"""Dựng lại năm lượt thực hành từ các tệp đã lưu, trong một thư mục riêng."""

import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


BUNDLE = Path(__file__).resolve().parent
ROOT = BUNDLE.parents[2]
MODULE_PATH = Path("LeanBook/Ch26/Practice")
LEAN = ["lean", "-DwarningAsError=true"]

STATEMENT = """\
import LeanBook.Ch26.Practice.Showcase
open LeanBook.Ch26.Practice

example (α β : Type*) :
    ImageInterStatement α β ↔
      (∀ f : α → β, Function.Injective f → ∀ s t : Set α,
        f '' (s ∩ t) = f '' s ∩ f '' t) := Iff.rfl
"""

COUNTEREXAMPLE = """\
example (b : Bool) : constTrue b = true := rfl

example :
    constTrue '' (({true} : Set Bool) ∩ {false}) ≠
      constTrue '' {true} ∩ constTrue '' {false} :=
  const_true_image_inter_ne
"""

PROOF_INTERFACE = """\
import LeanBook.Ch26.Practice.Proof
open LeanBook.Ch26.Practice

example (α β : Type*) : ImageInterStatement α β :=
  fun f hf s t => image_inter_eq_of_injective f hf s t
"""


def code_block(path, language):
    markdown = path.read_text(encoding="utf-8")
    blocks = re.findall(rf"^```{language}\n(.*?)^```$", markdown, re.M | re.S)
    if len(blocks) != 1:
        raise ValueError(f"{path.name} cần đúng một khối mã {language}.")
    return blocks[0]


def theorem(path):
    tex = path.read_text(encoding="utf-8")
    statements = re.findall(
        r"\\begin\{theorem\}\s*\\label\{thm:image_inter\}(.*?)\\end\{theorem\}",
        tex, re.S,
    )
    if len(statements) != 1:
        raise ValueError(f"{path.name} cần đúng một định lý có nhãn thm:image_inter.")
    return statements[0].split()


def check_stubs(source, name):
    if re.search(r"\b(?:sorry|admit)\b", source):
        raise ValueError(f"{name} còn chứa sorry hoặc admit.")


def main():
    if not os.environ.get("LEAN_PATH"):
        raise ValueError("Hãy chạy make check-ch26 từ gốc kho.")
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="ch26-check-", dir=build))
    print(f"Thư mục kết quả: {work.relative_to(ROOT)}", flush=True)

    practice = work / MODULE_PATH
    practice.mkdir(parents=True)
    lib = work / "lib"
    (lib / MODULE_PATH).mkdir(parents=True)
    tex_cache = work / "texmf-cache"
    tex_cache.mkdir()

    # Keep Mathlib's search paths while excluding modules built by the book.
    project_lib = (ROOT / ".lake/build/lib/lean").resolve()
    search_paths = [
        path for path in os.environ["LEAN_PATH"].split(os.pathsep)
        if path and Path(path).resolve() != project_lib
    ]
    env = dict(
        os.environ, LEAN_PATH=os.pathsep.join([str(lib), *search_paths]),
        TEXMFCACHE=str(tex_cache), TEXMFVAR=str(tex_cache),
    )

    def run(log_name, args, stdin=None):
        log = work / log_name
        result = subprocess.run(
            args, cwd=work, env=env, input=stdin,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
        )
        log.write_text(result.stdout, encoding="utf-8")
        if result.returncode:
            raise ValueError(
                f"{args[0]} kết thúc với mã {result.returncode}. Xem {log.relative_to(ROOT)}."
            )
        return result.stdout

    def copy_output(source, destination=practice):
        path = BUNDLE / "outputs" / source
        if not path.read_bytes().strip():
            raise ValueError(f"Tệp mẫu {source} rỗng.")
        return Path(shutil.copyfile(path, destination / path.name))

    def compile_lean(file_name, log_name):
        source = practice / file_name
        check_stubs(source.read_text(encoding="utf-8"), file_name)
        olean = lib / MODULE_PATH / source.with_suffix(".olean").name
        run(log_name, [*LEAN, f"--root={work}", "-o", str(olean), str(source)])

    for name in ("Draft.lean", "paper.tex"):
        shutil.copyfile(BUNDLE / name, practice / name)

    copy_output("01/Showcase.lean")
    copy_output("01/RESPONSE.md", work)
    compile_lean("Showcase.lean", "01-showcase.log")
    run("01-statement.log", [*LEAN, "--stdin"], STATEMENT)
    print("Lượt 1. Phát biểu Lean đúng mẫu.", flush=True)

    audit = copy_output("02/AUDIT.md")
    _, start, body = code_block(audit, "sh").partition("<<'LEAN'\n")
    source, stop, rest = body.partition("\nLEAN\n")
    if not start or not stop or rest.strip():
        raise ValueError("Không đọc được đoạn Lean trong AUDIT.md.")
    check_stubs(source, audit.name)
    result = run("02-audit.log", [*LEAN, "--stdin"], source + "\n\n" + COUNTEREXAMPLE)
    if not all(name in result for name in ("Set.image_inter_subset", "Set.image_inter :")):
        raise ValueError("AUDIT.md chưa in đủ hai chữ ký Mathlib. Xem 02-audit.log.")
    print("Lượt 2. Đã tra hai bổ đề Mathlib và kiểm tra phản ví dụ Bool.", flush=True)

    refactored = copy_output("03/refactored.tex")
    blueprint = copy_output("03/BLUEPRINT.md").read_text(encoding="utf-8")
    if theorem(refactored) != theorem(practice / "paper.tex"):
        raise ValueError("Phát biểu trong refactored.tex khác paper.tex.")
    for name in ("image_inter_subset_draft", "image_inter_eq_of_injective",
                 "image_inter_eq_matches_showcase", "ImageInterStatement"):
        if name not in blueprint:
            raise ValueError(f"BLUEPRINT.md thiếu khai báo {name}.")
    run("03-latexmk.log", ["latexmk", "-lualatex", "-interaction=nonstopmode",
                          "-halt-on-error", "-file-line-error", f"-outdir={work}",
                          str(refactored)])
    if not (work / "refactored.pdf").is_file():
        raise ValueError("Chưa tạo được refactored.pdf.")
    print("Lượt 3. Nhãn và phát biểu khớp, đã dựng refactored.pdf.", flush=True)

    proof = copy_output("04/Proof.lean")
    compile_lean("Draft.lean", "04-draft.log")
    compile_lean("Proof.lean", "04-proof.log")
    run("04-interface.log", [*LEAN, "--stdin"], PROOF_INTERFACE)
    print("Lượt 4. Đã dựng Proof.lean với Draft và Showcase.", flush=True)

    recorded = copy_output("05/CHECK.md", work)
    before = {path.name: path.read_bytes() for path in practice.iterdir()}
    actual = run("05-proof.log", [*LEAN, f"--root={work}", str(proof)])
    if (actual.split() != code_block(recorded, "text").split()
            or "ImageInterStatement α β" not in actual
            or "depends on axioms: [propext, Quot.sound]" not in actual):
        raise ValueError("Chữ ký hoặc tiên đề khác CHECK.md. Xem 05-proof.log.")
    if before != {path.name: path.read_bytes() for path in practice.iterdir()}:
        raise ValueError("Tệp thực hành đã đổi ở lượt kiểm tra.")
    print("Lượt 5. Chữ ký và tiên đề khớp CHECK.md. Đã rà sorry, admit và so nội dung các tệp.",
          flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(f"Kiểm tra Chương 26 thất bại. {error}") from error
