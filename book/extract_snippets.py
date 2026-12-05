"""Refresh the LaTeX listings from within the Lake environment."""

import json
import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "book"
MARKER = re.compile(r"-- (BEGIN|END): ([a-z][a-z0-9-]*)")


def read_snippets(source):
    lines = source.read_text(encoding="utf-8").splitlines()
    snippets = {}
    opened = None
    for number, line in enumerate(lines, start=1):
        marker = MARKER.fullmatch(line)
        if marker is None:
            continue
        kind, name = marker.groups()
        if kind == "BEGIN" and opened is None and name not in snippets:
            opened = (name, number)
        elif kind == "END" and opened is not None and opened[0] == name:
            first = opened[1] + 1
            snippets[name] = (first, number, "\n".join(lines[first - 1:number - 1]))
            opened = None
        else:
            raise SystemExit(f"{source}:{number}: invalid or repeated marker {name}")
    if opened is not None:
        raise SystemExit(f"{source}:{opened[1]}: unclosed marker {opened[0]}")
    return snippets


def lean_messages(source):
    result = subprocess.run(
        ["lean", "--json", "-DwarningAsError=true", str(source)],
        cwd=ROOT,
        text=True,
        capture_output=True,
        encoding="utf-8",
    )
    if result.returncode:
        raise SystemExit(result.stderr + result.stdout)
    return [json.loads(line) for line in result.stdout.splitlines() if line]


def write_text(path, value):
    text = value + "\n"
    if not path.is_file() or path.read_text(encoding="utf-8") != text:
        path.write_text(text, encoding="utf-8")


def main():
    manuscript = "\n".join(
        path.read_text(encoding="utf-8")
        for path in sorted(BOOK.rglob("*.tex"))
        if "generated" not in path.relative_to(BOOK).parts
    )
    code_ids = set(re.findall(r"\\LeanCode\{([a-z0-9-]+)\}", manuscript))
    output_ids = set(re.findall(r"\\LeanOutput\{([a-z0-9-]+)\}", manuscript))
    generated = {}
    sources = (
        source
        for folder in ("LeanBook", "Exercises", "Solutions", "Demos")
        for source in sorted((ROOT / folder).rglob("*.lean"))
    )
    for source in sources:
        snippets = read_snippets(source)
        messages = lean_messages(source) if output_ids.intersection(snippets) else []
        for name, (first, end, code) in snippets.items():
            if name in generated:
                raise SystemExit(f"{source}: repeated snippet {name}")
            output = "\n".join(
                message["data"].rstrip("\n")
                for message in messages
                if message["severity"] == "information"
                and first <= message["pos"]["line"] < end
            )
            generated[name] = (code, output)

    for name in sorted(code_ids | output_ids):
        if name not in generated:
            raise SystemExit(f"The manuscript refers to missing snippet {name}")
        if name in output_ids and not generated[name][1]:
            raise SystemExit(f"The manuscript expects output for snippet {name}")

    target = BOOK / "generated"
    target.mkdir(exist_ok=True)
    for name in sorted(code_ids):
        write_text(target / f"{name}.lean", generated[name][0])
    for name in sorted(output_ids):
        write_text(target / f"{name}.txt", generated[name][1])


if __name__ == "__main__":
    main()
