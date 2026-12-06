# Lượt 5. Kiểm tra phát biểu đã chứng minh

Chạy khối lệnh này từ gốc kho sau lượt 4. Khối lệnh dựng mô-đun, chạy lại tệp để in kết quả, rà ba tệp Lean và đối chiếu nội dung các tệp thực hành trước và sau.

```sh
(
  ch26_practice=LeanBook/Ch26/Practice
  ch26_before=$(cksum "$ch26_practice"/*) || exit $?
  lake build +LeanBook.Ch26.Practice.Proof || exit $?
  lake env lean -DwarningAsError=true "$ch26_practice/Proof.lean" || exit $?

  ch26_scan_status=0
  git grep --no-index -n -w -E 'sorry|admit' -- "$ch26_practice"/*.lean ||
    ch26_scan_status=$?
  case "$ch26_scan_status" in
    0) printf '%s\n' 'Phát hiện từ sorry hoặc admit trong mã.' >&2
       exit 1 ;;
    1) printf '%s\n' 'Không thấy sorry hay admit trong ba tệp Lean.' ;;
    *) exit "$ch26_scan_status" ;;
  esac

  ch26_after=$(cksum "$ch26_practice"/*) || exit $?
  if [ "$ch26_before" != "$ch26_after" ]; then
    printf '%s\n' 'Kết quả cksum trước và sau khác nhau.' >&2
    exit 1
  fi
  printf '%s\n' 'Kết quả cksum trước và sau trùng nhau.'
)
```

Cả hai lệnh Lean đều kết thúc với mã `0` và không báo lỗi. Lệnh `lake env lean` chạy lại `#check` và `#print axioms` ngay cả khi Lake dùng bản dựng đã có.

```text
LeanBook.Ch26.Practice.image_inter_eq_matches_showcase.{u_1, u_2} (α : Type u_1) (β : Type u_2) :
  ImageInterStatement α β
'LeanBook.Ch26.Practice.image_inter_eq_matches_showcase' depends on axioms: [propext, Quot.sound]
```

Trong `paper.tex`, tính đơn ánh của `f` trong định lý `thm:image_inter` tương ứng với `Function.Injective f` trong `Showcase.lean`. Với hai tập `s`, `t` tùy ý, dấu `=` giữa `f '' (s ∩ t)` và `f '' s ∩ f '' t` là dấu bằng trong công thức ảnh của giao. `#check` xác nhận định lý đã chứng minh có kiểu `ImageInterStatement α β`. `#print axioms` cho biết chứng minh phụ thuộc vào `propext` và `Quot.sound`.

`git grep --no-index` đọc cả tệp chưa được đưa vào Git. Lệnh trả mã `1` vì không thấy hai từ cần rà trong `Draft.lean`, `Showcase.lean` và `Proof.lean`. Kết quả `cksum` trùng nhau cho cả bảy tệp trong `Practice` ở lần kiểm tra này.
