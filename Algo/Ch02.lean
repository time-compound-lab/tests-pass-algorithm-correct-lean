import Mathlib

/-! 第2章　止まることを示す -/

namespace Ch02

-- 2.2 何もしなくても止まると分かる再帰
def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

#eval sumTo 100

-- 2.3 何が減るのかを書く
def digits (n : ℕ) : ℕ :=
  if n < 10 then 1 else digits (n / 10) + 1
termination_by n
decreasing_by omega

#eval digits 2100

-- 2.4 二つの量が辞書式に減る
def acker : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | m + 1, 0 => acker m 1
  | m + 1, n + 1 => acker m (acker (m + 1) n)
termination_by m n => (m, n)

#eval acker 2 3

-- 2.5 コラッツ：止まるかどうか、誰も知らない
partial def collatz (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else if n % 2 = 0 then collatz (n / 2) + 1
  else collatz (3 * n + 1) + 1

#eval collatz 27

-- 2.6 燃料を渡して、有限の範囲だけ試す
def reaches : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if n ≤ 1 then true
    else if n % 2 = 0 then reaches fuel (n / 2)
    else reaches fuel (3 * n + 1)

example : ∀ n < 100, reaches 120 n = true := by
  decide +kernel

end Ch02
