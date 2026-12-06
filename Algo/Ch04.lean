import Mathlib

/-! 第4章　二分探索 -/

namespace Ch04

-- 4.1 黒板の二分探索（x 以上の最初の位置を返す）
def search (a : ℕ → ℤ) (x : ℤ) (lo hi : ℕ) : ℕ :=
  if lo < hi then
    if a ((lo + hi) / 2) < x then
      search a x ((lo + hi) / 2 + 1) hi
    else search a x lo ((lo + hi) / 2)
  else lo
termination_by hi - lo

def A : ℕ → ℤ :=
  fun i => [1, 3, 5, 7, 9, 11].getD i 100

#eval search A 7 0 6
#eval search A 8 0 6

-- 4.5 不変条件：lo の左は x 未満、hi から先は x 以上
theorem search_spec (a : ℕ → ℤ) (ha : Monotone a)
    (x : ℤ) (n lo hi : ℕ) (hhi : hi ≤ n)
    (hL : ∀ i < lo, a i < x)
    (hR : ∀ i, hi ≤ i → i < n → x ≤ a i) :
    (∀ i < search a x lo hi, a i < x) ∧
    (∀ i, search a x lo hi ≤ i → i < n →
      x ≤ a i) := by
  fun_induction search a x lo hi with
  | case1 lo hi h hmid ih =>
    apply ih hhi
    · intro i hi'
      have : a i ≤ a ((lo + hi) / 2) := ha (by omega)
      linarith
    · exact hR
  | case2 lo hi h hmid ih =>
    apply ih (by omega) hL
    intro i hi' _
    have : a ((lo + hi) / 2) ≤ a i := ha hi'
    linarith
  | case3 lo hi h =>
    refine ⟨hL, ?_⟩
    intro i hi' hn
    exact hR i (by omega) hn

-- 4.7 32 ビットの整数は、あふれると 0 に戻る
#eval (4294967295 : UInt32) + 1

#eval ((3000000000 : UInt32) + 3000000002) / 2

#eval (3000000000 : UInt32)
  + (3000000002 - 3000000000) / 2

-- 4.7 直し方は、自然数の世界では同じ値
example (lo hi : ℕ) (h : lo ≤ hi) :
    lo + (hi - lo) / 2 = (lo + hi) / 2 := by
  omega

end Ch04
