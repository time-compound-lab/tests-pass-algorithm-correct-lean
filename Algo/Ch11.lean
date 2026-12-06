import Mathlib

/-! 第11章　貪欲法はいつ正しいか -/

namespace Ch11

-- 11.1 大きい硬貨から使えるだけ使う（大きい順に渡す）
def greedy : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: cs, n =>
    List.replicate (n / c) c ++ greedy cs (n % c)

#eval greedy [500, 100, 50, 10, 5, 1] 1234
#eval greedy [4, 3, 1] 6

-- 11.2 硬貨 4, 3, 1 円では、貪欲法は最少にならない
example : (greedy [4, 3, 1] 6).length = 3 ∧
    [3, 3].sum = 6 ∧ [3, 3].length = 2 := by
  decide

-- 11.4 日本の硬貨で、貪欲法が使う枚数
def yenG (n : ℕ) : ℕ :=
  n / 500 + n % 500 / 100 + n % 100 / 50
    + n % 50 / 10 + n % 10 / 5 + n % 5

theorem greedy_yen (n : ℕ) :
    (greedy [500, 100, 50, 10, 5, 1] n).length
      = yenG n := by
  simp only [greedy, List.length_append,
    List.length_replicate, List.length_nil, yenG]
  omega

-- 11.5 交換論法：取り替えられる限り取り替える
-- a, b, c, d, e, f は 1, 5, 10, 50, 100, 500 円の枚数
theorem yen_best : ∀ k a b c d e f : ℕ,
    a + b + c + d + e + f = k →
    yenG (a + 5 * b + 10 * c + 50 * d
      + 100 * e + 500 * f) ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a b c d e f hk
  by_cases ha : 5 ≤ a
  · -- 1 円 5 枚を、5 円 1 枚に
    have h := ih (k - 4) (by omega)
      (a - 5) (b + 1) c d e f (by omega)
    have hv : a - 5 + 5 * (b + 1) + 10 * c + 50 * d
        + 100 * e + 500 * f
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  by_cases hb : 2 ≤ b
  · -- 5 円 2 枚を、10 円 1 枚に
    have h := ih (k - 1) (by omega)
      a (b - 2) (c + 1) d e f (by omega)
    have hv : a + 5 * (b - 2) + 10 * (c + 1) + 50 * d
        + 100 * e + 500 * f
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  by_cases hc : 5 ≤ c
  · -- 10 円 5 枚を、50 円 1 枚に
    have h := ih (k - 4) (by omega)
      a b (c - 5) (d + 1) e f (by omega)
    have hv : a + 5 * b + 10 * (c - 5) + 50 * (d + 1)
        + 100 * e + 500 * f
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  by_cases hd : 2 ≤ d
  · -- 50 円 2 枚を、100 円 1 枚に
    have h := ih (k - 1) (by omega)
      a b c (d - 2) (e + 1) f (by omega)
    have hv : a + 5 * b + 10 * c + 50 * (d - 2)
        + 100 * (e + 1) + 500 * f
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  by_cases he : 5 ≤ e
  · -- 100 円 5 枚を、500 円 1 枚に
    have h := ih (k - 4) (by omega)
      a b c d (e - 5) (f + 1) (by omega)
    have hv : a + 5 * b + 10 * c + 50 * d
        + 100 * (e - 5) + 500 * (f + 1)
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  -- 取り替えられない払い方は、貪欲法の払い方
  unfold yenG
  set n := a + 5 * b + 10 * c + 50 * d
    + 100 * e + 500 * f
  have h1 : n % 5 = a := by omega
  have h2 : n % 10 / 5 = b := by omega
  have h3 : n % 50 / 10 = c := by omega
  have h4 : n % 100 / 50 = d := by omega
  have h5 : n % 500 / 100 = e := by omega
  have h6 : n / 500 = f := by omega
  omega

-- 11.6 同じ形の主張は、硬貨 4, 3, 1 円では偽
example : ¬ ∀ a b c : ℕ,
    (greedy [4, 3, 1] (a + 3 * b + 4 * c)).length
      ≤ a + b + c := by
  intro h
  have := h 0 2 0
  revert this
  decide

end Ch11
