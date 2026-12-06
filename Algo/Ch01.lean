import Mathlib

/-! 第1章　テストが通れば正しいのか -/

namespace Ch01

-- 1.1 佐伯の最大値
def maxOf : List ℤ → ℤ
  | [] => 0
  | x :: xs => max x (maxOf xs)

#eval maxOf [3, 1, 4, 1, 5]

-- 1.2 テストは example で書ける
example : maxOf [3, 1, 4, 1, 5] = 5 := by decide
example : maxOf [2, 7, 1, 8] = 8 := by decide
example : maxOf [10] = 10 := by decide

-- 1.3 採点の入力
#eval maxOf [-3, -1, -4]

-- 1.5 仕様の前半：どの要素よりも小さくない
theorem le_maxOf (l : List ℤ) :
    ∀ y ∈ l, y ≤ maxOf l := by
  induction l with
  | nil =>
    intro y hy
    simp at hy
  | cons x xs ih =>
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_max_left _ _
    · exact le_trans (ih y hy) (le_max_right _ _)

-- 1.5 仕様の後半は成り立たない
example : maxOf [-3, -1] ∉ [-3, -1] := by decide

-- 1.6 直した版：最初の要素から始める
def maxFrom : ℤ → List ℤ → ℤ
  | x, [] => x
  | x, y :: ys => max x (maxFrom y ys)

#eval maxFrom (-3) [-1, -4]

theorem maxFrom_mem (x : ℤ) (xs : List ℤ) :
    maxFrom x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [maxFrom]
  | cons y ys ih =>
    simp only [maxFrom]
    rcases max_choice x (maxFrom y ys) with h | h
    · rw [h]
      simp
    · rw [h]
      exact List.mem_cons_of_mem x (ih y)

theorem le_maxFrom (x : ℤ) (xs : List ℤ) :
    ∀ z ∈ x :: xs, z ≤ maxFrom x xs := by
  induction xs generalizing x with
  | nil => simp [maxFrom]
  | cons y ys ih =>
    intro z hz
    simp only [maxFrom]
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact le_max_left _ _
    · exact le_trans (ih y z (List.mem_cons.mpr hz))
        (le_max_right _ _)

-- 1.7 有限なら全部試せる
example : ∀ a b : Fin 8, max a b = max b a := by
  decide

end Ch01
