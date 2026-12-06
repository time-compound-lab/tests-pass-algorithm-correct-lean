import Mathlib

/-! はじめに -/

namespace Ch00

-- Lean の最小限のおさらい
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith

example (h : ∃ n : ℕ, 10 < n) : ∃ m : ℕ, 9 < m := by
  obtain ⟨n, hn⟩ := h
  use n
  omega

-- プログラムと、その性質の証明
def double (n : ℕ) : ℕ := n + n

#eval double 21

theorem double_eq (n : ℕ) : double n = 2 * n := by
  unfold double
  omega

end Ch00
