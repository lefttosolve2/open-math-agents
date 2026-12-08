import OMAStatements.S_mo_35005
import Mathlib
theorem MAIN350 : ∀ (n : ℕ) (x : ℝ) (α β c : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (y : ℕ → ℝ),
    (∀ k : ℕ, 1 ≤ k → F (k + 1) x = α k * F k x + β k * F (k - 1) x) → y (n + 2) = 0 →
    y (n + 1) = 0 → (∀ k : ℕ, 1 ≤ k → k ≤ n → y k = α k * y (k + 1) + β (k + 1) * y (k + 2) + c k) →
    ∑ k ∈ Finset.range (n + 1), c k * F k x = y 1 * F 1 x + (β 1 * y 2 + c 0) * F 0 x := by
  intro n x α β c F y hF hy2 hy1 hy
  have key : ∀ m, m ≤ n → ∑ k ∈ Finset.range m, c (k + 1) * F (k + 1) x =
      y 1 * F 1 x + β 1 * y 2 * F 0 x - y (m + 1) * F (m + 1) x - β (m + 1) * y (m + 2) * F m x := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have e1 := hF (m + 1) (by omega)
      have e2 := hy (m + 1) (by omega) hm
      simp only [Nat.add_sub_cancel] at e1
      rw [Finset.sum_range_succ, ih (by omega)]
      rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl] at *
      linear_combination (-(F (m + 1) x)) * e2 + y (m + 2) * e1
  rw [Finset.sum_range_succ', key n le_rfl, hy1, hy2]
  ring
theorem OMA.solution : type_of% @OMA.S_mo_35005.main := by
  exact MAIN350
