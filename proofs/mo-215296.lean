import OMAStatements.S_mo_215296
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r h0 h1
  have key : ∀ s : ℝ, |s| < 1 → ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x ^ 2 + 2 * s * x * y + y ^ 2 := by
    intro s hs x y hxy
    have hs2 : s ^ 2 < 1 := by nlinarith [abs_nonneg s, sq_abs s]
    by_cases hy : y = 0
    · subst hy
      rcases hxy with hx | hx
      · have : 0 < x ^ 2 := by positivity
        nlinarith
      · exact absurd rfl hx
    · have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg (x + s * y), mul_pos (sub_pos.mpr hs2) this]
  refine ⟨key r (by rw [abs_lt]; constructor <;> linarith), fun x y hxy => ?_, ?_, ?_⟩
  · have := key (-r) (by rw [abs_lt]; constructor <;> linarith) x y hxy
    linarith
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_215296.R] at this
    linarith
  · simp only [OMA.S_mo_215296.D]
    congr 1
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    ring
