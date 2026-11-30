import OMAStatements.S_mo_408793
import Mathlib

/-- The region is the interval `[0, p/q]`, whose Lebesgue measure is `p/q`. -/
theorem OMA.solution : type_of% @OMA.S_mo_408793.main := by
  intro p q _ hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hset : {x : ℝ | 0 ≤ x ∧ 0 ≤ (p : ℝ) - (q : ℝ) * x} = Set.Icc 0 ((p : ℝ) / q) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc, le_div_iff₀ hq']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  rw [hset, Real.volume_Icc, sub_zero]
