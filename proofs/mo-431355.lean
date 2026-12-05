import OMAStatements.S_mo_431355
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro nodes ω hω f hf target
  let q : ℂ := Complex.I * (ω : ℂ)
  let P : ℂ → ℂ := fun z => ∏ x ∈ nodes, (z - (x : ℂ))
  have hP : Differentiable ℂ P := by
    dsimp [P]
    fun_prop
  have hPq : P q ≠ 0 := by
    intro hzero
    have hprod : ∀ x ∈ nodes, q - (x : ℂ) ≠ 0 := by
      intro x hx hz
      have him := congrArg Complex.im hz
      dsimp [q] at him
      simp at him
      exact hω him
    exact (Finset.prod_ne_zero_iff.mpr hprod) hzero
  let c : ℂ := (target - f q) / P q
  let g : ℂ → ℂ := fun z => f z + c * P z
  refine ⟨g, ?_, ?_, ?_⟩
  · dsimp [g]
    fun_prop
  · intro x hx
    have hzero : P (x : ℂ) = 0 := by
      dsimp [P]
      apply Finset.prod_eq_zero hx
      simp
    dsimp [g]
    rw [hzero]
    simp
  · dsimp [g, c]
    rw [div_mul_eq_mul_div]
    field_simp
    ring
