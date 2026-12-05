import OMAStatements.S_mo_431355
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro nodes ω hω f hf target
  have hq0 : (∏ x ∈ nodes, (Complex.I * (ω : ℂ) - (x : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x _ h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hω h2
  have hqd : Differentiable ℂ (fun z : ℂ => ∏ x ∈ nodes, (z - (x : ℂ))) := by
    apply Differentiable.fun_finsetProd
    intro x _
    exact differentiable_id.sub_const _
  refine ⟨fun z => f z + (target - f (Complex.I * (ω : ℂ))) /
      (∏ x ∈ nodes, (Complex.I * (ω : ℂ) - (x : ℂ))) * ∏ x ∈ nodes, (z - (x : ℂ)), ?_, ?_, ?_⟩
  · exact hf.add (hqd.const_mul _)
  · intro x hx
    have hz : (∏ y ∈ nodes, ((x : ℂ) - (y : ℂ))) = 0 :=
      Finset.prod_eq_zero hx (sub_self _)
    simp only [hz, mul_zero, add_zero]
  · simp only
    rw [div_mul_cancel₀ _ hq0]
    ring
