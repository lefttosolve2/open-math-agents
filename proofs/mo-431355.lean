import OMAStatements.S_mo_431355
open OMA.S_mo_431355
open scoped BigOperators
namespace OMAAux_S_mo_431355

theorem main_aux : ∀ (nodes : Finset ℝ) (ω : ℝ) (_hω : ω ≠ 0)
    (f : ℂ → ℂ) (_hf : Differentiable ℂ f) (target : ℂ),
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ x ∈ nodes, g (x : ℂ) = f (x : ℂ)) ∧
      g (Complex.I * (ω : ℂ)) = target  := by
  intro nodes ω hω f hf target
  set w : ℂ := Complex.I * (ω : ℂ) with hw
  set q : ℂ → ℂ := fun z => ∏ x ∈ nodes, (z - (x : ℂ)) with hq
  have hqd : Differentiable ℂ q :=
    Differentiable.fun_finsetProd fun x _ => differentiable_id.sub_const _
  have hqw : q w ≠ 0 := by
    simp only [hq]
    rw [Finset.prod_ne_zero_iff]
    intro x _ h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp [hw] at this
    exact hω this
  refine ⟨fun z => f z + (target - f w) / q w * q z, hf.add (hqd.const_mul _), fun x hx => ?_, ?_⟩
  · have : q x = 0 := by
      simp only [hq]
      exact Finset.prod_eq_zero hx (by simp)
    simp [this]
  · show f w + (target - f w) / q w * q w = target
    rw [div_mul_cancel₀ _ hqw]; ring
end OMAAux_S_mo_431355

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by exact @OMAAux_S_mo_431355.main_aux
