import OMAStatements.S_mo_431355

open scoped BigOperators

namespace OMA.S_mo_431355

private lemma solution_proof :
    ∀ (nodes : Finset ℝ) (ω : ℝ) (_hω : ω ≠ 0)
      (f : ℂ → ℂ) (_hf : Differentiable ℂ f) (target : ℂ),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        (∀ x ∈ nodes, g (x : ℂ) = f (x : ℂ)) ∧
        g (Complex.I * (ω : ℂ)) = target := by
  intro nodes ω hω f hf target
  let P : ℂ → ℂ := fun z => ∏ x ∈ nodes, (z - (x : ℂ))
  have hP_diff : Differentiable ℂ P := by
    induction nodes using Finset.induction_on with
    | empty =>
      simpa [P] using differentiable_const (1 : ℂ)
    | insert a s ha ih =>
      have heq : (fun z : ℂ => ∏ x ∈ insert a s, (z - (x : ℂ))) =
          fun z : ℂ => (z - (a : ℂ)) * ∏ x ∈ s, (z - (x : ℂ)) := by
        funext z
        exact Finset.prod_insert ha
      rw [show P = fun z : ℂ => ∏ x ∈ insert a s, (z - (x : ℂ)) from rfl, heq]
      exact (differentiable_id.sub (differentiable_const _)).mul ih
  have hP_ne : P (Complex.I * (ω : ℂ)) ≠ 0 := by
    dsimp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro x _ h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add, add_zero, sub_zero, Complex.zero_im] at him
    exact hω him
  let c : ℂ := (target - f (Complex.I * (ω : ℂ))) / P (Complex.I * (ω : ℂ))
  let g : ℂ → ℂ := fun z => f z + c * P z
  refine ⟨g, hf.add ((differentiable_const c).mul hP_diff), ?_, ?_⟩
  · intro x hx
    have hPx : P (x : ℂ) = 0 := Finset.prod_eq_zero hx (sub_self _)
    simp [g, hPx]
  · dsimp only [g, c]
    rw [div_mul_cancel₀ _ hP_ne]
    ring

end OMA.S_mo_431355

theorem OMA.solution : type_of% @OMA.S_mo_431355.main :=
  OMA.S_mo_431355.solution_proof
