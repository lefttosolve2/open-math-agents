import OMAStatements.S_mo_85441

open OMA.S_mo_85441

theorem OMA.solution : type_of% @OMA.S_mo_85441.main := by
  intro E _ _ φ hC hS _
  have hf : Differentiable ℝ (fun p : ℝ × E => φ p.1 p.2) := hC.differentiable (by simp)
  have hd : ∀ t a, HasDerivAt (fun s => φ s a) (deriv (fun s => φ s a) t) t := by
    intro t a
    have h2 : DifferentiableAt ℝ (fun s : ℝ => (s, a)) t :=
      differentiableAt_id.prodMk (differentiableAt_const a)
    exact ((hf (t, a)).comp t h2).hasDerivAt
  have hv : ∀ t a, deriv (fun s => φ s ((φ t).symm (φ t a))) t = deriv (fun s => φ s a) t := by
    intro t a
    simp only [Equiv.symm_apply_apply]
  refine ⟨fun t x => deriv (fun s => φ s ((φ t).symm x)) t, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t a
    simp only [hv]
    exact hd t a
  · intro t x
    rfl
  · intro t x
    exact hd t _
  · intro t a
    simp only [hv]
    have hs : DifferentiableAt ℝ (φ t).symm (φ t a) :=
      (hS t).differentiable (by simp) _
    exact hs.hasFDerivAt.comp_hasDerivAt t (hd t a)
  · intro ψ t x
    simp only [hv]
    exact hd t _
  · intro ψ hψ t x
    simp only [hv]
    exact (hψ _).hasFDerivAt.comp_hasDerivAt t (hd t x)
  · intro w hw
    funext t x
    exact hw.2.1 t x
