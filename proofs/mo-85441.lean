import OMAStatements.S_mo_85441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_85441.main := by
  intro E _ _ φ hF hsymm _
  have hd : ∀ (a : E) (t : ℝ), HasDerivAt (fun s => φ s a) (deriv (fun s => φ s a) t) t := by
    intro a t
    have h1 : DifferentiableAt ℝ (fun p : ℝ × E => φ p.1 p.2) (t, a) :=
      (hF.differentiable (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun s : ℝ => (s, a)) t :=
      differentiableAt_id.prodMk (differentiableAt_const a)
    exact (h1.comp t h2).hasDerivAt
  let v : ℝ → E → E := fun t x => deriv (fun s => φ s ((φ t).symm x)) t
  have P1 : ∀ t a, HasDerivAt (fun s => φ s a) (v t (φ t a)) t := by
    intro t a
    have : v t (φ t a) = deriv (fun s => φ s a) t := by
      simp only [v, Equiv.symm_apply_apply]
    rw [this]; exact hd a t
  refine ⟨v, ⟨P1, fun t x => rfl, fun t x => hd _ t, fun t a => ?_, fun ψ t x => P1 t (ψ x),
    fun ψ hψ t x => ?_⟩, ?_⟩
  · have hs : HasFDerivAt (φ t).symm (fderiv ℝ (φ t).symm (φ t a)) (φ t a) :=
      ((hsymm t).differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hs.comp_hasDerivAt t (P1 t a)
  · exact (hψ (φ t x)).hasFDerivAt.comp_hasDerivAt t (P1 t x)
  · rintro w ⟨hw, -⟩
    funext t y
    have e1 := hw t ((φ t).symm y)
    have e2 := P1 t ((φ t).symm y)
    rw [Equiv.apply_symm_apply] at e1 e2
    exact e1.unique e2
