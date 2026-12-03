import OMAStatements.S_mo_407804
import Mathlib

/-!
Take `T` to be the image of the Bochner integral of the Hilbert space valued representative.
Evaluation at a Schwartz function composed with the embedding is a continuous linear functional
on the Hilbert space, so it commutes with the integral. Uniqueness holds because a tempered
distribution is determined by its values on Schwartz functions.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hΦ
  have key : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      j (∫ ω, f ω ∂μ) φ = ∫ ω, Φ ω φ ∂μ := by
    intro φ
    have h1 :=
      ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j).integral_comp_comm hf
    have h2 : ∫ ω, Φ ω φ ∂μ =
        ∫ ω, ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j) (f ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hΦ] with ω hω
      exact congrArg
        (fun T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ => T φ) hω.symm
    exact (h2.trans h1).symm
  refine ExistsUnique.intro _ key fun T hT => ?_
  refine DFunLike.ext _ _ fun φ => ?_
  rw [hT φ, key φ]
