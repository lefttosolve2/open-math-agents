import OMAStatements.S_mo_403021

namespace OMA.P_mo_403021

open OMA.S_mo_403021 MeasureTheory Filter Topology

theorem solution : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (C : ℝ),
    (∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C) →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ᵐ x ∂μ, |g x| ≤ C := by
  intro Ω _ μ f g C hf ht
  filter_upwards [ae_all_iff.mpr hf, ht] with x hfx htx
  exact le_of_tendsto htx.abs (Eventually.of_forall hfx)

end OMA.P_mo_403021

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := OMA.P_mo_403021.solution
