import OMAStatements.S_mo_67675
import Mathlib

/-!
The coordinates of a map `F` and the map built from a family `B` correspond to each other:
`B i ω = F ω i`. A family of measurable maps is independent exactly when the law of the joint map
is the product of the marginal laws, and the marginals of the product of fair coins are fair coins.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_67675.main := by
  intro C hC
  constructor
  · rintro ⟨F, hF, hmap⟩
    refine ⟨fun i ω => F ω i, fun i => (measurable_pi_apply i).comp hF, fun μ hμ => ?_⟩
    have hprob : IsProbabilityMeasure μ := hC μ hμ
    have hBm : ∀ i, Measurable (fun ω => F ω i) := fun i => (measurable_pi_apply i).comp hF
    have hlaw : ∀ i, μ.map (fun ω => F ω i) = OMA.S_mo_67675.fairCoin := by
      intro i
      have h1 : μ.map (fun ω => F ω i) = (μ.map F).map (fun x => x i) :=
        (Measure.map_map (measurable_pi_apply i) hF).symm
      rw [h1, hmap μ hμ]
      exact Measure.infinitePi_map_eval (fun _ : ℕ => OMA.S_mo_67675.fairCoin) i
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hBm).mpr ?_, hlaw⟩
    show μ.map F = Measure.infinitePi (fun i => μ.map (fun ω => F ω i))
    have h3 : (fun i => μ.map (fun ω => F ω i)) = fun _ => OMA.S_mo_67675.fairCoin := funext hlaw
    rw [hmap μ hμ, h3]
    rfl
  · rintro ⟨B, hB, hall⟩
    refine ⟨fun ω i => B i ω, measurable_pi_iff.mpr hB, fun μ hμ => ?_⟩
    have hprob : IsProbabilityMeasure μ := hC μ hμ
    obtain ⟨hind, hlaw⟩ := hall μ hμ
    have h3 : (fun i => μ.map (B i)) = fun _ => OMA.S_mo_67675.fairCoin := funext hlaw
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hB).mp hind, h3]
    rfl
