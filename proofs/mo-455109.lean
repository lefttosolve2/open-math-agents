import OMAStatements.S_mo_455109
import Mathlib

namespace T455109
open MeasureTheory ProbabilityTheory OMA.S_mo_455109

lemma c2facts {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ z, HasDerivAt f (deriv f z) z) ∧ (∀ z, HasDerivAt (deriv f) (deriv (deriv f) z) z) := by
  refine ⟨fun z => ((hf.differentiable (by norm_num)) z).hasDerivAt, fun z => ?_⟩
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]; exact hf
  have := (contDiff_succ_iff_deriv.mp h2).2.2
  exact ((this.differentiable (by norm_num)) z).hasDerivAt

lemma keyAB (B V R P B1 V1 V2 R1 R2 P1 P2 : ℝ → ℝ)
    (hB : ∀ z, HasDerivAt B (B1 z) z) (hV : ∀ z, HasDerivAt V (V1 z) z)
    (hV1 : ∀ z, HasDerivAt V1 (V2 z) z) (hR : ∀ z, HasDerivAt R (R1 z) z)
    (hR1 : ∀ z, HasDerivAt R1 (R2 z) z) (hP : ∀ z, HasDerivAt P (P1 z) z)
    (hP1 : ∀ z, HasDerivAt P1 (P2 z) z) (hPne : ∀ z, P z ≠ 0) (hRne : ∀ z, R z ≠ 0) (x : ℝ) :
    forward B V R x * P x - R x * generator B V P x =
        forward (fun z => B z + V z * deriv P z / P z) V (fun z => R z * P z) x ∧
    forward B V R x * P x - R x * generator B V P x =
        -forward (fun z => -B z + deriv (fun z => V z * R z) z / R z) V (fun z => R z * P z) x := by
  have dP : deriv P = P1 := funext fun z => (hP z).deriv
  have dP1 : deriv P1 = P2 := funext fun z => (hP1 z).deriv
  have dR : deriv R = R1 := funext fun z => (hR z).deriv
  have dR1 : deriv R1 = R2 := funext fun z => (hR1 z).deriv
  have dBR : deriv (fun z => B z * R z) x = B1 x * R x + B x * R1 x := ((hB x).mul (hR x)).deriv
  have dVR : deriv (fun z => V z * R z) = fun z => V1 z * R z + V z * R1 z :=
    funext fun z => ((hV z).mul (hR z)).deriv
  have ddVR : deriv (fun z => V1 z * R z + V z * R1 z) x =
      V2 x * R x + V1 x * R1 x + (V1 x * R1 x + V x * R2 x) :=
    (((hV1 x).mul (hR x)).add ((hV x).mul (hR1 x))).deriv
  have dVRP : deriv (fun z => V z * (R z * P z)) =
      fun z => V1 z * (R z * P z) + V z * (R1 z * P z + R z * P1 z) :=
    funext fun z => ((hV z).mul ((hR z).mul (hP z))).deriv
  have ddVRP : deriv (fun z => V1 z * (R z * P z) + V z * (R1 z * P z + R z * P1 z)) x =
      V2 x * (R x * P x) + V1 x * (R1 x * P x + R x * P1 x) +
        (V1 x * (R1 x * P x + R x * P1 x) +
          V x * (R2 x * P x + R1 x * P1 x + (R1 x * P1 x + R x * P2 x))) :=
    (((hV1 x).mul ((hR x).mul (hP x))).add
      ((hV x).mul (((hR1 x).mul (hP x)).add ((hR x).mul (hP1 x))))).deriv
  have eA : (fun z => (B z + V z * deriv P z / P z) * (R z * P z)) =
      fun z => B z * (R z * P z) + V z * R z * P1 z := by
    funext z; rw [dP]; field_simp [hPne z]
  have dA : deriv (fun z => B z * (R z * P z) + V z * R z * P1 z) x =
      B1 x * (R x * P x) + B x * (R1 x * P x + R x * P1 x) +
        ((V1 x * R x + V x * R1 x) * P1 x + V x * R x * P2 x) :=
    (((hB x).mul ((hR x).mul (hP x))).add (((hV x).mul (hR x)).mul (hP1 x))).deriv
  have eB : (fun z => (-B z + deriv (fun z => V z * R z) z / R z) * (R z * P z)) =
      fun z => -(B z * (R z * P z)) + (V1 z * R z + V z * R1 z) * P z := by
    funext z; rw [dVR]; field_simp [hRne z]
  have dB : deriv (fun z => -(B z * (R z * P z)) + (V1 z * R z + V z * R1 z) * P z) x =
      -(B1 x * (R x * P x) + B x * (R1 x * P x + R x * P1 x)) +
        ((V2 x * R x + V1 x * R1 x + (V1 x * R1 x + V x * R2 x)) * P x +
          (V1 x * R x + V x * R1 x) * P1 x) :=
    (((hB x).mul ((hR x).mul (hP x))).neg.add
      ((((hV1 x).mul (hR x)).add ((hV x).mul (hR1 x))).mul (hP x))).deriv
  unfold forward generator
  rw [eA, eB, dA, dB, dVRP, ddVRP, dBR, dVR, ddVR, dP, dP1]
  constructor <;> ring

lemma fwd_const_mul (B V f : ℝ → ℝ) (c y : ℝ) :
    forward B V (fun z => c * f z) y = c * forward B V f y := by
  unfold forward
  have e1 : (fun z => B z * (c * f z)) = fun z => c * (B z * f z) := by funext z; ring
  have e2 : (fun z => V z * (c * f z)) = fun z => c * (V z * f z) := by funext z; ring
  rw [e1, e2]
  simp only [deriv_const_mul_field']
  ring

lemma timeDeriv (f : ℝ × ℝ → ℝ) (t δ : ℝ) (hf : DifferentiableAt ℝ f (t, t + δ)) :
    HasDerivAt (fun s => f (s, s + δ))
      (deriv (fun s => f (s, t + δ)) t + deriv (fun s => f (t, s)) (t + δ)) t := by
  have hF := hf.hasFDerivAt
  have h1 : HasDerivAt (fun s => f (s, t + δ)) (fderiv ℝ f (t, t + δ) (1, 0)) t :=
    hF.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (t + δ)))
  have h2 : HasDerivAt (fun s => f (t, s)) (fderiv ℝ f (t, t + δ) (0, 1)) (t + δ) :=
    hF.comp_hasDerivAt (t + δ) ((hasDerivAt_const (t + δ) t).prodMk (hasDerivAt_id (t + δ)))
  have h3 : HasDerivAt (fun s => f (s, s + δ)) (fderiv ℝ f (t, t + δ) (1, 1)) t :=
    hF.comp_hasDerivAt t ((hasDerivAt_id t).prodMk ((hasDerivAt_id t).add_const δ))
  rw [h1.deriv, h2.deriv, ← map_add]
  simpa using h3

lemma measPart (ρ : ℝ → ℝ) (hρm : Measurable ρ) (hρ : ∀ x, 0 ≤ ρ x)
    (q2 : ℝ → ℝ → ℝ) (hq : Measurable (Function.uncurry q2))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (hm : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hK : ∀ x, K x = volume.withDensity (fun y => ENNReal.ofReal (q2 x y))) :
    μ ⊗ₘ K = volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1 * q2 z.1 z.2)) := by
  have hqm : Measurable (Function.uncurry fun x y => ENNReal.ofReal (q2 x y)) :=
    ENNReal.measurable_ofReal.comp hq
  have hKe : K = (Kernel.const ℝ (volume : Measure ℝ)).withDensity
      (fun x y => ENNReal.ofReal (q2 x y)) := by
    ext1 x
    rw [Kernel.withDensity_apply _ hqm, Kernel.const_apply, hK]
  have : IsSFiniteKernel ((Kernel.const ℝ (volume : Measure ℝ)).withDensity
      (fun x y => ENNReal.ofReal (q2 x y))) := by rw [← hKe]; infer_instance
  rw [hKe, Measure.compProd_withDensity hqm, Measure.compProd_const, hm,
    prod_withDensity_left (show Measurable fun x => ENNReal.ofReal (ρ x) from hρm.ennreal_ofReal), Measure.volume_eq_prod,
    ← withDensity_mul]
  · congr 1
    funext z
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (hρ z.1)]
  · exact hρm.ennreal_ofReal.comp measurable_fst
  · exact hqm

end T455109

open MeasureTheory ProbabilityTheory OMA.S_mo_455109 T455109 in
theorem OMA.solution : type_of% @OMA.S_mo_455109.main := by
  intro b a r p h δ t hδ ht hr hp hmk μ _ K _ hm hK
  refine ⟨measPart (r t) (h.marginal_smooth t ht).continuous.measurable (fun z => (hr z).le)
    (p (t, t + δ)) hmk μ K hm hK, fun x y => ?_⟩
  have htd : t < t + δ := by linarith
  obtain ⟨hB, -⟩ := c2facts (h.drift_smooth t ht)
  obtain ⟨hV, hV1⟩ := c2facts (h.variance_smooth t ht)
  obtain ⟨hR, hR1⟩ := c2facts (h.marginal_smooth t ht)
  obtain ⟨hP, hP1⟩ := c2facts (h.kernel_smooth t ht (t + δ) htd y)
  have hAB := keyAB (b t) (variance a t) (r t) (fun z => p (t, t + δ) z y) _ _ _ _ _ _ _ hB hV hV1 hR hR1
    hP hP1 (fun z => (hp z y).ne') (fun z => (hr z).ne') x
  have hT := timeDeriv (fun z => p z x y) t δ (h.time_regular t ht (t + δ) htd x y)
  rw [h.kernel_backward t ht (t + δ) htd x y, h.kernel_forward t ht (t + δ) htd x y] at hT
  have hD : HasDerivAt (fun s => r s x * p (s, s + δ) x y) _ t :=
    (h.marginal_forward t ht x).mul hT
  have eq1 : (fun s => lagDensity r p δ s x y) = fun s => r s x * p (s, s + δ) x y := rfl
  have eq2 : lagDensity r p δ t x = fun z => r t x * p (t, t + δ) x z := rfl
  rw [eq1, eq2, fwd_const_mul]
  constructor
  · refine hD.congr_deriv ?_
    unfold bridgeDrift lagDensity
    rw [← hAB.1]
    ring
  · refine hD.congr_deriv ?_
    unfold reverseDrift lagDensity
    rw [← hAB.2]
    ring
