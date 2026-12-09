import OMAStatements.S_mo_437781

/-!
# Proof of MO 437781: Moyal products of exponentials

Ref: https://mathoverflow.net/questions/437781

Proves Sharan's product formula `(exp(-i t H / n))⋆ⁿ → exp⋆(-i t H)` uniformly
on `ℝ^{2d}`, Sharan's `O(1/n²)` single-step estimate, exact pointwise
representation of `exp(-i t H / n)`, and the Moyal evolution ODE
`∂_t F_t = -i H ⋆ F_t`, `F_0 = 1` in the unital Moyal–Wiener Banach algebra.
-/

namespace OMA.MoyalProof

open OMA.S_mo_437781 MeasureTheory Filter Topology

section PhaseSpaceBasics

private noncomputable def twist {d : ℕ} (ħ : ℝ) (x y : PhaseSpace d) : ℂ :=
  Complex.exp (-(Complex.I * (ħ : ℂ) / 2) * (symplecticForm x y : ℂ))

private lemma continuous_phaseDot {d : ℕ} :
    Continuous (fun p : PhaseSpace d × PhaseSpace d => phaseDot p.1 p.2) := by
  unfold phaseDot
  fun_prop

private lemma continuous_symplecticForm {d : ℕ} :
    Continuous (fun p : PhaseSpace d × PhaseSpace d => symplecticForm p.1 p.2) := by
  unfold symplecticForm
  fun_prop

private lemma continuous_twist {d : ℕ} (ħ : ℝ) :
    Continuous (fun p : PhaseSpace d × PhaseSpace d => twist ħ p.1 p.2) := by
  unfold twist
  have h := continuous_symplecticForm (d := d)
  fun_prop

private lemma phaseDot_add_left {d : ℕ} (x y z : PhaseSpace d) :
    phaseDot (x + y) z = phaseDot x z + phaseDot y z := by
  simp only [phaseDot, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma symplecticForm_add_left {d : ℕ} (x y z : PhaseSpace d) :
    symplecticForm (x + y) z = symplecticForm x z + symplecticForm y z := by
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma symplecticForm_add_right {d : ℕ} (x y z : PhaseSpace d) :
    symplecticForm x (y + z) = symplecticForm x y + symplecticForm x z := by
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma symplecticForm_cocycle {d : ℕ} (ξ η ζ : PhaseSpace d) :
    symplecticForm ξ η + symplecticForm (ξ + η) ζ =
      symplecticForm ξ (η + ζ) + symplecticForm η ζ := by
  simp only [symplecticForm_add_left, symplecticForm_add_right]
  ring

private lemma norm_exp_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma enorm_exp_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ₑ = 1 := by
  rw [← ofReal_norm, norm_exp_I_mul_ofReal, ENNReal.ofReal_one]

private lemma norm_twist {d : ℕ} (ħ : ℝ) (x y : PhaseSpace d) :
    ‖twist ħ x y‖ = 1 := by
  unfold twist
  have h : -(Complex.I * (ħ : ℂ) / 2) * (symplecticForm x y : ℂ) =
      ((-(ħ / 2 * symplecticForm x y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma enorm_twist {d : ℕ} (ħ : ℝ) (x y : PhaseSpace d) :
    ‖twist ħ x y‖ₑ = 1 := by
  rw [← ofReal_norm, norm_twist, ENNReal.ofReal_one]

private lemma twist_zero {d : ℕ} (x y : PhaseSpace d) :
    twist 0 x y = 1 := by
  simp [twist]

private lemma twist_cocycle {d : ℕ} (ħ : ℝ) (ξ η ζ : PhaseSpace d) :
    twist ħ ξ η * twist ħ (ξ + η) ζ = twist ħ ξ (η + ζ) * twist ħ η ζ := by
  simp only [twist, ← Complex.exp_add]
  congr 1
  have hc := symplecticForm_cocycle ξ η ζ
  have hcC : (symplecticForm ξ η : ℂ) + (symplecticForm (ξ + η) ζ : ℂ) =
      (symplecticForm ξ (η + ζ) : ℂ) + (symplecticForm η ζ : ℂ) := by
    exact_mod_cast hc
  linear_combination (-(Complex.I * (ħ : ℂ) / 2)) * hcC

private lemma measurePreserving_sub_right_phase {d : ℕ} (a : PhaseSpace d) :
    MeasurePreserving (fun x : PhaseSpace d => x - a) volume volume := by
  have h1 : MeasurePreserving (fun x : Fin d → ℝ => x - a.1) volume volume :=
    measurePreserving_sub_right volume a.1
  have h2 : MeasurePreserving (fun y : Fin d → ℝ => y - a.2) volume volume :=
    measurePreserving_sub_right volume a.2
  exact h1.prod h2

private lemma measurePreserving_add_left_phase {d : ℕ} (a : PhaseSpace d) :
    MeasurePreserving (fun x : PhaseSpace d => a + x) volume volume := by
  have h1 : MeasurePreserving (fun x : Fin d → ℝ => a.1 + x) volume volume :=
    measurePreserving_add_left volume a.1
  have h2 : MeasurePreserving (fun y : Fin d → ℝ => a.2 + y) volume volume :=
    measurePreserving_add_left volume a.2
  exact h1.prod h2

private lemma integral_add_left_phase {d : ℕ} (f : PhaseSpace d → ℂ) (a : PhaseSpace d) :
    ∫ x : PhaseSpace d, f (a + x) = ∫ x : PhaseSpace d, f x :=
  (measurePreserving_add_left_phase a).integral_comp
    (MeasurableEquiv.addLeft a).measurableEmbedding f

end PhaseSpaceBasics

section TwistedConvolution

private def shear {d : ℕ} (p : PhaseSpace d × PhaseSpace d) :
    PhaseSpace d × PhaseSpace d :=
  (p.2, p.1 - p.2)

private def shearInv {d : ℕ} (q : PhaseSpace d × PhaseSpace d) :
    PhaseSpace d × PhaseSpace d :=
  (q.1 + q.2, q.1)

private lemma shear_shearInv {d : ℕ} (q : PhaseSpace d × PhaseSpace d) :
    shear (shearInv q) = q := by
  simp [shear, shearInv]

private lemma shearInv_shear {d : ℕ} (p : PhaseSpace d × PhaseSpace d) :
    shearInv (shear p) = p := by
  simp [shear, shearInv]

private lemma measurePreserving_shear {d : ℕ} :
    MeasurePreserving (shear (d := d))
      ((volume : Measure (PhaseSpace d)).prod volume)
      ((volume : Measure (PhaseSpace d)).prod volume) := by
  have hmeas : Measurable (shear (d := d)) :=
    measurable_snd.prodMk (measurable_fst.sub measurable_snd)
  refine ⟨hmeas, ?_⟩
  refine (Measure.prod_eq (μ := (volume : Measure (PhaseSpace d)))
    (ν := (volume : Measure (PhaseSpace d))) ?_).symm
  intro s t hs ht
  rw [Measure.map_apply hmeas (hs.prod ht)]
  rw [Measure.prod_apply_symm (hmeas (hs.prod ht))]
  have hslice : ∀ ξ : PhaseSpace d,
      volume ((fun ζ : PhaseSpace d => (ζ, ξ)) ⁻¹' (shear ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ => volume t) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ s
    · rw [Set.indicator_of_mem hξ]
      have hset : (fun ζ => (ζ, ξ)) ⁻¹' (shear ⁻¹' (s ×ˢ t)) =
          (fun ζ => ζ - ξ) ⁻¹' t := by
        ext ζ
        simp [shear, hξ]
      rw [hset]
      exact (measurePreserving_sub_right_phase ξ).measure_preimage ht.nullMeasurableSet
    · rw [Set.indicator_of_notMem hξ]
      have hset : (fun ζ => (ζ, ξ)) ⁻¹' (shear ⁻¹' (s ×ˢ t)) = ∅ := by
        ext ζ
        simp [shear, hξ]
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator_const hs, mul_comm]

private lemma measurePreserving_shearInv {d : ℕ} :
    MeasurePreserving (shearInv (d := d))
      ((volume : Measure (PhaseSpace d)).prod volume)
      ((volume : Measure (PhaseSpace d)).prod volume) := by
  let e : PhaseSpace d × PhaseSpace d ≃ᵐ PhaseSpace d × PhaseSpace d :=
    { toFun := shear
      invFun := shearInv
      left_inv := shearInv_shear
      right_inv := shear_shearInv
      measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst }
  exact (measurePreserving_shear (d := d)).symm e

private lemma integrable_twistedConv_prod {d : ℕ} (ħ : ℝ) {u v : PhaseSpace d → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    Integrable
      (fun p : PhaseSpace d × PhaseSpace d =>
        u p.2 * v (p.1 - p.2) * twist ħ p.2 (p.1 - p.2))
      ((volume : Measure (PhaseSpace d)).prod volume) := by
  have hbase : Integrable
      (fun q : PhaseSpace d × PhaseSpace d => u q.1 * v q.2 * twist ħ q.1 q.2)
      ((volume : Measure (PhaseSpace d)).prod volume) := by
    have hnorm : Integrable
        (fun q : PhaseSpace d × PhaseSpace d => ‖u q.1‖ * ‖v q.2‖)
        ((volume : Measure (PhaseSpace d)).prod volume) :=
      hu.norm.mul_prod hv.norm
    have hmeas : AEStronglyMeasurable
        (fun q : PhaseSpace d × PhaseSpace d => u q.1 * v q.2 * twist ħ q.1 q.2)
        ((volume : Measure (PhaseSpace d)).prod volume) :=
      ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul
        (continuous_twist ħ).aestronglyMeasurable
    refine hnorm.mono' hmeas (Eventually.of_forall fun q => ?_)
    simp [norm_twist]
  let e : PhaseSpace d × PhaseSpace d ≃ᵐ PhaseSpace d × PhaseSpace d :=
    { toFun := shear
      invFun := shearInv
      left_inv := shearInv_shear
      right_inv := shear_shearInv
      measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst }
  exact ((measurePreserving_shear (d := d)).integrable_comp_emb e.measurableEmbedding).mpr hbase

private lemma integrable_twistedConv {d : ℕ} (ħ : ℝ) {u v : PhaseSpace d → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    Integrable (twistedConv ħ u v) volume := by
  have h := (integrable_twistedConv_prod ħ hu hv).integral_prod_left
  exact h

private lemma norm_twistedConv_le {d : ℕ} (ħ : ℝ) {u v : PhaseSpace d → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    ∫ ζ, ‖twistedConv ħ u v ζ‖ ≤ (∫ ξ, ‖u ξ‖) * (∫ η, ‖v η‖) := by
  have hprod := integrable_twistedConv_prod ħ hu hv
  have hnorm_prod : Integrable
      (fun p : PhaseSpace d × PhaseSpace d => ‖u p.2‖ * ‖v (p.1 - p.2)‖)
      ((volume : Measure (PhaseSpace d)).prod volume) := by
    simpa [norm_twist] using hprod.norm
  have hle : ∫ ζ, ‖twistedConv ħ u v ζ‖ ≤
      ∫ ζ, ∫ ξ, ‖u ξ‖ * ‖v (ζ - ξ)‖ := by
    refine integral_mono (integrable_twistedConv ħ hu hv).norm
      hnorm_prod.integral_prod_left fun ζ => ?_
    calc
      ‖twistedConv ħ u v ζ‖
        ≤ ∫ ξ, ‖u ξ * v (ζ - ξ) * twist ħ ξ (ζ - ξ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ, ‖u ξ‖ * ‖v (ζ - ξ)‖ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp [norm_twist]
  calc
    ∫ ζ, ‖twistedConv ħ u v ζ‖
      ≤ ∫ ζ, ∫ ξ, ‖u ξ‖ * ‖v (ζ - ξ)‖ := hle
    _ = ∫ p : PhaseSpace d × PhaseSpace d, ‖u p.2‖ * ‖v (p.1 - p.2)‖
          ∂((volume : Measure (PhaseSpace d)).prod volume) :=
        (integral_prod _ hnorm_prod).symm
    _ = ∫ q : PhaseSpace d × PhaseSpace d, ‖u q.1‖ * ‖v q.2‖
          ∂((volume : Measure (PhaseSpace d)).prod volume) := by
        let e : PhaseSpace d × PhaseSpace d ≃ᵐ PhaseSpace d × PhaseSpace d :=
          { toFun := shear
            invFun := shearInv
            left_inv := shearInv_shear
            right_inv := shear_shearInv
            measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
            measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst }
        exact (measurePreserving_shear (d := d)).integral_comp e.measurableEmbedding
          (fun q : PhaseSpace d × PhaseSpace d => ‖u q.1‖ * ‖v q.2‖)
    _ = (∫ ξ, ‖u ξ‖) * (∫ η, ‖v η‖) :=
        integral_prod_mul (μ := (volume : Measure (PhaseSpace d)))
          (ν := (volume : Measure (PhaseSpace d))) (fun ξ => ‖u ξ‖) (fun η => ‖v η‖)

private lemma twistedConv_congr_ae {d : ℕ} (ħ : ℝ) {u u' v v' : PhaseSpace d → ℂ}
    (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v') :
    twistedConv ħ u v =ᵐ[volume] twistedConv ħ u' v' := by
  have hq : (fun q : PhaseSpace d × PhaseSpace d => u q.1 * v q.2 * twist ħ q.1 q.2) =ᵐ[
      (volume : Measure (PhaseSpace d)).prod volume]
      (fun q => u' q.1 * v' q.2 * twist ħ q.1 q.2) := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (PhaseSpace d)))
      (ν := (volume : Measure (PhaseSpace d)))).ae_eq_comp hu
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (PhaseSpace d)))
      (ν := (volume : Measure (PhaseSpace d)))).ae_eq_comp hv
    filter_upwards [h1, h2] with q hq1 hq2
    dsimp only [Function.comp_apply] at hq1 hq2
    rw [hq1, hq2]
  have hp := (measurePreserving_shear (d := d)).quasiMeasurePreserving.ae_eq_comp hq
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with ζ hζ
  exact integral_congr_ae hζ

private lemma twistedConv_zero_left {d : ℕ} (ħ : ℝ) (v : PhaseSpace d → ℂ) :
    twistedConv ħ (fun _ => 0) v = fun _ => 0 := by
  ext ζ
  simp [twistedConv]

private lemma twistedConv_zero_right {d : ℕ} (ħ : ℝ) (u : PhaseSpace d → ℂ) :
    twistedConv ħ u (fun _ => 0) = fun _ => 0 := by
  ext ζ
  simp [twistedConv]

private lemma twistedConv_smul_left {d : ℕ} (ħ : ℝ) (c : ℂ) (u v : PhaseSpace d → ℂ) :
    twistedConv ħ (fun ξ => c * u ξ) v = fun ζ => c * twistedConv ħ u v ζ := by
  ext ζ
  simp only [twistedConv, mul_assoc, integral_const_mul]

private lemma twistedConv_smul_right {d : ℕ} (ħ : ℝ) (c : ℂ) (u v : PhaseSpace d → ℂ) :
    twistedConv ħ u (fun ξ => c * v ξ) = fun ζ => c * twistedConv ħ u v ζ := by
  ext ζ
  simp only [twistedConv, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  ring

private lemma twistedConv_add_left_ae {d : ℕ} (ħ : ℝ) {u₁ u₂ v : PhaseSpace d → ℂ}
    (hu₁ : Integrable u₁ volume) (hu₂ : Integrable u₂ volume) (hv : Integrable v volume) :
    twistedConv ħ (fun ξ => u₁ ξ + u₂ ξ) v =ᵐ[volume]
      fun ζ => twistedConv ħ u₁ v ζ + twistedConv ħ u₂ v ζ := by
  have h1 := (integrable_twistedConv_prod ħ hu₁ hv).prod_right_ae
  have h2 := (integrable_twistedConv_prod ħ hu₂ hv).prod_right_ae
  filter_upwards [h1, h2] with ζ hζ1 hζ2
  change ∫ ξ, (u₁ ξ + u₂ ξ) * v (ζ - ξ) * twist ħ ξ (ζ - ξ) =
    (∫ ξ, u₁ ξ * v (ζ - ξ) * twist ħ ξ (ζ - ξ)) +
      ∫ ξ, u₂ ξ * v (ζ - ξ) * twist ħ ξ (ζ - ξ)
  have heq : (fun ξ => (u₁ ξ + u₂ ξ) * v (ζ - ξ) * twist ħ ξ (ζ - ξ)) =
      fun ξ => u₁ ξ * v (ζ - ξ) * twist ħ ξ (ζ - ξ) +
        u₂ ξ * v (ζ - ξ) * twist ħ ξ (ζ - ξ) := by
    ext ξ; ring
  rw [heq]
  exact integral_add hζ1 hζ2

private lemma twistedConv_add_right_ae {d : ℕ} (ħ : ℝ) {u v₁ v₂ : PhaseSpace d → ℂ}
    (hu : Integrable u volume) (hv₁ : Integrable v₁ volume) (hv₂ : Integrable v₂ volume) :
    twistedConv ħ u (fun ξ => v₁ ξ + v₂ ξ) =ᵐ[volume]
      fun ζ => twistedConv ħ u v₁ ζ + twistedConv ħ u v₂ ζ := by
  have h1 := (integrable_twistedConv_prod ħ hu hv₁).prod_right_ae
  have h2 := (integrable_twistedConv_prod ħ hu hv₂).prod_right_ae
  filter_upwards [h1, h2] with ζ hζ1 hζ2
  change ∫ ξ, u ξ * (v₁ (ζ - ξ) + v₂ (ζ - ξ)) * twist ħ ξ (ζ - ξ) =
    (∫ ξ, u ξ * v₁ (ζ - ξ) * twist ħ ξ (ζ - ξ)) +
      ∫ ξ, u ξ * v₂ (ζ - ξ) * twist ħ ξ (ζ - ξ)
  have heq : (fun ξ => u ξ * (v₁ (ζ - ξ) + v₂ (ζ - ξ)) * twist ħ ξ (ζ - ξ)) =
      fun ξ => u ξ * v₁ (ζ - ξ) * twist ħ ξ (ζ - ξ) +
        u ξ * v₂ (ζ - ξ) * twist ħ ξ (ζ - ξ) := by
    ext ξ; ring
  rw [heq]
  exact integral_add hζ1 hζ2

private lemma integral_twistedConv_mul_exp {d : ℕ} (ħ : ℝ) {u v : PhaseSpace d → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume) (z : PhaseSpace d) :
    ∫ ζ, twistedConv ħ u v ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ)) =
      ∫ q : PhaseSpace d × PhaseSpace d,
        u q.1 * v q.2 * twist ħ q.1 q.2 *
          Complex.exp (Complex.I * (phaseDot (q.1 + q.2) z : ℂ))
        ∂((volume : Measure (PhaseSpace d)).prod volume) := by
  have hprod : Integrable
      (fun p : PhaseSpace d × PhaseSpace d =>
        u p.2 * v (p.1 - p.2) * twist ħ p.2 (p.1 - p.2) *
          Complex.exp (Complex.I * (phaseDot p.1 z : ℂ)))
      ((volume : Measure (PhaseSpace d)).prod volume) := by
    have hbase := integrable_twistedConv_prod ħ hu hv
    have hcont : Continuous (fun p : PhaseSpace d × PhaseSpace d =>
        Complex.exp (Complex.I * (phaseDot p.1 z : ℂ))) := by
      have := continuous_phaseDot (d := d)
      fun_prop
    refine hbase.norm.mono' (hbase.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
  calc
    ∫ ζ, twistedConv ħ u v ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ))
      = ∫ ζ, ∫ ξ, u ξ * v (ζ - ξ) * twist ħ ξ (ζ - ξ) *
          Complex.exp (Complex.I * (phaseDot ζ z : ℂ)) := by
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        change (∫ ξ, u ξ * v (ζ - ξ) * twist ħ ξ (ζ - ξ)) *
            Complex.exp (Complex.I * (phaseDot ζ z : ℂ)) =
          ∫ ξ, u ξ * v (ζ - ξ) * twist ħ ξ (ζ - ξ) *
            Complex.exp (Complex.I * (phaseDot ζ z : ℂ))
        exact (integral_mul_const _ _).symm
    _ = ∫ p : PhaseSpace d × PhaseSpace d,
          u p.2 * v (p.1 - p.2) * twist ħ p.2 (p.1 - p.2) *
            Complex.exp (Complex.I * (phaseDot p.1 z : ℂ))
          ∂((volume : Measure (PhaseSpace d)).prod volume) :=
        (integral_prod _ hprod).symm
    _ = ∫ q : PhaseSpace d × PhaseSpace d,
          u q.1 * v q.2 * twist ħ q.1 q.2 *
            Complex.exp (Complex.I * (phaseDot (q.1 + q.2) z : ℂ))
          ∂((volume : Measure (PhaseSpace d)).prod volume) := by
        let e : PhaseSpace d × PhaseSpace d ≃ᵐ PhaseSpace d × PhaseSpace d :=
          { toFun := shearInv
            invFun := shear
            left_inv := shear_shearInv
            right_inv := shearInv_shear
            measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_fst
            measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd) }
        have hcomp := (measurePreserving_shearInv (d := d)).integral_comp
          e.measurableEmbedding
          (fun p : PhaseSpace d × PhaseSpace d =>
            u p.2 * v (p.1 - p.2) * twist ħ p.2 (p.1 - p.2) *
              Complex.exp (Complex.I * (phaseDot p.1 z : ℂ)))
        simpa [e, shearInv] using hcomp.symm

private lemma integral_twistedConv_zero_mul_exp {d : ℕ} {u v : PhaseSpace d → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume) (z : PhaseSpace d) :
    ∫ ζ, twistedConv 0 u v ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ)) =
      (∫ ξ, u ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ))) *
        (∫ η, v η * Complex.exp (Complex.I * (phaseDot η z : ℂ))) := by
  rw [integral_twistedConv_mul_exp 0 hu hv z]
  have hfun : (fun q : PhaseSpace d × PhaseSpace d =>
      u q.1 * v q.2 * twist 0 q.1 q.2 *
        Complex.exp (Complex.I * (phaseDot (q.1 + q.2) z : ℂ))) =
      fun q => (u q.1 * Complex.exp (Complex.I * (phaseDot q.1 z : ℂ))) *
        (v q.2 * Complex.exp (Complex.I * (phaseDot q.2 z : ℂ))) := by
    ext q
    rw [twist_zero, mul_one, phaseDot_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  rw [hfun]
  exact integral_prod_mul (μ := (volume : Measure (PhaseSpace d)))
    (ν := (volume : Measure (PhaseSpace d)))
    (fun ξ => u ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ)))
    (fun η => v η * Complex.exp (Complex.I * (phaseDot η z : ℂ)))

private lemma quasiMeasurePreserving_tripleSub {d : ℕ} :
    Measure.QuasiMeasurePreserving
      (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) => p.1 - p.2.1 - p.2.2)
      ((volume : Measure (PhaseSpace d)).prod ((volume : Measure (PhaseSpace d)).prod volume))
      (volume : Measure (PhaseSpace d)) := by
  have hmeas : Measurable
      (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) => p.1 - p.2.1 - p.2.2) :=
    (measurable_fst.sub (measurable_fst.comp measurable_snd)).sub
      (measurable_snd.comp measurable_snd)
  refine ⟨hmeas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs)]
  have hslice : ∀ q : PhaseSpace d × PhaseSpace d,
      volume ((fun ζ : PhaseSpace d => (ζ, q)) ⁻¹'
        ((fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) =>
          p.1 - p.2.1 - p.2.2) ⁻¹' s)) = 0 := by
    intro q
    have hset : (fun ζ : PhaseSpace d => (ζ, q)) ⁻¹'
        ((fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) =>
          p.1 - p.2.1 - p.2.2) ⁻¹' s) = (fun ζ => ζ - (q.1 + q.2)) ⁻¹' s := by
      ext ζ
      simp [sub_sub]
    rw [hset, (measurePreserving_sub_right_phase (q.1 + q.2)).measure_preimage
      hs.nullMeasurableSet, h0]
  simp [hslice]

private lemma integrable_triple_kernel {d : ℕ} (ħ : ℝ) {u v w : PhaseSpace d → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume) (hw : Integrable w volume) :
    Integrable
      (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) =>
        u p.2.1 * v (p.2.2 - p.2.1) * w (p.1 - p.2.2) *
          twist ħ p.2.1 (p.2.2 - p.2.1) * twist ħ p.2.2 (p.1 - p.2.2))
      ((volume : Measure (PhaseSpace d)).prod
        ((volume : Measure (PhaseSpace d)).prod volume)) := by
  have hclean : Integrable
      (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) =>
        u p.2.1 * v p.2.2 * w (p.1 - p.2.1 - p.2.2) *
          twist ħ p.2.1 p.2.2 * twist ħ (p.2.1 + p.2.2) (p.1 - p.2.1 - p.2.2))
      ((volume : Measure (PhaseSpace d)).prod
        ((volume : Measure (PhaseSpace d)).prod volume)) := by
    have hmeas_u : AEStronglyMeasurable
        (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) => u p.2.1)
        ((volume : Measure (PhaseSpace d)).prod
          ((volume : Measure (PhaseSpace d)).prod volume)) :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
    have hmeas_v : AEStronglyMeasurable
        (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) => v p.2.2)
        ((volume : Measure (PhaseSpace d)).prod
          ((volume : Measure (PhaseSpace d)).prod volume)) :=
      hv.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
    have hmeas_w : AEStronglyMeasurable
        (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) => w (p.1 - p.2.1 - p.2.2))
        ((volume : Measure (PhaseSpace d)).prod
          ((volume : Measure (PhaseSpace d)).prod volume)) :=
      hw.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_tripleSub
    have hmeas_t1 : Continuous
        (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) => twist ħ p.2.1 p.2.2) :=
      (continuous_twist (d := d) ħ).comp continuous_snd
    have hmeas_t2 : Continuous
        (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) =>
          twist ħ (p.2.1 + p.2.2) (p.1 - p.2.1 - p.2.2)) := by
      have ht := continuous_twist (d := d) ħ
      fun_prop
    have hmeas : AEStronglyMeasurable
        (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) =>
          u p.2.1 * v p.2.2 * w (p.1 - p.2.1 - p.2.2) *
            twist ħ p.2.1 p.2.2 * twist ħ (p.2.1 + p.2.2) (p.1 - p.2.1 - p.2.2))
        ((volume : Measure (PhaseSpace d)).prod
          ((volume : Measure (PhaseSpace d)).prod volume)) :=
      (((hmeas_u.mul hmeas_v).mul hmeas_w).mul hmeas_t1.aestronglyMeasurable).mul
        hmeas_t2.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have heq_norm : (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) =>
        ‖u p.2.1 * v p.2.2 * w (p.1 - p.2.1 - p.2.2) *
          twist ħ p.2.1 p.2.2 * twist ħ (p.2.1 + p.2.2) (p.1 - p.2.1 - p.2.2)‖ₑ) =
        fun p => ‖u p.2.1‖ₑ * ‖v p.2.2‖ₑ * ‖w (p.1 - p.2.1 - p.2.2)‖ₑ := by
      ext p
      simp [enorm_mul, enorm_twist]
    have hmeas_norm : AEMeasurable
        (fun p : PhaseSpace d × (PhaseSpace d × PhaseSpace d) =>
          ‖u p.2.1‖ₑ * ‖v p.2.2‖ₑ * ‖w (p.1 - p.2.1 - p.2.2)‖ₑ)
        ((volume : Measure (PhaseSpace d)).prod
          ((volume : Measure (PhaseSpace d)).prod volume)) :=
      (hmeas_u.enorm.mul hmeas_v.enorm).mul hmeas_w.enorm
    rw [heq_norm, lintegral_prod_symm _ hmeas_norm]
    have hinner : ∀ q : PhaseSpace d × PhaseSpace d,
        ∫⁻ ζ, ‖u q.1‖ₑ * ‖v q.2‖ₑ * ‖w (ζ - q.1 - q.2)‖ₑ ∂volume =
          ‖u q.1‖ₑ * ‖v q.2‖ₑ * ∫⁻ z, ‖w z‖ₑ ∂volume := by
      intro q
      rw [lintegral_const_mul'']
      · congr 1
        have hsub : (fun ζ => ‖w (ζ - q.1 - q.2)‖ₑ) =
            fun ζ => ‖w (ζ - (q.1 + q.2))‖ₑ := by
          ext ζ
          simp [sub_sub]
        rw [hsub]
        exact (measurePreserving_sub_right_phase (q.1 + q.2)).lintegral_comp_emb
          (MeasurableEquiv.subRight (q.1 + q.2)).measurableEmbedding (fun z => ‖w z‖ₑ)
      · exact (hw.aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_sub_right_phase (q.1 + q.2))).enorm.congr
          (Eventually.of_forall fun ζ => by simp [sub_sub])
    simp_rw [hinner]
    rw [lintegral_mul_const'']
    · rw [lintegral_prod_mul hu.aestronglyMeasurable.enorm hv.aestronglyMeasurable.enorm]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hu.2 hv.2) hw.2
    · exact (hu.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (hv.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
  let f2 : PhaseSpace d × PhaseSpace d → PhaseSpace d × PhaseSpace d :=
    fun q => (q.1, q.2 - q.1)
  let f2Inv : PhaseSpace d × PhaseSpace d → PhaseSpace d × PhaseSpace d :=
    fun q => (q.1, q.1 + q.2)
  have hmp2 : MeasurePreserving f2
      ((volume : Measure (PhaseSpace d)).prod volume)
      ((volume : Measure (PhaseSpace d)).prod volume) :=
    (measurePreserving_shear (d := d)).comp Measure.measurePreserving_swap
  have hmp : MeasurePreserving (Prod.map (id : PhaseSpace d → PhaseSpace d) f2)
      ((volume : Measure (PhaseSpace d)).prod
        ((volume : Measure (PhaseSpace d)).prod volume))
      ((volume : Measure (PhaseSpace d)).prod
        ((volume : Measure (PhaseSpace d)).prod volume)) :=
    (MeasurePreserving.id _).prod hmp2
  let e : PhaseSpace d × (PhaseSpace d × PhaseSpace d) ≃ᵐ
      PhaseSpace d × (PhaseSpace d × PhaseSpace d) :=
    { toFun := Prod.map id f2
      invFun := Prod.map id f2Inv
      left_inv := fun p => by simp [Prod.map, f2, f2Inv]
      right_inv := fun p => by simp [Prod.map, f2, f2Inv]
      measurable_toFun := measurable_id.prodMap
        (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
      measurable_invFun := measurable_id.prodMap
        (measurable_fst.prodMk (measurable_fst.add measurable_snd)) }
  have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hclean
  refine hcomp.congr (Eventually.of_forall fun p => ?_)
  simp [Prod.map, f2, add_sub_cancel, sub_sub]

private lemma twistedConv_assoc_ae {d : ℕ} (ħ : ℝ) {u v w : PhaseSpace d → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume) (hw : Integrable w volume) :
    twistedConv ħ (twistedConv ħ u v) w =ᵐ[volume]
      twistedConv ħ u (twistedConv ħ v w) := by
  have htriple := (integrable_triple_kernel ħ hu hv hw).prod_right_ae
  filter_upwards [htriple] with ζ hζ
  have hswap : ∫ α, ∫ ξ,
      u ξ * v (α - ξ) * w (ζ - α) * twist ħ ξ (α - ξ) * twist ħ α (ζ - α) =
      ∫ ξ, ∫ α,
        u ξ * v (α - ξ) * w (ζ - α) * twist ħ ξ (α - ξ) * twist ħ α (ζ - α) :=
    (integral_integral_swap hζ).symm
  calc
    twistedConv ħ (twistedConv ħ u v) w ζ
      = ∫ α, (∫ ξ, u ξ * v (α - ξ) * twist ħ ξ (α - ξ)) *
          w (ζ - α) * twist ħ α (ζ - α) := rfl
    _ = ∫ α, ∫ ξ,
          u ξ * v (α - ξ) * w (ζ - α) * twist ħ ξ (α - ξ) * twist ħ α (ζ - α) := by
        refine integral_congr_ae (Eventually.of_forall fun α => ?_)
        dsimp only
        rw [mul_assoc, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        ring
    _ = ∫ ξ, ∫ α,
          u ξ * v (α - ξ) * w (ζ - α) * twist ħ ξ (α - ξ) * twist ħ α (ζ - α) := hswap
    _ = ∫ ξ, ∫ η,
          u ξ * v η * w (ζ - ξ - η) * twist ħ ξ η * twist ħ (ξ + η) (ζ - ξ - η) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [← integral_add_left_phase
          (fun α => u ξ * v (α - ξ) * w (ζ - α) * twist ħ ξ (α - ξ) * twist ħ α (ζ - α)) ξ]
        refine integral_congr_ae (Eventually.of_forall fun η => ?_)
        dsimp only
        have h1 : ξ + η - ξ = η := add_sub_cancel_left ξ η
        have h2 : ζ - (ξ + η) = ζ - ξ - η := (sub_sub ζ ξ η).symm
        rw [h1, h2]
    _ = ∫ ξ, ∫ η,
          u ξ * (v η * w ((ζ - ξ) - η) * twist ħ η ((ζ - ξ) - η)) * twist ħ ξ (ζ - ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        refine integral_congr_ae (Eventually.of_forall fun η => ?_)
        have hc := twist_cocycle ħ ξ η (ζ - ξ - η)
        have hadd : η + (ζ - ξ - η) = ζ - ξ := by abel
        rw [hadd] at hc
        calc
          u ξ * v η * w (ζ - ξ - η) * twist ħ ξ η * twist ħ (ξ + η) (ζ - ξ - η)
            = u ξ * v η * w (ζ - ξ - η) * (twist ħ ξ η * twist ħ (ξ + η) (ζ - ξ - η)) := by
              ring
          _ = u ξ * v η * w (ζ - ξ - η) * (twist ħ ξ (ζ - ξ) * twist ħ η (ζ - ξ - η)) := by
              rw [hc]
          _ = u ξ * (v η * w ((ζ - ξ) - η) * twist ħ η ((ζ - ξ) - η)) *
                twist ħ ξ (ζ - ξ) := by ring
    _ = twistedConv ħ u (twistedConv ħ v w) ζ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        change ∫ η, u ξ * (v η * w (ζ - ξ - η) * twist ħ η (ζ - ξ - η)) *
            twist ħ ξ (ζ - ξ) =
          u ξ * (∫ η, v η * w (ζ - ξ - η) * twist ħ η (ζ - ξ - η)) * twist ħ ξ (ζ - ξ)
        rw [integral_mul_const, integral_const_mul]

end TwistedConvolution

section WienerAlgebra

private def EquivAE {d : ℕ} (f g : WienerSymbol d) : Prop :=
  f.const = g.const ∧ f.freq =ᵐ[volume] g.freq

private noncomputable def wienerNorm {d : ℕ} (f : WienerSymbol d) : ℝ :=
  ‖f.const‖ + ∫ ξ, ‖f.freq ξ‖

private def zeroSymbol (d : ℕ) : WienerSymbol d where
  const := 0
  freq := fun _ => 0

private def oneSymbol (d : ℕ) : WienerSymbol d where
  const := 1
  freq := fun _ => 0

private def addSymbol {d : ℕ} (f g : WienerSymbol d) : WienerSymbol d where
  const := f.const + g.const
  freq := fun ξ => f.freq ξ + g.freq ξ

private def subSymbol {d : ℕ} (f g : WienerSymbol d) : WienerSymbol d where
  const := f.const - g.const
  freq := fun ξ => f.freq ξ - g.freq ξ

private def sumSymbol {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → WienerSymbol d) :
    WienerSymbol d where
  const := ∑ i ∈ s, (F i).const
  freq := fun ξ => ∑ i ∈ s, (F i).freq ξ

private lemma equivAE_refl {d : ℕ} (f : WienerSymbol d) : EquivAE f f :=
  ⟨rfl, EventuallyEq.rfl⟩

private lemma equivAE_symm {d : ℕ} {f g : WienerSymbol d} (h : EquivAE f g) :
    EquivAE g f :=
  ⟨h.1.symm, h.2.symm⟩

private lemma equivAE_trans {d : ℕ} {f g h : WienerSymbol d}
    (h1 : EquivAE f g) (h2 : EquivAE g h) : EquivAE f h :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private lemma isWiener_zero (d : ℕ) : IsWiener (zeroSymbol d) :=
  integrable_zero _ _ _

private lemma isWiener_one (d : ℕ) : IsWiener (oneSymbol d) :=
  integrable_zero _ _ _

private lemma isWiener_smul {d : ℕ} (c : ℂ) {f : WienerSymbol d} (hf : IsWiener f) :
    IsWiener (smulSymbol c f) :=
  hf.const_mul c

private lemma isWiener_add {d : ℕ} {f g : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) : IsWiener (addSymbol f g) :=
  hf.add hg

private lemma isWiener_sub {d : ℕ} {f g : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) : IsWiener (subSymbol f g) :=
  hf.sub hg

private lemma isWiener_sumSymbol {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → WienerSymbol d)
    (hF : ∀ i ∈ s, IsWiener (F i)) : IsWiener (sumSymbol s F) :=
  integrable_finsetSum s fun i hi => hF i hi

private lemma isWiener_moyalMul {d : ℕ} (ħ : ℝ) {f g : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) : IsWiener (moyalMul ħ f g) :=
  ((hg.const_mul f.const).add (hf.const_mul g.const)).add (integrable_twistedConv ħ hf hg)

private lemma isWiener_moyalPow {d : ℕ} (ħ : ℝ) {f : WienerSymbol d}
    (hf : IsWiener f) (k : ℕ) : IsWiener (moyalPow ħ f k) := by
  induction k with
  | zero => exact isWiener_one d
  | succ k ih => exact isWiener_moyalMul ħ ih hf

private lemma wienerNorm_nonneg {d : ℕ} (f : WienerSymbol d) : 0 ≤ wienerNorm f :=
  add_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

private lemma wienerNorm_congr {d : ℕ} {f g : WienerSymbol d} (h : EquivAE f g) :
    wienerNorm f = wienerNorm g := by
  simp only [wienerNorm, h.1]
  congr 1
  exact integral_congr_ae (h.2.fun_comp norm)

private lemma wienerNorm_zero (d : ℕ) : wienerNorm (zeroSymbol d) = 0 := by
  simp [wienerNorm, zeroSymbol]

private lemma wienerNorm_smul {d : ℕ} (c : ℂ) (f : WienerSymbol d) :
    wienerNorm (smulSymbol c f) = ‖c‖ * wienerNorm f := by
  simp only [wienerNorm, smulSymbol, norm_mul, integral_const_mul]
  ring

private lemma wienerNorm_add_le {d : ℕ} {f g : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) :
    wienerNorm (addSymbol f g) ≤ wienerNorm f + wienerNorm g := by
  unfold wienerNorm addSymbol
  have h1 : ‖f.const + g.const‖ ≤ ‖f.const‖ + ‖g.const‖ := norm_add_le _ _
  have h2 : ∫ ξ, ‖f.freq ξ + g.freq ξ‖ ≤ (∫ ξ, ‖f.freq ξ‖) + (∫ ξ, ‖g.freq ξ‖) := by
    rw [← integral_add hf.norm hg.norm]
    exact integral_mono (hf.add hg).norm (hf.norm.add hg.norm) fun ξ => norm_add_le _ _
  linarith

private lemma wienerNorm_sumSymbol_le {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → WienerSymbol d) (hF : ∀ i ∈ s, IsWiener (F i)) :
    wienerNorm (sumSymbol s F) ≤ ∑ i ∈ s, wienerNorm (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : EquivAE (sumSymbol ∅ F) (zeroSymbol d) :=
      ⟨by simp [sumSymbol, zeroSymbol],
        Eventually.of_forall fun _ => by simp [sumSymbol, zeroSymbol]⟩
    rw [wienerNorm_congr heq, wienerNorm_zero, Finset.sum_empty]
  | insert a s ha ih =>
    have hsplit : EquivAE (sumSymbol (insert a s) F) (addSymbol (F a) (sumSymbol s F)) :=
      ⟨by simp [sumSymbol, addSymbol, ha],
        Eventually.of_forall fun ξ => by simp [sumSymbol, addSymbol, ha]⟩
    rw [wienerNorm_congr hsplit, Finset.sum_insert ha]
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, IsWiener (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    exact (wienerNorm_add_le hFa (isWiener_sumSymbol s F hFs)).trans
      (add_le_add (le_refl _) (ih hFs))

private lemma wienerNorm_sub_triangle {d : ℕ} {f g h : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) (hh : IsWiener h) :
    wienerNorm (subSymbol f h) ≤ wienerNorm (subSymbol f g) + wienerNorm (subSymbol g h) := by
  have heq : EquivAE (subSymbol f h) (addSymbol (subSymbol f g) (subSymbol g h)) :=
    ⟨by simp [subSymbol, addSymbol], Eventually.of_forall fun ξ => by simp [subSymbol, addSymbol]⟩
  rw [wienerNorm_congr heq]
  exact wienerNorm_add_le (isWiener_sub hf hg) (isWiener_sub hg hh)

private lemma equivAE_of_wienerNorm_sub_eq_zero {d : ℕ} {f g : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) (h : wienerNorm (subSymbol f g) = 0) :
    EquivAE f g := by
  unfold wienerNorm subSymbol at h
  have h1 : 0 ≤ ‖f.const - g.const‖ := norm_nonneg _
  have h2 : 0 ≤ ∫ ξ, ‖f.freq ξ - g.freq ξ‖ := integral_nonneg fun _ => norm_nonneg _
  have hc : ‖f.const - g.const‖ = 0 := by linarith
  have hi : ∫ ξ, ‖f.freq ξ - g.freq ξ‖ = 0 := by linarith
  refine ⟨sub_eq_zero.mp (norm_eq_zero.mp hc), ?_⟩
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun ξ => norm_nonneg (f.freq ξ - g.freq ξ))
    (hf.sub hg).norm).mp hi
  filter_upwards [hae] with ξ hξ
  exact sub_eq_zero.mp (norm_eq_zero.mp hξ)

private lemma wienerNorm_moyalMul_le {d : ℕ} (ħ : ℝ) {f g : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) :
    wienerNorm (moyalMul ħ f g) ≤ wienerNorm f * wienerNorm g := by
  unfold wienerNorm moyalMul
  have htc := integrable_twistedConv ħ hf hg
  have h1 : Integrable (fun ξ => ‖f.const‖ * ‖g.freq ξ‖) volume := hg.norm.const_mul _
  have h2 : Integrable (fun ξ => ‖g.const‖ * ‖f.freq ξ‖) volume := hf.norm.const_mul _
  have h12 : Integrable (fun ξ => ‖f.const‖ * ‖g.freq ξ‖ + ‖g.const‖ * ‖f.freq ξ‖) volume :=
    h1.add h2
  have hsum : ∫ ξ, ‖f.const * g.freq ξ + g.const * f.freq ξ + twistedConv ħ f.freq g.freq ξ‖ ≤
      ‖f.const‖ * (∫ ξ, ‖g.freq ξ‖) + ‖g.const‖ * (∫ ξ, ‖f.freq ξ‖) +
        (∫ ξ, ‖f.freq ξ‖) * (∫ ξ, ‖g.freq ξ‖) := by
    have hle1 : ∫ ξ, ‖f.const * g.freq ξ + g.const * f.freq ξ + twistedConv ħ f.freq g.freq ξ‖ ≤
        ∫ ξ, (‖f.const‖ * ‖g.freq ξ‖ + ‖g.const‖ * ‖f.freq ξ‖ +
          ‖twistedConv ħ f.freq g.freq ξ‖) := by
      refine integral_mono (isWiener_moyalMul ħ hf hg).norm (h12.add htc.norm) fun ξ => ?_
      calc
        ‖f.const * g.freq ξ + g.const * f.freq ξ + twistedConv ħ f.freq g.freq ξ‖
          ≤ ‖f.const * g.freq ξ + g.const * f.freq ξ‖ + ‖twistedConv ħ f.freq g.freq ξ‖ :=
            norm_add_le _ _
        _ ≤ ‖f.const * g.freq ξ‖ + ‖g.const * f.freq ξ‖ + ‖twistedConv ħ f.freq g.freq ξ‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖f.const‖ * ‖g.freq ξ‖ + ‖g.const‖ * ‖f.freq ξ‖ +
              ‖twistedConv ħ f.freq g.freq ξ‖ := by simp
    have hsplit : ∫ ξ, (‖f.const‖ * ‖g.freq ξ‖ + ‖g.const‖ * ‖f.freq ξ‖ +
          ‖twistedConv ħ f.freq g.freq ξ‖) =
        ‖f.const‖ * (∫ ξ, ‖g.freq ξ‖) + ‖g.const‖ * (∫ ξ, ‖f.freq ξ‖) +
          ∫ ξ, ‖twistedConv ħ f.freq g.freq ξ‖ := by
      rw [integral_add h12 htc.norm, integral_add h1 h2, integral_const_mul, integral_const_mul]
    have hbound := norm_twistedConv_le ħ hf hg
    linarith
  rw [norm_mul]
  nlinarith

private lemma wienerNorm_moyalPow_le {d : ℕ} (ħ : ℝ) {f : WienerSymbol d}
    (hf : IsWiener f) (k : ℕ) :
    wienerNorm (moyalPow ħ f k) ≤ (wienerNorm f) ^ k := by
  induction k with
  | zero =>
    simp [moyalPow, wienerNorm]
  | succ k ih =>
    calc
      wienerNorm (moyalPow ħ f (k + 1))
        ≤ wienerNorm (moyalPow ħ f k) * wienerNorm f :=
          wienerNorm_moyalMul_le ħ (isWiener_moyalPow ħ hf k) hf
      _ ≤ (wienerNorm f) ^ k * wienerNorm f :=
          mul_le_mul_of_nonneg_right ih (wienerNorm_nonneg f)
      _ = (wienerNorm f) ^ (k + 1) := by ring

private lemma integrable_eval_integrand {d : ℕ} {f : WienerSymbol d}
    (hf : IsWiener f) (z : PhaseSpace d) :
    Integrable (fun ξ => f.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ))) volume := by
  have hcont : Continuous (fun ξ : PhaseSpace d =>
      Complex.exp (Complex.I * (phaseDot ξ z : ℂ))) := by
    have := continuous_phaseDot (d := d)
    fun_prop
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]

private lemma eval_congr {d : ℕ} {f g : WienerSymbol d} (h : EquivAE f g) (z : PhaseSpace d) :
    eval f z = eval g z := by
  simp only [eval, h.1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h.2] with ξ hξ
  rw [hξ]

private lemma norm_eval_le {d : ℕ} {f : WienerSymbol d} (_hf : IsWiener f) (z : PhaseSpace d) :
    ‖eval f z‖ ≤ wienerNorm f := by
  unfold eval wienerNorm
  calc
    ‖f.const + ∫ ξ, f.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ))‖
      ≤ ‖f.const‖ + ‖∫ ξ, f.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ ‖f.const‖ + ∫ ξ, ‖f.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ))‖ := by
        gcongr
        exact norm_integral_le_integral_norm _
    _ = ‖f.const‖ + ∫ ξ, ‖f.freq ξ‖ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]

private lemma eval_one {d : ℕ} (z : PhaseSpace d) : eval (oneSymbol d) z = 1 := by
  simp [eval, oneSymbol]

private lemma eval_smul {d : ℕ} (c : ℂ) (f : WienerSymbol d) (z : PhaseSpace d) :
    eval (smulSymbol c f) z = c * eval f z := by
  simp only [eval, smulSymbol, mul_assoc, integral_const_mul]
  ring

private lemma eval_add {d : ℕ} {f g : WienerSymbol d} (hf : IsWiener f) (hg : IsWiener g)
    (z : PhaseSpace d) :
    eval (addSymbol f g) z = eval f z + eval g z := by
  unfold eval addSymbol
  have heq : (fun ξ => (f.freq ξ + g.freq ξ) * Complex.exp (Complex.I * (phaseDot ξ z : ℂ))) =
      fun ξ => f.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ)) +
        g.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ)) := by
    ext ξ; ring
  rw [heq, integral_add (integrable_eval_integrand hf z) (integrable_eval_integrand hg z)]
  ring

private lemma eval_sub {d : ℕ} {f g : WienerSymbol d} (hf : IsWiener f) (hg : IsWiener g)
    (z : PhaseSpace d) :
    eval (subSymbol f g) z = eval f z - eval g z := by
  unfold eval subSymbol
  have heq : (fun ξ => (f.freq ξ - g.freq ξ) * Complex.exp (Complex.I * (phaseDot ξ z : ℂ))) =
      fun ξ => f.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ)) -
        g.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ)) := by
    ext ξ; ring
  rw [heq, integral_sub (integrable_eval_integrand hf z) (integrable_eval_integrand hg z)]
  ring

private lemma eval_moyalMul_zero {d : ℕ} {f g : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) (z : PhaseSpace d) :
    eval (moyalMul 0 f g) z = eval f z * eval g z := by
  unfold eval moyalMul
  dsimp only
  have htc := integrable_twistedConv 0 hf hg
  have h1 : Integrable
      (fun ζ => f.const * (g.freq ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ)))) volume :=
    (integrable_eval_integrand hg z).const_mul f.const
  have h2 : Integrable
      (fun ζ => g.const * (f.freq ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ)))) volume :=
    (integrable_eval_integrand hf z).const_mul g.const
  have h12 : Integrable
      (fun ζ => f.const * (g.freq ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ))) +
        g.const * (f.freq ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ)))) volume :=
    h1.add h2
  have h3 : Integrable
      (fun ζ => twistedConv 0 f.freq g.freq ζ *
        Complex.exp (Complex.I * (phaseDot ζ z : ℂ))) volume :=
    integrable_eval_integrand (f := ⟨0, twistedConv 0 f.freq g.freq⟩) htc z
  have heq : (fun ζ =>
      (f.const * g.freq ζ + g.const * f.freq ζ + twistedConv 0 f.freq g.freq ζ) *
        Complex.exp (Complex.I * (phaseDot ζ z : ℂ))) =
      fun ζ =>
        f.const * (g.freq ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ))) +
        g.const * (f.freq ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ))) +
        twistedConv 0 f.freq g.freq ζ * Complex.exp (Complex.I * (phaseDot ζ z : ℂ)) := by
    ext ζ; ring
  rw [heq, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_twistedConv_zero_mul_exp hf hg z]
  ring

private lemma eval_moyalPow_zero {d : ℕ} {f : WienerSymbol d} (hf : IsWiener f) (k : ℕ)
    (z : PhaseSpace d) :
    eval (moyalPow 0 f k) z = (eval f z) ^ k := by
  induction k with
  | zero => simp [moyalPow, eval]
  | succ k ih =>
    rw [moyalPow, eval_moyalMul_zero (isWiener_moyalPow 0 hf k) hf z, ih, pow_succ]

private lemma sumSymbol_congr_ae {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {F G : ι → WienerSymbol d} (h : ∀ i ∈ s, EquivAE (F i) (G i)) :
    EquivAE (sumSymbol s F) (sumSymbol s G) := by
  induction s using Finset.induction_on with
  | empty => exact equivAE_refl _
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · change ∑ i ∈ insert a s, (F i).const = ∑ i ∈ insert a s, (G i).const
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h1.1]
      exact congrArg ((G a).const + ·) h2.1
    · filter_upwards [h1.2, h2.2] with ξ e1 e2
      simp only [sumSymbol, Finset.sum_insert ha] at e2 ⊢
      rw [e1, e2]

private lemma moyalMul_congr_ae {d : ℕ} (ħ : ℝ) {f f' g g' : WienerSymbol d}
    (hf : EquivAE f f') (hg : EquivAE g g') :
    EquivAE (moyalMul ħ f g) (moyalMul ħ f' g') := by
  refine ⟨by simp [moyalMul, hf.1, hg.1], ?_⟩
  have htc := twistedConv_congr_ae ħ hf.2 hg.2
  filter_upwards [hf.2, hg.2, htc] with ζ h1 h2 h3
  simp [moyalMul, hf.1, hg.1, h1, h2, h3]

private lemma moyalMul_zero_left_ae {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) :
    EquivAE (moyalMul ħ (zeroSymbol d) f) (zeroSymbol d) :=
  ⟨by simp [moyalMul, zeroSymbol],
    Eventually.of_forall fun ζ => by simp [moyalMul, zeroSymbol, twistedConv_zero_left]⟩

private lemma moyalMul_zero_right_ae {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) :
    EquivAE (moyalMul ħ f (zeroSymbol d)) (zeroSymbol d) :=
  ⟨by simp [moyalMul, zeroSymbol],
    Eventually.of_forall fun ζ => by simp [moyalMul, zeroSymbol, twistedConv_zero_right]⟩

private lemma moyalMul_one_left_ae {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) :
    EquivAE (moyalMul ħ (oneSymbol d) f) f :=
  ⟨by simp [moyalMul, oneSymbol],
    Eventually.of_forall fun ζ => by simp [moyalMul, oneSymbol, twistedConv_zero_left]⟩

private lemma moyalMul_one_right_ae {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) :
    EquivAE (moyalMul ħ f (oneSymbol d)) f :=
  ⟨by simp [moyalMul, oneSymbol],
    Eventually.of_forall fun ζ => by simp [moyalMul, oneSymbol, twistedConv_zero_right]⟩

private lemma moyalMul_smul_left_ae {d : ℕ} (ħ : ℝ) (c : ℂ) (f g : WienerSymbol d) :
    EquivAE (moyalMul ħ (smulSymbol c f) g) (smulSymbol c (moyalMul ħ f g)) := by
  refine ⟨by simp [moyalMul, smulSymbol]; ring, Eventually.of_forall fun ζ => ?_⟩
  simp only [moyalMul, smulSymbol, twistedConv_smul_left]
  ring

private lemma moyalMul_smul_right_ae {d : ℕ} (ħ : ℝ) (c : ℂ) (f g : WienerSymbol d) :
    EquivAE (moyalMul ħ f (smulSymbol c g)) (smulSymbol c (moyalMul ħ f g)) := by
  refine ⟨by simp [moyalMul, smulSymbol]; ring, Eventually.of_forall fun ζ => ?_⟩
  simp only [moyalMul, smulSymbol, twistedConv_smul_right]
  ring

private lemma moyalMul_add_left_ae {d : ℕ} (ħ : ℝ) {f₁ f₂ g : WienerSymbol d}
    (hf₁ : IsWiener f₁) (hf₂ : IsWiener f₂) (hg : IsWiener g) :
    EquivAE (moyalMul ħ (addSymbol f₁ f₂) g)
      (addSymbol (moyalMul ħ f₁ g) (moyalMul ħ f₂ g)) := by
  refine ⟨by simp [moyalMul, addSymbol]; ring, ?_⟩
  filter_upwards [twistedConv_add_left_ae ħ hf₁ hf₂ hg] with ζ hζ
  simp only [moyalMul, addSymbol, hζ]
  ring

private lemma moyalMul_add_right_ae {d : ℕ} (ħ : ℝ) {f g₁ g₂ : WienerSymbol d}
    (hf : IsWiener f) (hg₁ : IsWiener g₁) (hg₂ : IsWiener g₂) :
    EquivAE (moyalMul ħ f (addSymbol g₁ g₂))
      (addSymbol (moyalMul ħ f g₁) (moyalMul ħ f g₂)) := by
  refine ⟨by simp [moyalMul, addSymbol]; ring, ?_⟩
  filter_upwards [twistedConv_add_right_ae ħ hf hg₁ hg₂] with ζ hζ
  simp only [moyalMul, addSymbol, hζ]
  ring

private lemma moyalMul_sub_left_ae {d : ℕ} (ħ : ℝ) {f₁ f₂ g : WienerSymbol d}
    (hf₁ : IsWiener f₁) (hf₂ : IsWiener f₂) (hg : IsWiener g) :
    EquivAE (moyalMul ħ (subSymbol f₁ f₂) g)
      (subSymbol (moyalMul ħ f₁ g) (moyalMul ħ f₂ g)) := by
  have heq : subSymbol f₁ f₂ = addSymbol f₁ (smulSymbol (-1) f₂) := by
    cases f₁; cases f₂
    simp [subSymbol, addSymbol, smulSymbol, sub_eq_add_neg]
  rw [heq]
  refine equivAE_trans (moyalMul_add_left_ae ħ hf₁ (isWiener_smul (-1) hf₂) hg) ?_
  have hs := moyalMul_smul_left_ae ħ (-1) f₂ g
  refine ⟨?_, ?_⟩
  · change (moyalMul ħ f₁ g).const + (moyalMul ħ (smulSymbol (-1) f₂) g).const =
      (moyalMul ħ f₁ g).const - (moyalMul ħ f₂ g).const
    rw [hs.1]
    change (moyalMul ħ f₁ g).const + (-1 * (moyalMul ħ f₂ g).const) = _
    ring
  · filter_upwards [hs.2] with ζ hζ
    simp only [addSymbol, subSymbol, smulSymbol] at hζ ⊢
    rw [hζ]
    ring

private lemma moyalMul_sub_right_ae {d : ℕ} (ħ : ℝ) {f g₁ g₂ : WienerSymbol d}
    (hf : IsWiener f) (hg₁ : IsWiener g₁) (hg₂ : IsWiener g₂) :
    EquivAE (moyalMul ħ f (subSymbol g₁ g₂))
      (subSymbol (moyalMul ħ f g₁) (moyalMul ħ f g₂)) := by
  have heq : subSymbol g₁ g₂ = addSymbol g₁ (smulSymbol (-1) g₂) := by
    cases g₁; cases g₂
    simp [subSymbol, addSymbol, smulSymbol, sub_eq_add_neg]
  rw [heq]
  refine equivAE_trans (moyalMul_add_right_ae ħ hf hg₁ (isWiener_smul (-1) hg₂)) ?_
  have hs := moyalMul_smul_right_ae ħ (-1) f g₂
  refine ⟨?_, ?_⟩
  · change (moyalMul ħ f g₁).const + (moyalMul ħ f (smulSymbol (-1) g₂)).const =
      (moyalMul ħ f g₁).const - (moyalMul ħ f g₂).const
    rw [hs.1]
    change (moyalMul ħ f g₁).const + (-1 * (moyalMul ħ f g₂).const) = _
    ring
  · filter_upwards [hs.2] with ζ hζ
    simp only [addSymbol, subSymbol, smulSymbol] at hζ ⊢
    rw [hζ]
    ring

private lemma moyalMul_sumSymbol_left_ae {d : ℕ} {ι : Type*} [DecidableEq ι] (ħ : ℝ)
    (s : Finset ι) (F : ι → WienerSymbol d) (g : WienerSymbol d)
    (hF : ∀ i ∈ s, IsWiener (F i)) (hg : IsWiener g) :
    EquivAE (moyalMul ħ (sumSymbol s F) g) (sumSymbol s fun i => moyalMul ħ (F i) g) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : EquivAE (sumSymbol ∅ F) (zeroSymbol d) :=
      ⟨by simp [sumSymbol, zeroSymbol],
        Eventually.of_forall fun _ => by simp [sumSymbol, zeroSymbol]⟩
    have hz2 : EquivAE (zeroSymbol d) (sumSymbol ∅ fun i => moyalMul ħ (F i) g) :=
      ⟨by simp [sumSymbol, zeroSymbol],
        Eventually.of_forall fun _ => by simp [sumSymbol, zeroSymbol]⟩
    exact equivAE_trans (moyalMul_congr_ae ħ hz (equivAE_refl g))
      (equivAE_trans (moyalMul_zero_left_ae ħ g) hz2)
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, IsWiener (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsplit : EquivAE (sumSymbol (insert a s) F) (addSymbol (F a) (sumSymbol s F)) :=
      ⟨by simp [sumSymbol, addSymbol, ha],
        Eventually.of_forall fun ξ => by simp [sumSymbol, addSymbol, ha]⟩
    refine equivAE_trans (moyalMul_congr_ae ħ hsplit (equivAE_refl g)) ?_
    refine equivAE_trans (moyalMul_add_left_ae ħ hFa (isWiener_sumSymbol s F hFs) hg) ?_
    have hih := ih hFs
    refine ⟨?_, ?_⟩
    · change (moyalMul ħ (F a) g).const + (moyalMul ħ (sumSymbol s F) g).const =
        ∑ i ∈ insert a s, (moyalMul ħ (F i) g).const
      rw [Finset.sum_insert ha, hih.1]
      rfl
    · filter_upwards [hih.2] with ζ hζ
      simp only [addSymbol, sumSymbol, Finset.sum_insert ha] at hζ ⊢
      rw [hζ]

private lemma moyalMul_sumSymbol_right_ae {d : ℕ} {ι : Type*} [DecidableEq ι] (ħ : ℝ)
    (f : WienerSymbol d) (s : Finset ι) (G : ι → WienerSymbol d)
    (hf : IsWiener f) (hG : ∀ i ∈ s, IsWiener (G i)) :
    EquivAE (moyalMul ħ f (sumSymbol s G)) (sumSymbol s fun i => moyalMul ħ f (G i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : EquivAE (sumSymbol ∅ G) (zeroSymbol d) :=
      ⟨by simp [sumSymbol, zeroSymbol],
        Eventually.of_forall fun _ => by simp [sumSymbol, zeroSymbol]⟩
    have hz2 : EquivAE (zeroSymbol d) (sumSymbol ∅ fun i => moyalMul ħ f (G i)) :=
      ⟨by simp [sumSymbol, zeroSymbol],
        Eventually.of_forall fun _ => by simp [sumSymbol, zeroSymbol]⟩
    exact equivAE_trans (moyalMul_congr_ae ħ (equivAE_refl f) hz)
      (equivAE_trans (moyalMul_zero_right_ae ħ f) hz2)
  | insert a s ha ih =>
    have hGa := hG a (Finset.mem_insert_self a s)
    have hGs : ∀ i ∈ s, IsWiener (G i) := fun i hi => hG i (Finset.mem_insert_of_mem hi)
    have hsplit : EquivAE (sumSymbol (insert a s) G) (addSymbol (G a) (sumSymbol s G)) :=
      ⟨by simp [sumSymbol, addSymbol, ha],
        Eventually.of_forall fun ξ => by simp [sumSymbol, addSymbol, ha]⟩
    refine equivAE_trans (moyalMul_congr_ae ħ (equivAE_refl f) hsplit) ?_
    refine equivAE_trans (moyalMul_add_right_ae ħ hf hGa (isWiener_sumSymbol s G hGs)) ?_
    have hih := ih hGs
    refine ⟨?_, ?_⟩
    · change (moyalMul ħ f (G a)).const + (moyalMul ħ f (sumSymbol s G)).const =
        ∑ i ∈ insert a s, (moyalMul ħ f (G i)).const
      rw [Finset.sum_insert ha, hih.1]
      rfl
    · filter_upwards [hih.2] with ζ hζ
      simp only [addSymbol, sumSymbol, Finset.sum_insert ha] at hζ ⊢
      rw [hζ]

private lemma moyalMul_assoc_ae {d : ℕ} (ħ : ℝ) {f g h : WienerSymbol d}
    (hf : IsWiener f) (hg : IsWiener g) (hh : IsWiener h) :
    EquivAE (moyalMul ħ (moyalMul ħ f g) h) (moyalMul ħ f (moyalMul ħ g h)) := by
  refine ⟨by simp [moyalMul]; ring, ?_⟩
  have hfg1 : Integrable (fun ξ => f.const * g.freq ξ) volume := hg.const_mul f.const
  have hfg2 : Integrable (fun ξ => g.const * f.freq ξ) volume := hf.const_mul g.const
  have hfg12 : Integrable (fun ξ => f.const * g.freq ξ + g.const * f.freq ξ) volume :=
    hfg1.add hfg2
  have hgh1 : Integrable (fun ξ => g.const * h.freq ξ) volume := hh.const_mul g.const
  have hgh2 : Integrable (fun ξ => h.const * g.freq ξ) volume := hg.const_mul h.const
  have hgh12 : Integrable (fun ξ => g.const * h.freq ξ + h.const * g.freq ξ) volume :=
    hgh1.add hgh2
  have h1 := twistedConv_add_left_ae ħ hfg12 (integrable_twistedConv ħ hf hg) hh
  have h2 := twistedConv_add_left_ae ħ hfg1 hfg2 hh
  have h3 := twistedConv_add_right_ae ħ hf hgh12 (integrable_twistedConv ħ hg hh)
  have h4 := twistedConv_add_right_ae ħ hf hgh1 hgh2
  have ha := twistedConv_assoc_ae ħ hf hg hh
  filter_upwards [h1, h2, h3, h4, ha] with ζ e1 e2 e3 e4 ea
  simp only [moyalMul]
  rw [e1, e2, e3, e4, ea]
  simp only [twistedConv_smul_left, twistedConv_smul_right]
  ring

private lemma moyalPow_congr_ae {d : ℕ} (ħ : ℝ) {f g : WienerSymbol d}
    (h : EquivAE f g) (k : ℕ) :
    EquivAE (moyalPow ħ f k) (moyalPow ħ g k) := by
  induction k with
  | zero => exact equivAE_refl _
  | succ k ih => exact moyalMul_congr_ae ħ ih h

private lemma moyalPow_const {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) (k : ℕ) :
    (moyalPow ħ f k).const = f.const ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [moyalPow, moyalMul, ih, pow_succ]

private lemma moyalPow_one_ae {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) :
    EquivAE (moyalPow ħ f 1) f :=
  moyalMul_one_left_ae ħ f

private lemma moyalPow_add_ae {d : ℕ} (ħ : ℝ) {f : WienerSymbol d} (hf : IsWiener f)
    (j k : ℕ) :
    EquivAE (moyalPow ħ f (j + k)) (moyalMul ħ (moyalPow ħ f j) (moyalPow ħ f k)) := by
  induction k with
  | zero => exact equivAE_symm (moyalMul_one_right_ae ħ _)
  | succ k ih =>
    rw [Nat.add_succ, moyalPow]
    refine equivAE_trans (moyalMul_congr_ae ħ ih (equivAE_refl f)) ?_
    exact moyalMul_assoc_ae ħ (isWiener_moyalPow ħ hf j) (isWiener_moyalPow ħ hf k) hf

private lemma moyalPow_smul_ae {d : ℕ} (ħ : ℝ) (c : ℂ) (f : WienerSymbol d) (k : ℕ) :
    EquivAE (moyalPow ħ (smulSymbol c f) k) (smulSymbol (c ^ k) (moyalPow ħ f k)) := by
  induction k with
  | zero =>
    exact ⟨by simp [moyalPow, smulSymbol],
      Eventually.of_forall fun ξ => by simp [moyalPow, smulSymbol]⟩
  | succ k ih =>
    change EquivAE (moyalMul ħ (moyalPow ħ (smulSymbol c f) k) (smulSymbol c f))
      (smulSymbol (c ^ (k + 1)) (moyalMul ħ (moyalPow ħ f k) f))
    refine equivAE_trans (moyalMul_congr_ae ħ ih (equivAE_refl _)) ?_
    refine equivAE_trans (moyalMul_smul_left_ae ħ (c ^ k) _ _) ?_
    have hr := moyalMul_smul_right_ae ħ c (moyalPow ħ f k) f
    refine ⟨?_, ?_⟩
    · change c ^ k * (moyalMul ħ (moyalPow ħ f k) (smulSymbol c f)).const =
        c ^ (k + 1) * (moyalMul ħ (moyalPow ħ f k) f).const
      rw [hr.1]
      change c ^ k * (c * (moyalMul ħ (moyalPow ħ f k) f).const) =
        c ^ (k + 1) * (moyalMul ħ (moyalPow ħ f k) f).const
      rw [pow_succ]
      ring
    · filter_upwards [hr.2] with ζ hζ
      change c ^ k * (moyalMul ħ (moyalPow ħ f k) (smulSymbol c f)).freq ζ =
        c ^ (k + 1) * (moyalMul ħ (moyalPow ħ f k) f).freq ζ
      rw [hζ]
      change c ^ k * (c * (moyalMul ħ (moyalPow ħ f k) f).freq ζ) =
        c ^ (k + 1) * (moyalMul ħ (moyalPow ħ f k) f).freq ζ
      rw [pow_succ]
      ring

private lemma wienerNorm_moyalPow_sub_le {d : ℕ} (ħ : ℝ) {a b : WienerSymbol d}
    (ha : IsWiener a) (hb : IsWiener b) (R : ℝ)
    (haR : wienerNorm a ≤ R) (hbR : wienerNorm b ≤ R) (hR : 0 ≤ R) (n : ℕ) :
    wienerNorm (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) ≤
      (n : ℝ) * R ^ (n - 1) * wienerNorm (subSymbol a b) := by
  induction n with
  | zero =>
    have heq : EquivAE (subSymbol (moyalPow ħ a 0) (moyalPow ħ b 0)) (zeroSymbol d) :=
      ⟨by simp [subSymbol, moyalPow, zeroSymbol],
        Eventually.of_forall fun _ => by simp [subSymbol, moyalPow, zeroSymbol]⟩
    rw [wienerNorm_congr heq, wienerNorm_zero]
    simp
  | succ n ih =>
    have hpa := isWiener_moyalPow ħ ha n
    have hpb := isWiener_moyalPow ħ hb n
    have hsplit : EquivAE
        (subSymbol (moyalPow ħ a (n + 1)) (moyalPow ħ b (n + 1)))
        (addSymbol
          (moyalMul ħ (moyalPow ħ a n) (subSymbol a b))
          (moyalMul ħ (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) b)) := by
      have h1 := moyalMul_sub_right_ae ħ hpa ha hb
      have h2 := moyalMul_sub_left_ae ħ hpa hpb hb
      refine ⟨?_, ?_⟩
      · change (moyalMul ħ (moyalPow ħ a n) a).const - (moyalMul ħ (moyalPow ħ b n) b).const =
          (moyalMul ħ (moyalPow ħ a n) (subSymbol a b)).const +
            (moyalMul ħ (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) b).const
        rw [h1.1, h2.1]
        change _ = ((moyalMul ħ (moyalPow ħ a n) a).const -
            (moyalMul ħ (moyalPow ħ a n) b).const) +
          ((moyalMul ħ (moyalPow ħ a n) b).const - (moyalMul ħ (moyalPow ħ b n) b).const)
        ring
      · filter_upwards [h1.2, h2.2] with ζ e1 e2
        change (moyalMul ħ (moyalPow ħ a n) a).freq ζ - (moyalMul ħ (moyalPow ħ b n) b).freq ζ =
          (moyalMul ħ (moyalPow ħ a n) (subSymbol a b)).freq ζ +
            (moyalMul ħ (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) b).freq ζ
        rw [e1, e2]
        change _ = ((moyalMul ħ (moyalPow ħ a n) a).freq ζ -
            (moyalMul ħ (moyalPow ħ a n) b).freq ζ) +
          ((moyalMul ħ (moyalPow ħ a n) b).freq ζ - (moyalMul ħ (moyalPow ħ b n) b).freq ζ)
        ring
    rw [wienerNorm_congr hsplit]
    have hterm1 : wienerNorm (moyalMul ħ (moyalPow ħ a n) (subSymbol a b)) ≤
        R ^ n * wienerNorm (subSymbol a b) := by
      calc
        wienerNorm (moyalMul ħ (moyalPow ħ a n) (subSymbol a b))
          ≤ wienerNorm (moyalPow ħ a n) * wienerNorm (subSymbol a b) :=
            wienerNorm_moyalMul_le ħ hpa (isWiener_sub ha hb)
        _ ≤ (wienerNorm a) ^ n * wienerNorm (subSymbol a b) :=
            mul_le_mul_of_nonneg_right (wienerNorm_moyalPow_le ħ ha n) (wienerNorm_nonneg _)
        _ ≤ R ^ n * wienerNorm (subSymbol a b) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wienerNorm_nonneg a) haR n)
              (wienerNorm_nonneg _)
    have hterm2 : wienerNorm (moyalMul ħ (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) b) ≤
        (n : ℝ) * R ^ n * wienerNorm (subSymbol a b) := by
      cases n with
      | zero =>
        have hz : EquivAE (subSymbol (moyalPow ħ a 0) (moyalPow ħ b 0)) (zeroSymbol d) :=
          ⟨by simp [subSymbol, moyalPow, zeroSymbol],
            Eventually.of_forall fun _ => by simp [subSymbol, moyalPow, zeroSymbol]⟩
        have hmul : EquivAE
            (moyalMul ħ (subSymbol (moyalPow ħ a 0) (moyalPow ħ b 0)) b) (zeroSymbol d) :=
          equivAE_trans (moyalMul_congr_ae ħ hz (equivAE_refl b)) (moyalMul_zero_left_ae ħ b)
        rw [wienerNorm_congr hmul, wienerNorm_zero]
        simp
      | succ m =>
        calc
          wienerNorm (moyalMul ħ (subSymbol (moyalPow ħ a (m + 1)) (moyalPow ħ b (m + 1))) b)
            ≤ wienerNorm (subSymbol (moyalPow ħ a (m + 1)) (moyalPow ħ b (m + 1))) *
                wienerNorm b :=
              wienerNorm_moyalMul_le ħ (isWiener_sub hpa hpb) hb
          _ ≤ (((m + 1 : ℕ) : ℝ) * R ^ m * wienerNorm (subSymbol a b)) * R := by
              have ih' : wienerNorm (subSymbol (moyalPow ħ a (m + 1)) (moyalPow ħ b (m + 1))) ≤
                  ((m + 1 : ℕ) : ℝ) * R ^ m * wienerNorm (subSymbol a b) := by
                simpa using ih
              exact mul_le_mul ih' hbR (wienerNorm_nonneg b)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR m))
                  (wienerNorm_nonneg _))
          _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * wienerNorm (subSymbol a b) := by
              rw [pow_succ]; ring
    calc
      wienerNorm (addSymbol
          (moyalMul ħ (moyalPow ħ a n) (subSymbol a b))
          (moyalMul ħ (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) b))
        ≤ wienerNorm (moyalMul ħ (moyalPow ħ a n) (subSymbol a b)) +
          wienerNorm (moyalMul ħ (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) b) :=
          wienerNorm_add_le (isWiener_moyalMul ħ hpa (isWiener_sub ha hb))
            (isWiener_moyalMul ħ (isWiener_sub hpa hpb) hb)
      _ ≤ R ^ n * wienerNorm (subSymbol a b) + (n : ℝ) * R ^ n * wienerNorm (subSymbol a b) :=
          add_le_add hterm1 hterm2
      _ = ((n + 1 : ℕ) : ℝ) * R ^ ((n + 1) - 1) * wienerNorm (subSymbol a b) := by
          rw [Nat.add_sub_cancel]; push_cast; ring

end WienerAlgebra

section MoyalExponential

private noncomputable def partialExp {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) :
    ℕ → WienerSymbol d
  | 0 => zeroSymbol d
  | n + 1 => addSymbol (partialExp ħ f n)
      (smulSymbol ((n.factorial : ℂ)⁻¹) (moyalPow ħ f n))

private lemma isWiener_partialExp {d : ℕ} (ħ : ℝ) {f : WienerSymbol d}
    (hf : IsWiener f) (N : ℕ) : IsWiener (partialExp ħ f N) := by
  induction N with
  | zero => exact isWiener_zero d
  | succ N ih =>
    exact isWiener_add ih (isWiener_smul _ (isWiener_moyalPow ħ hf N))

private lemma partialExp_eq_sumSymbol {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) (N : ℕ) :
    partialExp ħ f N =
      sumSymbol (Finset.range N)
        (fun k => smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ f k)) := by
  induction N with
  | zero =>
    cases h : sumSymbol (Finset.range 0)
        (fun k => smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ f k)) with
    | mk c u =>
      simp only [Finset.range_zero, sumSymbol, Finset.sum_empty] at h
      cases h
      rfl
  | succ N ih =>
    have hconst : (partialExp ħ f (N + 1)).const =
        (sumSymbol (Finset.range (N + 1))
          (fun k => smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ f k))).const := by
      change (partialExp ħ f N).const + _ = _
      rw [ih]
      simp [sumSymbol, Finset.sum_range_succ]
    have hfreq : (partialExp ħ f (N + 1)).freq =
        (sumSymbol (Finset.range (N + 1))
          (fun k => smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ f k))).freq := by
      ext ξ
      change (partialExp ħ f N).freq ξ + _ = _
      rw [ih]
      simp [sumSymbol, Finset.sum_range_succ]
    cases h1 : partialExp ħ f (N + 1)
    cases h2 : sumSymbol (Finset.range (N + 1))
        (fun k => smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ f k))
    rw [h1, h2] at hconst hfreq
    simp only at hconst hfreq
    subst hconst hfreq
    rfl

private lemma partialExp_const {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) (N : ℕ) :
    (partialExp ħ f N).const = ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) * f.const ^ k := by
  rw [partialExp_eq_sumSymbol]
  simp [sumSymbol, smulSymbol, moyalPow_const]

private lemma partialExp_freq {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) (N : ℕ)
    (ξ : PhaseSpace d) :
    (partialExp ħ f N).freq ξ =
      ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ := by
  rw [partialExp_eq_sumSymbol]
  simp [sumSymbol, smulSymbol]

private lemma partialExp_two_ae {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) :
    EquivAE (partialExp ħ f 2) (addSymbol (oneSymbol d) f) := by
  have h1 := moyalPow_one_ae ħ f
  refine ⟨?_, ?_⟩
  · change (0 + ((Nat.factorial 0 : ℂ)⁻¹) * 1) +
        ((Nat.factorial 1 : ℂ)⁻¹) * (moyalPow ħ f 1).const = 1 + f.const
    rw [h1.1]
    simp
  · filter_upwards [h1.2] with ζ hζ
    change (0 + ((Nat.factorial 0 : ℂ)⁻¹) * 0) +
        ((Nat.factorial 1 : ℂ)⁻¹) * (moyalPow ħ f 1).freq ζ = 0 + f.freq ζ
    rw [hζ]
    simp

private lemma summable_exp_series_real (x : ℝ) :
    Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * x ^ k) := by
  simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial x

private lemma summable_exp_series_complex (z : ℂ) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) * z ^ k) := by
  refine Summable.of_norm ?_
  have h := summable_exp_series_real ‖z‖
  refine h.congr fun k => ?_
  simp [norm_pow]

private lemma tsum_exp_series_real (x : ℝ) :
    ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * x ^ k = Real.exp x := by
  have h : NormedSpace.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) :=
    congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa [div_eq_inv_mul] using h.symm

private lemma tsum_exp_series_complex (z : ℂ) :
    ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * z ^ k = Complex.exp z := by
  have h : NormedSpace.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) :=
    congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) z
  rw [← Complex.exp_eq_exp_ℂ] at h
  simpa [div_eq_inv_mul] using h.symm

private lemma tsum_exp_tail_two_le (x : ℝ) (hx : 0 ≤ x) :
    ∑' m : ℕ, (((m + 2).factorial : ℝ)⁻¹) * x ^ (m + 2) ≤ (1 / 2 : ℝ) * x ^ 2 * Real.exp x := by
  have hsumL : Summable (fun m : ℕ => (((m + 2).factorial : ℝ)⁻¹) * x ^ (m + 2)) :=
    (summable_exp_series_real x).comp_injective (add_left_injective 2)
  have hsumR : Summable (fun m : ℕ => (1 / 2 : ℝ) * x ^ 2 * (((m.factorial : ℝ)⁻¹) * x ^ m)) :=
    (summable_exp_series_real x).mul_left _
  calc
    ∑' m : ℕ, (((m + 2).factorial : ℝ)⁻¹) * x ^ (m + 2)
      ≤ ∑' m : ℕ, (1 / 2 : ℝ) * x ^ 2 * (((m.factorial : ℝ)⁻¹) * x ^ m) := by
        refine hsumL.tsum_le_tsum (fun m => ?_) hsumR
        have hfac : (2 * m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
          have hnat : 2 * m.factorial ≤ (m + 2).factorial := by
            rw [Nat.factorial_succ, Nat.factorial_succ]
            have h2 : 2 ≤ (m + 2) * (m + 1) := by nlinarith
            calc
              2 * m.factorial ≤ ((m + 2) * (m + 1)) * m.factorial :=
                Nat.mul_le_mul_right _ h2
              _ = (m + 2) * ((m + 1) * m.factorial) := by ring
          exact_mod_cast hnat
        have hpos : (0 : ℝ) < 2 * m.factorial := by positivity
        have hinv : (((m + 2).factorial : ℝ)⁻¹) ≤ (2 * (m.factorial : ℝ))⁻¹ :=
          inv_anti₀ hpos hfac
        have hpow : x ^ (m + 2) = x ^ 2 * x ^ m := by ring
        rw [hpow]
        calc
          (((m + 2).factorial : ℝ)⁻¹) * (x ^ 2 * x ^ m)
            ≤ (2 * (m.factorial : ℝ))⁻¹ * (x ^ 2 * x ^ m) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
          _ = (1 / 2 : ℝ) * x ^ 2 * (((m.factorial : ℝ)⁻¹) * x ^ m) := by
              rw [mul_inv]; ring
    _ = (1 / 2 : ℝ) * x ^ 2 * ∑' m : ℕ, ((m.factorial : ℝ)⁻¹) * x ^ m := tsum_mul_left
    _ = (1 / 2 : ℝ) * x ^ 2 * Real.exp x := by rw [tsum_exp_series_real]

private lemma lintegral_moyalPow_term_ne_top {d : ℕ} (ħ : ℝ) {f : WienerSymbol d}
    (hf : IsWiener f) :
    ∑' k : ℕ, ∫⁻ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖ₑ ∂volume ≠ ⊤ := by
  have hterm : ∀ k : ℕ,
      ∫⁻ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖ₑ ∂volume ≤
        ENNReal.ofReal (((k.factorial : ℝ)⁻¹) * (wienerNorm f) ^ k) := by
    intro k
    have hk : Integrable (fun ξ => ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ) volume :=
      (isWiener_moyalPow ħ hf k).const_mul _
    rw [← ofReal_integral_norm_eq_lintegral_enorm hk]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : ∫ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖ =
        ((k.factorial : ℝ)⁻¹) * ∫ ξ, ‖(moyalPow ħ f k).freq ξ‖ := by
      have : (fun ξ => ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖) =
          fun ξ => ((k.factorial : ℝ)⁻¹) * ‖(moyalPow ħ f k).freq ξ‖ := by
        ext ξ; simp
      rw [this, integral_const_mul]
    rw [hnorm]
    have hle : ∫ ξ, ‖(moyalPow ħ f k).freq ξ‖ ≤ wienerNorm (moyalPow ħ f k) := by
      unfold wienerNorm
      linarith [norm_nonneg (moyalPow ħ f k).const]
    exact mul_le_mul_of_nonneg_left (hle.trans (wienerNorm_moyalPow_le ħ hf k)) (by positivity)
  have hle_top : ∑' k : ℕ, ∫⁻ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖ₑ ∂volume ≤
      ENNReal.ofReal (Real.exp (wienerNorm f)) := by
    calc
      ∑' k : ℕ, ∫⁻ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖ₑ ∂volume
        ≤ ∑' k : ℕ, ENNReal.ofReal (((k.factorial : ℝ)⁻¹) * (wienerNorm f) ^ k) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (wienerNorm f) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (pow_nonneg (wienerNorm_nonneg f) k))
            (summable_exp_series_real _)).symm
      _ = ENNReal.ofReal (Real.exp (wienerNorm f)) := by rw [tsum_exp_series_real]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_top

private lemma summable_norm_of_tsum_enorm_ne_top {E : Type*} [NormedAddCommGroup E]
    {a : ℕ → E} (h : ∑' k : ℕ, ‖a k‖ₑ ≠ ⊤) :
    Summable (fun k : ℕ => ‖a k‖) := by
  refine summable_of_sum_le (fun k => norm_nonneg _) (c := (∑' k : ℕ, ‖a k‖ₑ).toReal) fun s => ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal h,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => norm_nonneg _)]
  simp_rw [ofReal_norm]
  exact ENNReal.sum_le_tsum s

private lemma integrable_tsum_of_lintegral {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {g : ℕ → PhaseSpace d → E}
    (hmeas : ∀ k, AEStronglyMeasurable (g k) volume)
    (hsum : ∑' k : ℕ, ∫⁻ ξ, ‖g k ξ‖ₑ ∂volume ≠ ⊤) :
    Integrable (fun ξ => ∑' k : ℕ, g k ξ) volume := by
  have hlt : ∫⁻ ξ, ∑' k : ℕ, ‖g k ξ‖ₑ ∂volume < ⊤ := by
    rw [lintegral_tsum (fun k => (hmeas k).enorm)]
    exact lt_top_iff_ne_top.mpr hsum
  have hae_summable : ∀ᵐ ξ ∂(volume : Measure (PhaseSpace d)),
      Summable (fun k : ℕ => ‖g k ξ‖) := by
    filter_upwards [ae_lt_top'
      (AEMeasurable.tsum fun k => (hmeas k).enorm) hlt.ne] with ξ hξ
    exact summable_norm_of_tsum_enorm_ne_top hξ.ne
  have hm : AEStronglyMeasurable (fun ξ => ∑' k : ℕ, g k ξ) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N ξ => ∑ k ∈ Finset.range N, g k ξ)
      (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ => hmeas k) ?_
    filter_upwards [hae_summable] with ξ hξ
    exact (Summable.of_norm hξ).hasSum.tendsto_sum_nat
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ ξ, ‖∑' k : ℕ, g k ξ‖ₑ ∂volume ≤ ∫⁻ ξ, ∑' k : ℕ, ‖g k ξ‖ₑ ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_summable] with ξ hξ
    rw [← ofReal_norm]
    calc
      ENNReal.ofReal ‖∑' k : ℕ, g k ξ‖
        ≤ ENNReal.ofReal (∑' k : ℕ, ‖g k ξ‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hξ)
      _ = ∑' k : ℕ, ENNReal.ofReal ‖g k ξ‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) hξ
      _ = ∑' k : ℕ, ‖g k ξ‖ₑ := by simp
  exact lt_of_le_of_lt hle hlt

private lemma isWiener_moyalExp {d : ℕ} (ħ : ℝ) {f : WienerSymbol d} (hf : IsWiener f) :
    IsWiener (moyalExp ħ f) :=
  integrable_tsum_of_lintegral
    (fun k => ((isWiener_moyalPow ħ hf k).const_mul _).aestronglyMeasurable)
    (lintegral_moyalPow_term_ne_top ħ hf)

private lemma ae_summable_norm_moyalExp_freq {d : ℕ} (ħ : ℝ) {f : WienerSymbol d}
    (hf : IsWiener f) :
    ∀ᵐ ξ ∂(volume : Measure (PhaseSpace d)),
      Summable (fun k : ℕ => ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖) := by
  have hlt : ∫⁻ ξ, ∑' k : ℕ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖ₑ ∂volume < ⊤ := by
    rw [lintegral_tsum
      (fun k => ((isWiener_moyalPow ħ hf k).const_mul _).aestronglyMeasurable.enorm)]
    exact lt_top_iff_ne_top.mpr (lintegral_moyalPow_term_ne_top ħ hf)
  filter_upwards [ae_lt_top'
    (AEMeasurable.tsum fun k =>
      ((isWiener_moyalPow ħ hf k).const_mul _).aestronglyMeasurable.enorm) hlt.ne] with ξ hξ
  exact summable_norm_of_tsum_enorm_ne_top hξ.ne

private lemma wienerNorm_moyalExp_sub_partialExp_le {d : ℕ} (ħ : ℝ) {f : WienerSymbol d}
    (hf : IsWiener f) (N : ℕ) :
    wienerNorm (subSymbol (moyalExp ħ f) (partialExp ħ f N)) ≤
      ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * (wienerNorm f) ^ (m + N) := by
  have hsum_c := summable_exp_series_complex f.const
  have hsum_norm_c : Summable (fun m : ℕ => (((m + N).factorial : ℝ)⁻¹) * ‖f.const‖ ^ (m + N)) :=
    (summable_exp_series_real ‖f.const‖).comp_injective (add_left_injective N)
  have hconst : ‖(moyalExp ħ f).const - (partialExp ħ f N).const‖ ≤
      ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ‖f.const‖ ^ (m + N) := by
    change ‖Complex.exp f.const - (partialExp ħ f N).const‖ ≤ _
    rw [partialExp_const, ← tsum_exp_series_complex f.const,
      ← hsum_c.sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hsn : Summable (fun m : ℕ => ‖(((m + N).factorial : ℂ)⁻¹) * f.const ^ (m + N)‖) :=
      hsum_norm_c.congr fun m => by simp [norm_pow]
    calc
      ‖∑' m : ℕ, (((m + N).factorial : ℂ)⁻¹) * f.const ^ (m + N)‖
        ≤ ∑' m : ℕ, ‖(((m + N).factorial : ℂ)⁻¹) * f.const ^ (m + N)‖ :=
          norm_tsum_le_tsum_norm hsn
      _ = ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ‖f.const‖ ^ (m + N) := by
          congr 1; ext m; simp [norm_pow]
  have hsum_tail_int : Summable
      (fun m : ℕ => (((m + N).factorial : ℝ)⁻¹) * ∫ ξ, ‖(moyalPow ħ f (m + N)).freq ξ‖) := by
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (integral_nonneg fun _ => norm_nonneg _))
      (fun m => ?_)
      ((summable_exp_series_real (wienerNorm f)).comp_injective (add_left_injective N))
    have hle : ∫ ξ, ‖(moyalPow ħ f (m + N)).freq ξ‖ ≤ wienerNorm (moyalPow ħ f (m + N)) := by
      unfold wienerNorm; linarith [norm_nonneg (moyalPow ħ f (m + N)).const]
    exact mul_le_mul_of_nonneg_left (hle.trans (wienerNorm_moyalPow_le ħ hf (m + N)))
      (by positivity)
  have hfreq : ∫ ξ, ‖(moyalExp ħ f).freq ξ - (partialExp ħ f N).freq ξ‖ ≤
      ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ∫ ξ, ‖(moyalPow ħ f (m + N)).freq ξ‖ := by
    have htail_ae : (fun ξ => ‖(moyalExp ħ f).freq ξ - (partialExp ħ f N).freq ξ‖) ≤ᵐ[volume]
        fun ξ => ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ‖(moyalPow ħ f (m + N)).freq ξ‖ := by
      filter_upwards [ae_summable_norm_moyalExp_freq ħ hf] with ξ hξ_norm_all
      have hξ := Summable.of_norm hξ_norm_all
      change ‖(∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ) -
          (partialExp ħ f N).freq ξ‖ ≤ _
      rw [partialExp_freq, ← hξ.sum_add_tsum_nat_add N, add_sub_cancel_left]
      have hξ_norm : Summable
          (fun m : ℕ => ‖(((m + N).factorial : ℂ)⁻¹) * (moyalPow ħ f (m + N)).freq ξ‖) :=
        hξ_norm_all.comp_injective (add_left_injective N)
      calc
        ‖∑' m : ℕ, (((m + N).factorial : ℂ)⁻¹) * (moyalPow ħ f (m + N)).freq ξ‖
          ≤ ∑' m : ℕ, ‖(((m + N).factorial : ℂ)⁻¹) * (moyalPow ħ f (m + N)).freq ξ‖ :=
            norm_tsum_le_tsum_norm hξ_norm
        _ = ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ‖(moyalPow ħ f (m + N)).freq ξ‖ := by
            congr 1; ext m; simp
    have hsum_enorm : ∑' m : ℕ,
        ∫⁻ ξ, ‖(((m + N).factorial : ℝ)⁻¹) * ‖(moyalPow ħ f (m + N)).freq ξ‖‖ₑ ∂volume ≠ ⊤ := by
      have hsub := lintegral_moyalPow_term_ne_top ħ hf
      have hle : ∑' m : ℕ,
          ∫⁻ ξ, ‖(((m + N).factorial : ℝ)⁻¹) * ‖(moyalPow ħ f (m + N)).freq ξ‖‖ₑ ∂volume ≤
          ∑' k : ℕ, ∫⁻ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖ₑ ∂volume := by
        have heq : ∀ m : ℕ,
            ∫⁻ ξ, ‖(((m + N).factorial : ℝ)⁻¹) * ‖(moyalPow ħ f (m + N)).freq ξ‖‖ₑ ∂volume =
            ∫⁻ ξ, ‖(((m + N).factorial : ℂ)⁻¹) * (moyalPow ħ f (m + N)).freq ξ‖ₑ ∂volume := by
          intro m
          congr 1; ext ξ
          rw [← ofReal_norm, ← ofReal_norm]
          congr 1
          rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (norm_nonneg _),
            norm_mul, norm_inv, Complex.norm_natCast]
        simp_rw [heq]
        exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) _
      exact ne_top_of_le_ne_top hsub hle
    have hint_rhs : Integrable
        (fun ξ => ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ‖(moyalPow ħ f (m + N)).freq ξ‖)
        volume :=
      integrable_tsum_of_lintegral
        (fun m => ((isWiener_moyalPow ħ hf (m + N)).norm.const_mul _).aestronglyMeasurable)
        hsum_enorm
    calc
      ∫ ξ, ‖(moyalExp ħ f).freq ξ - (partialExp ħ f N).freq ξ‖
        ≤ ∫ ξ, ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ‖(moyalPow ħ f (m + N)).freq ξ‖ :=
          integral_mono_ae ((isWiener_moyalExp ħ hf).sub (isWiener_partialExp ħ hf N)).norm
            hint_rhs htail_ae
      _ = ∑' m : ℕ, ∫ ξ, (((m + N).factorial : ℝ)⁻¹) * ‖(moyalPow ħ f (m + N)).freq ξ‖ :=
          integral_tsum
            (fun m => ((isWiener_moyalPow ħ hf (m + N)).norm.const_mul _).aestronglyMeasurable)
            hsum_enorm
      _ = ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ∫ ξ, ‖(moyalPow ħ f (m + N)).freq ξ‖ := by
          congr 1; ext m; exact integral_const_mul _ _
  have hsum_comb : Summable
      (fun m : ℕ => (((m + N).factorial : ℝ)⁻¹) *
        (‖f.const‖ ^ (m + N) + ∫ ξ, ‖(moyalPow ħ f (m + N)).freq ξ‖)) :=
    (hsum_norm_c.add hsum_tail_int).congr fun m => by ring
  calc
    wienerNorm (subSymbol (moyalExp ħ f) (partialExp ħ f N))
      = ‖(moyalExp ħ f).const - (partialExp ħ f N).const‖ +
          ∫ ξ, ‖(moyalExp ħ f).freq ξ - (partialExp ħ f N).freq ξ‖ := rfl
    _ ≤ (∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ‖f.const‖ ^ (m + N)) +
        (∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * ∫ ξ, ‖(moyalPow ħ f (m + N)).freq ξ‖) :=
        add_le_add hconst hfreq
    _ = ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) *
          (‖f.const‖ ^ (m + N) + ∫ ξ, ‖(moyalPow ħ f (m + N)).freq ξ‖) := by
        rw [← hsum_norm_c.tsum_add hsum_tail_int]
        congr 1; ext m; ring
    _ ≤ ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * (wienerNorm f) ^ (m + N) := by
        refine hsum_comb.tsum_le_tsum (fun m => ?_)
          ((summable_exp_series_real (wienerNorm f)).comp_injective (add_left_injective N))
        have hpow_c : ‖f.const‖ ^ (m + N) = ‖(moyalPow ħ f (m + N)).const‖ := by
          rw [moyalPow_const, norm_pow]
        have hwn : ‖f.const‖ ^ (m + N) + ∫ ξ, ‖(moyalPow ħ f (m + N)).freq ξ‖ =
            wienerNorm (moyalPow ħ f (m + N)) := by
          rw [hpow_c]; rfl
        rw [hwn]
        exact mul_le_mul_of_nonneg_left (wienerNorm_moyalPow_le ħ hf (m + N)) (by positivity)

private lemma wienerNorm_moyalExp_le {d : ℕ} (ħ : ℝ) {f : WienerSymbol d} (hf : IsWiener f) :
    wienerNorm (moyalExp ħ f) ≤ Real.exp (wienerNorm f) := by
  have h0 := wienerNorm_moyalExp_sub_partialExp_le ħ hf 0
  have heq : EquivAE (subSymbol (moyalExp ħ f) (partialExp ħ f 0)) (moyalExp ħ f) :=
    ⟨by simp [subSymbol, partialExp, zeroSymbol],
      Eventually.of_forall fun _ => by simp [subSymbol, partialExp, zeroSymbol]⟩
  rw [wienerNorm_congr heq] at h0
  simpa [tsum_exp_series_real] using h0

private lemma eval_moyalExp {d : ℕ} (ħ : ℝ) {f : WienerSymbol d} (hf : IsWiener f)
    (z : PhaseSpace d) :
    eval (moyalExp ħ f) z = moyalExpSeries ħ f z := by
  unfold eval moyalExp moyalExpSeries
  dsimp only
  have hsum_enorm : ∑' k : ℕ,
      ∫⁻ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ *
        Complex.exp (Complex.I * (phaseDot ξ z : ℂ))‖ₑ ∂volume ≠ ⊤ := by
    have heq : ∀ k : ℕ,
        ∫⁻ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ *
          Complex.exp (Complex.I * (phaseDot ξ z : ℂ))‖ₑ ∂volume =
        ∫⁻ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ‖ₑ ∂volume := by
      intro k; congr 1; ext ξ; rw [enorm_mul, enorm_exp_I_mul_ofReal, mul_one]
    simp_rw [heq]
    exact lintegral_moyalPow_term_ne_top ħ hf
  have htsum_mul : (fun ξ =>
      (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ) *
        Complex.exp (Complex.I * (phaseDot ξ z : ℂ))) =
      fun ξ => ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ *
        Complex.exp (Complex.I * (phaseDot ξ z : ℂ)) := by
    ext ξ; rw [tsum_mul_right]
  rw [htsum_mul, integral_tsum (fun k => ?_) hsum_enorm]
  · have hsum_c : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).const) := by
      simp_rw [moyalPow_const]
      exact summable_exp_series_complex f.const
    have hsum_i : Summable (fun k : ℕ =>
        ∫ ξ, ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ *
          Complex.exp (Complex.I * (phaseDot ξ z : ℂ))) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
        (summable_exp_series_real (wienerNorm f))
      calc
        ‖∫ ξ, ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ *
            Complex.exp (Complex.I * (phaseDot ξ z : ℂ))‖
          ≤ ∫ ξ, ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ *
              Complex.exp (Complex.I * (phaseDot ξ z : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ((k.factorial : ℝ)⁻¹) * ∫ ξ, ‖(moyalPow ħ f k).freq ξ‖ := by
            have : (fun ξ => ‖((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ *
                Complex.exp (Complex.I * (phaseDot ξ z : ℂ))‖) =
                fun ξ => ((k.factorial : ℝ)⁻¹) * ‖(moyalPow ħ f k).freq ξ‖ := by
              ext ξ
              rw [norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_mul, norm_inv,
                Complex.norm_natCast]
            rw [this, integral_const_mul]
        _ ≤ ((k.factorial : ℝ)⁻¹) * (wienerNorm f) ^ k := by
            have hle : ∫ ξ, ‖(moyalPow ħ f k).freq ξ‖ ≤ wienerNorm (moyalPow ħ f k) := by
              unfold wienerNorm; linarith [norm_nonneg (moyalPow ħ f k).const]
            exact mul_le_mul_of_nonneg_left (hle.trans (wienerNorm_moyalPow_le ħ hf k))
              (by positivity)
    have hexp : Complex.exp f.const =
        ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).const := by
      simp_rw [moyalPow_const]
      exact (tsum_exp_series_complex f.const).symm
    rw [hexp, ← hsum_c.tsum_add hsum_i]
    congr 1; ext k
    simp only [eval, mul_assoc, integral_const_mul]
    ring
  · have hcont : Continuous (fun ξ : PhaseSpace d =>
        Complex.exp (Complex.I * (phaseDot ξ z : ℂ))) := by
      have := continuous_phaseDot (d := d); fun_prop
    exact (((isWiener_moyalPow ħ hf k).const_mul _).aestronglyMeasurable).mul
      hcont.aestronglyMeasurable

private lemma eval_moyalExp_zero {d : ℕ} {f : WienerSymbol d} (hf : IsWiener f)
    (z : PhaseSpace d) :
    eval (moyalExp 0 f) z = Complex.exp (eval f z) := by
  rw [eval_moyalExp 0 hf z]
  unfold moyalExpSeries
  simp_rw [eval_moyalPow_zero hf]
  exact tsum_exp_series_complex (eval f z)

private lemma wienerNorm_moyalExp_sub_pointwiseExp_le {d : ℕ} (ħ : ℝ) {f : WienerSymbol d}
    (hf : IsWiener f) :
    wienerNorm (subSymbol (moyalExp ħ f) (moyalExp 0 f)) ≤
      (wienerNorm f) ^ 2 * Real.exp (wienerNorm f) := by
  have h1 := wienerNorm_moyalExp_sub_partialExp_le ħ hf 2
  have h2 := wienerNorm_moyalExp_sub_partialExp_le 0 hf 2
  have hp : EquivAE (partialExp ħ f 2) (partialExp 0 f 2) :=
    equivAE_trans (partialExp_two_ae ħ f) (equivAE_symm (partialExp_two_ae 0 f))
  have htri : wienerNorm (subSymbol (moyalExp ħ f) (moyalExp 0 f)) ≤
      wienerNorm (subSymbol (moyalExp ħ f) (partialExp ħ f 2)) +
        wienerNorm (subSymbol (partialExp ħ f 2) (moyalExp 0 f)) :=
    wienerNorm_sub_triangle (isWiener_moyalExp ħ hf) (isWiener_partialExp ħ hf 2)
      (isWiener_moyalExp 0 hf)
  have hsym : wienerNorm (subSymbol (partialExp ħ f 2) (moyalExp 0 f)) =
      wienerNorm (subSymbol (moyalExp 0 f) (partialExp 0 f 2)) := by
    have heq : EquivAE (subSymbol (partialExp ħ f 2) (moyalExp 0 f))
        (smulSymbol (-1) (subSymbol (moyalExp 0 f) (partialExp 0 f 2))) := by
      refine ⟨by simp [subSymbol, smulSymbol, hp.1], ?_⟩
      filter_upwards [hp.2] with ξ hξ
      simp [subSymbol, smulSymbol, hξ]
    rw [wienerNorm_congr heq, wienerNorm_smul]
    simp
  rw [hsym] at htri
  have htail := tsum_exp_tail_two_le (wienerNorm f) (wienerNorm_nonneg f)
  linarith

private lemma moyalExp_zero_smul_ae {d : ℕ} (ħ : ℝ) (H : WienerSymbol d) :
    EquivAE (moyalExp ħ (smulSymbol 0 H)) (oneSymbol d) := by
  refine ⟨by simp [moyalExp, smulSymbol, oneSymbol], ?_⟩
  have hpow : ∀ k : ℕ, (moyalPow ħ (smulSymbol 0 H) k).freq = fun _ => 0 := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      ext ζ
      simp [moyalPow, moyalMul, smulSymbol, twistedConv_zero_right]
  refine Eventually.of_forall fun ξ => ?_
  simp [moyalExp, oneSymbol, hpow]

private lemma partialExp_mul_sub_le {d : ℕ} (ħ : ℝ) {H : WienerSymbol d} (hH : IsWiener H)
    (s r : ℂ) (K : ℕ) :
    wienerNorm (subSymbol
      (moyalMul ħ (partialExp ħ (smulSymbol s H) (2 * K))
        (partialExp ħ (smulSymbol r H) (2 * K)))
      (partialExp ħ (smulSymbol (s + r) H) (2 * K))) ≤
      (∑' m : ℕ, (((m + K).factorial : ℝ)⁻¹) * (‖s‖ * wienerNorm H) ^ (m + K)) *
        Real.exp (‖r‖ * wienerNorm H) +
      Real.exp (‖s‖ * wienerNorm H) *
        (∑' m : ℕ, (((m + K).factorial : ℝ)⁻¹) * (‖r‖ * wienerNorm H) ^ (m + K)) := by
  set N := 2 * K
  set M := wienerNorm H
  let term : ℕ × ℕ → WienerSymbol d := fun p =>
    smulSymbol (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * s ^ p.1 * r ^ p.2)
      (moyalPow ħ H (p.1 + p.2))
  have hterm_w : ∀ p : ℕ × ℕ, IsWiener (term p) :=
    fun p => isWiener_smul _ (isWiener_moyalPow ħ hH (p.1 + p.2))
  -- Expand product of partialExps into double sum over range N ×ˢ range N
  have hprod_eq : EquivAE
      (moyalMul ħ (partialExp ħ (smulSymbol s H) N) (partialExp ħ (smulSymbol r H) N))
      (sumSymbol (Finset.range N ×ˢ Finset.range N) term) := by
    rw [partialExp_eq_sumSymbol, partialExp_eq_sumSymbol]
    refine equivAE_trans
      (moyalMul_sumSymbol_left_ae ħ _ _ _
        (fun j _ => isWiener_smul _ (isWiener_moyalPow ħ (isWiener_smul s hH) j))
        (isWiener_sumSymbol _ _ fun k _ =>
          isWiener_smul _ (isWiener_moyalPow ħ (isWiener_smul r hH) k))) ?_
    have hinner : EquivAE
        (sumSymbol (Finset.range N) fun j =>
          moyalMul ħ (smulSymbol ((j.factorial : ℂ)⁻¹) (moyalPow ħ (smulSymbol s H) j))
            (sumSymbol (Finset.range N) fun k =>
              smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ (smulSymbol r H) k)))
        (sumSymbol (Finset.range N) fun j =>
          sumSymbol (Finset.range N) fun k => term (j, k)) := by
      refine sumSymbol_congr_ae _ fun j _ => ?_
      refine equivAE_trans
        (moyalMul_sumSymbol_right_ae ħ _ _ _
          (isWiener_smul _ (isWiener_moyalPow ħ (isWiener_smul s hH) j))
          (fun k _ => isWiener_smul _ (isWiener_moyalPow ħ (isWiener_smul r hH) k))) ?_
      refine sumSymbol_congr_ae _ fun k _ => ?_
      have hsj := moyalPow_smul_ae ħ s H j
      have hrk := moyalPow_smul_ae ħ r H k
      have h1 : EquivAE (smulSymbol ((j.factorial : ℂ)⁻¹) (moyalPow ħ (smulSymbol s H) j))
          (smulSymbol (((j.factorial : ℂ)⁻¹) * s ^ j) (moyalPow ħ H j)) := by
        refine ⟨?_, ?_⟩
        · change ((j.factorial : ℂ)⁻¹) * (moyalPow ħ (smulSymbol s H) j).const =
            (((j.factorial : ℂ)⁻¹) * s ^ j) * (moyalPow ħ H j).const
          rw [hsj.1]
          change ((j.factorial : ℂ)⁻¹) * (s ^ j * (moyalPow ħ H j).const) = _
          ring
        · filter_upwards [hsj.2] with ζ hζ
          change ((j.factorial : ℂ)⁻¹) * (moyalPow ħ (smulSymbol s H) j).freq ζ =
            (((j.factorial : ℂ)⁻¹) * s ^ j) * (moyalPow ħ H j).freq ζ
          rw [hζ]
          change ((j.factorial : ℂ)⁻¹) * (s ^ j * (moyalPow ħ H j).freq ζ) = _
          ring
      have h2 : EquivAE (smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ (smulSymbol r H) k))
          (smulSymbol (((k.factorial : ℂ)⁻¹) * r ^ k) (moyalPow ħ H k)) := by
        refine ⟨?_, ?_⟩
        · change ((k.factorial : ℂ)⁻¹) * (moyalPow ħ (smulSymbol r H) k).const =
            (((k.factorial : ℂ)⁻¹) * r ^ k) * (moyalPow ħ H k).const
          rw [hrk.1]
          change ((k.factorial : ℂ)⁻¹) * (r ^ k * (moyalPow ħ H k).const) = _
          ring
        · filter_upwards [hrk.2] with ζ hζ
          change ((k.factorial : ℂ)⁻¹) * (moyalPow ħ (smulSymbol r H) k).freq ζ =
            (((k.factorial : ℂ)⁻¹) * r ^ k) * (moyalPow ħ H k).freq ζ
          rw [hζ]
          change ((k.factorial : ℂ)⁻¹) * (r ^ k * (moyalPow ħ H k).freq ζ) = _
          ring
      refine equivAE_trans (moyalMul_congr_ae ħ h1 h2) ?_
      refine equivAE_trans (moyalMul_smul_left_ae ħ _ _ _) ?_
      have hsr := moyalMul_smul_right_ae ħ (((k.factorial : ℂ)⁻¹) * r ^ k)
        (moyalPow ħ H j) (moyalPow ħ H k)
      have hadd := equivAE_symm (moyalPow_add_ae ħ hH j k)
      refine ⟨?_, ?_⟩
      · change (((j.factorial : ℂ)⁻¹) * s ^ j) *
            (moyalMul ħ (moyalPow ħ H j) (smulSymbol (((k.factorial : ℂ)⁻¹) * r ^ k)
              (moyalPow ħ H k))).const =
          (((j.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹) * s ^ j * r ^ k) *
            (moyalPow ħ H (j + k)).const
        rw [hsr.1]
        change (((j.factorial : ℂ)⁻¹) * s ^ j) *
            ((((k.factorial : ℂ)⁻¹) * r ^ k) *
              (moyalMul ħ (moyalPow ħ H j) (moyalPow ħ H k)).const) = _
        rw [hadd.1]; ring
      · filter_upwards [hsr.2, hadd.2] with ζ e1 e2
        change (((j.factorial : ℂ)⁻¹) * s ^ j) *
            (moyalMul ħ (moyalPow ħ H j) (smulSymbol (((k.factorial : ℂ)⁻¹) * r ^ k)
              (moyalPow ħ H k))).freq ζ =
          (((j.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹) * s ^ j * r ^ k) *
            (moyalPow ħ H (j + k)).freq ζ
        rw [e1]
        change (((j.factorial : ℂ)⁻¹) * s ^ j) *
            ((((k.factorial : ℂ)⁻¹) * r ^ k) *
              (moyalMul ħ (moyalPow ħ H j) (moyalPow ħ H k)).freq ζ) = _
        rw [e2]; ring
    refine equivAE_trans hinner ?_
    refine ⟨by simp [sumSymbol, Finset.sum_product],
      Eventually.of_forall fun ξ => by simp [sumSymbol, Finset.sum_product]⟩
  -- Split range N ×ˢ range N into S_lt (p.1 + p.2 < N) and S_ge (N ≤ p.1 + p.2)
  let S_lt := (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 < N)
  let S_ge := (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => ¬ p.1 + p.2 < N)
  have hlt_eq : EquivAE (sumSymbol S_lt term) (partialExp ħ (smulSymbol (s + r) H) N) := by
    rw [partialExp_eq_sumSymbol]
    have hcoeff : ∀ m : ℕ,
        ∑ j ∈ Finset.range (m + 1),
          ((j.factorial : ℂ)⁻¹ * ((m - j).factorial : ℂ)⁻¹) * s ^ j * r ^ (m - j) =
          ((m.factorial : ℂ)⁻¹) * (s + r) ^ m := by
      intro m
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hchoose : (m.choose j : ℂ) * (j.factorial : ℂ) * ((m - j).factorial : ℂ) =
          (m.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
      have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hmj_ne : ((m - j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
      have hinv : ((j.factorial : ℂ)⁻¹ * ((m - j).factorial : ℂ)⁻¹) =
          ((m.factorial : ℂ)⁻¹) * (m.choose j : ℂ) := by
        field_simp [hfac_ne, hj_ne, hmj_ne]
        linear_combination -hchoose
      rw [hinv]; ring
    have hSlt_fib : ∀ (g : ℕ × ℕ → ℂ),
        ∑ p ∈ S_lt, g p = ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), g (j, m - j) := by
      intro g
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun p : ℕ × ℕ => p.1 + p.2) (t := Finset.range N)
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmN : m < N := Finset.mem_range.mp hm
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (by omega)
      · intro j hj
        have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        refine ⟨(j, m - j), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        have hp2 : m - p.1 = p.2 := by omega
        exact congrArg g (Prod.ext rfl hp2.symm)
    have hpow_sr : ∀ m ∈ Finset.range N,
        EquivAE (smulSymbol ((m.factorial : ℂ)⁻¹) (moyalPow ħ (smulSymbol (s + r) H) m))
          (smulSymbol (((m.factorial : ℂ)⁻¹) * (s + r) ^ m) (moyalPow ħ H m)) := by
      intro m _
      have hm := moyalPow_smul_ae ħ (s + r) H m
      refine ⟨?_, ?_⟩
      · change ((m.factorial : ℂ)⁻¹) * (moyalPow ħ (smulSymbol (s + r) H) m).const =
          (((m.factorial : ℂ)⁻¹) * (s + r) ^ m) * (moyalPow ħ H m).const
        rw [hm.1]
        change ((m.factorial : ℂ)⁻¹) * ((s + r) ^ m * (moyalPow ħ H m).const) = _
        ring
      · filter_upwards [hm.2] with ξ hξ
        change ((m.factorial : ℂ)⁻¹) * (moyalPow ħ (smulSymbol (s + r) H) m).freq ξ =
          (((m.factorial : ℂ)⁻¹) * (s + r) ^ m) * (moyalPow ħ H m).freq ξ
        rw [hξ]
        change ((m.factorial : ℂ)⁻¹) * ((s + r) ^ m * (moyalPow ħ H m).freq ξ) = _
        ring
    refine equivAE_trans ?_ (equivAE_symm (sumSymbol_congr_ae _ hpow_sr))
    refine ⟨?_, ?_⟩
    · change ∑ p ∈ S_lt, (term p).const =
        ∑ m ∈ Finset.range N, (((m.factorial : ℂ)⁻¹) * (s + r) ^ m) * (moyalPow ħ H m).const
      rw [hSlt_fib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : ∑ j ∈ Finset.range (m + 1), (term (j, m - j)).const =
          (∑ j ∈ Finset.range (m + 1),
            ((j.factorial : ℂ)⁻¹ * ((m - j).factorial : ℂ)⁻¹) * s ^ j * r ^ (m - j)) *
            (moyalPow ħ H m).const := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j + (m - j) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        simp [term, smulSymbol, hjm]
      rw [this, hcoeff m]
    · refine Eventually.of_forall fun ξ => ?_
      change ∑ p ∈ S_lt, (term p).freq ξ =
        ∑ m ∈ Finset.range N, (((m.factorial : ℂ)⁻¹) * (s + r) ^ m) * (moyalPow ħ H m).freq ξ
      rw [hSlt_fib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : ∑ j ∈ Finset.range (m + 1), (term (j, m - j)).freq ξ =
          (∑ j ∈ Finset.range (m + 1),
            ((j.factorial : ℂ)⁻¹ * ((m - j).factorial : ℂ)⁻¹) * s ^ j * r ^ (m - j)) *
            (moyalPow ħ H m).freq ξ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j + (m - j) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        simp [term, smulSymbol, hjm]
      rw [this, hcoeff m]
  -- Now subSymbol (prod) (partialExp (s+r) N) =ᵐ sumSymbol S_ge term
  have hsub_eq : EquivAE
      (subSymbol
        (moyalMul ħ (partialExp ħ (smulSymbol s H) N) (partialExp ħ (smulSymbol r H) N))
        (partialExp ħ (smulSymbol (s + r) H) N))
      (sumSymbol S_ge term) := by
    have hsplit : EquivAE (sumSymbol (Finset.range N ×ˢ Finset.range N) term)
        (addSymbol (sumSymbol S_lt term) (sumSymbol S_ge term)) := by
      refine ⟨?_, Eventually.of_forall fun ξ => ?_⟩
      · change ∑ p ∈ Finset.range N ×ˢ Finset.range N, (term p).const =
          (∑ p ∈ S_lt, (term p).const) + ∑ p ∈ S_ge, (term p).const
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      · change ∑ p ∈ Finset.range N ×ˢ Finset.range N, (term p).freq ξ =
          (∑ p ∈ S_lt, (term p).freq ξ) + ∑ p ∈ S_ge, (term p).freq ξ
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hprod2 := equivAE_trans hprod_eq hsplit
    refine ⟨?_, ?_⟩
    · change (moyalMul ħ (partialExp ħ (smulSymbol s H) N)
            (partialExp ħ (smulSymbol r H) N)).const -
          (partialExp ħ (smulSymbol (s + r) H) N).const = (sumSymbol S_ge term).const
      rw [hprod2.1, ← hlt_eq.1]
      change ((sumSymbol S_lt term).const + (sumSymbol S_ge term).const) -
        (sumSymbol S_lt term).const = _
      ring
    · filter_upwards [hprod2.2, hlt_eq.2] with ξ e1 e2
      change (moyalMul ħ (partialExp ħ (smulSymbol s H) N)
            (partialExp ħ (smulSymbol r H) N)).freq ξ -
          (partialExp ħ (smulSymbol (s + r) H) N).freq ξ = (sumSymbol S_ge term).freq ξ
      rw [e1, ← e2]
      change ((sumSymbol S_lt term).freq ξ + (sumSymbol S_ge term).freq ξ) -
        (sumSymbol S_lt term).freq ξ = _
      ring
  rw [wienerNorm_congr hsub_eq]
  -- Bound wienerNorm (sumSymbol S_ge term) by two rectangle tails
  let a : ℕ → ℝ := fun j => ((j.factorial : ℝ)⁻¹) * (‖s‖ * M) ^ j
  let b : ℕ → ℝ := fun k => ((k.factorial : ℝ)⁻¹) * (‖r‖ * M) ^ k
  have ha_nn : ∀ j, 0 ≤ a j := fun j =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (norm_nonneg _) (wienerNorm_nonneg _)) j)
  have hb_nn : ∀ k, 0 ≤ b k := fun k =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (norm_nonneg _) (wienerNorm_nonneg _)) k)
  have hterm_le : ∀ p : ℕ × ℕ, wienerNorm (term p) ≤ a p.1 * b p.2 := by
    intro p
    rw [wienerNorm_smul]
    calc
      ‖((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * s ^ p.1 * r ^ p.2‖ *
          wienerNorm (moyalPow ħ H (p.1 + p.2))
        ≤ ‖((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * s ^ p.1 * r ^ p.2‖ *
            M ^ (p.1 + p.2) :=
          mul_le_mul_of_nonneg_left (wienerNorm_moyalPow_le ħ hH (p.1 + p.2)) (norm_nonneg _)
      _ = a p.1 * b p.2 := by
          simp only [a, b, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, pow_add, mul_pow]
          ring
  have hSge_sub : S_ge ⊆
      (Finset.Ico K N ×ˢ Finset.range N) ∪ (Finset.range N ×ˢ Finset.Ico K N) := by
    intro p hp
    simp only [S_ge, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_lt] at hp
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    by_cases h1 : K ≤ p.1
    · left; exact ⟨⟨h1, hp.1.1⟩, hp.1.2⟩
    · right; exact ⟨hp.1.1, ⟨by omega, hp.1.2⟩⟩
  have hsum_Ico_a : ∑ j ∈ Finset.Ico K N, a j ≤ ∑' m : ℕ, a (m + K) := by
    have hsum_a := summable_exp_series_real (‖s‖ * M)
    have hshift := hsum_a.comp_injective (add_left_injective K)
    have hIco : ∑ j ∈ Finset.Ico K N, a j = ∑ m ∈ Finset.range K, a (m + K) := by
      have hN : N = K + K := by omega
      rw [hN, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [add_comm]
    rw [hIco]
    exact hshift.sum_le_tsum (Finset.range K) (fun m _ => ha_nn (m + K))
  have hsum_Ico_b : ∑ k ∈ Finset.Ico K N, b k ≤ ∑' m : ℕ, b (m + K) := by
    have hsum_b := summable_exp_series_real (‖r‖ * M)
    have hshift := hsum_b.comp_injective (add_left_injective K)
    have hIco : ∑ k ∈ Finset.Ico K N, b k = ∑ m ∈ Finset.range K, b (m + K) := by
      have hN : N = K + K := by omega
      rw [hN, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [add_comm]
    rw [hIco]
    exact hshift.sum_le_tsum (Finset.range K) (fun m _ => hb_nn (m + K))
  have hsum_range_a : ∑ j ∈ Finset.range N, a j ≤ Real.exp (‖s‖ * M) := by
    rw [← tsum_exp_series_real (‖s‖ * M)]
    exact (summable_exp_series_real (‖s‖ * M)).sum_le_tsum _ (fun j _ => ha_nn j)
  have hsum_range_b : ∑ k ∈ Finset.range N, b k ≤ Real.exp (‖r‖ * M) := by
    rw [← tsum_exp_series_real (‖r‖ * M)]
    exact (summable_exp_series_real (‖r‖ * M)).sum_le_tsum _ (fun k _ => hb_nn k)
  calc
    wienerNorm (sumSymbol S_ge term)
      ≤ ∑ p ∈ S_ge, wienerNorm (term p) := wienerNorm_sumSymbol_le S_ge term (fun p _ => hterm_w p)
    _ ≤ ∑ p ∈ S_ge, a p.1 * b p.2 := Finset.sum_le_sum fun p _ => hterm_le p
    _ ≤ ∑ p ∈ (Finset.Ico K N ×ˢ Finset.range N) ∪ (Finset.range N ×ˢ Finset.Ico K N),
          a p.1 * b p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSge_sub fun p _ _ => mul_nonneg (ha_nn _) (hb_nn _)
    _ ≤ (∑ p ∈ Finset.Ico K N ×ˢ Finset.range N, a p.1 * b p.2) +
          (∑ p ∈ Finset.range N ×ˢ Finset.Ico K N, a p.1 * b p.2) := by
        have hnn : 0 ≤ ∑ p ∈ (Finset.Ico K N ×ˢ Finset.range N) ∩
            (Finset.range N ×ˢ Finset.Ico K N), a p.1 * b p.2 :=
          Finset.sum_nonneg fun p _ => mul_nonneg (ha_nn p.1) (hb_nn p.2)
        have hui := Finset.sum_union_inter (s₁ := Finset.Ico K N ×ˢ Finset.range N)
          (s₂ := Finset.range N ×ˢ Finset.Ico K N) (f := fun p : ℕ × ℕ => a p.1 * b p.2)
        linarith
    _ = (∑ j ∈ Finset.Ico K N, a j) * (∑ k ∈ Finset.range N, b k) +
          (∑ j ∈ Finset.range N, a j) * (∑ k ∈ Finset.Ico K N, b k) := by
        rw [Finset.sum_product, Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (∑' m : ℕ, a (m + K)) * Real.exp (‖r‖ * M) +
          Real.exp (‖s‖ * M) * (∑' m : ℕ, b (m + K)) :=
        add_le_add
          (mul_le_mul hsum_Ico_a hsum_range_b (Finset.sum_nonneg fun k _ => hb_nn k)
            (tsum_nonneg fun m => ha_nn _))
          (mul_le_mul hsum_range_a hsum_Ico_b (Finset.sum_nonneg fun k _ => hb_nn k)
            (Real.exp_nonneg _))

private lemma tendsto_exp_tail_zero (x : ℝ) :
    Tendsto (fun K : ℕ => ∑' m : ℕ, (((m + K).factorial : ℝ)⁻¹) * x ^ (m + K)) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * x ^ k)

private lemma moyalMul_moyalExp_smul_ae {d : ℕ} (ħ : ℝ) {H : WienerSymbol d} (hH : IsWiener H)
    (s r : ℂ) :
    EquivAE
      (moyalMul ħ (moyalExp ħ (smulSymbol s H)) (moyalExp ħ (smulSymbol r H)))
      (moyalExp ħ (smulSymbol (s + r) H)) := by
  have hsH := isWiener_smul s hH
  have hrH := isWiener_smul r hH
  have hsrH := isWiener_smul (s + r) hH
  have hEs := isWiener_moyalExp ħ hsH
  have hEr := isWiener_moyalExp ħ hrH
  have hEsr := isWiener_moyalExp ħ hsrH
  refine equivAE_of_wienerNorm_sub_eq_zero (isWiener_moyalMul ħ hEs hEr) hEsr ?_
  set D := wienerNorm (subSymbol
    (moyalMul ħ (moyalExp ħ (smulSymbol s H)) (moyalExp ħ (smulSymbol r H)))
    (moyalExp ħ (smulSymbol (s + r) H)))
  have hD_nn : 0 ≤ D := wienerNorm_nonneg _
  set M := wienerNorm H
  let B : ℕ → ℝ := fun K =>
    (∑' m : ℕ, (((m + 2 * K).factorial : ℝ)⁻¹) * (‖s‖ * M) ^ (m + 2 * K)) *
      Real.exp (‖r‖ * M) +
    Real.exp (‖s‖ * M) *
      (∑' m : ℕ, (((m + 2 * K).factorial : ℝ)⁻¹) * (‖r‖ * M) ^ (m + 2 * K)) +
    ((∑' m : ℕ, (((m + K).factorial : ℝ)⁻¹) * (‖s‖ * M) ^ (m + K)) * Real.exp (‖r‖ * M) +
      Real.exp (‖s‖ * M) * (∑' m : ℕ, (((m + K).factorial : ℝ)⁻¹) * (‖r‖ * M) ^ (m + K))) +
    ∑' m : ℕ, (((m + 2 * K).factorial : ℝ)⁻¹) * (‖s + r‖ * M) ^ (m + 2 * K)
  have hD_le : ∀ K : ℕ, D ≤ B K := by
    intro K
    set N := 2 * K
    set Ps := partialExp ħ (smulSymbol s H) N
    set Pr := partialExp ħ (smulSymbol r H) N
    set Psr := partialExp ħ (smulSymbol (s + r) H) N
    have hPs := isWiener_partialExp ħ hsH N
    have hPr := isWiener_partialExp ħ hrH N
    have hPsr := isWiener_partialExp ħ hsrH N
    have hPs_norm : wienerNorm Ps ≤ Real.exp (‖s‖ * M) := by
      dsimp only [Ps]
      rw [partialExp_eq_sumSymbol]
      calc
        wienerNorm (sumSymbol (Finset.range N) fun k =>
            smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ (smulSymbol s H) k))
          ≤ ∑ k ∈ Finset.range N,
              wienerNorm (smulSymbol ((k.factorial : ℂ)⁻¹) (moyalPow ħ (smulSymbol s H) k)) :=
            wienerNorm_sumSymbol_le _ _ fun k _ => isWiener_smul _ (isWiener_moyalPow ħ hsH k)
        _ ≤ ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) * (‖s‖ * M) ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [wienerNorm_smul, norm_inv, Complex.norm_natCast]
            have := wienerNorm_moyalPow_le ħ hsH k
            rw [wienerNorm_smul] at this
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ Real.exp (‖s‖ * M) := by
            rw [← tsum_exp_series_real (‖s‖ * M)]
            exact (summable_exp_series_real (‖s‖ * M)).sum_le_tsum _ fun k _ =>
              mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                (pow_nonneg (mul_nonneg (norm_nonneg _) (wienerNorm_nonneg _)) k)
    have hstep1 : wienerNorm (subSymbol
        (moyalMul ħ (moyalExp ħ (smulSymbol s H)) (moyalExp ħ (smulSymbol r H)))
        (moyalMul ħ Ps Pr)) ≤
        (∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * (‖s‖ * M) ^ (m + N)) * Real.exp (‖r‖ * M) +
        Real.exp (‖s‖ * M) * (∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * (‖r‖ * M) ^ (m + N)) := by
      have htri := wienerNorm_sub_triangle
        (isWiener_moyalMul ħ hEs hEr)
        (isWiener_moyalMul ħ hPs hEr)
        (isWiener_moyalMul ħ hPs hPr)
      have hL : wienerNorm (subSymbol
          (moyalMul ħ (moyalExp ħ (smulSymbol s H)) (moyalExp ħ (smulSymbol r H)))
          (moyalMul ħ Ps (moyalExp ħ (smulSymbol r H)))) ≤
          (∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * (‖s‖ * M) ^ (m + N)) * Real.exp (‖r‖ * M) := by
        rw [wienerNorm_congr (equivAE_symm (moyalMul_sub_left_ae ħ hEs hPs hEr))]
        have hsub := wienerNorm_moyalExp_sub_partialExp_le ħ hsH N
        rw [wienerNorm_smul] at hsub
        have hEr_norm := wienerNorm_moyalExp_le ħ hrH
        rw [wienerNorm_smul] at hEr_norm
        exact (wienerNorm_moyalMul_le ħ (isWiener_sub hEs hPs) hEr).trans
          (mul_le_mul hsub hEr_norm (wienerNorm_nonneg _)
            (tsum_nonneg fun m => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (pow_nonneg (mul_nonneg (norm_nonneg _) (wienerNorm_nonneg _)) _)))
      have hR : wienerNorm (subSymbol
          (moyalMul ħ Ps (moyalExp ħ (smulSymbol r H)))
          (moyalMul ħ Ps Pr)) ≤
          Real.exp (‖s‖ * M) * (∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * (‖r‖ * M) ^ (m + N)) := by
        rw [wienerNorm_congr (equivAE_symm (moyalMul_sub_right_ae ħ hPs hEr hPr))]
        have hsub := wienerNorm_moyalExp_sub_partialExp_le ħ hrH N
        rw [wienerNorm_smul] at hsub
        exact (wienerNorm_moyalMul_le ħ hPs (isWiener_sub hEr hPr)).trans
          (mul_le_mul hPs_norm hsub (wienerNorm_nonneg _) (Real.exp_nonneg _))
      linarith
    have hstep2 := partialExp_mul_sub_le ħ hH s r K
    have hstep3 : wienerNorm (subSymbol Psr (moyalExp ħ (smulSymbol (s + r) H))) ≤
        ∑' m : ℕ, (((m + N).factorial : ℝ)⁻¹) * (‖s + r‖ * M) ^ (m + N) := by
      have hsym : EquivAE (subSymbol Psr (moyalExp ħ (smulSymbol (s + r) H)))
          (smulSymbol (-1) (subSymbol (moyalExp ħ (smulSymbol (s + r) H)) Psr)) :=
        ⟨by simp [subSymbol, smulSymbol],
          Eventually.of_forall fun _ => by simp [subSymbol, smulSymbol]⟩
      rw [wienerNorm_congr hsym, wienerNorm_smul, norm_neg, norm_one, one_mul]
      have h := wienerNorm_moyalExp_sub_partialExp_le ħ hsrH N
      rwa [wienerNorm_smul] at h
    have htri1 := wienerNorm_sub_triangle (isWiener_moyalMul ħ hEs hEr)
      (isWiener_moyalMul ħ hPs hPr) hEsr
    have htri2 := wienerNorm_sub_triangle (isWiener_moyalMul ħ hPs hPr) hPsr hEsr
    change D ≤ _
    linarith
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have h2 : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun K hK => by omega⟩
    have ht_s2 := (tendsto_exp_tail_zero (‖s‖ * M)).comp h2
    have ht_r2 := (tendsto_exp_tail_zero (‖r‖ * M)).comp h2
    have ht_s1 := tendsto_exp_tail_zero (‖s‖ * M)
    have ht_r1 := tendsto_exp_tail_zero (‖r‖ * M)
    have ht_sr2 := (tendsto_exp_tail_zero (‖s + r‖ * M)).comp h2
    have h0 : (((0 : ℝ) * Real.exp (‖r‖ * M) + Real.exp (‖s‖ * M) * 0) +
        (0 * Real.exp (‖r‖ * M) + Real.exp (‖s‖ * M) * 0)) + 0 = 0 := by ring
    rw [← h0]
    exact (((ht_s2.mul_const _).add (ht_r2.const_mul _)).add
      ((ht_s1.mul_const _).add (ht_r1.const_mul _))).add ht_sr2
  have hD_le_zero : D ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hB_tendsto hD_le
  linarith

private lemma moyalPow_moyalExp_smul_ae {d : ℕ} (ħ : ℝ) {H : WienerSymbol d} (hH : IsWiener H)
    (s : ℂ) (n : ℕ) :
    EquivAE
      (moyalPow ħ (moyalExp ħ (smulSymbol s H)) n)
      (moyalExp ħ (smulSymbol ((n : ℂ) * s) H)) := by
  induction n with
  | zero =>
    change EquivAE (oneSymbol d) (moyalExp ħ (smulSymbol ((0 : ℕ) * s) H))
    simpa using equivAE_symm (moyalExp_zero_smul_ae ħ H)
  | succ n ih =>
    change EquivAE
      (moyalMul ħ (moyalPow ħ (moyalExp ħ (smulSymbol s H)) n) (moyalExp ħ (smulSymbol s H)))
      (moyalExp ħ (smulSymbol (((n + 1 : ℕ) : ℂ) * s) H))
    refine equivAE_trans (moyalMul_congr_ae ħ ih (equivAE_refl _)) ?_
    have hm := moyalMul_moyalExp_smul_ae ħ hH ((n : ℂ) * s) s
    have hadd : (n : ℂ) * s + s = ((n + 1 : ℕ) : ℂ) * s := by push_cast; ring
    rwa [hadd] at hm

end MoyalExponential

section MainTheorem

private lemma main_part1 {d : ℕ} {H : WienerSymbol d} (hH : IsWiener H)
    (t : ℝ) (n : ℕ) (_hn : 1 ≤ n) :
    IsWiener (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) ∧
    ∀ z : PhaseSpace d,
      eval (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) z =
        Complex.exp (-Complex.I * (t : ℂ) * eval H z / (n : ℂ)) := by
  have hcH := isWiener_smul (-Complex.I * (t : ℂ) / (n : ℂ)) hH
  refine ⟨isWiener_moyalExp 0 hcH, fun z => ?_⟩
  rw [eval_moyalExp_zero hcH z, eval_smul]
  congr 1
  ring

private lemma main_part2 {d : ℕ} (ħ : ℝ) {H : WienerSymbol d} (hH : IsWiener H) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ z : PhaseSpace d,
      ‖moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H) z -
        eval (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) z‖ ≤
          C / (n : ℝ) ^ 2 := by
  set M := wienerNorm H
  refine ⟨(|t| * M) ^ 2 * Real.exp (|t| * M), by positivity, fun n hn z => ?_⟩
  set c : ℂ := -Complex.I * (t : ℂ) / (n : ℂ)
  have hcH := isWiener_smul c hH
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_c : ‖c‖ = |t| / (n : ℝ) := by
    simp [c, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hwn_c : wienerNorm (smulSymbol c H) = |t| * M / (n : ℝ) := by
    rw [wienerNorm_smul, hnorm_c]; ring
  rw [← eval_moyalExp ħ hcH z,
    ← eval_sub (isWiener_moyalExp ħ hcH) (isWiener_moyalExp 0 hcH) z]
  calc
    ‖eval (subSymbol (moyalExp ħ (smulSymbol c H)) (moyalExp 0 (smulSymbol c H))) z‖
      ≤ wienerNorm (subSymbol (moyalExp ħ (smulSymbol c H)) (moyalExp 0 (smulSymbol c H))) :=
        norm_eval_le (isWiener_sub (isWiener_moyalExp ħ hcH) (isWiener_moyalExp 0 hcH)) z
    _ ≤ (wienerNorm (smulSymbol c H)) ^ 2 * Real.exp (wienerNorm (smulSymbol c H)) :=
        wienerNorm_moyalExp_sub_pointwiseExp_le ħ hcH
    _ = (|t| * M / (n : ℝ)) ^ 2 * Real.exp (|t| * M / (n : ℝ)) := by rw [hwn_c]
    _ ≤ (|t| * M / (n : ℝ)) ^ 2 * Real.exp (|t| * M) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        exact div_le_self (mul_nonneg (abs_nonneg t) (wienerNorm_nonneg H))
          (by exact_mod_cast hn)
    _ = (|t| * M) ^ 2 * Real.exp (|t| * M) / (n : ℝ) ^ 2 := by rw [div_pow]; ring

private lemma main_part3 {d : ℕ} (ħ : ℝ) {H : WienerSymbol d} (hH : IsWiener H)
    (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : PhaseSpace d,
      ‖eval (moyalPow ħ
          (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) n) z -
        moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ)) H) z‖ < ε := by
  set M := wienerNorm H
  set C := (|t| * M) ^ 2 * Real.exp (|t| * M)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨max 1 (Nat.floor (C / ε) + 1), fun n hn z => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c : ℂ := -Complex.I * (t : ℂ) / (n : ℂ)
  have hcH := isWiener_smul c hH
  have hnorm_c : ‖c‖ = |t| / (n : ℝ) := by
    simp [c, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hwn_c : wienerNorm (smulSymbol c H) = |t| * M / (n : ℝ) := by
    rw [wienerNorm_smul, hnorm_c]; ring
  set a := moyalExp 0 (smulSymbol c H)
  set b := moyalExp ħ (smulSymbol c H)
  set R := Real.exp (|t| * M / (n : ℝ))
  have ha := isWiener_moyalExp 0 hcH
  have hb := isWiener_moyalExp ħ hcH
  have haR : wienerNorm a ≤ R := by
    have := wienerNorm_moyalExp_le 0 hcH; rwa [hwn_c] at this
  have hbR : wienerNorm b ≤ R := by
    have := wienerNorm_moyalExp_le ħ hcH; rwa [hwn_c] at this
  have hpow_b : EquivAE (moyalPow ħ b n) (moyalExp ħ (smulSymbol (-Complex.I * (t : ℂ)) H)) := by
    have h := moyalPow_moyalExp_smul_ae ħ hH c n
    have hnc : (n : ℂ) * c = -Complex.I * (t : ℂ) := by
      dsimp only [c]
      field_simp [hn_ne]
    rwa [hnc] at h
  have hdiff_ab : wienerNorm (subSymbol a b) ≤ (|t| * M / (n : ℝ)) ^ 2 * R := by
    have hsym : EquivAE (subSymbol a b) (smulSymbol (-1) (subSymbol b a)) :=
      ⟨by simp [subSymbol, smulSymbol],
        Eventually.of_forall fun _ => by simp [subSymbol, smulSymbol]⟩
    rw [wienerNorm_congr hsym, wienerNorm_smul, norm_neg, norm_one, one_mul]
    have := wienerNorm_moyalExp_sub_pointwiseExp_le ħ hcH
    rwa [hwn_c] at this
  have hbound : ‖eval (moyalPow ħ a n) z -
      moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ)) H) z‖ ≤ C / (n : ℝ) := by
    rw [← eval_moyalExp ħ (isWiener_smul _ hH) z, ← eval_congr hpow_b z,
      ← eval_sub (isWiener_moyalPow ħ ha n) (isWiener_moyalPow ħ hb n) z]
    calc
      ‖eval (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) z‖
        ≤ wienerNorm (subSymbol (moyalPow ħ a n) (moyalPow ħ b n)) :=
          norm_eval_le (isWiener_sub (isWiener_moyalPow ħ ha n) (isWiener_moyalPow ħ hb n)) z
      _ ≤ (n : ℝ) * R ^ (n - 1) * wienerNorm (subSymbol a b) :=
          wienerNorm_moyalPow_sub_le ħ ha hb R haR hbR (Real.exp_nonneg _) n
      _ ≤ (n : ℝ) * R ^ (n - 1) * ((|t| * M / (n : ℝ)) ^ 2 * R) :=
          mul_le_mul_of_nonneg_left hdiff_ab
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_nonneg _) _))
      _ = (n : ℝ) * (R ^ (n - 1) * R) * ((|t| * M / (n : ℝ)) ^ 2) := by ring
      _ = (n : ℝ) * R ^ n * ((|t| * M / (n : ℝ)) ^ 2) := by
          rw [← pow_succ, Nat.sub_add_cancel hn1]
      _ = (n : ℝ) * Real.exp (|t| * M) * ((|t| * M / (n : ℝ)) ^ 2) := by
          have hRn : R ^ n = Real.exp (|t| * M) := by
            dsimp only [R]
            rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']
          rw [hRn]
      _ = C / (n : ℝ) := by
          dsimp only [C]
          field_simp [hn_pos.ne']
  have hn_gt : C / ε < (n : ℝ) := by
    have hfl : C / ε < ((Nat.floor (C / ε) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (C / ε)
    have hle : ((Nat.floor (C / ε) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right 1 _) hn
    linarith
  have hlt : C / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hε).mp hn_gt
    linarith
  exact lt_of_le_of_lt hbound hlt

private lemma main_part4 {d : ℕ} (ħ : ℝ) {H : WienerSymbol d} (hH : IsWiener H)
    (z : PhaseSpace d) :
    moyalExpSeries ħ (smulSymbol (-Complex.I * ((0 : ℝ) : ℂ)) H) z = 1 ∧
    ∀ t : ℝ,
      HasDerivAt
        (fun s : ℝ => moyalExpSeries ħ (smulSymbol (-Complex.I * (s : ℂ)) H) z)
        (eval (moyalMul ħ (smulSymbol (-Complex.I) H)
          (moyalExp ħ (smulSymbol (-Complex.I * (t : ℂ)) H))) z) t := by
  refine ⟨?_, ?_⟩
  · have h0 : -Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
    rw [h0, ← eval_moyalExp ħ (isWiener_smul 0 hH) z,
      eval_congr (moyalExp_zero_smul_ae ħ H) z, eval_one]
  · intro t
    set M := wienerNorm H
    set Et := moyalExp ħ (smulSymbol (-Complex.I * (t : ℂ)) H)
    set Dt := moyalMul ħ (smulSymbol (-Complex.I) H) Et
    have hEt := isWiener_moyalExp ħ (isWiener_smul (-Complex.I * (t : ℂ)) hH)
    have hDt := isWiener_moyalMul ħ (isWiener_smul (-Complex.I) hH) hEt
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ h : ℝ, h ≠ 0 →
        ‖h⁻¹ • (moyalExpSeries ħ (smulSymbol (-Complex.I * ((t + h : ℝ) : ℂ)) H) z -
            moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ)) H) z) - eval Dt z‖ ≤
          (1 / 2 : ℝ) * |h| * M ^ 2 * Real.exp (|h| * M) * Real.exp (|t| * M) := by
      intro h hh
      set Eh := moyalExp ħ (smulSymbol (-Complex.I * (h : ℂ)) H)
      set Ph := partialExp ħ (smulSymbol (-Complex.I * (h : ℂ)) H) 2
      have hEh := isWiener_moyalExp ħ (isWiener_smul (-Complex.I * (h : ℂ)) hH)
      have hPh := isWiener_partialExp ħ (isWiener_smul (-Complex.I * (h : ℂ)) hH) 2
      have hsum_exp : EquivAE (moyalExp ħ (smulSymbol (-Complex.I * ((t + h : ℝ) : ℂ)) H))
          (moyalMul ħ Eh Et) := by
        have hm := equivAE_symm (moyalMul_moyalExp_smul_ae ħ hH
          (-Complex.I * (h : ℂ)) (-Complex.I * (t : ℂ)))
        have hadd : -Complex.I * (h : ℂ) + -Complex.I * (t : ℂ) =
            -Complex.I * ((t + h : ℝ) : ℂ) := by push_cast; ring
        rwa [hadd] at hm
      have hPh_mul : EquivAE (moyalMul ħ Ph Et)
          (addSymbol Et (smulSymbol (h : ℂ) Dt)) := by
        have hp2 := partialExp_two_ae ħ (smulSymbol (-Complex.I * (h : ℂ)) H)
        refine equivAE_trans (moyalMul_congr_ae ħ hp2 (equivAE_refl Et)) ?_
        refine equivAE_trans (moyalMul_add_left_ae ħ (isWiener_one d)
          (isWiener_smul (-Complex.I * (h : ℂ)) hH) hEt) ?_
        have h1 := moyalMul_one_left_ae ħ Et
        have hsm : smulSymbol (-Complex.I * (h : ℂ)) H =
            smulSymbol (h : ℂ) (smulSymbol (-Complex.I) H) := by
          cases H with | mk c u =>
            simp only [smulSymbol, WienerSymbol.mk.injEq]
            exact ⟨by ring, funext fun ξ => by ring⟩
        have h2 : EquivAE (moyalMul ħ (smulSymbol (-Complex.I * (h : ℂ)) H) Et)
            (smulSymbol (h : ℂ) Dt) := by
          rw [hsm]
          exact moyalMul_smul_left_ae ħ (h : ℂ) (smulSymbol (-Complex.I) H) Et
        refine ⟨?_, ?_⟩
        · change (moyalMul ħ (oneSymbol d) Et).const +
              (moyalMul ħ (smulSymbol (-Complex.I * (h : ℂ)) H) Et).const =
            Et.const + (smulSymbol (h : ℂ) Dt).const
          rw [h1.1, h2.1]
        · filter_upwards [h1.2, h2.2] with ζ e1 e2
          change (moyalMul ħ (oneSymbol d) Et).freq ζ +
              (moyalMul ħ (smulSymbol (-Complex.I * (h : ℂ)) H) Et).freq ζ =
            Et.freq ζ + (smulSymbol (h : ℂ) Dt).freq ζ
          rw [e1, e2]
      have hdiff_eval :
          moyalExpSeries ħ (smulSymbol (-Complex.I * ((t + h : ℝ) : ℂ)) H) z -
            moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ)) H) z -
            (h : ℂ) * eval Dt z =
          eval (moyalMul ħ (subSymbol Eh Ph) Et) z := by
        rw [← eval_moyalExp ħ (isWiener_smul _ hH) z, ← eval_moyalExp ħ (isWiener_smul _ hH) z,
          eval_congr hsum_exp z]
        have hsub := moyalMul_sub_left_ae ħ hEh hPh hEt
        rw [eval_congr hsub z, eval_sub (isWiener_moyalMul ħ hEh hEt)
          (isWiener_moyalMul ħ hPh hEt) z, eval_congr hPh_mul z,
          eval_add hEt (isWiener_smul (h : ℂ) hDt) z, eval_smul]
        ring
      have hslope : h⁻¹ • (moyalExpSeries ħ (smulSymbol (-Complex.I * ((t + h : ℝ) : ℂ)) H) z -
            moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ)) H) z) - eval Dt z =
          ((h : ℂ)⁻¹) * eval (moyalMul ħ (subSymbol Eh Ph) Et) z := by
        rw [Complex.real_smul, ← hdiff_eval]
        have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
        push_cast
        field_simp [hhC]
      rw [hslope, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hnorm_Eh : wienerNorm (subSymbol Eh Ph) ≤
          (1 / 2 : ℝ) * (|h| * M) ^ 2 * Real.exp (|h| * M) := by
        have h1 := wienerNorm_moyalExp_sub_partialExp_le ħ
          (isWiener_smul (-Complex.I * (h : ℂ)) hH) 2
        have hwn : wienerNorm (smulSymbol (-Complex.I * (h : ℂ)) H) = |h| * M := by
          rw [wienerNorm_smul]; simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, M]
        rw [hwn] at h1
        exact h1.trans (tsum_exp_tail_two_le (|h| * M)
          (mul_nonneg (abs_nonneg _) (wienerNorm_nonneg _)))
      have hnorm_Et : wienerNorm Et ≤ Real.exp (|t| * M) := by
        have h1 := wienerNorm_moyalExp_le ħ (isWiener_smul (-Complex.I * (t : ℂ)) hH)
        have hwn : wienerNorm (smulSymbol (-Complex.I * (t : ℂ)) H) = |t| * M := by
          rw [wienerNorm_smul]; simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, M]
        rwa [hwn] at h1
      have hprod_le : ‖eval (moyalMul ħ (subSymbol Eh Ph) Et) z‖ ≤
          ((1 / 2 : ℝ) * (|h| * M) ^ 2 * Real.exp (|h| * M)) * Real.exp (|t| * M) := by
        exact (norm_eval_le (isWiener_moyalMul ħ (isWiener_sub hEh hPh) hEt) z).trans
          ((wienerNorm_moyalMul_le ħ (isWiener_sub hEh hPh) hEt).trans
            (mul_le_mul hnorm_Eh hnorm_Et (wienerNorm_nonneg _) (by positivity)))
      have habs_pos : 0 < |h| := abs_pos.mpr hh
      calc
        |h|⁻¹ * ‖eval (moyalMul ħ (subSymbol Eh Ph) Et) z‖
          ≤ |h|⁻¹ * (((1 / 2 : ℝ) * (|h| * M) ^ 2 * Real.exp (|h| * M)) * Real.exp (|t| * M)) :=
            mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr (abs_nonneg _))
        _ = (1 / 2 : ℝ) * |h| * M ^ 2 * Real.exp (|h| * M) * Real.exp (|t| * M) := by
            field_simp [habs_pos.ne']
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm'
      (a := fun h : ℝ => (1 / 2 : ℝ) * |h| * M ^ 2 * Real.exp (|h| * M) * Real.exp (|t| * M))
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := by simpa using hh
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound h hh'
    · have hcont : Continuous (fun h : ℝ =>
          (1 / 2 : ℝ) * |h| * M ^ 2 * Real.exp (|h| * M) * Real.exp (|t| * M)) := by fun_prop
      have h0 := hcont.continuousAt (x := 0)
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds

lemma main_proof :
    ∀ (d : ℕ) (ħ : ℝ) (H : WienerSymbol d), IsWiener H →
      (∀ (t : ℝ) (n : ℕ), 1 ≤ n →
        IsWiener (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) ∧
        ∀ z : PhaseSpace d,
          eval (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) z =
            Complex.exp (-Complex.I * (t : ℂ) * eval H z / (n : ℂ))) ∧
      (∀ (t : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ z : PhaseSpace d,
        ‖moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H) z -
          eval (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) z‖ ≤
            C / (n : ℝ) ^ 2) ∧
      (∀ (t : ℝ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : PhaseSpace d,
        ‖eval (moyalPow ħ
            (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) n) z -
          moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ)) H) z‖ < ε) ∧
      (∀ z : PhaseSpace d,
        moyalExpSeries ħ (smulSymbol (-Complex.I * ((0 : ℝ) : ℂ)) H) z = 1 ∧
        ∀ t : ℝ,
          HasDerivAt
            (fun s : ℝ => moyalExpSeries ħ (smulSymbol (-Complex.I * (s : ℂ)) H) z)
            (eval (moyalMul ħ (smulSymbol (-Complex.I) H)
              (moyalExp ħ (smulSymbol (-Complex.I * (t : ℂ)) H))) z) t) :=
  fun _ ħ _ hH =>
    ⟨main_part1 hH, main_part2 ħ hH, main_part3 ħ hH, main_part4 ħ hH⟩

end MainTheorem

end OMA.MoyalProof
theorem OMA.solution : type_of% @OMA.S_mo_437781.main :=
  OMA.MoyalProof.main_proof
