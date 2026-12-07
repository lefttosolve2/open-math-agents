import OMAStatements.S_mo_410472

/-!
# Disproof of MathOverflow 410472

We construct an explicit counterexample showing that a symplectic projective orbit `G · [v]` of
an irreducible unitary representation `(π, 𝓗)` of a connected (in fact simply connected) real
Lie group `G` on an infinite-dimensional complex Hilbert space `𝓗` need not be simply connected:

* `G = ℂ ⋉ ℂ` (real dimension `4`), the universal cover of the complex `ax + b` group, with
  multiplication `(u₁, b₁) * (u₂, b₂) = (u₁ + u₂, b₁ + exp(u₁) b₂)`.
* `𝓗 = L²(ℝ², ℂ)`, which is an infinite-dimensional complex Hilbert space.
* `(π(u, b) f)(z) = exp(Re u) exp(i (Re b · z₁ - Im b · z₂)) f(exp(u) · z)`, which is a
  strongly continuous, topologically irreducible unitary representation of `G` on `𝓗`.
* `v₀(z) = π^{-1/2} exp(-((z₁ - 1)² + z₂²) / 2)`, a unit smooth vector (`v₀ ∈ 𝓗^∞ \ {0}`).
* At `[v₀]`, the horizontal tangent space of `G · [v₀]` is `4`-dimensional and the Fubini-Study
  symplectic form is in standard Darboux form with determinant `1`; by `G`-equivariance and
  unitarity of `π`, `G · [v₀]` is a symplectic submanifold of `P(𝓗)`.
* The projective stabilizer is `G_{[v₀]} = {(2π i k, 0) : k ∈ ℤ}`, so the orbit `G ⧸ G_{[v₀]}`
  retracts onto `AddCircle (2π) ≅ S¹` (in fact is homeomorphic to `ℂˣ × ℂ`) and is therefore
  not simply connected.
-/

namespace Mo410472

open MeasureTheory Filter Topology Set
open scoped ContDiff Manifold ENNReal Real unitInterval

/-! ### 1. The 4-dimensional connected Lie group `CAff = ℂ ⋉ ℂ` -/

/-- The universal cover `ℂ ⋉ ℂ` of the complex affine group `Aff(ℂ)`. -/
structure CAff where
  u : ℂ
  b : ℂ

private lemma caff_ext {g h : CAff} (hu : g.u = h.u) (hb : g.b = h.b) : g = h := by
  cases g; cases h; simp_all

private noncomputable instance : Group CAff where
  one := ⟨0, 0⟩
  mul g h := ⟨g.u + h.u, g.b + Complex.exp g.u * h.b⟩
  inv g := ⟨-g.u, -Complex.exp (-g.u) * g.b⟩
  mul_assoc g₁ g₂ g₃ := by
    refine caff_ext (add_assoc _ _ _) ?_
    change (g₁.b + Complex.exp g₁.u * g₂.b) + Complex.exp (g₁.u + g₂.u) * g₃.b =
      g₁.b + Complex.exp g₁.u * (g₂.b + Complex.exp g₂.u * g₃.b)
    rw [Complex.exp_add]
    ring
  one_mul g := caff_ext (zero_add g.u) (by change 0 + Complex.exp 0 * g.b = g.b; simp)
  mul_one g := caff_ext (add_zero g.u) (by change g.b + Complex.exp g.u * 0 = g.b; simp)
  inv_mul_cancel g := by
    refine caff_ext (neg_add_cancel g.u) ?_
    change -Complex.exp (-g.u) * g.b + Complex.exp (-g.u) * g.b = 0
    ring

private lemma caff_mul_u (g h : CAff) : (g * h).u = g.u + h.u := rfl
private lemma caff_mul_b (g h : CAff) : (g * h).b = g.b + Complex.exp g.u * h.b := rfl
private lemma caff_inv_u (g : CAff) : g⁻¹.u = -g.u := rfl
private lemma caff_inv_b (g : CAff) : g⁻¹.b = -Complex.exp (-g.u) * g.b := rfl

private def caffEquiv : CAff ≃ ℂ × ℂ where
  toFun g := (g.u, g.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

private noncomputable instance : TopologicalSpace CAff :=
  TopologicalSpace.induced caffEquiv inferInstance

private noncomputable def caffHomeo : CAff ≃ₜ ℂ × ℂ :=
  caffEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

private instance : T2Space CAff :=
  caffHomeo.isEmbedding.t2Space

private instance : SecondCountableTopology CAff :=
  caffHomeo.secondCountableTopology

private instance : ConnectedSpace CAff :=
  caffHomeo.symm.surjective.connectedSpace caffHomeo.symm.continuous

private noncomputable instance : ChartedSpace (ℂ × ℂ) CAff :=
  caffHomeo.isOpenEmbedding.singletonChartedSpace

private instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ CAff :=
  caffHomeo.isOpenEmbedding.isManifold_singleton

private lemma caffHomeo_contMDiff :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ caffHomeo :=
  contMDiff_isOpenEmbedding caffHomeo.isOpenEmbedding

private lemma caffHomeo_symm_contMDiff :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ caffHomeo.symm := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨caffHomeo.symm.continuous.continuousAt, ?_⟩
  have hch : ⇑(chartAt (ℂ × ℂ) (caffHomeo.symm p)) = ⇑caffHomeo :=
    caffHomeo.isOpenEmbedding.singletonChartedSpace_chartAt_eq
  have heq : ∀ q : ℂ × ℂ,
      (extChartAt 𝓘(ℝ, ℂ × ℂ) (caffHomeo.symm p) ∘ caffHomeo.symm ∘
        (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm) q = q := fun q => by
    have h1 : (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm q = q := by simp [extChartAt, chartAt_self_eq]
    have h2 : extChartAt 𝓘(ℝ, ℂ × ℂ) (caffHomeo.symm p) (caffHomeo.symm q) = q := by
      change chartAt (ℂ × ℂ) (caffHomeo.symm p) (caffHomeo.symm q) = q
      rw [hch, caffHomeo.apply_symm_apply]
    simp only [Function.comp_apply, h1, h2]
  exact (contDiffAt_id (𝕜 := ℝ) (x := p)).contDiffWithinAt.congr_of_eventuallyEq
    (Eventually.of_forall heq) (heq p)

private noncomputable instance : LieGroup 𝓘(ℝ, ℂ × ℂ) ∞ CAff where
  contMDiff_mul := by
    have hraw : ContDiff ℝ ∞ (fun q : (ℂ × ℂ) × (ℂ × ℂ) =>
        (q.1.1 + q.2.1, q.1.2 + Complex.exp q.1.1 * q.2.2)) := by
      fun_prop
    have hpair : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, (ℂ × ℂ) × (ℂ × ℂ)) ∞
        (fun p : CAff × CAff => (caffHomeo p.1, caffHomeo p.2)) :=
      (caffHomeo_contMDiff.comp contMDiff_fst).prodMk_space
        (caffHomeo_contMDiff.comp contMDiff_snd)
    exact caffHomeo_symm_contMDiff.comp (hraw.comp_contMDiff hpair)
  contMDiff_inv := by
    have hraw : ContDiff ℝ ∞ (fun p : ℂ × ℂ => (-p.1, -Complex.exp (-p.1) * p.2)) := by
      fun_prop
    exact caffHomeo_symm_contMDiff.comp (hraw.contMDiff.comp caffHomeo_contMDiff)

/-! ### 2. The infinite-dimensional Hilbert space `𝓗 = L²(ℝ², ℂ)` -/

private abbrev 𝓗 : Type := Lp ℂ 2 (volume : Measure (ℝ × ℝ))

private def unitSq (n : ℕ) : Set (ℝ × ℝ) :=
  Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Ico (0 : ℝ) 1

private lemma measurableSet_unitSq (n : ℕ) : MeasurableSet (unitSq n) :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma volume_unitSq (n : ℕ) : volume (unitSq n) = 1 := by
  rw [unitSq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

private lemma disjoint_unitSq {m n : ℕ} (hmn : m ≠ n) : Disjoint (unitSq m) (unitSq n) := by
  rw [Set.disjoint_left]
  rintro ⟨x, _⟩ ⟨⟨_, hm2⟩, _⟩ ⟨⟨hn1, _⟩, _⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

lemma not_finiteDimensional_H : ¬ FiniteDimensional ℂ 𝓗 := by
  let e : ℕ → 𝓗 := fun n =>
    indicatorConstLp 2 (measurableSet_unitSq n) (by simp [volume_unitSq]) (1 : ℂ)
  have hne : ∀ n : ℕ, e n ≠ 0 := by
    intro n h0
    have hn : ‖e n‖ = 1 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real_def, volume_unitSq]
      norm_num
    rw [h0, norm_zero] at hn
    norm_num at hn
  have horth : Pairwise (fun m n => inner ℂ (e m) (e n) = 0) := by
    intro m n hmn
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (s := unitSq m)
        (hs := measurableSet_unitSq m) (hμs := by simp [volume_unitSq]) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (s := unitSq n)
        (hs := measurableSet_unitSq n) (hμs := by simp [volume_unitSq]) (c := (1 : ℂ))]
      with z hm hn
    rw [hm, hn]
    by_cases hzm : z ∈ unitSq m
    · have hzn : z ∉ unitSq n := Set.disjoint_left.mp (disjoint_unitSq hmn) hzm
      simp [hzm, hzn]
    · simp [hzm]
  have hli : LinearIndependent ℂ e :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  intro hfin
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-! ### 3. The unitary representation `caffRep : CAff →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)` -/

private noncomputable def dilRotFun (u : ℂ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp u.re * (Real.cos u.im * z.1 - Real.sin u.im * z.2),
   Real.exp u.re * (Real.sin u.im * z.1 + Real.cos u.im * z.2))

private lemma dilRotFun_zero (z : ℝ × ℝ) : dilRotFun 0 z = z := by
  simp [dilRotFun]

private lemma dilRotFun_add (u₁ u₂ : ℂ) (z : ℝ × ℝ) :
    dilRotFun u₁ (dilRotFun u₂ z) = dilRotFun (u₁ + u₂) z := by
  ext <;>
    simp only [dilRotFun, Complex.add_re, Complex.add_im, Real.exp_add, Real.cos_add,
      Real.sin_add] <;>
    ring

private lemma dilRotFun_norm_sq (u : ℂ) (z : ℝ × ℝ) :
    (dilRotFun u z).1 ^ 2 + (dilRotFun u z).2 ^ 2 =
      Real.exp (2 * u.re) * (z.1 ^ 2 + z.2 ^ 2) := by
  have hcs : Real.cos u.im ^ 2 + Real.sin u.im ^ 2 = 1 := Real.cos_sq_add_sin_sq u.im
  have hexp : Real.exp (2 * u.re) = Real.exp u.re ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  simp only [dilRotFun, hexp]
  calc
    (Real.exp u.re * (Real.cos u.im * z.1 - Real.sin u.im * z.2)) ^ 2 +
        (Real.exp u.re * (Real.sin u.im * z.1 + Real.cos u.im * z.2)) ^ 2
      = Real.exp u.re ^ 2 *
          ((Real.cos u.im ^ 2 + Real.sin u.im ^ 2) * (z.1 ^ 2 + z.2 ^ 2)) := by ring
    _ = Real.exp u.re ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by rw [hcs, one_mul]

private noncomputable def dilRot (u : ℂ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun := dilRotFun u
  map_add' z w := by
    refine Prod.ext ?_ ?_ <;> (simp only [dilRotFun, Prod.fst_add, Prod.snd_add]; ring)
  map_smul' r z := by
    refine Prod.ext ?_ ?_ <;>
      (simp only [dilRotFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  invFun := dilRotFun (-u)
  left_inv z := by rw [dilRotFun_add, neg_add_cancel, dilRotFun_zero]
  right_inv z := by rw [dilRotFun_add, add_neg_cancel, dilRotFun_zero]

private lemma continuous_dilRot (u : ℂ) : Continuous (dilRot u) := by
  change Continuous (dilRotFun u)
  unfold dilRotFun
  fun_prop

private lemma det_dilRot (u : ℂ) :
    LinearMap.det (dilRot u).toLinearMap = Real.exp (2 * u.re) := by
  let B : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix B B (dilRot u).toLinearMap 0 0 =
      Real.exp u.re * Real.cos u.im := by
    simp [LinearMap.toMatrix_apply, B, dilRot, dilRotFun]
  have h01 : LinearMap.toMatrix B B (dilRot u).toLinearMap 0 1 =
      -(Real.exp u.re * Real.sin u.im) := by
    simp [LinearMap.toMatrix_apply, B, dilRot, dilRotFun]
  have h10 : LinearMap.toMatrix B B (dilRot u).toLinearMap 1 0 =
      Real.exp u.re * Real.sin u.im := by
    simp [LinearMap.toMatrix_apply, B, dilRot, dilRotFun]
  have h11 : LinearMap.toMatrix B B (dilRot u).toLinearMap 1 1 =
      Real.exp u.re * Real.cos u.im := by
    simp [LinearMap.toMatrix_apply, B, dilRot, dilRotFun]
  rw [h00, h01, h10, h11]
  have hcs : Real.cos u.im ^ 2 + Real.sin u.im ^ 2 = 1 := Real.cos_sq_add_sin_sq u.im
  calc
    Real.exp u.re * Real.cos u.im * (Real.exp u.re * Real.cos u.im) -
        -(Real.exp u.re * Real.sin u.im) * (Real.exp u.re * Real.sin u.im)
      = Real.exp u.re * Real.exp u.re * (Real.cos u.im ^ 2 + Real.sin u.im ^ 2) := by ring
    _ = Real.exp (2 * u.re) := by rw [hcs, mul_one, ← Real.exp_add, two_mul]

private lemma map_dilRot_volume (u : ℂ) :
    Measure.map (dilRot u) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (Real.exp (-2 * u.re)) • (volume : Measure (ℝ × ℝ)) := by
  ext s hs
  rw [Measure.map_apply (continuous_dilRot u).measurable hs,
    Measure.smul_apply, smul_eq_mul, Measure.addHaar_preimage_linearEquiv,
    show (dilRot u).symm = dilRot (-u) by ext z <;> rfl, det_dilRot]
  simp only [Complex.neg_re, mul_neg, neg_mul, abs_of_pos (Real.exp_pos _)]

private lemma qmp_dilRot (u : ℂ) :
    Measure.QuasiMeasurePreserving (dilRot u) volume volume := by
  refine ⟨(continuous_dilRot u).measurable, ?_⟩
  rw [map_dilRot_volume]
  intro s hs
  simp [hs]

private lemma lintegral_comp_dilRot (u : ℂ) {F : ℝ × ℝ → ℝ≥0∞} (hF : AEMeasurable F volume) :
    ∫⁻ z : ℝ × ℝ, F (dilRot u z) =
      ENNReal.ofReal (Real.exp (-2 * u.re)) * ∫⁻ z : ℝ × ℝ, F z := by
  have hmap : ∫⁻ z : ℝ × ℝ, F z ∂(Measure.map (dilRot u) volume) =
      ∫⁻ z : ℝ × ℝ, F (dilRot u z) :=
    lintegral_map' (hF.mono_ac (qmp_dilRot u).absolutelyContinuous)
      (continuous_dilRot u).aemeasurable
  rw [← hmap, map_dilRot_volume, lintegral_smul_measure, smul_eq_mul]

private def phaseVal (b : ℂ) (z : ℝ × ℝ) : ℝ :=
  b.re * z.1 - b.im * z.2

private lemma phaseVal_mul (g h : CAff) (z : ℝ × ℝ) :
    phaseVal g.b z + phaseVal h.b (dilRot g.u z) = phaseVal (g * h).b z := by
  simp only [phaseVal, dilRot, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dilRotFun,
    caff_mul_b, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.exp_re, Complex.exp_im]
  ring

private noncomputable def phase (b : ℂ) (z : ℝ × ℝ) : ℂ :=
  Complex.exp ((phaseVal b z : ℂ) * Complex.I)

private lemma norm_phase (b : ℂ) (z : ℝ × ℝ) : ‖phase b z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (phaseVal b z)

private noncomputable def actRaw (g : CAff) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (Real.exp g.u.re : ℂ) * phase g.b z * f (dilRot g.u z)

private lemma norm_actRaw (g : CAff) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    ‖actRaw g f z‖ = Real.exp g.u.re * ‖f (dilRot g.u z)‖ := by
  simp [actRaw, norm_phase]

private lemma actRaw_one (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : actRaw 1 f z = f z := by
  change (Real.exp 0 : ℂ) * phase 0 z * f (dilRotFun 0 z) = f z
  simp [phase, phaseVal, dilRotFun_zero]

private lemma actRaw_mul (g h : CAff) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    actRaw g (actRaw h f) z = actRaw (g * h) f z := by
  simp only [actRaw, phase]
  have hd : dilRot h.u (dilRot g.u z) = dilRot (g * h).u z := by
    change dilRotFun h.u (dilRotFun g.u z) = dilRotFun (g.u + h.u) z
    rw [dilRotFun_add, add_comm]
  rw [hd, ← phaseVal_mul g h z, caff_mul_u, Complex.add_re, Real.exp_add]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

private lemma comp_dilRot_ae_eq (u : ℂ) {f₁ f₂ : ℝ × ℝ → ℂ} (h : f₁ =ᵐ[volume] f₂) :
    (fun z => f₁ (dilRot u z)) =ᵐ[volume] (fun z => f₂ (dilRot u z)) :=
  (qmp_dilRot u).ae_eq h

private lemma actRaw_ae_congr (g : CAff) {f₁ f₂ : ℝ × ℝ → ℂ} (h : f₁ =ᵐ[volume] f₂) :
    actRaw g f₁ =ᵐ[volume] actRaw g f₂ := by
  filter_upwards [comp_dilRot_ae_eq g.u h] with z hz
  exact congrArg ((Real.exp g.u.re : ℂ) * phase g.b z * ·) hz

private lemma aestronglyMeasurable_actRaw (g : CAff) {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (actRaw g f) volume := by
  have hc : Continuous (fun z : ℝ × ℝ => (Real.exp g.u.re : ℂ) * phase g.b z) := by
    unfold phase phaseVal
    fun_prop
  exact hc.aestronglyMeasurable.mul (hf.comp_quasiMeasurePreserving (qmp_dilRot g.u))

private lemma eLpNorm_actRaw (g : CAff) {f : ℝ × ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (actRaw g f) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  have hpoint : ∀ z : ℝ × ℝ, (‖actRaw g f z‖ₑ : ℝ≥0∞) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp (2 * g.u.re)) * (‖f (dilRot g.u z)‖ₑ : ℝ≥0∞) ^ (2 : ℝ) := by
    intro z
    rw [← enorm_norm, norm_actRaw, Real.enorm_eq_ofReal (by positivity),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.exp_pos _).le 2,
      sq (Real.exp g.u.re), ← Real.exp_add, ← two_mul, ofReal_norm, ← ENNReal.rpow_two]
  simp_rw [hpoint]
  have hfm : AEMeasurable (fun w : ℝ × ℝ => (‖f w‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) volume :=
    hf.enorm.pow_const (2 : ℝ)
  have hfm_c : AEMeasurable (fun z : ℝ × ℝ => (‖f (dilRot g.u z)‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) volume :=
    hfm.comp_quasiMeasurePreserving (qmp_dilRot g.u)
  rw [lintegral_const_mul'' _ hfm_c, lintegral_comp_dilRot g.u hfm, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

private lemma memLp_actRaw (g : CAff) {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (actRaw g f) 2 volume :=
  ⟨aestronglyMeasurable_actRaw g hf.1, by rw [eLpNorm_actRaw g hf.1]; exact hf.2⟩

private noncomputable def actLpFun (g : CAff) (w : 𝓗) : 𝓗 :=
  (memLp_actRaw g (Lp.memLp w)).toLp (actRaw g w)

private lemma actLpFun_coeFn (g : CAff) (w : 𝓗) :
    (actLpFun g w : ℝ × ℝ → ℂ) =ᵐ[volume] actRaw g w :=
  MemLp.coeFn_toLp (memLp_actRaw g (Lp.memLp w))

private lemma actLpFun_one (w : 𝓗) : actLpFun 1 w = w := by
  rw [Lp.ext_iff]
  exact (actLpFun_coeFn 1 w).trans (Eventually.of_forall (actRaw_one w))

private lemma actLpFun_mul (g h : CAff) (w : 𝓗) :
    actLpFun g (actLpFun h w) = actLpFun (g * h) w := by
  rw [Lp.ext_iff]
  have hmul : (fun z => actRaw g (actRaw h w) z) =ᵐ[volume] actRaw (g * h) w :=
    Eventually.of_forall (actRaw_mul g h w)
  exact (actLpFun_coeFn g _).trans
    ((actRaw_ae_congr g (actLpFun_coeFn h w)).trans (hmul.trans (actLpFun_coeFn (g * h) w).symm))

private lemma norm_actLpFun (g : CAff) (w : 𝓗) : ‖actLpFun g w‖ = ‖w‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (actLpFun_coeFn g w),
    eLpNorm_actRaw g (Lp.aestronglyMeasurable w)]

private noncomputable def caffRep : CAff →* (𝓗 ≃ₗᵢ[ℂ] 𝓗) where
  toFun g :=
    { toFun := actLpFun g
      map_add' w₁ w₂ := by
        rw [Lp.ext_iff]
        filter_upwards [actLpFun_coeFn g (w₁ + w₂), Lp.coeFn_add (actLpFun g w₁) (actLpFun g w₂),
          actLpFun_coeFn g w₁, actLpFun_coeFn g w₂,
          comp_dilRot_ae_eq g.u (Lp.coeFn_add w₁ w₂)] with z h1 h2 h3 h4 h5
        dsimp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h3, h4]
        simp only [actRaw, h5, mul_add]
      map_smul' c w := by
        rw [Lp.ext_iff]
        filter_upwards [actLpFun_coeFn g (c • w), Lp.coeFn_smul c (actLpFun g w),
          actLpFun_coeFn g w,
          comp_dilRot_ae_eq g.u (Lp.coeFn_smul c w)] with z h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        have h4' : (c • w : 𝓗) (dilRot g.u z) = c * w (dilRot g.u z) := h4
        simp only [actRaw, h4']
        ring
      invFun := actLpFun g⁻¹
      left_inv w := by rw [actLpFun_mul, inv_mul_cancel, actLpFun_one]
      right_inv w := by rw [actLpFun_mul, mul_inv_cancel, actLpFun_one]
      norm_map' := norm_actLpFun g }
  map_one' := by ext w : 1; exact actLpFun_one w
  map_mul' g h := by ext w : 1; exact (actLpFun_mul g h w).symm

private lemma caffRep_coeFn (g : CAff) (w : 𝓗) :
    (caffRep g w : ℝ × ℝ → ℂ) =ᵐ[volume] actRaw g w :=
  actLpFun_coeFn g w

private lemma integral_norm_sq_eq_norm_sq (w : 𝓗) {f : ℝ × ℝ → ℂ}
    (hmem : MemLp f 2 volume) (hae : (w : ℝ × ℝ → ℂ) =ᵐ[volume] f) :
    ‖w‖ ^ 2 = ∫ z : ℝ × ℝ, ‖f z‖ ^ 2 := by
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hmem]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hnn : 0 ≤ ∫ z : ℝ × ℝ, ‖f z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hnn]
  norm_num

/-! ### 4. Strong continuity of `caffRep` -/

private lemma norm_dilRotFun_le (u : ℂ) (z : ℝ × ℝ) :
    ‖dilRotFun u z‖ ≤ Real.sqrt 2 * Real.exp u.re * ‖z‖ := by
  have h1 : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by
    have h : |z.1| ≤ ‖z‖ := le_max_left |z.1| |z.2|
    exact (sq_abs z.1).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have h2 : z.2 ^ 2 ≤ ‖z‖ ^ 2 := by
    have h : |z.2| ≤ ‖z‖ := le_max_right |z.1| |z.2|
    exact (sq_abs z.2).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hsq : (dilRotFun u z).1 ^ 2 + (dilRotFun u z).2 ^ 2 ≤
      (Real.sqrt 2 * Real.exp u.re * ‖z‖) ^ 2 := by
    rw [dilRotFun_norm_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      show Real.exp (2 * u.re) = Real.exp u.re ^ 2 by rw [two_mul, Real.exp_add, sq]]
    have hexp : 0 ≤ Real.exp u.re ^ 2 := sq_nonneg _
    nlinarith
  have hmax : ‖dilRotFun u z‖ ^ 2 ≤ (dilRotFun u z).1 ^ 2 + (dilRotFun u z).2 ^ 2 := by
    change (max |(dilRotFun u z).1| |(dilRotFun u z).2|) ^ 2 ≤ _
    rcases max_choice |(dilRotFun u z).1| |(dilRotFun u z).2| with h | h <;>
      rw [h, sq_abs] <;> nlinarith [sq_nonneg (dilRotFun u z).1, sq_nonneg (dilRotFun u z).2]
  exact le_of_sq_le_sq (hmax.trans hsq) (by positivity)

private lemma continuous_actRaw_param {f : ℝ × ℝ → ℂ} (hfc : Continuous f) (z : ℝ × ℝ) :
    Continuous (fun p : ℂ × ℂ => actRaw ⟨p.1, p.2⟩ f z) := by
  have hre1 : Continuous (fun p : ℂ × ℂ => p.1.re) :=
    Complex.continuous_re.comp continuous_fst
  have him1 : Continuous (fun p : ℂ × ℂ => p.1.im) :=
    Complex.continuous_im.comp continuous_fst
  have hre2 : Continuous (fun p : ℂ × ℂ => p.2.re) :=
    Complex.continuous_re.comp continuous_snd
  have him2 : Continuous (fun p : ℂ × ℂ => p.2.im) :=
    Complex.continuous_im.comp continuous_snd
  have hd : Continuous (fun p : ℂ × ℂ => dilRot p.1 z) :=
    ((Real.continuous_exp.comp hre1).mul
      (((Real.continuous_cos.comp him1).mul continuous_const).sub
        ((Real.continuous_sin.comp him1).mul continuous_const))).prodMk
    ((Real.continuous_exp.comp hre1).mul
      (((Real.continuous_sin.comp him1).mul continuous_const).add
        ((Real.continuous_cos.comp him1).mul continuous_const)))
  have hph : Continuous (fun p : ℂ × ℂ => phase p.2 z) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((hre2.mul continuous_const).sub (him2.mul continuous_const))).mul continuous_const)
  exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp hre1)).mul hph).mul
    (hfc.comp hd)

private lemma continuous_actRaw_space {f : ℝ × ℝ → ℂ} (hfc : Continuous f) (p : ℂ × ℂ) :
    Continuous (actRaw ⟨p.1, p.2⟩ f) := by
  have hph : Continuous (phase p.2) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).sub
          (continuous_const.mul continuous_snd))).mul continuous_const)
  exact (continuous_const.mul hph).mul (hfc.comp (continuous_dilRot p.1))

private lemma tendsto_caffRep_one_of_ccs_aux {f : ℝ × ℝ → ℂ} (hfc : Continuous f)
    (hf : MemLp f 2 volume) {ε R' B : ℝ} (hε : ε > 0)
    (hdom : Integrable ((Metric.closedBall (0 : ℝ × ℝ) R').indicator fun _ => B ^ 2) volume)
    (hbound : ∀ g : CAff, ‖g.u‖ ≤ 1 → ∀ z : ℝ × ℝ,
      ‖actRaw g f z - f z‖ ^ 2 ≤
        (Metric.closedBall (0 : ℝ × ℝ) R').indicator (fun _ => B ^ 2) z) :
    ∀ᶠ g : CAff in 𝓝 1, dist (caffRep g (hf.toLp f)) (hf.toLp f) < ε := by
  let bound : ℝ × ℝ → ℝ := (Metric.closedBall (0 : ℝ × ℝ) R').indicator fun _ => B ^ 2
  have hint : Tendsto (fun p : ℂ × ℂ => ∫ z : ℝ × ℝ, ‖actRaw ⟨p.1, p.2⟩ f z - f z‖ ^ 2)
      (𝓝 (0 : ℂ × ℂ)) (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun p =>
        (((continuous_actRaw_space hfc p).sub hfc).norm.pow 2).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) one_pos] with p hp
      have hpu : ‖p.1‖ ≤ 1 := (norm_fst_le p).trans (mem_ball_zero_iff.mp hp).le
      exact Eventually.of_forall fun z =>
        (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hbound ⟨p.1, p.2⟩ hpu z
    · refine Eventually.of_forall fun z => ?_
      have hc : Continuous (fun p : ℂ × ℂ => ‖actRaw ⟨p.1, p.2⟩ f z - f z‖ ^ 2) :=
        ((continuous_actRaw_param hfc z).sub continuous_const).norm.pow 2
      have h0 : ‖actRaw (1 : CAff) f z - f z‖ ^ 2 = 0 := by
        rw [actRaw_one, sub_self, norm_zero, sq, mul_zero]
      have ht := hc.tendsto (0 : ℂ × ℂ)
      change Tendsto _ (𝓝 (0 : ℂ × ℂ)) (𝓝 (‖actRaw (1 : CAff) f z - f z‖ ^ 2)) at ht
      rwa [h0] at ht
  rw [integral_zero] at hint
  have hc1 : Tendsto caffHomeo (𝓝 (1 : CAff)) (𝓝 (0 : ℂ × ℂ)) :=
    caffHomeo.continuous.tendsto 1
  have hint' : Tendsto (fun g : CAff => ∫ z : ℝ × ℝ, ‖actRaw g f z - f z‖ ^ 2) (𝓝 1) (𝓝 0) :=
    (hint.comp hc1).congr fun _ => rfl
  filter_upwards [hint' (Iio_mem_nhds (sq_pos_of_pos hε))] with g hg
  have hglt : ∫ z : ℝ × ℝ, ‖actRaw g f z - f z‖ ^ 2 < ε ^ 2 := hg
  rw [dist_eq_norm]
  have hsub : ((caffRep g (hf.toLp f) - hf.toLp f : 𝓗) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun z => actRaw g f z - f z := by
    filter_upwards [Lp.coeFn_sub (caffRep g (hf.toLp f)) (hf.toLp f),
      caffRep_coeFn g (hf.toLp f), actRaw_ae_congr g (MemLp.coeFn_toLp hf),
      MemLp.coeFn_toLp hf] with z h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
  have hnsq := integral_norm_sq_eq_norm_sq _ ((memLp_actRaw g hf).sub hf) hsub
  have hlt : ‖caffRep g (hf.toLp f) - hf.toLp f‖ ^ 2 < ε ^ 2 := by rwa [hnsq]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

private lemma tendsto_caffRep_one_of_ccs {f : ℝ × ℝ → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hf : MemLp f 2 volume) :
    Tendsto (fun g : CAff => caffRep g (hf.toLp f)) (𝓝 1) (𝓝 (hf.toLp f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := hfs.exists_bound_of_continuous hfc
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hfs.isCompact.isBounded
  let R' : ℝ := max 1 (Real.sqrt 2 * Real.exp 1 * max R 1)
  let B : ℝ := (Real.exp 1 + 1) * M
  have hdom : Integrable
      ((Metric.closedBall (0 : ℝ × ℝ) R').indicator (fun _ : ℝ × ℝ => B ^ 2)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hbound : ∀ g : CAff, ‖g.u‖ ≤ 1 → ∀ z : ℝ × ℝ,
      ‖actRaw g f z - f z‖ ^ 2 ≤
        (Metric.closedBall (0 : ℝ × ℝ) R').indicator (fun _ => B ^ 2) z := by
    intro g hgu z
    have hure : |g.u.re| ≤ 1 := (Complex.abs_re_le_norm g.u).trans hgu
    by_cases hz : z ∈ Metric.closedBall (0 : ℝ × ℝ) R'
    · rw [Set.indicator_of_mem hz]
      have h1 : ‖actRaw g f z - f z‖ ≤ B := by
        calc
          ‖actRaw g f z - f z‖ ≤ ‖actRaw g f z‖ + ‖f z‖ := norm_sub_le _ _
          _ = Real.exp g.u.re * ‖f (dilRot g.u z)‖ + ‖f z‖ := by rw [norm_actRaw]
          _ ≤ Real.exp 1 * M + M := by
            gcongr
            · exact (abs_le.mp hure).2
            · exact hM _
            · exact hM _
          _ = B := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · rw [Set.indicator_of_notMem hz]
      have hzR' : R' < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hfz : f z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have h12 : (1 : ℝ) ≤ Real.sqrt 2 * Real.exp 1 := by
          have ha : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          have hb : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
          nlinarith
        have hRm : R ≤ max R 1 := le_max_left R 1
        have hm0 : 0 ≤ max R 1 := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right R 1)
        have hRle : R ≤ R' := (by nlinarith : R ≤ Real.sqrt 2 * Real.exp 1 * max R 1).trans
          (le_max_right _ _)
        linarith
      have hfgz : f (dilRot g.u z) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hwR : ‖dilRot g.u z‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have hzle : ‖z‖ ≤ Real.sqrt 2 * Real.exp (-g.u.re) * ‖dilRot g.u z‖ := by
          have h := norm_dilRotFun_le (-g.u) (dilRot g.u z)
          have heq : dilRotFun (-g.u) (dilRot g.u z) = z := (dilRot g.u).left_inv z
          simpa [heq] using h
        have hneg : -g.u.re ≤ 1 := by linarith [(abs_le.mp hure).1]
        have hle : ‖z‖ ≤ Real.sqrt 2 * Real.exp 1 * max R 1 :=
          hzle.trans (by gcongr; exact hwR.trans (le_max_left R 1))
        exact absurd (hle.trans (le_max_right _ _)) (not_le.mpr hzR')
      simp [actRaw, hfz, hfgz]
  exact tendsto_caffRep_one_of_ccs_aux hfc hf hε hdom hbound

private lemma tendsto_caffRep_one (w : 𝓗) :
    Tendsto (fun g : CAff => caffRep g w) (𝓝 1) (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨f, hfs, hdist, hfc, hfm⟩ :=
    (Lp.memLp w).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hε3).ne'
  have hwf : ‖w - hfm.toLp f‖ ≤ ε / 3 := by
    have hsub : ((w - hfm.toLp f : 𝓗) : ℝ × ℝ → ℂ) =ᵐ[volume] fun z => w z - f z := by
      filter_upwards [Lp.coeFn_sub w (hfm.toLp f), MemLp.coeFn_toLp hfm] with z h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [Lp.norm_def, eLpNorm_congr_ae hsub]
    exact ENNReal.toReal_le_of_le_ofReal hε3.le hdist
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_caffRep_one_of_ccs hfc hfs hfm) (ε / 3) hε3]
    with g hg
  rw [dist_eq_norm] at hg ⊢
  have hsplit : caffRep g w - w =
      caffRep g (w - hfm.toLp f) + (caffRep g (hfm.toLp f) - hfm.toLp f) +
        (hfm.toLp f - w) := by
    rw [map_sub]; abel
  rw [hsplit]
  have htri : ‖caffRep g (w - hfm.toLp f) + (caffRep g (hfm.toLp f) - hfm.toLp f) +
      (hfm.toLp f - w)‖ ≤
      ‖w - hfm.toLp f‖ + ‖caffRep g (hfm.toLp f) - hfm.toLp f‖ + ‖w - hfm.toLp f‖ := by
    have h1 := (norm_add_le
      (caffRep g (w - hfm.toLp f) + (caffRep g (hfm.toLp f) - hfm.toLp f))
      (hfm.toLp f - w)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rwa [(caffRep g).norm_map, norm_sub_rev (hfm.toLp f) w] at h1
  linarith

private lemma continuous_mul_left_caff (a : CAff) : Continuous (fun g : CAff => a * g) :=
  caffHomeo.symm.continuous.comp
    (((continuous_const.add continuous_fst).prodMk
      (continuous_const.add (continuous_const.mul continuous_snd))).comp
        caffHomeo.continuous)

private lemma caffRep_mul_apply (g h : CAff) (w : 𝓗) :
    caffRep (g * h) w = caffRep g (caffRep h w) := by
  rw [map_mul]; rfl

lemma isUnitaryRep_caffRep : OMA.S_mo_410472.IsUnitaryRep caffRep := by
  intro w
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  have hmul : Tendsto (fun g : CAff => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have ht := (continuous_mul_left_caff g₀⁻¹).tendsto g₀
    rwa [inv_mul_cancel] at ht
  have hcomp : Tendsto (fun g : CAff => caffRep g₀ (caffRep (g₀⁻¹ * g) w))
      (𝓝 g₀) (𝓝 (caffRep g₀ w)) :=
    ((caffRep g₀).continuous.tendsto w).comp ((tendsto_caffRep_one w).comp hmul)
  refine hcomp.congr fun g => ?_
  rw [← caffRep_mul_apply, mul_inv_cancel_left]

/-! ### 5. Irreducibility of `caffRep` -/

private lemma ae_zero_of_ccs_integral_zero {f : ℝ → ℂ} (hf : Integrable f volume)
    (hccs : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → ∫ x : ℝ, φ x • f x = 0) :
    f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hf fun s hs => ?_
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hs.isBounded
  let φ : ℕ → ℝ → ℝ := fun m x => max 0 (1 - ((m : ℝ) + 1) * Metric.infDist x s)
  have hφc : ∀ m : ℕ, Continuous (φ m) := fun m =>
    continuous_const.max (continuous_const.sub
      (continuous_const.mul (Metric.continuous_infDist_pt s)))
  have hφs : ∀ m : ℕ, HasCompactSupport (φ m) := by
    intro m
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) (max R 0 + 1)) fun x hx => ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hdist : 1 ≤ Metric.infDist x s := by
      refine (Metric.le_infDist hsne).mpr fun y hy => ?_
      have hyR : ‖y‖ ≤ max R 0 :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy : ‖y‖ ≤ R).trans
          (le_max_left R 0)
      have htri : ‖x‖ - ‖y‖ ≤ dist x y := by
        rw [dist_eq_norm]; exact norm_sub_norm_le x y
      linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : 1 - ((m : ℝ) + 1) * Metric.infDist x s ≤ 0 := by nlinarith
    exact hx (max_eq_left hle)
  have hφ01 : ∀ m x, 0 ≤ φ m x ∧ φ m x ≤ 1 := fun m x =>
    ⟨le_max_left _ _, max_le zero_le_one
      (sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg))⟩
  have hpt : ∀ x : ℝ, Tendsto (fun m : ℕ => φ m x • f x) atTop
      (𝓝 (s.indicator (fun _ => (1 : ℝ)) x • f x)) := by
    intro x
    refine Tendsto.smul_const ?_ (f x)
    by_cases hxs : x ∈ s
    · simp [φ, Metric.infDist_zero_of_mem hxs, hxs]
    · rw [Set.indicator_of_notMem hxs]
      have hd : 0 < Metric.infDist x s :=
        (hs.isClosed.notMem_iff_infDist_pos hsne).mp hxs
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / Metric.infDist x s))
        fun m hm => ?_
      have h1 : 1 / Metric.infDist x s ≤ (m : ℝ) := Nat.le_of_ceil_le hm
      have h2 : 1 ≤ ((m : ℝ) + 1) * Metric.infDist x s := by
        have := mul_le_mul_of_nonneg_right h1 hd.le
        rw [one_div, inv_mul_cancel₀ hd.ne'] at this
        nlinarith
      exact max_eq_left (by linarith)
  have hlim : Tendsto (fun m : ℕ => ∫ x : ℝ, φ m x • f x) atTop
      (𝓝 (∫ x : ℝ, s.indicator (fun _ => (1 : ℝ)) x • f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun m => (hφc m).aestronglyMeasurable.smul hf.1) hf.norm
      (fun m => Eventually.of_forall fun x => ?_) (Eventually.of_forall hpt)
    rw [norm_smul, Real.norm_of_nonneg (hφ01 m x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ01 m x).2
  have hzero : ∀ m : ℕ, ∫ x : ℝ, φ m x • f x = 0 := fun m => hccs (φ m) (hφc m) (hφs m)
  simp_rw [hzero] at hlim
  have heq : ∫ x : ℝ, s.indicator (fun _ => (1 : ℝ)) x • f x = ∫ x in s, f x := by
    rw [← integral_indicator hs.measurableSet]
    congr 1 with x
    by_cases hxs : x ∈ s <;> simp [hxs]
  rw [← heq]
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

private lemma fourier_zero_ae_zero_1d {f : ℝ → ℂ} (hf : Integrable f volume)
    (hfour : ∀ ξ : ℝ, ∫ x : ℝ, Complex.exp ((ξ * x : ℂ) * Complex.I) * f x = 0) :
    f =ᵐ[volume] 0 := by
  have hgauss : ∀ (a : ℝ), 0 < a → ∀ t : ℝ,
      ∫ ξ : ℝ, Complex.exp (-(a : ℂ) * (ξ : ℂ) ^ 2 + (t : ℂ) * Complex.I * (ξ : ℂ)) =
        (Real.sqrt (Real.pi / a) : ℂ) * Complex.exp (-((t : ℂ) ^ 2) / (4 * (a : ℂ))) := by
    intro a ha t
    have hneg : (-(a : ℂ)).re < 0 := by simpa using ha
    have h := integral_cexp_quadratic hneg ((t : ℂ) * Complex.I) 0
    simp only [add_zero, neg_neg, zero_sub, mul_pow, Complex.I_sq, mul_neg, mul_one] at h
    rw [h]
    congr 1
    · have hpa : (0 : ℝ) ≤ Real.pi / a := by positivity
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpa]
      push_cast; rfl
    · congr 1
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      field_simp
  have hconv : ∀ (a : ℝ), 0 < a → ∀ x₀ : ℝ,
      ∫ x : ℝ, Complex.exp (-(((x - x₀ : ℝ) : ℂ) ^ 2) / (4 * (a : ℂ))) * f x = 0 := by
    intro a ha x₀
    have hprod : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (-(a : ℂ) * (p.1 : ℂ) ^ 2 +
          ((p.2 - x₀ : ℝ) : ℂ) * Complex.I * (p.1 : ℂ)) * f p.2) (volume.prod volume) := by
      have hg : Integrable (fun ξ : ℝ => Real.exp (-a * ξ ^ 2)) volume :=
        integrable_exp_neg_mul_sq ha
      refine (hg.mul_prod hf.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hc : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (-(a : ℂ) * (p.1 : ℂ) ^ 2 +
              ((p.2 - x₀ : ℝ) : ℂ) * Complex.I * (p.1 : ℂ))) := by fun_prop
        exact hc.aestronglyMeasurable.mul hf.1.comp_snd
      · rw [norm_mul, Complex.norm_exp]
        have hre : (-(a : ℂ) * (p.1 : ℂ) ^ 2 +
            ((p.2 - x₀ : ℝ) : ℂ) * Complex.I * (p.1 : ℂ)).re = -a * p.1 ^ 2 := by
          simp [sq]
        rw [hre]
    have h0 : ∫ ξ : ℝ, ∫ x : ℝ,
        Complex.exp (-(a : ℂ) * (ξ : ℂ) ^ 2 +
          ((x - x₀ : ℝ) : ℂ) * Complex.I * (ξ : ℂ)) * f x = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
      have hsplit : ∀ x : ℝ,
          Complex.exp (-(a : ℂ) * (ξ : ℂ) ^ 2 +
            ((x - x₀ : ℝ) : ℂ) * Complex.I * (ξ : ℂ)) * f x =
            Complex.exp (-(a : ℂ) * (ξ : ℂ) ^ 2 - (ξ * x₀ : ℂ) * Complex.I) *
              (Complex.exp ((ξ * x : ℂ) * Complex.I) * f x) := by
        intro x
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      change _ = (0 : ℂ)
      simp_rw [hsplit]
      rw [integral_const_mul, hfour ξ, mul_zero]
    rw [integral_integral_swap hprod] at h0
    have hinner_eq : ∀ x : ℝ,
        (∫ ξ : ℝ, Complex.exp (-(a : ℂ) * (ξ : ℂ) ^ 2 +
          ((x - x₀ : ℝ) : ℂ) * Complex.I * (ξ : ℂ)) * f x) =
        (Real.sqrt (Real.pi / a) : ℂ) *
          (Complex.exp (-(((x - x₀ : ℝ) : ℂ) ^ 2) / (4 * (a : ℂ))) * f x) := by
      intro x
      rw [integral_mul_const, hgauss a ha, mul_assoc]
    simp_rw [hinner_eq, integral_const_mul] at h0
    have hne : (Real.sqrt (Real.pi / a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp h0).resolve_left hne
  refine ae_zero_of_ccs_integral_zero hf fun φ hφc hφs => ?_
  obtain ⟨M, hM⟩ := hφs.exists_bound_of_continuous hφc
  let K : ℕ → ℝ → ℝ := fun n x =>
    Real.sqrt (((n : ℝ) + 1) / Real.pi) * Real.exp (-((n : ℝ) + 1) * x ^ 2)
  have hK_int : ∀ n : ℕ, ∫ u : ℝ, K n u = 1 := by
    intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    simp only [K, integral_const_mul, integral_gaussian ((n : ℝ) + 1)]
    rw [← Real.sqrt_mul (by positivity),
      div_mul_div_cancel₀ Real.pi_ne_zero, div_self hn.ne', Real.sqrt_one]
  have hKn_zero : ∀ n : ℕ, ∫ x : ℝ, (∫ x₀ : ℝ, K n (x - x₀) * φ x₀) • f x = 0 := by
    intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    let a : ℝ := 1 / (4 * ((n : ℝ) + 1))
    have ha : 0 < a := by positivity
    have hker : ∀ u : ℝ, (K n u : ℂ) =
        (Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℂ) *
          Complex.exp (-((u : ℂ) ^ 2) / (4 * (a : ℂ))) := by
      intro u
      simp only [K, a, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast; field_simp
    have hφi : Integrable φ volume := hφc.integrable_of_hasCompactSupport hφs
    have hcb : ∀ u : ℝ, K n u ≤ Real.sqrt (((n : ℝ) + 1) / Real.pi) := fun u =>
      mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
    have hprod : Integrable (fun p : ℝ × ℝ => (K n (p.1 - p.2) * φ p.2 : ℂ) * f p.1)
        (volume.prod volume) := by
      refine ((hf.norm.mul_prod hφi.norm).const_mul
        (Real.sqrt (((n : ℝ) + 1) / Real.pi))).mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hc : Continuous (fun p : ℝ × ℝ => (K n (p.1 - p.2) * φ p.2 : ℂ)) := by
          unfold K; fun_prop
        exact hc.aestronglyMeasurable.mul hf.1.comp_fst
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ K n _ by
          positivity)]
        calc
          K n (p.1 - p.2) * |φ p.2| * ‖f p.1‖
            ≤ Real.sqrt (((n : ℝ) + 1) / Real.pi) * |φ p.2| * ‖f p.1‖ := by
                gcongr; exact hcb _
          _ = Real.sqrt (((n : ℝ) + 1) / Real.pi) * (‖f p.1‖ * |φ p.2|) := by ring
    have hswap : ∫ x : ℝ, (∫ x₀ : ℝ, K n (x - x₀) * φ x₀) • f x =
        ∫ x₀ : ℝ, (φ x₀ : ℂ) * ∫ x : ℝ, (K n (x - x₀) : ℂ) * f x := by
      calc
        ∫ x : ℝ, (∫ x₀ : ℝ, K n (x - x₀) * φ x₀) • f x
          = ∫ x : ℝ, ∫ x₀ : ℝ, (K n (x - x₀) * φ x₀ : ℂ) * f x := by
              congr 1 with x
              have hofR : ((∫ x₀ : ℝ, K n (x - x₀) * φ x₀ : ℝ) : ℂ) =
                  ∫ x₀ : ℝ, ((K n (x - x₀) * φ x₀ : ℝ) : ℂ) := integral_ofReal.symm
              rw [Complex.real_smul, hofR, ← integral_mul_const]
              exact integral_congr_ae (Eventually.of_forall fun x₀ => by
                simp only [Complex.ofReal_mul])
        _ = ∫ x₀ : ℝ, ∫ x : ℝ, (K n (x - x₀) * φ x₀ : ℂ) * f x := integral_integral_swap hprod
        _ = ∫ x₀ : ℝ, (φ x₀ : ℂ) * ∫ x : ℝ, (K n (x - x₀) : ℂ) * f x := by
              congr 1 with x₀
              rw [← integral_const_mul]
              congr 1 with x; ring
    rw [hswap]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x₀ => ?_)
    change (φ x₀ : ℂ) * _ = (0 : ℂ)
    simp_rw [hker, mul_assoc]
    rw [integral_const_mul, hconv a ha x₀, mul_zero, mul_zero]
  have huc : UniformContinuous φ := hφs.uniformContinuous_of_continuous hφc
  have hpt : ∀ x : ℝ, Tendsto (fun n : ℕ => ∫ x₀ : ℝ, K n (x - x₀) * φ x₀) atTop (𝓝 (φ x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by linarith)
    have hM1 : 0 < M + 1 := by linarith [(norm_nonneg (φ 0)).trans (hM 0)]
    have hms : MeasurableSet {u : ℝ | δ ≤ |u|} :=
      measurableSet_le measurable_const measurable_norm
    have htail : Tendsto (fun n : ℕ =>
        2 * (M + 1) * ∫ u in {u : ℝ | δ ≤ |u|}, K n u) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ =>
          2 * (M + 1) * (Real.exp (-(((n : ℝ) + 1) / 2) * δ ^ 2) * Real.sqrt 2))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => -(((n : ℝ) + 1) / 2) * δ ^ 2) atTop atBot := by
          have hpos : 0 < δ ^ 2 / 2 := by positivity
          have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (δ ^ 2 / 2)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hpos
          have ht' : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 2 * δ ^ 2) atTop atTop :=
            ht.congr fun _ => by ring
          exact (tendsto_neg_atBot_iff.mpr ht').congr fun _ => by ring
        simpa using ((Real.tendsto_exp_atBot.comp h1).mul_const (Real.sqrt 2)).const_mul
          (2 * (M + 1))
      refine squeeze_zero (fun n => mul_nonneg (by positivity)
        (setIntegral_nonneg hms fun _ _ => by positivity)) (fun n => ?_) hsub
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hhalf : ∫ u : ℝ, Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          Real.exp (-(((n : ℝ) + 1) / 2) * u ^ 2) = Real.sqrt 2 := by
        rw [integral_const_mul, integral_gaussian (((n : ℝ) + 1) / 2),
          ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp
      calc
        ∫ u in {u : ℝ | δ ≤ |u|}, K n u
          ≤ ∫ u in {u : ℝ | δ ≤ |u|},
              Real.exp (-(((n : ℝ) + 1) / 2) * δ ^ 2) *
                (Real.sqrt (((n : ℝ) + 1) / Real.pi) *
                  Real.exp (-(((n : ℝ) + 1) / 2) * u ^ 2)) := by
            refine setIntegral_mono_on
              (((integrable_exp_neg_mul_sq hn).const_mul _).integrableOn)
              ((((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul
                _).integrableOn) hms fun u hu => ?_
            change δ ≤ |u| at hu
            simp only [K]
            rw [mul_left_comm, ← Real.exp_add]
            gcongr
            have : δ ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs u]
            nlinarith
        _ ≤ ∫ u : ℝ, Real.exp (-(((n : ℝ) + 1) / 2) * δ ^ 2) *
              (Real.sqrt (((n : ℝ) + 1) / Real.pi) *
                Real.exp (-(((n : ℝ) + 1) / 2) * u ^ 2)) :=
            setIntegral_le_integral
              (((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _)
              (Eventually.of_forall fun _ => by positivity)
        _ = Real.exp (-(((n : ℝ) + 1) / 2) * δ ^ 2) * Real.sqrt 2 := by
            rw [integral_const_mul, hhalf]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    have hKi : Integrable (K n) volume := (integrable_exp_neg_mul_sq hnpos).const_mul _
    have hch : ∫ x₀ : ℝ, K n (x - x₀) * φ x₀ = ∫ u : ℝ, K n u * φ (x - u) := by
      have := integral_sub_left_eq_self (fun u => K n u * φ (x - u)) volume x
      simpa only [sub_sub_cancel] using this
    have hi1 : Integrable (fun u => K n u * φ (x - u)) volume := by
      refine (hKi.mul_const M).mono' (by unfold K; fun_prop)
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    have hdiff : (∫ x₀ : ℝ, K n (x - x₀) * φ x₀) - φ x =
        ∫ u : ℝ, K n u * (φ (x - u) - φ x) := by
      have hsub := (integral_sub hi1 (hKi.mul_const (φ x))).symm
      calc
        (∫ x₀ : ℝ, K n (x - x₀) * φ x₀) - φ x
          = (∫ u : ℝ, K n u * φ (x - u)) - (∫ u : ℝ, K n u * φ x) := by
              rw [hch, integral_mul_const, hK_int n, one_mul]
        _ = ∫ u : ℝ, (K n u * φ (x - u) - K n u * φ x) := hsub
        _ = ∫ u : ℝ, K n u * (φ (x - u) - φ x) :=
              integral_congr_ae (Eventually.of_forall fun u => by ring)
    rw [Real.dist_eq, hdiff]
    have hpt_bd : ∀ u : ℝ, |K n u * (φ (x - u) - φ x)| ≤
        K n u * (ε / 2) + ({u : ℝ | δ ≤ |u|}).indicator (fun v => 2 * (M + 1) * K n v) u := by
      intro u
      have hK0 : 0 ≤ K n u := by positivity
      rw [abs_mul, abs_of_nonneg hK0]
      by_cases hu : u ∈ {v : ℝ | δ ≤ |v|}
      · rw [indicator_of_mem hu]
        change δ ≤ |u| at hu
        have h1 : |φ (x - u)| ≤ M := by simpa using hM (x - u)
        have h2 : |φ x| ≤ M := by simpa using hM x
        have : |φ (x - u) - φ x| ≤ 2 * (M + 1) := (abs_sub _ _).trans (by linarith)
        nlinarith
      · rw [indicator_of_notMem hu, add_zero]
        change ¬ δ ≤ |u| at hu
        have hlt : dist (x - u) x < δ := by simpa [Real.dist_eq] using lt_of_not_ge hu
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hucδ hlt).le) hK0
    calc
      |∫ u : ℝ, K n u * (φ (x - u) - φ x)|
        ≤ ∫ u : ℝ, |K n u * (φ (x - u) - φ x)| := by
            simpa using norm_integral_le_integral_norm (fun u => K n u * (φ (x - u) - φ x))
      _ ≤ ∫ u : ℝ, (K n u * (ε / 2) +
            ({u : ℝ | δ ≤ |u|}).indicator (fun v => 2 * (M + 1) * K n v) u) :=
          integral_mono ((hi1.sub (hKi.mul_const (φ x))).norm.congr
              (Eventually.of_forall fun u => by
                change |K n u * φ (x - u) - K n u * φ x| = |K n u * (φ (x - u) - φ x)|
                rw [mul_sub]))
            ((hKi.mul_const (ε / 2)).add ((hKi.const_mul (2 * (M + 1))).indicator hms)) hpt_bd
      _ = (∫ u : ℝ, K n u) * (ε / 2) + 2 * (M + 1) * ∫ u in {u : ℝ | δ ≤ |u|}, K n u := by
          rw [integral_add (hKi.mul_const (ε / 2)) ((hKi.const_mul (2 * (M + 1))).indicator hms),
            integral_mul_const, integral_indicator hms, integral_const_mul (2 * (M + 1))]
      _ < ε / 2 + ε / 2 := by
          rw [hK_int n, one_mul]
          have hNn := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
            (setIntegral_nonneg hms fun _ _ => by positivity))] at hNn
          linarith
      _ = ε := by ring
  have hlim : Tendsto (fun n : ℕ => ∫ x : ℝ, (∫ x₀ : ℝ, K n (x - x₀) * φ x₀) • f x)
      atTop (𝓝 (∫ x : ℝ, φ x • f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * ‖f x‖) (fun n => ?_)
      (hf.norm.const_mul M) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (hpt x).smul_const (f x))
    · have hφi : Integrable φ volume := hφc.integrable_of_hasCompactSupport hφs
      have hc : Continuous (fun x : ℝ => ∫ x₀ : ℝ, K n (x - x₀) * φ x₀) :=
        continuous_of_dominated (fun _ => by unfold K; fun_prop)
          (fun x => Eventually.of_forall fun x₀ => by
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (by positivity)
                (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - x₀)])))
              (norm_nonneg _))
          (hφi.norm.const_mul (Real.sqrt (((n : ℝ) + 1) / Real.pi)))
          (Eventually.of_forall fun _ => by unfold K; fun_prop)
      exact hc.aestronglyMeasurable.smul hf.1
    · rw [norm_smul, Real.norm_eq_abs]
      have hnpos : 0 < (n : ℝ) + 1 := by positivity
      have hKi : Integrable (K n) volume := (integrable_exp_neg_mul_sq hnpos).const_mul _
      have hch : ∫ x₀ : ℝ, K n (x - x₀) * φ x₀ = ∫ u : ℝ, K n u * φ (x - u) := by
        simpa only [sub_sub_cancel] using
          integral_sub_left_eq_self (fun u => K n u * φ (x - u)) volume x
      have habs : |∫ x₀ : ℝ, K n (x - x₀) * φ x₀| ≤ M := by
        rw [hch]
        calc
          |∫ u : ℝ, K n u * φ (x - u)|
            ≤ ∫ u : ℝ, |K n u * φ (x - u)| := by
                simpa using norm_integral_le_integral_norm (fun u => K n u * φ (x - u))
          _ ≤ ∫ u : ℝ, K n u * M :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (hKi.mul_const M) (Eventually.of_forall fun u => by
                  dsimp only
                  rw [abs_mul, abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left (by simpa using hM (x - u)) (by positivity))
          _ = M := by rw [integral_mul_const, hK_int n, one_mul]
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  simp_rw [hKn_zero] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

private lemma fourier_zero_ae_zero_2d {F : ℝ × ℝ → ℂ} (hF : Integrable F volume)
    (hfour : ∀ b₁ b₂ : ℝ,
      ∫ z : ℝ × ℝ, Complex.exp ((b₁ * z.1 + b₂ * z.2 : ℂ) * Complex.I) * F z = 0) :
    F =ᵐ[volume] 0 := by
  rw [Measure.volume_eq_prod] at hF hfour ⊢
  have h1 : ∀ b₂ : ℝ, (fun x : ℝ =>
      ∫ y : ℝ, Complex.exp ((b₂ * y : ℂ) * Complex.I) * F (x, y)) =ᵐ[volume] 0 := by
    intro b₂
    have hFb : Integrable (fun z : ℝ × ℝ =>
        Complex.exp ((b₂ * z.2 : ℂ) * Complex.I) * F z) (volume.prod volume) := by
      refine hF.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
      · have hc : Continuous (fun z : ℝ × ℝ => Complex.exp ((b₂ * z.2 : ℂ) * Complex.I)) := by
          fun_prop
        exact hc.aestronglyMeasurable.mul hF.1
      · have he : (b₂ * z.2 : ℂ) = ((b₂ * z.2 : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine fourier_zero_ae_zero_1d hFb.integral_prod_left fun b₁ => ?_
    have hprod : Integrable (fun z : ℝ × ℝ =>
        Complex.exp ((b₁ * z.1 + b₂ * z.2 : ℂ) * Complex.I) * F z) (volume.prod volume) := by
      refine hF.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
      · have hc : Continuous (fun z : ℝ × ℝ =>
            Complex.exp ((b₁ * z.1 + b₂ * z.2 : ℂ) * Complex.I)) := by fun_prop
        exact hc.aestronglyMeasurable.mul hF.1
      · have he : (b₁ * z.1 + b₂ * z.2 : ℂ) = ((b₁ * z.1 + b₂ * z.2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← hfour b₁ b₂, integral_prod _ hprod]
    congr 1 with x
    rw [← integral_const_mul]
    congr 1 with y
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hrat : ∀ᵐ x : ℝ, ∀ q : ℚ,
      ∫ y : ℝ, Complex.exp (((q : ℝ) * y : ℂ) * Complex.I) * F (x, y) = 0 :=
    ae_all_iff.mpr fun q => h1 (q : ℝ)
  have hall : ∀ᵐ x : ℝ, (fun y : ℝ => F (x, y)) =ᵐ[volume] 0 := by
    filter_upwards [hrat, hF.prod_right_ae] with x hx hFx
    refine fourier_zero_ae_zero_1d hFx fun b₂ => ?_
    have hmem_cl : b₂ ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
      rw [Rat.denseRange_cast.closure_range]; trivial
    obtain ⟨_, hqmem, hqs⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    choose qs hqs_eq using hqmem
    have hqs' : Tendsto (fun n : ℕ => (qs n : ℝ)) atTop (𝓝 b₂) := by
      simpa only [hqs_eq] using hqs
    have ht : Tendsto (fun n : ℕ =>
        ∫ y : ℝ, Complex.exp (((qs n : ℝ) * y : ℂ) * Complex.I) * F (x, y))
        atTop (𝓝 (∫ y : ℝ, Complex.exp ((b₂ * y : ℂ) * Complex.I) * F (x, y))) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖F (x, y)‖) (fun n => ?_)
        hFx.norm (fun k => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      · have hc : Continuous (fun y : ℝ => Complex.exp (((qs n : ℝ) * y : ℂ) * Complex.I)) := by
          fun_prop
        exact hc.aestronglyMeasurable.mul hFx.1
      · have he : ((qs k : ℝ) : ℂ) * (y : ℂ) = (((qs k : ℝ) * y : ℝ) : ℂ) :=
          (Complex.ofReal_mul _ _).symm
        rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
      · have hc : Continuous (fun r : ℝ => Complex.exp ((r * y : ℂ) * Complex.I) * F (x, y)) := by
          fun_prop
        exact (hc.tendsto b₂).comp hqs'
    simp_rw [hx] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  obtain ⟨G, hGm, hFG⟩ := hF.1.aemeasurable
  have hGcur : ∀ᵐ x : ℝ, (fun y : ℝ => G (x, y)) =ᵐ[volume] 0 := by
    filter_upwards [hall, Measure.ae_ae_of_ae_prod hFG.symm] with x hx hgx
    exact Filter.EventuallyEq.trans hgx hx
  have hG0 : G =ᵐ[volume.prod volume] 0 := by
    change ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), G z = 0
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hGm measurable_const)]
    exact hGcur
  exact hFG.trans hG0

private lemma polar_lintegral_pos {f : ℝ × ℝ → ℂ} (hf : Measurable f)
    (hpos : 0 < ∫⁻ w : ℝ × ℝ, ‖f w‖ₑ) {z : ℝ × ℝ} (hz : z ≠ 0) :
    0 < ∫⁻ sv : ℝ, ∫⁻ θ in Ioc (-Real.pi) Real.pi,
      ENNReal.ofReal (Real.exp (2 * sv)) * ‖f (dilRot ⟨sv, θ⟩ z)‖ₑ := by
  let ζ : ℂ := ⟨z.1, z.2⟩
  have hζ : ζ ≠ 0 := fun h0 => hz (Prod.ext (congrArg Complex.re h0) (congrArg Complex.im h0))
  let r₀ : ℝ := ‖ζ‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hζ
  let α : ℝ := ζ.arg
  have hcos : r₀ * Real.cos α = z.1 := Complex.norm_mul_cos_arg ζ
  have hsin : r₀ * Real.sin α = z.2 := Complex.norm_mul_sin_arg ζ
  have hdil : ∀ sv θ : ℝ, dilRot ⟨sv, θ⟩ z =
      (Real.exp (sv + Real.log r₀) * Real.cos (θ + α),
       Real.exp (sv + Real.log r₀) * Real.sin (θ + α)) := by
    intro sv θ
    ext
    · simp only [dilRot, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dilRotFun,
        Real.exp_add, Real.exp_log hr₀, Real.cos_add]
      rw [← hcos, ← hsin]; ring
    · simp only [dilRot, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dilRotFun,
        Real.exp_add, Real.exp_log hr₀, Real.sin_add]
      rw [← hcos, ← hsin]; ring
  have hper : ∀ sv : ℝ,
      ∫⁻ θ in Ioc (-Real.pi) Real.pi, ‖f (dilRot ⟨sv, θ⟩ z)‖ₑ =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ‖f (Real.exp (sv + Real.log r₀) * Real.cos θ,
              Real.exp (sv + Real.log r₀) * Real.sin θ)‖ₑ := by
    intro sv
    let g : ℝ → ℝ≥0∞ := fun θ =>
      ‖f (Real.exp (sv + Real.log r₀) * Real.cos θ,
          Real.exp (sv + Real.log r₀) * Real.sin θ)‖ₑ
    have hgm : Measurable g := hf.enorm.comp (by fun_prop)
    have hgper : Function.Periodic g (2 * Real.pi) := fun θ => by
      simp only [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have h1 : ∫⁻ θ in Ioc (-Real.pi) Real.pi, ‖f (dilRot ⟨sv, θ⟩ z)‖ₑ =
        ∫⁻ θ in Ioc (-Real.pi) Real.pi, g (θ + α) :=
      setLIntegral_congr_fun measurableSet_Ioc fun θ _ => by simp only [g, hdil]
    have h2 : ∫⁻ θ in Ioc (-Real.pi) Real.pi, g (θ + α) =
        ∫⁻ θ in Ioc (-Real.pi + α) (Real.pi + α), g θ := by
      have hs := lintegral_add_right_eq_self (μ := volume)
        ((Ioc (-Real.pi + α) (Real.pi + α)).indicator g) α
      rw [← lintegral_indicator measurableSet_Ioc,
        ← lintegral_indicator measurableSet_Ioc, ← hs]
      congr 1 with θ
      by_cases hθ : θ ∈ Ioc (-Real.pi) Real.pi
      · have hθ' : θ + α ∈ Ioc (-Real.pi + α) (Real.pi + α) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        simp [hθ, hθ']
      · have hθ' : θ + α ∉ Ioc (-Real.pi + α) (Real.pi + α) := fun hc =>
          hθ ⟨by linarith [hc.1], by linarith [hc.2]⟩
        simp [hθ, hθ']
    have hα_lo : -Real.pi < α := Complex.neg_pi_lt_arg ζ
    have hα_hi : α ≤ Real.pi := Complex.arg_le_pi ζ
    have hsh2pi : ∀ a b : ℝ,
        ∫⁻ θ in Ioc a b, g θ = ∫⁻ θ in Ioc (a + 2 * Real.pi) (b + 2 * Real.pi), g θ := by
      intro a b
      have hs := lintegral_add_right_eq_self (μ := volume)
        ((Ioc (a + 2 * Real.pi) (b + 2 * Real.pi)).indicator g) (2 * Real.pi)
      rw [← lintegral_indicator measurableSet_Ioc,
        ← lintegral_indicator measurableSet_Ioc, ← hs]
      congr 1 with θ
      by_cases hθ : θ ∈ Ioc a b
      · have hθ' : θ + 2 * Real.pi ∈ Ioc (a + 2 * Real.pi) (b + 2 * Real.pi) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        simp [hθ, hθ', hgper θ]
      · have hθ' : θ + 2 * Real.pi ∉ Ioc (a + 2 * Real.pi) (b + 2 * Real.pi) := fun hc =>
          hθ ⟨by linarith [hc.1], by linarith [hc.2]⟩
        simp [hθ, hθ']
    have h3 : ∫⁻ θ in Ioc (-Real.pi + α) (Real.pi + α), g θ =
        ∫⁻ θ in Ioc (-Real.pi) Real.pi, g θ := by
      rcases le_or_gt 0 α with hα0 | hα0
      · have hu1 : Ioc (-Real.pi + α) (Real.pi + α) =
            Ioc (-Real.pi + α) Real.pi ∪ Ioc Real.pi (Real.pi + α) :=
          (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
        have hu2 : Ioc (-Real.pi) Real.pi =
            Ioc (-Real.pi) (-Real.pi + α) ∪ Ioc (-Real.pi + α) Real.pi :=
          (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
        have hd1 : Disjoint (Ioc (-Real.pi + α) Real.pi) (Ioc Real.pi (Real.pi + α)) :=
          Ioc_disjoint_Ioc_of_le le_rfl
        have hd2 : Disjoint (Ioc (-Real.pi) (-Real.pi + α)) (Ioc (-Real.pi + α) Real.pi) :=
          Ioc_disjoint_Ioc_of_le le_rfl
        rw [hu1, hu2, lintegral_union measurableSet_Ioc hd1,
          lintegral_union measurableSet_Ioc hd2, hsh2pi (-Real.pi) (-Real.pi + α)]
        have ha1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
        have ha2 : -Real.pi + α + 2 * Real.pi = Real.pi + α := by ring
        rw [ha1, ha2, add_comm]
      · have hu1 : Ioc (-Real.pi + α) (Real.pi + α) =
            Ioc (-Real.pi + α) (-Real.pi) ∪ Ioc (-Real.pi) (Real.pi + α) :=
          (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
        have hu2 : Ioc (-Real.pi) Real.pi =
            Ioc (-Real.pi) (Real.pi + α) ∪ Ioc (Real.pi + α) Real.pi :=
          (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
        have hd1 : Disjoint (Ioc (-Real.pi + α) (-Real.pi)) (Ioc (-Real.pi) (Real.pi + α)) :=
          Ioc_disjoint_Ioc_of_le le_rfl
        have hd2 : Disjoint (Ioc (-Real.pi) (Real.pi + α)) (Ioc (Real.pi + α) Real.pi) :=
          Ioc_disjoint_Ioc_of_le le_rfl
        rw [hu1, hu2, lintegral_union measurableSet_Ioc hd1,
          lintegral_union measurableSet_Ioc hd2, hsh2pi (-Real.pi + α) (-Real.pi)]
        have ha1 : -Real.pi + α + 2 * Real.pi = Real.pi + α := by ring
        have ha2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
        rw [ha1, ha2, add_comm]
    have h4 : ∫⁻ θ in Ioc (-Real.pi) Real.pi, g θ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, g θ :=
      (setLIntegral_congr Ioo_ae_eq_Ioc).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hval : ∫⁻ sv : ℝ, ∫⁻ θ in Ioc (-Real.pi) Real.pi,
      ENNReal.ofReal (Real.exp (2 * sv)) * ‖f (dilRot ⟨sv, θ⟩ z)‖ₑ =
      ENNReal.ofReal ((r₀ ^ 2)⁻¹) * ∫⁻ w : ℝ × ℝ, ‖f w‖ₑ := by
    have hstep1 : ∀ sv : ℝ,
        ∫⁻ θ in Ioc (-Real.pi) Real.pi,
            ENNReal.ofReal (Real.exp (2 * sv)) * ‖f (dilRot ⟨sv, θ⟩ z)‖ₑ =
          ENNReal.ofReal ((r₀ ^ 2)⁻¹) *
            (ENNReal.ofReal (Real.exp (2 * (sv + Real.log r₀))) *
              ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                ‖f (Real.exp (sv + Real.log r₀) * Real.cos θ,
                    Real.exp (sv + Real.log r₀) * Real.sin θ)‖ₑ) := by
      intro sv
      have hmθ : Measurable (fun θ : ℝ => ‖f (dilRot ⟨sv, θ⟩ z)‖ₑ) :=
        hf.enorm.comp (by
          simp only [dilRot, dilRotFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          fun_prop)
      rw [lintegral_const_mul (ENNReal.ofReal (Real.exp (2 * sv))) hmθ,
        hper sv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_add, Real.exp_add, show Real.exp (2 * Real.log r₀) = r₀ ^ 2 by
        rw [two_mul, Real.exp_add, Real.exp_log hr₀, sq]]
      field_simp
    simp_rw [hstep1]
    let Φ : ℝ → ℝ≥0∞ := fun s =>
      ENNReal.ofReal (Real.exp (2 * s)) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ‖f (Real.exp s * Real.cos θ, Real.exp s * Real.sin θ)‖ₑ
    have hΦm : Measurable Φ :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        ((hf.enorm.comp (show Measurable fun p : ℝ × ℝ =>
          (Real.exp p.1 * Real.cos p.2, Real.exp p.1 * Real.sin p.2) by
            fun_prop)).lintegral_prod_right')
    have hΦs : Measurable (fun sv : ℝ => Φ (sv + Real.log r₀)) :=
      hΦm.comp (measurable_id.add_const (Real.log r₀))
    rw [lintegral_const_mul (ENNReal.ofReal ((r₀ ^ 2)⁻¹)) hΦs]
    congr 1
    change ∫⁻ sv : ℝ, Φ (sv + Real.log r₀) = ∫⁻ w : ℝ × ℝ, ‖f w‖ₑ
    rw [lintegral_add_right_eq_self Φ (Real.log r₀)]
    have hpolar := (lintegral_comp_polarCoord_symm (fun w => ‖f w‖ₑ)).symm
    rw [hpolar, polarCoord_target, Measure.volume_eq_prod]
    let Ψ : ℝ → ℝ≥0∞ := fun r =>
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ‖f (r * Real.cos θ, r * Real.sin θ)‖ₑ
    have hRHS : ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * ‖f (polarCoord.symm p)‖ₑ = ∫⁻ r in Ioi (0 : ℝ), Ψ r := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        dsimp only [Ψ]
        have hmθ : Measurable (fun θ : ℝ => (r * Real.cos θ, r * Real.sin θ)) := by fun_prop
        change ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r * ‖f (r * Real.cos θ, r * Real.sin θ)‖ₑ = _
        exact lintegral_const_mul _ (hf.enorm.comp hmθ)
      · have hmp : Measurable (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
          fun_prop
        exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          (hf.enorm.comp hmp)).aemeasurable
    clear hpolar
    trans ∫⁻ r in Ioi (0 : ℝ), Ψ r
    · have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
        simp [Real.range_exp]
      have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
        (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt) Real.exp_injective.injOn Ψ
      rw [himg, Measure.restrict_univ] at hcov
      rw [hcov]
      congr 1 with s
      simp only [Φ, Ψ, abs_of_pos (Real.exp_pos s), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos s).le, ← Real.exp_add, two_mul]
    · exact hRHS.symm
  rw [hval]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos.ne'

lemma isIrreducibleRep_caffRep : OMA.S_mo_410472.IsIrreducibleRep caffRep := by
  refine ⟨?_, ?_⟩
  · by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton 𝓗 := hnt
    exact not_finiteDimensional_H inferInstance
  · intro S hSc hSinv
    have : CompleteSpace S := hSc.completeSpace_coe
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      rw [← S.orthogonal_eq_bot_iff]
      obtain ⟨f, hfS, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      by_contra horth
      obtain ⟨h, hhO, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
      obtain ⟨fm, hfm_meas, hfm_ae⟩ := (Lp.aestronglyMeasurable f).aemeasurable
      obtain ⟨hm, hhm_meas, hhm_ae⟩ := (Lp.aestronglyMeasurable h).aemeasurable
      have hae : ∀ u : ℂ, ∀ᵐ z : ℝ × ℝ, ‖hm z‖ₑ * ‖fm (dilRot u z)‖ₑ = 0 := by
        intro u
        have hfu : MemLp (fun z => f (dilRot u z)) 2 volume := by
          have hm1 := memLp_actRaw ⟨u, 0⟩ (Lp.memLp f)
          have heq : (fun z => f (dilRot u z)) =
              fun z => (Real.exp (-u.re) : ℂ) * actRaw ⟨u, 0⟩ f z := by
            ext z
            simp only [actRaw, phase, phaseVal, Complex.zero_re, Complex.zero_im, zero_mul,
              sub_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, ← mul_assoc,
              ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
              Complex.ofReal_one, one_mul]
          rw [heq]
          exact hm1.const_mul (Real.exp (-u.re) : ℂ)
        have hint : Integrable (fun z : ℝ × ℝ =>
            starRingEnd ℂ (h z) * f (dilRot u z)) volume := by
          have := (Lp.memLp h).star.integrable_mul hfu
          exact this.congr (Eventually.of_forall fun z => rfl)
        have hzero : (fun z : ℝ × ℝ =>
            starRingEnd ℂ (h z) * f (dilRot u z)) =ᵐ[volume] 0 := by
          refine fourier_zero_ae_zero_2d hint fun b₁ b₂ => ?_
          let g : CAff := ⟨u, ⟨b₁, -b₂⟩⟩
          have hinner : inner ℂ h (caffRep g f) = 0 := by
            rw [← inner_eq_zero_symm]
            exact (Submodule.mem_orthogonal S h).mp hhO (caffRep g f) (hSinv g f hfS)
          rw [L2.inner_def] at hinner
          have hcongr : ∫ z : ℝ × ℝ, inner ℂ (h z) ((caffRep g f : 𝓗) z) =
              (Real.exp u.re : ℂ) * ∫ z : ℝ × ℝ,
                Complex.exp ((b₁ * z.1 + b₂ * z.2 : ℂ) * Complex.I) *
                  (starRingEnd ℂ (h z) * f (dilRot u z)) := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [caffRep_coeFn g f] with z hz
            rw [hz]
            simp only [RCLike.inner_apply, actRaw, phase, phaseVal, g]
            push_cast; ring
          rw [hcongr] at hinner
          have hne : (Real.exp u.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
          exact (mul_eq_zero.mp hinner).resolve_left hne
        filter_upwards [hzero, hhm_ae, comp_dilRot_ae_eq u hfm_ae] with z hz hhz hfz
        dsimp only [Pi.zero_apply] at hz hfz
        rw [← hhz, ← hfz]
        have : ‖starRingEnd ℂ (h z) * f (dilRot u z)‖ = 0 := by rw [hz, norm_zero]
        rw [norm_mul, RingHomIsometric.norm_map] at this
        rcases mul_eq_zero.mp this with h1 | h2
        · simp [norm_eq_zero.mp h1]
        · simp [norm_eq_zero.mp h2]
      have htot : ∫⁻ z : ℝ × ℝ, ‖hm z‖ₑ *
          (∫⁻ sv : ℝ, ∫⁻ θ in Ioc (-Real.pi) Real.pi,
            ENNReal.ofReal (Real.exp (2 * sv)) * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ) = 0 := by
        have hmeas3 : Measurable (fun q : ℝ × ℝ × (ℝ × ℝ) =>
            ENNReal.ofReal (Real.exp (2 * q.1)) *
              (‖hm q.2.2‖ₑ * ‖fm (dilRot ⟨q.1, q.2.1⟩ q.2.2)‖ₑ)) := by
          have hd : Measurable (fun q : ℝ × ℝ × (ℝ × ℝ) => dilRot ⟨q.1, q.2.1⟩ q.2.2) := by
            simp only [dilRot, dilRotFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
            fun_prop
          exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
            ((hhm_meas.enorm.comp (measurable_snd.comp measurable_snd)).mul
              (hfm_meas.enorm.comp hd))
        calc
          ∫⁻ z : ℝ × ℝ, ‖hm z‖ₑ *
              (∫⁻ sv : ℝ, ∫⁻ θ in Ioc (-Real.pi) Real.pi,
                ENNReal.ofReal (Real.exp (2 * sv)) * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ)
            = ∫⁻ z : ℝ × ℝ, ∫⁻ sv : ℝ, ∫⁻ θ in Ioc (-Real.pi) Real.pi,
                ENNReal.ofReal (Real.exp (2 * sv)) *
                  (‖hm z‖ₑ * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ) := by
              congr 1 with z
              rw [← lintegral_const_mul _ (by
                have h2 : Measurable (fun p : ℝ × ℝ =>
                    ENNReal.ofReal (Real.exp (2 * p.1)) * ‖fm (dilRot ⟨p.1, p.2⟩ z)‖ₑ) :=
                  (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
                    (hfm_meas.enorm.comp (by
                      simp only [dilRot, dilRotFun, LinearEquiv.coe_mk, LinearMap.coe_mk,
                        AddHom.coe_mk]
                      fun_prop))
                exact h2.lintegral_prod_right')]
              congr 1 with sv
              have hmθ : Measurable (fun θ : ℝ =>
                  ENNReal.ofReal (Real.exp (2 * sv)) * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ) :=
                measurable_const.mul (hfm_meas.enorm.comp (by
                  simp only [dilRot, dilRotFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                  fun_prop))
              rw [← lintegral_const_mul (‖hm z‖ₑ) hmθ]
              refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ => by ring
          _ = ∫⁻ sv : ℝ, ∫⁻ z : ℝ × ℝ, ∫⁻ θ in Ioc (-Real.pi) Real.pi,
                ENNReal.ofReal (Real.exp (2 * sv)) *
                  (‖hm z‖ₑ * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ) := by
              refine lintegral_lintegral_swap ?_
              have h2 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
                  ENNReal.ofReal (Real.exp (2 * q.1.2)) *
                    (‖hm q.1.1‖ₑ * ‖fm (dilRot ⟨q.1.2, q.2⟩ q.1.1)‖ₑ)) :=
                hmeas3.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))
              have h3 : Measurable (Function.uncurry fun (z : ℝ × ℝ) (sv : ℝ) =>
                  ∫⁻ θ in Ioc (-Real.pi) Real.pi,
                    ENNReal.ofReal (Real.exp (2 * sv)) *
                      (‖hm z‖ₑ * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ)) := h2.lintegral_prod_right'
              exact h3.aemeasurable
          _ = ∫⁻ sv : ℝ, ∫⁻ θ in Ioc (-Real.pi) Real.pi, ∫⁻ z : ℝ × ℝ,
                ENNReal.ofReal (Real.exp (2 * sv)) *
                  (‖hm z‖ₑ * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ) := by
              congr 1 with sv
              refine lintegral_lintegral_swap ?_
              exact (hmeas3.comp (measurable_const.prodMk
                (measurable_snd.prodMk measurable_fst))).aemeasurable
          _ = 0 := by
              have hiz : ∀ (sv θ : ℝ), ∫⁻ z : ℝ × ℝ,
                  ENNReal.ofReal (Real.exp (2 * sv)) *
                    (‖hm z‖ₑ * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ) = 0 := fun sv θ => by
                calc
                  _ = ∫⁻ _ : ℝ × ℝ, (0 : ℝ≥0∞) := by
                      refine lintegral_congr_ae ?_
                      filter_upwards [hae ⟨sv, θ⟩] with z hz
                      rw [hz, mul_zero]
                  _ = 0 := lintegral_zero
              simp_rw [hiz, lintegral_zero]
      have hfpos : 0 < ∫⁻ w : ℝ × ℝ, ‖fm w‖ₑ := by
        by_contra hle
        push Not at hle
        have h0 : ∫⁻ w : ℝ × ℝ, ‖fm w‖ₑ = 0 := nonpos_iff_eq_zero.mp hle
        have hfm0 : (fun w => ‖fm w‖ₑ) =ᵐ[volume] 0 :=
          (lintegral_eq_zero_iff hfm_meas.enorm).mp h0
        apply hf0
        rw [Lp.ext_iff]
        filter_upwards [hfm_ae, hfm0, Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))]
          with w hw1 hw2 hw0
        rw [hw1, hw0, Pi.zero_apply]
        exact enorm_eq_zero.mp hw2
      have hfn_ae0 : (fun z : ℝ × ℝ => ‖hm z‖ₑ *
          (∫⁻ sv : ℝ, ∫⁻ θ in Ioc (-Real.pi) Real.pi,
            ENNReal.ofReal (Real.exp (2 * sv)) * ‖fm (dilRot ⟨sv, θ⟩ z)‖ₑ)) =ᵐ[volume] 0 := by
        refine (lintegral_eq_zero_iff ?_).mp htot
        have h1 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
            ∫⁻ θ in Ioc (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.exp (2 * p.2)) * ‖fm (dilRot ⟨p.2, θ⟩ p.1)‖ₑ) := by
          have h2 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
              ENNReal.ofReal (Real.exp (2 * q.1.2)) * ‖fm (dilRot ⟨q.1.2, q.2⟩ q.1.1)‖ₑ) :=
            (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
              (hfm_meas.enorm.comp (by
                simp only [dilRot, dilRotFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                fun_prop))
          exact h2.lintegral_prod_right'
        exact hhm_meas.enorm.mul h1.lintegral_prod_right'
      have hne0 : ∀ᵐ z : ℝ × ℝ, z ≠ 0 := by
        rw [ae_iff]
        have : {z : ℝ × ℝ | ¬ z ≠ 0} = {(0 : ℝ × ℝ)} := by ext z; simp
        rw [this]; simp
      apply hh0
      rw [Lp.ext_iff]
      filter_upwards [hhm_ae, hfn_ae0, hne0, Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))]
        with z hz1 hz2 hz0 hlp0
      dsimp only [Pi.zero_apply] at hz2
      rw [hz1, hlp0, Pi.zero_apply]
      have hp := (polar_lintegral_pos hfm_meas hfpos hz0).ne'
      exact enorm_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_right hp)

/-! ### 6. The smooth Gaussian unit vector `v₀` -/

private noncomputable def vRaw (z : ℝ × ℝ) : ℂ :=
  ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2) / 2) : ℝ)

private lemma poly_gauss_integrable (a : ℝ) (ha : 0 < a) (m : ℕ) :
    Integrable (fun t : ℝ => |t| ^ m * Real.exp (-a * t ^ 2)) volume := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hpow : ∀ t : ℝ, |t| ^ m * Real.exp (-(a / 2) * t ^ 2) ≤
      ((m : ℝ) / (a / 2) + 1) ^ m := by
    intro t
    by_cases hm : m = 0
    · subst hm
      simp only [pow_zero, one_mul]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t))
    · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      by_cases ht : |t| ≤ 1
      · have h1' : |t| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
        have h2' : Real.exp (-(a / 2) * t ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        have h3' : (1 : ℝ) ≤ ((m : ℝ) / (a / 2) + 1) ^ m :=
          one_le_pow₀ (by linarith [show 0 ≤ (m : ℝ) / (a / 2) by positivity])
        exact (mul_le_one₀ h1' (by positivity) h2').trans h3'
      · push Not at ht
        have htsq : |t| ≤ t ^ 2 := by nlinarith [sq_abs t]
        have hexp : (a / 2) / (m : ℝ) * |t| ≤ Real.exp ((a / 2) / (m : ℝ) * t ^ 2) :=
          (by have : (a / 2) / (m : ℝ) * |t| ≤ (a / 2) / (m : ℝ) * t ^ 2 :=
                mul_le_mul_of_nonneg_left htsq (by positivity)
              linarith : (a / 2) / (m : ℝ) * |t| ≤ (a / 2) / (m : ℝ) * t ^ 2 + 1).trans
            (Real.add_one_le_exp _)
        have hmpow : ((a / 2) / (m : ℝ)) ^ m * |t| ^ m ≤ Real.exp ((a / 2) * t ^ 2) := by
          calc
            ((a / 2) / (m : ℝ)) ^ m * |t| ^ m
              = ((a / 2) / (m : ℝ) * |t|) ^ m := (mul_pow _ _ _).symm
            _ ≤ (Real.exp ((a / 2) / (m : ℝ) * t ^ 2)) ^ m :=
                pow_le_pow_left₀ (by positivity) hexp m
            _ = Real.exp ((a / 2) * t ^ 2) := by
                rw [← Real.exp_nat_mul]; congr 1; field_simp
        have hmul := mul_le_mul_of_nonneg_right hmpow (Real.exp_pos (-(a / 2) * t ^ 2)).le
        rw [← Real.exp_add, show a / 2 * t ^ 2 + -(a / 2) * t ^ 2 = 0 by ring,
          Real.exp_zero] at hmul
        have hcpos : 0 < ((a / 2) / (m : ℝ)) ^ m := by positivity
        have hle1 : |t| ^ m * Real.exp (-(a / 2) * t ^ 2) ≤ ((m : ℝ) / (a / 2)) ^ m := by
          have hc : ((m : ℝ) / (a / 2)) ^ m * ((a / 2) / (m : ℝ)) ^ m = 1 := by
            rw [← mul_pow, div_mul_div_cancel₀ (by positivity), div_self hm_pos.ne', one_pow]
          have h2 := mul_le_mul_of_nonneg_left hmul
            (pow_nonneg (show 0 ≤ (m : ℝ) / (a / 2) by positivity) m)
          rwa [← mul_assoc, ← mul_assoc, hc, one_mul, mul_one] at h2
        exact hle1.trans (pow_le_pow_left₀ (by positivity) (by linarith) m)
  refine (h1.const_mul (((m : ℝ) / (a / 2) + 1) ^ m)).mono' (by fun_prop)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsplit : Real.exp (-a * t ^ 2) =
      Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpow t) (by positivity)

private lemma poly_gauss_integrable_2d (a : ℝ) (ha : 0 < a) (m n : ℕ) :
    Integrable (fun z : ℝ × ℝ =>
      |z.1| ^ m * |z.2| ^ n * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2))) volume := by
  rw [Measure.volume_eq_prod]
  have heq : (fun z : ℝ × ℝ => |z.1| ^ m * |z.2| ^ n * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2))) =
      fun z : ℝ × ℝ =>
        (|z.1| ^ m * Real.exp (-a * z.1 ^ 2)) * (|z.2| ^ n * Real.exp (-a * z.2 ^ 2)) := by
    ext z; rw [mul_add, Real.exp_add]; ring
  rw [heq]
  exact (poly_gauss_integrable a ha m).mul_prod (poly_gauss_integrable a ha n)

private lemma integral_vRaw_norm_sq : ∫ z : ℝ × ℝ, ‖vRaw z‖ ^ 2 = 1 := by
  have hpt : ∀ z : ℝ × ℝ, ‖vRaw z‖ ^ 2 =
      Real.pi⁻¹ * (Real.exp (-(1 : ℝ) * (z.1 - 1) ^ 2) * Real.exp (-(1 : ℝ) * z.2 ^ 2)) := by
    intro z
    simp only [vRaw, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
    congr 1; rw [← Real.exp_add]; congr 1; ring
  simp_rw [hpt]
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ => Real.exp (-(1 : ℝ) * (x - 1) ^ 2))
      (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)),
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) 1,
    integral_gaussian 1, div_one, ← sq, Real.sq_sqrt Real.pi_pos.le,
    inv_mul_cancel₀ Real.pi_ne_zero]

private lemma integrable_vRaw_norm_sq : Integrable (fun z : ℝ × ℝ => ‖vRaw z‖ ^ 2) volume := by
  have hpt : (fun z : ℝ × ℝ => ‖vRaw z‖ ^ 2) = fun z : ℝ × ℝ =>
      Real.pi⁻¹ * (Real.exp (-(1 : ℝ) * (z.1 - 1) ^ 2) * Real.exp (-(1 : ℝ) * z.2 ^ 2)) := by
    ext z
    simp only [vRaw, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
    congr 1; rw [← Real.exp_add]; congr 1; ring
  rw [hpt, Measure.volume_eq_prod]
  have hx : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * (x - 1) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).comp_sub_right 1
  exact (hx.mul_prod (integrable_exp_neg_mul_sq one_pos)).const_mul _

private lemma memLp_vRaw : MemLp vRaw 2 volume :=
  (memLp_two_iff_integrable_sq_norm (by unfold vRaw; fun_prop)).mpr integrable_vRaw_norm_sq

private noncomputable def v₀ : 𝓗 := memLp_vRaw.toLp vRaw

private lemma v₀_coeFn : (v₀ : ℝ × ℝ → ℂ) =ᵐ[volume] vRaw :=
  MemLp.coeFn_toLp memLp_vRaw

private lemma norm_v₀ : ‖v₀‖ = 1 := by
  have hsq : ‖v₀‖ ^ 2 = 1 :=
    (integral_norm_sq_eq_norm_sq v₀ memLp_vRaw v₀_coeFn).trans integral_vRaw_norm_sq
  nlinarith [norm_nonneg v₀]

lemma v₀_ne_zero : v₀ ≠ 0 := by
  intro h; have := norm_v₀; rw [h, norm_zero] at this; norm_num at this

/-! ### 7. Smoothness of the orbit map `g ↦ caffRep g v₀` and its differential at `1` -/

private noncomputable def c2Basis : Fin 4 → ℂ × ℂ
  | 0 => (1, 0)
  | 1 => (Complex.I, 0)
  | 2 => (0, 1)
  | 3 => (0, Complex.I)

private noncomputable def c2Coord : Fin 4 → (ℂ × ℂ) →L[ℝ] ℝ
  | 0 => Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  | 1 => Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  | 2 => Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  | 3 => Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private lemma c2_decomp (q : ℂ × ℂ) : ∑ k : Fin 4, c2Coord k q • c2Basis k = q := by
  rw [Fin.sum_univ_four]
  ext <;> simp [c2Coord, c2Basis]

private lemma abs_c2Coord_le (k : Fin 4) (q : ℂ × ℂ) : |c2Coord k q| ≤ ‖q‖ := by
  fin_cases k
  · exact (Complex.abs_re_le_norm q.1).trans (norm_fst_le q)
  · exact (Complex.abs_im_le_norm q.1).trans (norm_fst_le q)
  · exact (Complex.abs_re_le_norm q.2).trans (norm_snd_le q)
  · exact (Complex.abs_im_le_norm q.2).trans (norm_snd_le q)

/-- Smooth-coefficient bivariate polynomial amplitudes `A p z = ∑ cᵢⱼ(p) z₁ⁱ z₂ʲ`. -/
private def IsSmoothPoly (A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ) : Prop :=
  ∃ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → (ℂ × ℂ) → ℂ),
    (∀ m ∈ s, ContDiff ℝ ∞ (c m)) ∧
    ∀ p z, A p z = ∑ m ∈ s, c m p * (z.1 : ℂ) ^ m.1 * (z.2 : ℂ) ^ m.2

private lemma isSmoothPoly_one : IsSmoothPoly (fun _ _ => (1 : ℂ)) :=
  ⟨{(0, 0)}, fun _ _ => 1, fun _ _ => contDiff_const, fun _ _ => by simp⟩

private lemma isSmoothPoly_add {A B : (ℂ × ℂ) → (ℝ × ℝ) → ℂ}
    (hA : IsSmoothPoly A) (hB : IsSmoothPoly B) :
    IsSmoothPoly (fun p z => A p z + B p z) := by
  classical
  rcases hA with ⟨sA, cA, hcA, hAe⟩
  rcases hB with ⟨sB, cB, hcB, hBe⟩
  refine ⟨sA ∪ sB,
    fun m p => (if m ∈ sA then cA m p else 0) + (if m ∈ sB then cB m p else 0),
    fun m _ => ?_, fun p z => ?_⟩
  · refine ContDiff.add ?_ ?_
    · by_cases h : m ∈ sA
      · simpa only [h, ↓reduceIte] using hcA m h
      · simpa only [h, ↓reduceIte] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℂ × ℂ => (0 : ℂ))
    · by_cases h : m ∈ sB
      · simpa only [h, ↓reduceIte] using hcB m h
      · simpa only [h, ↓reduceIte] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℂ × ℂ => (0 : ℂ))
  · simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right, ← hAe, ← hBe]

private lemma isSmoothPoly_mul_monom {ϕ : (ℂ × ℂ) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (a b : ℕ)
    {A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ} (hA : IsSmoothPoly A) :
    IsSmoothPoly (fun p z => A p z * (ϕ p * (z.1 : ℂ) ^ a * (z.2 : ℂ) ^ b)) := by
  classical
  rcases hA with ⟨s, c, hc, hAe⟩
  let sh : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun m => (m.1 + a, m.2 + b), fun m₁ m₂ h => by
      simp only [Prod.mk.injEq] at h; ext <;> omega⟩
  refine ⟨s.map sh, fun n p =>
      if n.1 ≥ a ∧ n.2 ≥ b then ϕ p * c (n.1 - a, n.2 - b) p else 0,
    fun n hn => ?_, fun p z => ?_⟩
  · rcases Finset.mem_map.mp hn with ⟨m, hm, rfl⟩
    have hcond : m.1 + a ≥ a ∧ m.2 + b ≥ b := ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩
    change ContDiff ℝ ∞ (fun p => if m.1 + a ≥ a ∧ m.2 + b ≥ b then
      ϕ p * c (m.1 + a - a, m.2 + b - b) p else 0)
    simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]
    exact hϕ.mul (hc m hm)
  · dsimp only
    rw [Finset.sum_map, hAe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcond : m.1 + a ≥ a ∧ m.2 + b ≥ b := ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩
    have hsh : sh m = (m.1 + a, m.2 + b) := rfl
    rw [hsh]
    dsimp only
    rw [if_pos hcond, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_add, pow_add]
    ring

private lemma isSmoothPoly_mul {A B : (ℂ × ℂ) → (ℝ × ℝ) → ℂ}
    (hA : IsSmoothPoly A) (hB : IsSmoothPoly B) :
    IsSmoothPoly (fun p z => A p z * B p z) := by
  classical
  rcases hB with ⟨s, c, hc, hBe⟩
  suffices ∀ t : Finset (ℕ × ℕ), (∀ m ∈ t, ContDiff ℝ ∞ (c m)) →
      IsSmoothPoly (fun p z => A p z * ∑ m ∈ t, c m p * (z.1 : ℂ) ^ m.1 * (z.2 : ℂ) ^ m.2) by
    simpa only [← hBe] using this s hc
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, fun _ _ => 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp⟩
  | @insert m t hmt ih =>
    intro hct
    simp_rw [Finset.sum_insert hmt, mul_add]
    exact isSmoothPoly_add
      (isSmoothPoly_mul_monom (hct m (Finset.mem_insert_self m t)) m.1 m.2 hA)
      (ih fun n hn => hct n (Finset.mem_insert_of_mem hn))

private lemma isSmoothPoly_dirDeriv (k : Fin 4) {A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ}
    (hA : IsSmoothPoly A) :
    IsSmoothPoly (fun p z => fderiv ℝ (fun q => A q z) p (c2Basis k)) := by
  rcases hA with ⟨s, c, hc, hAe⟩
  refine ⟨s, fun m p => fderiv ℝ (c m) p (c2Basis k), fun m hm => ?_, fun p z => ?_⟩
  · exact ((hc m hm).fderiv_right (by simp)).clm_apply contDiff_const
  · have hfn : (fun q => A q z) =
        fun q => ∑ m ∈ s, ((z.1 : ℂ) ^ m.1 * (z.2 : ℂ) ^ m.2) * c m q := by
      ext q; rw [hAe]; refine Finset.sum_congr rfl fun m _ => by ring
    have hfd : HasFDerivAt (fun q => A q z)
        (∑ m ∈ s, ((z.1 : ℂ) ^ m.1 * (z.2 : ℂ) ^ m.2) • fderiv ℝ (c m) p) p := by
      rw [hfn]
      refine HasFDerivAt.fun_sum fun m hm => ?_
      exact (((hc m hm).differentiable (by simp) p).hasFDerivAt.const_mul
        ((z.1 : ℂ) ^ m.1 * (z.2 : ℂ) ^ m.2))
    dsimp only
    rw [hfd.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_apply, smul_eq_mul]; ring

private noncomputable def psiRaw (p : ℂ × ℂ) (z : ℝ × ℝ) : ℂ :=
  actRaw ⟨p.1, p.2⟩ vRaw z

/-- Logarithmic directional derivatives `(∂_k psiRaw) / psiRaw` along the 4 real basis vectors. -/
private noncomputable def logDerivPsi : Fin 4 → (ℂ × ℂ) → (ℝ × ℝ) → ℂ
  | 0 => fun p z =>
      let w := dilRotFun p.1 z
      ((1 - (w.1 - 1) * w.1 - w.2 ^ 2 : ℝ) : ℂ)
  | 1 => fun p z =>
      let w := dilRotFun p.1 z
      ((-w.2 : ℝ) : ℂ)
  | 2 => fun _ z => Complex.I * (z.1 : ℂ)
  | 3 => fun _ z => -Complex.I * (z.2 : ℂ)

private lemma isSmoothPoly_logDerivPsi (k : Fin 4) : IsSmoothPoly (logDerivPsi k) := by
  have hconst : ∀ ϕ : (ℂ × ℂ) → ℂ, ContDiff ℝ ∞ ϕ → IsSmoothPoly (fun p _ => ϕ p) := fun ϕ hϕ =>
    ⟨{(0, 0)}, fun _ => ϕ, fun _ _ => hϕ, fun _ _ => by simp⟩
  have hz1 : IsSmoothPoly (fun _ z => (z.1 : ℂ)) :=
    ⟨{(1, 0)}, fun _ _ => 1, fun _ _ => contDiff_const, fun _ _ => by simp⟩
  have hz2 : IsSmoothPoly (fun _ z => (z.2 : ℂ)) :=
    ⟨{(0, 1)}, fun _ _ => 1, fun _ _ => contDiff_const, fun _ _ => by simp⟩
  have hw1 : IsSmoothPoly (fun p z => ((dilRotFun p.1 z).1 : ℂ)) := by
    have heq : (fun p : ℂ × ℂ => fun z : ℝ × ℝ => ((dilRotFun p.1 z).1 : ℂ)) =
        fun p z => ((Real.exp p.1.re * Real.cos p.1.im : ℝ) : ℂ) * (z.1 : ℂ) +
          ((-(Real.exp p.1.re * Real.sin p.1.im) : ℝ) : ℂ) * (z.2 : ℂ) := by
      ext p z; simp [dilRotFun]; ring
    rw [heq]
    have hre : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.re) :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.im) :=
      Complex.imCLM.contDiff.comp contDiff_fst
    exact isSmoothPoly_add
      (isSmoothPoly_mul (hconst _ (Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_exp.comp hre).mul (Real.contDiff_cos.comp him)))) hz1)
      (isSmoothPoly_mul (hconst _ (Complex.ofRealCLM.contDiff.comp
        (((Real.contDiff_exp.comp hre).mul (Real.contDiff_sin.comp him)).neg))) hz2)
  have hw2 : IsSmoothPoly (fun p z => ((dilRotFun p.1 z).2 : ℂ)) := by
    have heq : (fun p : ℂ × ℂ => fun z : ℝ × ℝ => ((dilRotFun p.1 z).2 : ℂ)) =
        fun p z => ((Real.exp p.1.re * Real.sin p.1.im : ℝ) : ℂ) * (z.1 : ℂ) +
          ((Real.exp p.1.re * Real.cos p.1.im : ℝ) : ℂ) * (z.2 : ℂ) := by
      ext p z; simp [dilRotFun]; ring
    rw [heq]
    have hre : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.re) :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.im) :=
      Complex.imCLM.contDiff.comp contDiff_fst
    exact isSmoothPoly_add
      (isSmoothPoly_mul (hconst _ (Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_exp.comp hre).mul (Real.contDiff_sin.comp him)))) hz1)
      (isSmoothPoly_mul (hconst _ (Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_exp.comp hre).mul (Real.contDiff_cos.comp him)))) hz2)
  have hneg : ∀ {A}, IsSmoothPoly A → IsSmoothPoly (fun p z => -A p z) := fun hA => by
    simpa using isSmoothPoly_mul (hconst (fun _ => -1) contDiff_const) hA
  fin_cases k
  · have heq : logDerivPsi 0 = fun p z =>
        (1 : ℂ) + (-(((dilRotFun p.1 z).1 : ℂ) + (-1)) * ((dilRotFun p.1 z).1 : ℂ)) +
          (-(((dilRotFun p.1 z).2 : ℂ) * ((dilRotFun p.1 z).2 : ℂ))) := by
      ext p z; simp [logDerivPsi]; ring
    change IsSmoothPoly (logDerivPsi 0)
    rw [heq]
    exact isSmoothPoly_add
      (isSmoothPoly_add isSmoothPoly_one
        (isSmoothPoly_mul (hneg (isSmoothPoly_add hw1 (hconst _ contDiff_const))) hw1))
      (hneg (isSmoothPoly_mul hw2 hw2))
  · change IsSmoothPoly (logDerivPsi 1)
    have heq : logDerivPsi 1 = fun p z => (-1 : ℂ) * ((dilRotFun p.1 z).2 : ℂ) := by
      ext p z; simp [logDerivPsi]
    rw [heq]; exact isSmoothPoly_mul (hconst _ contDiff_const) hw2
  · exact isSmoothPoly_mul (hconst _ contDiff_const) hz1
  · exact isSmoothPoly_mul (hconst _ contDiff_const) hz2

private lemma hasFDerivAt_psiRaw (p : ℂ × ℂ) (z : ℝ × ℝ) :
    HasFDerivAt (fun q : ℂ × ℂ => psiRaw q z)
      (∑ k : Fin 4, (c2Coord k).smulRight (logDerivPsi k p z * psiRaw p z)) p := by
  let L0 := c2Coord 0
  let L1 := c2Coord 1
  let L2 := c2Coord 2
  let L3 := c2Coord 3
  have h0 : ∀ q : ℂ × ℂ, q.1.re = L0 q := fun _ => rfl
  have h1 : ∀ q : ℂ × ℂ, q.1.im = L1 q := fun _ => rfl
  have h2 : ∀ q : ℂ × ℂ, q.2.re = L2 q := fun _ => rfl
  have h3 : ∀ q : ℂ × ℂ, q.2.im = L3 q := fun _ => rfl
  let w1 : (ℂ × ℂ) → ℝ := fun q =>
    Real.exp (L0 q) * (Real.cos (L1 q) * z.1 - Real.sin (L1 q) * z.2)
  let w2 : (ℂ × ℂ) → ℝ := fun q =>
    Real.exp (L0 q) * (Real.sin (L1 q) * z.1 + Real.cos (L1 q) * z.2)
  have hw1 : HasFDerivAt w1 (w1 p • L0 + (-w2 p) • L1) p := by
    have ha : HasFDerivAt (fun q => Real.exp (L0 q)) (Real.exp (L0 p) • L0) p :=
      (Real.hasDerivAt_exp (L0 p)).comp_hasFDerivAt p L0.hasFDerivAt
    have hb : HasFDerivAt (fun q => Real.cos (L1 q) * z.1 - Real.sin (L1 q) * z.2)
        ((-(Real.sin (L1 p) * z.1) - Real.cos (L1 p) * z.2) • L1) p := by
      have hc := ((Real.hasDerivAt_cos (L1 p)).comp_hasFDerivAt p L1.hasFDerivAt).mul_const z.1
      have hs := ((Real.hasDerivAt_sin (L1 p)).comp_hasFDerivAt p L1.hasFDerivAt).mul_const z.2
      refine (hc.sub hs).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
      simp only [sub_apply, smul_apply, smul_eq_mul]; ring
    refine (ha.mul hb).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, w1, w2]; ring
  have hw2 : HasFDerivAt w2 (w2 p • L0 + w1 p • L1) p := by
    have ha : HasFDerivAt (fun q => Real.exp (L0 q)) (Real.exp (L0 p) • L0) p :=
      (Real.hasDerivAt_exp (L0 p)).comp_hasFDerivAt p L0.hasFDerivAt
    have hb : HasFDerivAt (fun q => Real.sin (L1 q) * z.1 + Real.cos (L1 q) * z.2)
        ((Real.cos (L1 p) * z.1 - Real.sin (L1 p) * z.2) • L1) p := by
      have hs := ((Real.hasDerivAt_sin (L1 p)).comp_hasFDerivAt p L1.hasFDerivAt).mul_const z.1
      have hc := ((Real.hasDerivAt_cos (L1 p)).comp_hasFDerivAt p L1.hasFDerivAt).mul_const z.2
      refine (hs.add hc).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    refine (ha.mul hb).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, w1, w2]; ring
  let G : (ℂ × ℂ) → ℝ := fun q => L0 q - ((w1 q - 1) ^ 2 + w2 q ^ 2) / 2
  have hG : HasFDerivAt G
      ((1 - (w1 p - 1) * w1 p - w2 p ^ 2) • L0 + (-w2 p) • L1) p := by
    have hq1 : HasFDerivAt (fun q => (w1 q - 1) ^ 2)
        ((2 * (w1 p - 1)) • (w1 p • L0 + (-w2 p) • L1)) p := by
      have hsq : (fun q => (w1 q - 1) ^ 2) = fun q => (w1 q - 1) * (w1 q - 1) :=
        funext fun q => sq _
      rw [hsq]
      refine ((hw1.sub_const 1).mul (hw1.sub_const 1)).congr_fderiv
        (ContinuousLinearMap.ext fun q => ?_)
      simp only [add_apply, smul_apply, smul_eq_mul]; dsimp only [w1, w2]; ring
    have hq2 : HasFDerivAt (fun q => w2 q ^ 2)
        ((2 * w2 p) • (w2 p • L0 + w1 p • L1)) p := by
      have hsq : (fun q => w2 q ^ 2) = fun q => w2 q * w2 q := funext fun q => sq _
      rw [hsq]
      refine (hw2.mul hw2).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hhalf : HasFDerivAt (fun q => ((w1 q - 1) ^ 2 + w2 q ^ 2) / 2)
        ((2⁻¹ : ℝ) • ((2 * (w1 p - 1)) • (w1 p • L0 + (-w2 p) • L1) +
          (2 * w2 p) • (w2 p • L0 + w1 p • L1))) p := by
      have hdiv : (fun q => ((w1 q - 1) ^ 2 + w2 q ^ 2) / 2) =
          fun q => ((w1 q - 1) ^ 2 + w2 q ^ 2) * (2⁻¹ : ℝ) := funext fun q => div_eq_mul_inv _ _
      rw [hdiv]
      refine ((hq1.add hq2).mul_const (2⁻¹ : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
      simp only [add_apply, smul_apply, smul_eq_mul]
    refine (L0.hasFDerivAt.sub hhalf).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    dsimp only [w1, w2]; ring
  let E : (ℂ × ℂ) → ℂ := fun q =>
    (G q : ℂ) + ((L2 q * z.1 - L3 q * z.2 : ℝ) : ℂ) * Complex.I
  have hE : HasFDerivAt E
      ((c2Coord 0).smulRight (logDerivPsi 0 p z) +
       (c2Coord 1).smulRight (logDerivPsi 1 p z) +
       (c2Coord 2).smulRight (logDerivPsi 2 p z) +
       (c2Coord 3).smulRight (logDerivPsi 3 p z)) p := by
    have hG' : HasFDerivAt (fun q => (G q : ℂ)) (Complex.ofRealCLM.comp
        ((1 - (w1 p - 1) * w1 p - w2 p ^ 2) • L0 + (-w2 p) • L1)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p hG
    have hP : HasFDerivAt (fun q => (L2 q * z.1 - L3 q * z.2 : ℝ))
        (z.1 • L2 - z.2 • L3) p := by
      refine ((L2.hasFDerivAt.mul_const z.1).sub (L3.hasFDerivAt.mul_const z.2)).congr_fderiv
        (ContinuousLinearMap.ext fun q => ?_)
      simp only [sub_apply, smul_apply, smul_eq_mul]
    have hP' : HasFDerivAt (fun q => ((L2 q * z.1 - L3 q * z.2 : ℝ) : ℂ) * Complex.I)
        ((z.1 • L2 - z.2 • L3).smulRight Complex.I) p := by
      refine ((Complex.ofRealCLM.hasFDerivAt.comp p hP).mul_const Complex.I).congr_fderiv
        (ContinuousLinearMap.ext fun q => ?_)
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        sub_apply, smul_apply, Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    refine (hG'.add hP').congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp only [logDerivPsi, dilRotFun, w1, w2, L0, L1, L2, L3, add_apply, sub_apply,
      smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
      Complex.real_smul, h0, h1, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one]
    ring
  have hform : ∀ q : ℂ × ℂ, psiRaw q z =
      ((Real.sqrt Real.pi)⁻¹ : ℂ) * Complex.exp (E q) := by
    intro q
    simp only [psiRaw, actRaw, phase, phaseVal, vRaw, dilRot, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, dilRotFun, E, G, w1, w2, h0, h1, h2, h3]
    have hexpG : Complex.exp ((L0 q -
          (((Real.exp (L0 q) * (Real.cos (L1 q) * z.1 - Real.sin (L1 q) * z.2) - 1) ^ 2 +
            (Real.exp (L0 q) * (Real.sin (L1 q) * z.1 +
              Real.cos (L1 q) * z.2)) ^ 2) / 2) : ℝ) : ℂ) =
        (Real.exp (L0 q) : ℂ) *
          (Real.exp (-((Real.exp (L0 q) * (Real.cos (L1 q) * z.1 - Real.sin (L1 q) * z.2) - 1) ^ 2 +
            (Real.exp (L0 q) * (Real.sin (L1 q) * z.1 + Real.cos (L1 q) * z.2)) ^ 2) / 2) : ℂ) := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    rw [Complex.exp_add, hexpG]
    push_cast; ring
  have heq_fn : (fun q : ℂ × ℂ => psiRaw q z) =
      fun q => ((Real.sqrt Real.pi)⁻¹ : ℂ) * Complex.exp (E q) := funext hform
  rw [heq_fn]
  have hexp := ((Complex.hasDerivAt_exp (E p)).comp_hasFDerivAt p hE).const_mul
    ((Real.sqrt Real.pi)⁻¹ : ℂ)
  refine (hexp).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  rw [sum_apply, Fin.sum_univ_four, hform p]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.real_smul, smul_eq_mul]
  ring

private noncomputable def polyDeriv (k : Fin 4) (A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ) :
    (ℂ × ℂ) → (ℝ × ℝ) → ℂ :=
  fun p z => fderiv ℝ (fun q => A q z) p (c2Basis k) + A p z * logDerivPsi k p z

private lemma isSmoothPoly_polyDeriv (k : Fin 4) {A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ}
    (hA : IsSmoothPoly A) : IsSmoothPoly (polyDeriv k A) :=
  isSmoothPoly_add (isSmoothPoly_dirDeriv k hA) (isSmoothPoly_mul hA (isSmoothPoly_logDerivPsi k))

private lemma hasFDerivAt_amp_psiRaw {A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ} (hA : IsSmoothPoly A)
    (p : ℂ × ℂ) (z : ℝ × ℝ) :
    HasFDerivAt (fun q => A q z * psiRaw q z)
      (∑ k : Fin 4, (c2Coord k).smulRight (polyDeriv k A p z * psiRaw p z)) p := by
  have hAd : DifferentiableAt ℝ (fun q => A q z) p := by
    rcases hA with ⟨s, c, hc, hAe⟩
    rw [show (fun q => A q z) = _ from funext fun q => hAe q z]
    exact DifferentiableAt.fun_sum fun m hm =>
      (((hc m hm).differentiable (by simp) p).mul_const _).mul_const _
  have hAf : HasFDerivAt (fun q => A q z)
      (∑ k : Fin 4, (c2Coord k).smulRight (fderiv ℝ (fun q => A q z) p (c2Basis k))) p := by
    refine (hAd.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    calc (fderiv ℝ (fun q => A q z) p) q
        = (fderiv ℝ (fun q => A q z) p) (∑ k : Fin 4, c2Coord k q • c2Basis k) :=
            congrArg (fderiv ℝ (fun q => A q z) p) (c2_decomp q).symm
      _ = ∑ k : Fin 4, c2Coord k q • (fderiv ℝ (fun q => A q z) p) (c2Basis k) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
      _ = (∑ k : Fin 4,
            (c2Coord k).smulRight ((fderiv ℝ (fun q => A q z) p) (c2Basis k))) q := by
            simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  refine (hAf.mul (hasFDerivAt_psiRaw p z)).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    Complex.real_smul, smul_eq_mul, polyDeriv, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma norm_psiRaw_le_on_ball (p₀ : ℂ × ℂ) :
    ∃ (C a : ℝ), 0 < C ∧ 0 < a ∧
      ∀ p ∈ Metric.closedBall p₀ 1, ∀ z : ℝ × ℝ,
        ‖psiRaw p z‖ ≤ C * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2)) := by
  let a : ℝ := Real.exp (2 * (p₀.1.re - 1)) / 4
  let C : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.exp (p₀.1.re + 1 + 1 / 2)
  refine ⟨C, a, by positivity, by positivity, fun p hp z => ?_⟩
  have hdist : ‖p.1 - p₀.1‖ ≤ 1 := by
    have hd : dist p p₀ ≤ 1 := Metric.mem_closedBall.mp hp
    rw [Prod.dist_eq] at hd
    simpa only [dist_eq_norm] using (le_max_left _ _).trans hd
  have hre : |p.1.re - p₀.1.re| ≤ 1 := by
    simpa using (Complex.abs_re_le_norm (p.1 - p₀.1)).trans hdist
  have hlo : p₀.1.re - 1 ≤ p.1.re := by linarith [(abs_le.mp hre).1]
  have hhi : p.1.re ≤ p₀.1.re + 1 := by linarith [(abs_le.mp hre).2]
  let w := dilRotFun p.1 z
  have hw_ineq : -((w.1 - 1) ^ 2 + w.2 ^ 2) / 2 ≤ 1 / 2 - (w.1 ^ 2 + w.2 ^ 2) / 4 := by
    nlinarith [sq_nonneg (w.1 - 2), sq_nonneg w.2]
  have hwnorm : a * (z.1 ^ 2 + z.2 ^ 2) ≤ (w.1 ^ 2 + w.2 ^ 2) / 4 := by
    change a * (z.1 ^ 2 + z.2 ^ 2) ≤ ((dilRotFun p.1 z).1 ^ 2 + (dilRotFun p.1 z).2 ^ 2) / 4
    rw [dilRotFun_norm_sq]
    simp only [a, div_eq_mul_inv]
    have h1 : Real.exp (2 * (p₀.1.re - 1)) ≤ Real.exp (2 * p.1.re) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := by positivity
    nlinarith
  rw [psiRaw, norm_actRaw]
  simp only [vRaw, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)), abs_of_pos (Real.exp_pos _)]
  change Real.exp p.1.re * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((w.1 - 1) ^ 2 + w.2 ^ 2) / 2)) ≤ _
  calc
    Real.exp p.1.re * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((w.1 - 1) ^ 2 + w.2 ^ 2) / 2))
      = (Real.sqrt Real.pi)⁻¹ * Real.exp (p.1.re + (-((w.1 - 1) ^ 2 + w.2 ^ 2) / 2)) := by
          rw [Real.exp_add]; ring
    _ ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp ((p₀.1.re + 1 + 1 / 2) + (-a * (z.1 ^ 2 + z.2 ^ 2))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = C * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2)) := by simp only [C, Real.exp_add]; ring

private lemma uniform_dom_amp_psiRaw {A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ} (hA : IsSmoothPoly A)
    (p₀ : ℂ × ℂ) :
    ∃ g : ℝ × ℝ → ℝ, (∀ z, 0 ≤ g z) ∧ MemLp g 2 volume ∧
      ∀ p ∈ Metric.closedBall p₀ 1, ∀ z : ℝ × ℝ, ‖A p z * psiRaw p z‖ ≤ g z := by
  rcases hA with ⟨s, c, hc, hAe⟩
  obtain ⟨C, a, hC, ha, hpsi⟩ := norm_psiRaw_le_on_ball p₀
  have hcb : ∀ m ∈ s, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Metric.closedBall p₀ 1, ‖c m p‖ ≤ M := by
    intro m hm
    obtain ⟨M, hM⟩ := (isCompact_closedBall p₀ 1).exists_bound_of_continuousOn
      (hc m hm).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun p hp => (hM p hp).trans (le_max_left _ _)⟩
  classical
  choose M hM0 hMb using fun (m : s) => hcb m.1 m.2
  let g : ℝ × ℝ → ℝ := fun z =>
    ∑ m : s, (M m * C) * (|z.1| ^ m.1.1 * |z.2| ^ m.1.2 * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2)))
  refine ⟨g, fun z => Finset.sum_nonneg fun m _ => by
      have := hM0 m; positivity, ?_, fun p hp z => ?_⟩
  · refine memLp_finsetSum Finset.univ fun m _ => ?_
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
    have heq : (fun z : ℝ × ℝ =>
        ‖(M m * C) * (|z.1| ^ m.1.1 * |z.2| ^ m.1.2 *
          Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2)))‖ ^ 2) =
        fun z => (M m * C) ^ 2 * (|z.1| ^ (2 * m.1.1) * |z.2| ^ (2 * m.1.2) *
          Real.exp (-(2 * a) * (z.1 ^ 2 + z.2 ^ 2))) := by
      ext z
      rw [Real.norm_of_nonneg (by have := hM0 m; positivity)]
      simp only [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      ring_nf
    rw [heq]
    exact (poly_gauss_integrable_2d (2 * a) (by positivity) _ _).const_mul _
  · rw [hAe, norm_mul]
    calc
      ‖∑ m ∈ s, c m p * (z.1 : ℂ) ^ m.1 * (z.2 : ℂ) ^ m.2‖ * ‖psiRaw p z‖
        ≤ (∑ m ∈ s, ‖c m p * (z.1 : ℂ) ^ m.1 * (z.2 : ℂ) ^ m.2‖) *
            (C * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2))) :=
          mul_le_mul (norm_sum_le _ _) (hpsi p hp z) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = ∑ m : s, ‖c m.1 p‖ * |z.1| ^ m.1.1 * |z.2| ^ m.1.2 *
            (C * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2))) := by
          rw [Finset.sum_mul, ← Finset.sum_attach s]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp
      _ ≤ g z := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h1 := hMb m p hp
          have h2 : 0 ≤ |z.1| ^ m.1.1 * |z.2| ^ m.1.2 *
              (C * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2))) := by positivity
          calc
            ‖c m.1 p‖ * |z.1| ^ m.1.1 * |z.2| ^ m.1.2 *
                (C * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2)))
              = ‖c m.1 p‖ * (|z.1| ^ m.1.1 * |z.2| ^ m.1.2 *
                  (C * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2)))) := by ring
            _ ≤ M m * (|z.1| ^ m.1.1 * |z.2| ^ m.1.2 *
                  (C * Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2)))) := mul_le_mul_of_nonneg_right h1 h2
            _ = (M m * C) * (|z.1| ^ m.1.1 * |z.2| ^ m.1.2 *
                  Real.exp (-a * (z.1 ^ 2 + z.2 ^ 2))) := by ring

private lemma memLp_amp_psiRaw {A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ} (hA : IsSmoothPoly A) (p : ℂ × ℂ) :
    MemLp (fun z => A p z * psiRaw p z) 2 volume := by
  obtain ⟨g, _, hgm, hbd⟩ := uniform_dom_amp_psiRaw hA p
  have hAc : Continuous (fun z => A p z) := by
    rcases hA with ⟨s, c, _, hAe⟩
    rw [show (fun z => A p z) = _ from funext fun z => hAe p z]
    fun_prop
  have hpc : Continuous (psiRaw p) := by
    unfold psiRaw actRaw phase phaseVal vRaw dilRot dilRotFun; fun_prop
  exact hgm.mono' (hAc.mul hpc).aestronglyMeasurable
    (Eventually.of_forall fun z => hbd p (Metric.mem_closedBall_self zero_le_one) z)

private noncomputable def ampLp (A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ) (hA : IsSmoothPoly A)
    (p : ℂ × ℂ) : 𝓗 :=
  (memLp_amp_psiRaw hA p).toLp (fun z => A p z * psiRaw p z)

private lemma hasFDerivAt_ampLp {A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ} (hA : IsSmoothPoly A) (p₀ : ℂ × ℂ) :
    HasFDerivAt (ampLp A hA)
      (∑ k : Fin 4, (c2Coord k).smulRight
        (ampLp (polyDeriv k A) (isSmoothPoly_polyDeriv k hA) p₀)) p₀ := by
  let hDk := fun k : Fin 4 => isSmoothPoly_polyDeriv k hA
  let L : (ℂ × ℂ) →L[ℝ] 𝓗 := ∑ k : Fin 4, (c2Coord k).smulRight (ampLp (polyDeriv k A) (hDk k) p₀)
  choose g hg0 hgm hbd using fun k : Fin 4 => uniform_dom_amp_psiRaw (hDk k) p₀
  let G : ℝ × ℝ → ℝ := fun z => ∑ k : Fin 4, g k z
  have hGm : MemLp G 2 volume := memLp_finsetSum Finset.univ fun k _ => hgm k
  have hGi : Integrable (fun z => (2 * G z) ^ 2) volume :=
    (hGm.const_mul 2).integrable_sq
  have hLp : ∀ z : ℝ × ℝ, ∀ q ∈ Metric.closedBall p₀ 1,
      ‖∑ k : Fin 4, (c2Coord k).smulRight (polyDeriv k A q z * psiRaw q z)‖ ≤ G z := by
    intro z q hq
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun k _ => hg0 k z) fun v => ?_
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      Complex.real_smul]
    calc
      ‖∑ k : Fin 4, (c2Coord k v : ℂ) * (polyDeriv k A q z * psiRaw q z)‖
        ≤ ∑ k : Fin 4, ‖(c2Coord k v : ℂ) * (polyDeriv k A q z * psiRaw q z)‖ :=
          norm_sum_le _ _
      _ = ∑ k : Fin 4, |c2Coord k v| * ‖polyDeriv k A q z * psiRaw q z‖ := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ k : Fin 4, ‖v‖ * g k z :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul (abs_c2Coord_le k v) (hbd k q hq z) (norm_nonneg _) (norm_nonneg _)
      _ = G z * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let quot : (ℂ × ℂ) → (ℝ × ℝ) → ℝ := fun h z =>
    if h = 0 then 0
    else (‖(A (p₀ + h) z * psiRaw (p₀ + h) z - A p₀ z * psiRaw p₀ z -
        ∑ k : Fin 4, (c2Coord k h : ℂ) * (polyDeriv k A p₀ z * psiRaw p₀ z))‖ / ‖h‖) ^ 2
  have hquot_bd : ∀ h : ℂ × ℂ, ‖h‖ ≤ 1 → ∀ z : ℝ × ℝ, quot h z ≤ (2 * G z) ^ 2 := by
    intro h hh z
    by_cases hh0 : h = 0
    · simp only [quot, hh0, ↓reduceIte]; positivity
    · simp only [quot, hh0, ↓reduceIte]
      have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀ hpos]
      let fz : (ℂ × ℂ) → ℂ := fun q => A q z * psiRaw q z
      let fz' : (ℂ × ℂ) → (ℂ × ℂ) →L[ℝ] ℂ := fun q =>
        ∑ k : Fin 4, (c2Coord k).smulRight (polyDeriv k A q z * psiRaw q z)
      have hseg : ∀ q ∈ Metric.closedBall p₀ 1,
          HasFDerivAt fz (fz' q) q ∧ ‖fz' q - fz' p₀‖ ≤ 2 * G z := by
        intro q hq
        refine ⟨hasFDerivAt_amp_psiRaw hA q z, ?_⟩
        calc
          ‖fz' q - fz' p₀‖ ≤ ‖fz' q‖ + ‖fz' p₀‖ := norm_sub_le _ _
          _ ≤ G z + G z :=
              add_le_add (hLp z q hq) (hLp z p₀ (Metric.mem_closedBall_self zero_le_one))
          _ = 2 * G z := by ring
      have hp1 : p₀ + h ∈ Metric.closedBall p₀ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hh
      have hmvt := (convex_closedBall p₀ 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun q => fz q - fz' p₀ q)
        (fun q hq => ((hseg q hq).1.sub (fz' p₀).hasFDerivAt).hasFDerivWithinAt)
        (fun q hq => (hseg q hq).2) (Metric.mem_closedBall_self zero_le_one) hp1
      have hlhs : ‖A (p₀ + h) z * psiRaw (p₀ + h) z - A p₀ z * psiRaw p₀ z -
          ∑ k : Fin 4, (c2Coord k h : ℂ) * (polyDeriv k A p₀ z * psiRaw p₀ z)‖ =
          ‖(fz (p₀ + h) - fz' p₀ (p₀ + h)) - (fz p₀ - fz' p₀ p₀)‖ := by
        congr 1
        simp only [fz, fz', map_add, sum_apply,
          ContinuousLinearMap.smulRight_apply, Complex.real_smul]
        ring
      have hrhs : ‖(p₀ + h) - p₀‖ = ‖h‖ := congrArg norm (add_sub_cancel_left p₀ h)
      rw [hlhs]
      simpa only [hrhs] using hmvt
  have htend : Tendsto (fun h : ℂ × ℂ => ∫ z : ℝ × ℝ, quot h z)
      (𝓝 0) (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => (2 * G z) ^ 2) ?_ ?_ hGi ?_
    · refine Eventually.of_forall fun h => ?_
      by_cases hh0 : h = 0
      · simp only [quot, hh0, ↓reduceIte]
        exact aestronglyMeasurable_const
      · simp only [quot, hh0, ↓reduceIte]
        have hm1 := (memLp_amp_psiRaw hA (p₀ + h)).1
        have hm2 := (memLp_amp_psiRaw hA p₀).1
        have hm3 : AEStronglyMeasurable (fun z =>
            ∑ k : Fin 4, (c2Coord k h : ℂ) * (polyDeriv k A p₀ z * psiRaw p₀ z)) volume :=
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ =>
            (memLp_amp_psiRaw (hDk k) p₀).1.const_mul _
        have hdm : AEStronglyMeasurable (fun z =>
            ‖A (p₀ + h) z * psiRaw (p₀ + h) z - A p₀ z * psiRaw p₀ z -
              ∑ k : Fin 4, (c2Coord k h : ℂ) * (polyDeriv k A p₀ z * psiRaw p₀ z)‖ * ‖h‖⁻¹)
            volume :=
          ((hm1.sub hm2).sub hm3).norm.mul_const ‖h‖⁻¹
        refine (hdm.pow 2).congr (Eventually.of_forall fun z => ?_)
        simp only [Pi.pow_apply, div_eq_mul_inv]
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) one_pos] with h hh
      have hle : ‖h‖ ≤ 1 := (by simpa using hh : ‖h‖ < 1).le
      exact Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by by_cases h0 : h = 0 <;> simp [quot, h0]; positivity)]
        exact hquot_bd h hle z
    · refine Eventually.of_forall fun z => ?_
      have hfd := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_amp_psiRaw hA p₀ z))
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hsqrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
      filter_upwards [Asymptotics.isLittleO_iff.mp hfd (show 0 < Real.sqrt δ / 2 by positivity)]
        with h hh
      rw [Real.dist_eq, sub_zero]
      by_cases hh0 : h = 0
      · simpa [quot, hh0] using hδ
      · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        dsimp only [quot]
        rw [if_neg hh0, abs_of_nonneg (sq_nonneg _)]
        have hdiv : ‖A (p₀ + h) z * psiRaw (p₀ + h) z - A p₀ z * psiRaw p₀ z -
            ∑ k : Fin 4, (c2Coord k h : ℂ) * (polyDeriv k A p₀ z * psiRaw p₀ z)‖ / ‖h‖ ≤
            Real.sqrt δ / 2 := by
          rw [div_le_iff₀ hpos]
          simpa [sum_apply, ContinuousLinearMap.smulRight_apply,
            Complex.real_smul] using hh
        calc
          (‖A (p₀ + h) z * psiRaw (p₀ + h) z - A p₀ z * psiRaw p₀ z -
              ∑ k : Fin 4, (c2Coord k h : ℂ) * (polyDeriv k A p₀ z * psiRaw p₀ z)‖ / ‖h‖) ^ 2
            ≤ (Real.sqrt δ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
          _ = δ / 4 := by rw [div_pow, Real.sq_sqrt hδ.le]; norm_num
          _ < δ := by linarith
  simp only [integral_zero] at htend
  filter_upwards [htend (Iio_mem_nhds (sq_pos_of_pos hε))] with h hh
  have hhlt : ∫ z : ℝ × ℝ, quot h z < ε ^ 2 := hh
  by_cases hh0 : h = 0
  · simp [hh0]
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let rem : ℝ × ℝ → ℂ := fun z =>
      A (p₀ + h) z * psiRaw (p₀ + h) z - A p₀ z * psiRaw p₀ z -
        ∑ k : Fin 4, (c2Coord k h : ℂ) * (polyDeriv k A p₀ z * psiRaw p₀ z)
    have hrem_mem : MemLp rem 2 volume :=
      ((memLp_amp_psiRaw hA (p₀ + h)).sub (memLp_amp_psiRaw hA p₀)).sub
        (memLp_finsetSum Finset.univ fun k _ =>
          (memLp_amp_psiRaw (hDk k) p₀).const_mul (c2Coord k h : ℂ))
    have hL_ae : ((L h : 𝓗) : ℝ × ℝ → ℂ) =ᵐ[volume] fun z =>
        ∑ k : Fin 4, (c2Coord k h : ℂ) * (polyDeriv k A p₀ z * psiRaw p₀ z) := by
      have hsum : L h = ∑ k : Fin 4, (c2Coord k h : ℂ) • ampLp (polyDeriv k A) (hDk k) p₀ := by
        simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply]
        exact Finset.sum_congr rfl fun k _ => (Complex.coe_smul _ _).symm
      rw [hsum, Fin.sum_univ_four]
      filter_upwards [
        Lp.coeFn_add ((c2Coord 0 h : ℂ) • ampLp (polyDeriv 0 A) (hDk 0) p₀ +
          (c2Coord 1 h : ℂ) • ampLp (polyDeriv 1 A) (hDk 1) p₀ +
          (c2Coord 2 h : ℂ) • ampLp (polyDeriv 2 A) (hDk 2) p₀)
          ((c2Coord 3 h : ℂ) • ampLp (polyDeriv 3 A) (hDk 3) p₀),
        Lp.coeFn_add ((c2Coord 0 h : ℂ) • ampLp (polyDeriv 0 A) (hDk 0) p₀ +
          (c2Coord 1 h : ℂ) • ampLp (polyDeriv 1 A) (hDk 1) p₀)
          ((c2Coord 2 h : ℂ) • ampLp (polyDeriv 2 A) (hDk 2) p₀),
        Lp.coeFn_add ((c2Coord 0 h : ℂ) • ampLp (polyDeriv 0 A) (hDk 0) p₀)
          ((c2Coord 1 h : ℂ) • ampLp (polyDeriv 1 A) (hDk 1) p₀),
        Lp.coeFn_smul (c2Coord 0 h : ℂ) (ampLp (polyDeriv 0 A) (hDk 0) p₀),
        Lp.coeFn_smul (c2Coord 1 h : ℂ) (ampLp (polyDeriv 1 A) (hDk 1) p₀),
        Lp.coeFn_smul (c2Coord 2 h : ℂ) (ampLp (polyDeriv 2 A) (hDk 2) p₀),
        Lp.coeFn_smul (c2Coord 3 h : ℂ) (ampLp (polyDeriv 3 A) (hDk 3) p₀),
        MemLp.coeFn_toLp (memLp_amp_psiRaw (hDk 0) p₀),
        MemLp.coeFn_toLp (memLp_amp_psiRaw (hDk 1) p₀),
        MemLp.coeFn_toLp (memLp_amp_psiRaw (hDk 2) p₀),
        MemLp.coeFn_toLp (memLp_amp_psiRaw (hDk 3) p₀)]
        with z ha1 ha2 ha3 hs0 hs1 hs2 hs3 hm0 hm1 hm2 hm3
      rw [Fin.sum_univ_four, ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply,
        hs0, hs1, hs2, hs3]
      dsimp only [ampLp] at hs0 hs1 hs2 hs3 ⊢
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hm0, hm1, hm2, hm3]
    have hrem_ae : ((ampLp A hA (p₀ + h) - ampLp A hA p₀ - L h : 𝓗) : ℝ × ℝ → ℂ) =ᵐ[volume]
        rem := by
      filter_upwards [Lp.coeFn_sub (ampLp A hA (p₀ + h) - ampLp A hA p₀) (L h),
        Lp.coeFn_sub (ampLp A hA (p₀ + h)) (ampLp A hA p₀),
        MemLp.coeFn_toLp (memLp_amp_psiRaw hA (p₀ + h)),
        MemLp.coeFn_toLp (memLp_amp_psiRaw hA p₀), hL_ae] with z h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h5]
      dsimp only [ampLp, rem]
      rw [h3, h4]
    have hnsq : ‖ampLp A hA (p₀ + h) - ampLp A hA p₀ - L h‖ ^ 2 =
        ‖h‖ ^ 2 * ∫ z : ℝ × ℝ, quot h z := by
      rw [integral_norm_sq_eq_norm_sq _ hrem_mem hrem_ae, ← integral_const_mul]
      congr 1 with z
      simp only [quot, hh0, ↓reduceIte, rem, div_pow]
      field_simp
    have hlt : ‖ampLp A hA (p₀ + h) - ampLp A hA p₀ - L h‖ ^ 2 ≤ (ε * ‖h‖) ^ 2 := by
      rw [hnsq, mul_pow, mul_comm (ε ^ 2)]
      exact mul_le_mul_of_nonneg_left hh.le (sq_nonneg ‖h‖)
    exact le_of_sq_le_sq hlt (by positivity)

private lemma contDiff_nat_ampLp :
    ∀ (n : ℕ) {A : (ℂ × ℂ) → (ℝ × ℝ) → ℂ} (hA : IsSmoothPoly A),
      ContDiff ℝ n (ampLp A hA)
  | 0, _, hA => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p =>
      (hasFDerivAt_ampLp hA p).continuousAt)
  | n + 1, A, hA => by
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast,
        contDiff_succ_iff_fderiv]
      refine ⟨fun p => (hasFDerivAt_ampLp hA p).differentiableAt, by simp, ?_⟩
      have hfeq : fderiv ℝ (ampLp A hA) = fun p =>
          ∑ k : Fin 4, (c2Coord k).smulRight
            (ampLp (polyDeriv k A) (isSmoothPoly_polyDeriv k hA) p) :=
        funext fun p => (hasFDerivAt_ampLp hA p).fderiv
      rw [hfeq]
      refine ContDiff.sum fun k _ => ?_
      let smulCLM : 𝓗 →L[ℝ] ((ℂ × ℂ) →L[ℝ] 𝓗) :=
        ContinuousLinearMap.smulRightL ℝ (ℂ × ℂ) 𝓗 (c2Coord k)
      exact smulCLM.contDiff.comp (contDiff_nat_ampLp n (isSmoothPoly_polyDeriv k hA))

private lemma orbit_eq_ampLp_one (p : ℂ × ℂ) :
    caffRep ⟨p.1, p.2⟩ v₀ = ampLp (fun _ _ => (1 : ℂ)) isSmoothPoly_one p := by
  rw [Lp.ext_iff]
  filter_upwards [caffRep_coeFn ⟨p.1, p.2⟩ v₀, actRaw_ae_congr ⟨p.1, p.2⟩ v₀_coeFn,
    MemLp.coeFn_toLp (memLp_amp_psiRaw isSmoothPoly_one p)] with z h1 h2 h3
  rw [h1, h2]
  exact ((one_mul (psiRaw p z)).symm.trans (h3.symm))

private lemma contDiff_orbit_coord :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => caffRep ⟨p.1, p.2⟩ v₀) := by
  have heq : (fun p : ℂ × ℂ => caffRep ⟨p.1, p.2⟩ v₀) =
      ampLp (fun _ _ => (1 : ℂ)) isSmoothPoly_one := funext orbit_eq_ampLp_one
  rw [heq]
  exact contDiff_infty.mpr fun n => contDiff_nat_ampLp n isSmoothPoly_one

lemma isSmoothVector_v₀ : OMA.S_mo_410472.IsSmoothVector (ℂ × ℂ) caffRep v₀ := by
  intro g
  exact (contDiff_orbit_coord.contDiffAt (x := caffHomeo g)).comp_contMDiffAt
    (caffHomeo_contMDiff g)

/-! ### 8. Darboux Fubini-Study form and `IsSymplecticOrbit` -/

private lemma integral_gauss_moments :
    (∫ t : ℝ, Real.exp (-(t ^ 2)) = Real.sqrt Real.pi) ∧
    (∫ t : ℝ, t * Real.exp (-(t ^ 2)) = 0) ∧
    (∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2) ∧
    (∫ t : ℝ, t ^ 3 * Real.exp (-(t ^ 2)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using integral_gaussian 1
  · have hneg := integral_neg_eq_self (fun t : ℝ => t * Real.exp (-(t ^ 2))) volume
    have heq : (∫ t : ℝ, (-t) * Real.exp (-((-t) ^ 2))) = -(∫ t : ℝ, t * Real.exp (-(t ^ 2))) := by
      rw [← integral_neg]; congr 1 with t; ring
    linarith
  · let F : ℝ → ℝ := fun t => -(2⁻¹ : ℝ) * t * Real.exp (-(t ^ 2))
    let f' : ℝ → ℝ := fun t => (t ^ 2 - 2⁻¹) * Real.exp (-(t ^ 2))
    have hderiv : ∀ t : ℝ, HasDerivAt F (f' t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2)) (-(2 * t)) t :=
        ((hasDerivAt_pow 2 t).neg).congr_deriv (by ring)
      have h2 := (Real.hasDerivAt_exp (-(t ^ 2))).comp t h1
      have h3 := ((hasDerivAt_id t).const_mul (-(2⁻¹ : ℝ))).mul h2
      exact h3.congr_deriv (by simp only [f', id_eq, Function.comp_apply]; ring)
    have hi_sq : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(t ^ 2))) volume := by
      refine (poly_gauss_integrable 1 one_pos 2).congr (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [sq_abs, neg_one_mul]
    have hi_g : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    have hi_f' : Integrable f' volume :=
      (hi_sq.sub (hi_g.const_mul (2⁻¹ : ℝ))).congr
        (Eventually.of_forall fun t => by
          change t ^ 2 * Real.exp (-(t ^ 2)) - 2⁻¹ * Real.exp (-(t ^ 2)) =
            (t ^ 2 - 2⁻¹) * Real.exp (-(t ^ 2))
          ring)
    have hF_lim : Tendsto (fun R : ℝ => F R - F (-R)) atTop (𝓝 0) := by
      have hbd : ∀ R : ℝ, 0 ≤ R → |F R - F (-R)| ≤ Real.exp (1 - R) := by
        intro R hR
        have hFsimp : F R - F (-R) = -(R * Real.exp (-(R ^ 2))) := by dsimp only [F]; ring
        rw [hFsimp, abs_neg, abs_mul, abs_of_nonneg hR, abs_of_pos (Real.exp_pos _)]
        have hReq : R ≤ Real.exp R := (by linarith : R ≤ R + 1).trans (Real.add_one_le_exp R)
        calc
          R * Real.exp (-(R ^ 2)) ≤ Real.exp R * Real.exp (-(R ^ 2)) :=
              mul_le_mul_of_nonneg_right hReq (Real.exp_pos _).le
          _ = Real.exp (R - R ^ 2) := by rw [← Real.exp_add, sub_eq_add_neg]
          _ ≤ Real.exp (1 - R) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (R - 1)])
      have hexp0 : Tendsto (fun R : ℝ => Real.exp (1 - R)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun R : ℝ => (1 : ℝ) + -R) atTop atBot :=
          Filter.tendsto_atBot_add_const_left atTop (1 : ℝ) tendsto_neg_atTop_atBot
        exact Real.tendsto_exp_atBot.comp (hlin.congr fun R => (sub_eq_add_neg 1 R).symm)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp0)
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      simpa only [Real.norm_eq_abs] using hbd R hR
    have hint_lim : Tendsto (fun R : ℝ => ∫ t in (-R)..R, f' t) atTop (𝓝 (∫ t : ℝ, f' t)) :=
      intervalIntegral_tendsto_integral hi_f' tendsto_neg_atTop_atBot tendsto_id
    have hftc : ∀ R : ℝ, ∫ t in (-R)..R, f' t = F R - F (-R) := fun R =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        hi_f'.intervalIntegrable
    simp_rw [hftc] at hint_lim
    have hzero : ∫ t : ℝ, f' t = 0 := tendsto_nhds_unique hint_lim hF_lim
    have hsplit : ∫ t : ℝ, f' t =
        (∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2))) - (2⁻¹ : ℝ) * ∫ t : ℝ, Real.exp (-(t ^ 2)) := by
      have heq : f' = fun t => t ^ 2 * Real.exp (-(t ^ 2)) - (2⁻¹ : ℝ) * Real.exp (-(t ^ 2)) :=
        funext fun t => by dsimp only [f']; ring
      rw [heq, integral_sub hi_sq (hi_g.const_mul _), integral_const_mul]
    have hg1 : ∫ t : ℝ, Real.exp (-(t ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian 1
    rw [hsplit, hg1] at hzero
    linarith
  · have hodd : ∀ t : ℝ, (-t) ^ 3 * Real.exp (-((-t) ^ 2)) = -(t ^ 3 * Real.exp (-(t ^ 2))) :=
      fun t => by ring
    have hneg := integral_neg_eq_self (fun t : ℝ => t ^ 3 * Real.exp (-(t ^ 2))) volume
    simp_rw [hodd, integral_neg] at hneg
    linarith

private lemma inner_toLp_vRaw {a b : ℝ × ℝ → ℂ}
    (ha : MemLp (fun z => a z * vRaw z) 2 volume)
    (hb : MemLp (fun z => b z * vRaw z) 2 volume) :
    inner ℂ (ha.toLp (fun z => a z * vRaw z)) (hb.toLp (fun z => b z * vRaw z)) =
      Real.pi⁻¹ * ∫ z : ℝ × ℝ,
        starRingEnd ℂ (a z) * b z *
          (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp ha, MemLp.coeFn_toLp hb] with z h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, vRaw, map_mul, map_inv₀, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_inv]
  have hpi : ((Real.sqrt Real.pi : ℂ)⁻¹) * ((Real.sqrt Real.pi : ℂ)⁻¹) = (Real.pi : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt Real.pi_pos.le]
  have hexp : (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2) / 2) : ℂ) *
      (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2) / 2) : ℂ) =
      (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  calc
    b z * ((Real.sqrt Real.pi : ℂ)⁻¹ * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2) / 2) : ℂ)) *
        (starRingEnd ℂ (a z) *
          ((Real.sqrt Real.pi : ℂ)⁻¹ * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2) / 2) : ℂ)))
      = (((Real.sqrt Real.pi : ℂ)⁻¹) * ((Real.sqrt Real.pi : ℂ)⁻¹)) *
          (starRingEnd ℂ (a z) * b z *
            ((Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2) / 2) : ℂ) *
              (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2) / 2) : ℂ))) := by ring
    _ = (Real.pi : ℂ)⁻¹ *
          (starRingEnd ℂ (a z) * b z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℂ)) := by
          rw [hpi, hexp]

private lemma gauss2d_real_integral (P : ℝ → ℝ → ℝ)
    (h : ∫ z : ℝ × ℝ, P z.1 z.2 * (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))) = r) :
    (Real.pi⁻¹ * ∫ z : ℝ × ℝ,
      (P (z.1 - 1) z.2 : ℂ) * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ)) =
      ((Real.pi⁻¹ * r : ℝ) : ℂ) := by
  have heq : (∫ z : ℝ × ℝ,
      (P (z.1 - 1) z.2 : ℂ) * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ)) =
      ((∫ z : ℝ × ℝ, P (z.1 - 1) z.2 *
        (Real.exp (-((z.1 - 1) ^ 2)) * Real.exp (-(z.2 ^ 2))) : ℝ) : ℂ) := by
    have hofR : ((∫ z : ℝ × ℝ, P (z.1 - 1) z.2 *
        (Real.exp (-((z.1 - 1) ^ 2)) * Real.exp (-(z.2 ^ 2))) : ℝ) : ℂ) =
        ∫ z : ℝ × ℝ, ((P (z.1 - 1) z.2 *
          (Real.exp (-((z.1 - 1) ^ 2)) * Real.exp (-(z.2 ^ 2))) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hofR]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← Complex.ofReal_mul]; congr 1
    rw [← Real.exp_add]; congr 2; ring
  rw [heq]
  have hshift : ∫ z : ℝ × ℝ, P (z.1 - 1) z.2 *
      (Real.exp (-((z.1 - 1) ^ 2)) * Real.exp (-(z.2 ^ 2))) = r := by
    have ht := integral_sub_right_eq_self (μ := volume)
      (fun z : ℝ × ℝ => P z.1 z.2 * (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))))
      ((1 : ℝ), (0 : ℝ))
    simpa using ht.trans h
  rw [hshift, Complex.ofReal_mul, Complex.ofReal_inv]

private lemma symplectic_at_one :
    ∀ η₁ ∈ OMA.S_mo_410472.orbitTangentSpace (ℂ × ℂ) caffRep v₀ 1,
      (∀ η₂ ∈ OMA.S_mo_410472.orbitTangentSpace (ℂ × ℂ) caffRep v₀ 1,
        OMA.S_mo_410472.fubiniStudyForm (caffRep 1 v₀) η₁ η₂ = 0) → η₁ = 0 := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := integral_gauss_moments
  let F : ℂ × ℂ → 𝓗 := fun p => caffRep ⟨p.1, p.2⟩ v₀
  have hFd : HasFDerivAt F
      (∑ k : Fin 4, (c2Coord k).smulRight
        (ampLp (polyDeriv k (fun _ _ => (1 : ℂ)))
          (isSmoothPoly_polyDeriv k isSmoothPoly_one) (0, 0))) (0, 0) := by
    have heq : F = ampLp (fun _ _ => (1 : ℂ)) isSmoothPoly_one := funext orbit_eq_ampLp_one
    rw [heq]
    exact hasFDerivAt_ampLp isSmoothPoly_one (0, 0)
  let ξ : Fin 4 → 𝓗 := fun k =>
    ampLp (polyDeriv k (fun _ _ => (1 : ℂ))) (isSmoothPoly_polyDeriv k isSmoothPoly_one) (0, 0)
  let η : Fin 4 → 𝓗 := fun k => OMA.S_mo_410472.horizontalProj v₀ (ξ k)
  have hmfd : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => caffRep h v₀) 1 =
      ∑ k : Fin 4, (c2Coord k).smulRight (ξ k) := by
    have hmd : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => caffRep h v₀) 1
        (∑ k : Fin 4, (c2Coord k).smulRight (ξ k)) := by
      have hch : chartAt (ℂ × ℂ) (1 : CAff) =
          caffHomeo.isOpenEmbedding.toOpenPartialHomeomorph caffHomeo := rfl
      have hcm : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) caffHomeo 1
          (ContinuousLinearMap.id ℝ (ℂ × ℂ)) := by
        refine ⟨caffHomeo.continuous.continuousAt, ?_⟩
        have heq : ∀ q : ℂ × ℂ,
            writtenInExtChartAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (1 : CAff) caffHomeo q = q := fun q => by
          have hmem : q ∈ (chartAt (ℂ × ℂ) (1 : CAff)).target := by
            rw [hch, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
              caffHomeo.range_coe]
            exact mem_univ q
          have hr := (chartAt (ℂ × ℂ) (1 : CAff)).right_inv hmem
          have hcoe : ⇑(chartAt (ℂ × ℂ) (1 : CAff)) = ⇑caffHomeo :=
            caffHomeo.isOpenEmbedding.singletonChartedSpace_chartAt_eq
          rw [hcoe] at hr
          simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq] using hr
        exact ((hasFDerivAt_id (extChartAt 𝓘(ℝ, ℂ × ℂ) (1 : CAff) 1)).hasFDerivWithinAt).congr
          (fun q _ => heq q) (heq _)
      have hFc : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) F (caffHomeo 1)
          (∑ k : Fin 4, (c2Coord k).smulRight (ξ k)) := hFd.hasMFDerivAt
      exact (hFc.comp (1 : CAff) hcm).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
    exact hmd.mfderiv
  have hproj_lin : ∀ a b : 𝓗,
      OMA.S_mo_410472.horizontalProj v₀ (a + b) =
        OMA.S_mo_410472.horizontalProj v₀ a + OMA.S_mo_410472.horizontalProj v₀ b := by
    intro a b
    simp only [OMA.S_mo_410472.horizontalProj, inner_add_right, add_div, add_smul]
    abel
  have hproj_rsmul : ∀ (r : ℝ) (a : 𝓗),
      OMA.S_mo_410472.horizontalProj v₀ (r • a) = r • OMA.S_mo_410472.horizontalProj v₀ a := by
    intro r a
    simp only [OMA.S_mo_410472.horizontalProj, smul_sub]
    congr 1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r a, inner_smul_right, mul_div_assoc,
      mul_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hrange : OMA.S_mo_410472.orbitTangentSpace (ℂ × ℂ) caffRep v₀ 1 =
      Set.range (fun X : ℂ × ℂ => ∑ k : Fin 4, c2Coord k X • η k) := by
    have h1v : caffRep 1 v₀ = v₀ := by rw [map_one]; rfl
    simp only [OMA.S_mo_410472.orbitTangentSpace, h1v]
    ext w; constructor
    · rintro ⟨X, rfl⟩
      let X' : ℂ × ℂ := X
      refine ⟨X', ?_⟩
      change ∑ k : Fin 4, c2Coord k X' • η k =
        OMA.S_mo_410472.horizontalProj v₀
          ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => caffRep h v₀) (1 : CAff)) X : 𝓗)
      have hX : ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => caffRep h v₀)
          (1 : CAff)) X : 𝓗) = ∑ k : Fin 4, c2Coord k X' • ξ k :=
        (congrArg (fun T : (ℂ × ℂ) →L[ℝ] 𝓗 => T X') hmfd).trans
          (by simp only [sum_apply, ContinuousLinearMap.smulRight_apply])
      rw [hX, Fin.sum_univ_four, Fin.sum_univ_four, hproj_lin, hproj_lin, hproj_lin,
        hproj_rsmul, hproj_rsmul, hproj_rsmul, hproj_rsmul]
    · rintro ⟨X, rfl⟩
      let X' : ℂ × ℂ := X
      refine ⟨X', ?_⟩
      change OMA.S_mo_410472.horizontalProj v₀
          ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => caffRep h v₀) 1) X) =
        ∑ k : Fin 4, c2Coord k X' • η k
      have hX : ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => caffRep h v₀) 1) X : 𝓗) =
          ∑ k : Fin 4, c2Coord k X' • ξ k :=
        (congrArg (fun T : (ℂ × ℂ) →L[ℝ] 𝓗 => T X') hmfd).trans
          (by simp only [sum_apply, ContinuousLinearMap.smulRight_apply])
      rw [hX, Fin.sum_univ_four, Fin.sum_univ_four, hproj_lin, hproj_lin, hproj_lin,
        hproj_rsmul, hproj_rsmul, hproj_rsmul, hproj_rsmul]
  -- Explicit amplitude functions for `η k` as `a_k z * vRaw z`
  let a : Fin 4 → ℝ × ℝ → ℂ
    | 0 => fun z => ((1 - (z.1 - 1) * z.1 - z.2 ^ 2 : ℝ) : ℂ)
    | 1 => fun z => ((-z.2 : ℝ) : ℂ)
    | 2 => fun z => Complex.I * ((z.1 - 1 : ℝ) : ℂ)
    | 3 => fun z => -Complex.I * ((z.2 : ℝ) : ℂ)
  have hξ_eq : ∀ k : Fin 4, ∀ z : ℝ × ℝ,
      polyDeriv k (fun _ _ => (1 : ℂ)) (0, 0) z * psiRaw (0, 0) z =
        logDerivPsi k (0, 0) z * vRaw z := by
    intro k z
    have hpsi0 : psiRaw (0, 0) z = vRaw z := actRaw_one vRaw z
    simp [polyDeriv, hpsi0]
  have hmem_a : ∀ k : Fin 4, MemLp (fun z => a k z * vRaw z) 2 volume := by
    intro k
    fin_cases k
    · simpa [a, hξ_eq 0, logDerivPsi, dilRotFun_zero] using
        memLp_amp_psiRaw (isSmoothPoly_polyDeriv 0 isSmoothPoly_one) (0, 0)
    · simpa [a, hξ_eq 1, logDerivPsi, dilRotFun_zero] using
        memLp_amp_psiRaw (isSmoothPoly_polyDeriv 1 isSmoothPoly_one) (0, 0)
    · have h1 : MemLp (fun z => logDerivPsi 2 (0, 0) z * vRaw z) 2 volume := by
        simpa [hξ_eq 2] using memLp_amp_psiRaw (isSmoothPoly_polyDeriv 2 isSmoothPoly_one) (0, 0)
      have heq : (fun z => a 2 z * vRaw z) =
          fun z => logDerivPsi 2 (0, 0) z * vRaw z - Complex.I * vRaw z := by
        ext z; simp [a, logDerivPsi]; ring
      rw [heq]; exact h1.sub (memLp_vRaw.const_mul Complex.I)
    · simpa [a, hξ_eq 3, logDerivPsi] using
        memLp_amp_psiRaw (isSmoothPoly_polyDeriv 3 isSmoothPoly_one) (0, 0)
  have hmem1 : MemLp (fun z => (1 : ℂ) * vRaw z) 2 volume := by simpa using memLp_vRaw
  have hv0_1 : v₀ = hmem1.toLp (fun z => (1 : ℂ) * vRaw z) := by
    rw [Lp.ext_iff]
    filter_upwards [v₀_coeFn, MemLp.coeFn_toLp hmem1] with z h1 h2
    rw [h1, h2, one_mul]
  have hξ_toLp : ∀ k : Fin 4,
      ∃ hm : MemLp (fun z => logDerivPsi k (0, 0) z * vRaw z) 2 volume,
        ξ k = hm.toLp (fun z => logDerivPsi k (0, 0) z * vRaw z) := by
    intro k
    have hm : MemLp (fun z => logDerivPsi k (0, 0) z * vRaw z) 2 volume := by
      simpa [hξ_eq k] using memLp_amp_psiRaw (isSmoothPoly_polyDeriv k isSmoothPoly_one) (0, 0)
    refine ⟨hm, ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp
        (memLp_amp_psiRaw (isSmoothPoly_polyDeriv k isSmoothPoly_one) (0, 0)),
      MemLp.coeFn_toLp hm] with z h1 h2
    dsimp only [ξ, ampLp]
    rw [h1, h2, hξ_eq k]
  -- Helper for 2D centered Gaussian moments `∫ s t, s^p t^q e^{-s^2} e^{-t^2}`
  have hmom2 : ∀ (f₁ f₂ : ℝ → ℝ),
      ∫ z : ℝ × ℝ, (f₁ z.1 * f₂ z.2) * (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))) =
        (∫ s : ℝ, f₁ s * Real.exp (-(s ^ 2))) * (∫ t : ℝ, f₂ t * Real.exp (-(t ^ 2))) := by
    intro f₁ f₂
    rw [Measure.volume_eq_prod, ← integral_prod_mul]
    congr 1 with z; ring
  have hge : Integrable (fun s : ℝ => Real.exp (-(s ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hge1 : Integrable (fun s : ℝ => s * Real.exp (-(s ^ 2))) volume :=
    (poly_gauss_integrable 1 one_pos 1).mono' (by fun_prop) (Eventually.of_forall fun s => by
      simp [abs_of_pos (Real.exp_pos _)])
  have hge2 : Integrable (fun s : ℝ => s ^ 2 * Real.exp (-(s ^ 2))) volume :=
    (poly_gauss_integrable 1 one_pos 2).mono' (by fun_prop) (Eventually.of_forall fun s => by
      simp [abs_of_pos (Real.exp_pos _)])
  have hge3 : Integrable (fun s : ℝ => s ^ 3 * Real.exp (-(s ^ 2))) volume :=
    (poly_gauss_integrable 1 one_pos 3).mono' (by fun_prop) (Eventually.of_forall fun s => by
      simp [abs_of_pos (Real.exp_pos _)])
  -- Prove `η k = (hmem_a k).toLp (fun z => a k z * vRaw z)` for all `k : Fin 4`
  have hη_eq : ∀ k : Fin 4, η k = (hmem_a k).toLp (fun z => a k z * vRaw z) := by
    have hin_all : ∀ k : Fin 4, ∀ (hm : MemLp (fun z => logDerivPsi k (0, 0) z * vRaw z) 2 volume),
        ξ k = hm.toLp (fun z => logDerivPsi k (0, 0) z * vRaw z) →
        inner ℂ v₀ (ξ k) = Real.pi⁻¹ * ∫ z : ℝ × ℝ,
          logDerivPsi k (0, 0) z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) := by
      intro k hm hξk; rw [hv0_1, hξk, inner_toLp_vRaw]; simp
    have hbranch : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      intro k; fin_cases k <;> simp
    intro k
    obtain ⟨hm, hξk⟩ := hξ_toLp k
    have hin := hin_all k hm hξk
    simp only [η, OMA.S_mo_410472.horizontalProj, norm_v₀, Complex.ofReal_one, one_pow, div_one]
    rcases hbranch k with rfl | rfl | rfl | rfl
    · have hi0 : inner ℂ v₀ (ξ 0) = 0 := by
        rw [hin]
        have hP : ∀ z : ℝ × ℝ, logDerivPsi 0 (0, 0) z =
            ((1 - (z.1 - 1) ^ 2 - (z.1 - 1) - z.2 ^ 2 : ℝ) : ℂ) := by
          intro z; simp [logDerivPsi, dilRotFun_zero]; ring
        simp_rw [hP]
        rw [gauss2d_real_integral (fun s t => 1 - s ^ 2 - s - t ^ 2) (r := 0)]
        · simp
        · have hsp : (fun z : ℝ × ℝ =>
              (1 - z.1 ^ 2 - z.1 - z.2 ^ 2) * (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2)))) =
              fun z => ((1 - z.1 ^ 2 - z.1) * 1) *
                (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))) -
                (1 * z.2 ^ 2) * (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))) := by
            ext z; ring
          have hiA : Integrable (fun s : ℝ => (1 - s ^ 2 - s) * Real.exp (-(s ^ 2))) volume := by
            exact ((hge.sub hge2).sub hge1).congr (Eventually.of_forall fun s => by
            change (Real.exp (-(s ^ 2)) - s ^ 2 * Real.exp (-(s ^ 2))) -
              s * Real.exp (-(s ^ 2)) = (1 - s ^ 2 - s) * Real.exp (-(s ^ 2))
            ring)
          rw [hsp, Measure.volume_eq_prod,
            integral_sub (by simpa [mul_assoc, mul_left_comm] using hiA.mul_prod hge)
              (by simpa [one_mul, mul_assoc, mul_left_comm] using hge.mul_prod hge2),
            ← Measure.volume_eq_prod,
            hmom2 (fun s => 1 - s ^ 2 - s) (fun _ => 1),
            hmom2 (fun _ => 1) (fun t => t ^ 2)]
          simp only [one_mul, sub_mul]
          have hge02 : Integrable (fun s : ℝ =>
              Real.exp (-(s ^ 2)) - s ^ 2 * Real.exp (-(s ^ 2))) volume := hge.sub hge2
          rw [integral_sub hge02 hge1, integral_sub hge hge2, hg0, hg1, hg2]
          ring
      rw [hi0, zero_smul, sub_zero, hξk, Lp.ext_iff]
      filter_upwards [MemLp.coeFn_toLp hm, MemLp.coeFn_toLp (hmem_a 0)] with z h1 h2
      rw [h1, h2]; simp [a, logDerivPsi, dilRotFun_zero]
    · have hi1 : inner ℂ v₀ (ξ 1) = 0 := by
        rw [hin]
        have hP : ∀ z : ℝ × ℝ, logDerivPsi 1 (0, 0) z = (((-1) * z.2 : ℝ) : ℂ) := by
          intro z; simp [logDerivPsi, dilRotFun_zero]
        simp_rw [hP]
        rw [gauss2d_real_integral (fun _ t => (-1) * t) (r := 0)]
        · simp
        · rw [hmom2 (fun _ => -1) (fun t => t)]; simp [hg1]
      rw [hi1, zero_smul, sub_zero, hξk, Lp.ext_iff]
      filter_upwards [MemLp.coeFn_toLp hm, MemLp.coeFn_toLp (hmem_a 1)] with z h1 h2
      rw [h1, h2]; simp [a, logDerivPsi, dilRotFun_zero]
    · have hi2 : inner ℂ v₀ (ξ 2) = Complex.I := by
        rw [hin]
        have hP : ∀ z : ℝ × ℝ,
            logDerivPsi 2 (0, 0) z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) =
              Complex.I * ((((z.1 - 1) + 1 : ℝ) : ℂ) *
                (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ)) := by
          intro z; simp [logDerivPsi]; ring
        simp_rw [hP, integral_const_mul, ← mul_assoc, mul_comm _ Complex.I, mul_assoc]
        rw [gauss2d_real_integral (fun s _ => s + 1) (r := Real.pi)]
        · rw [inv_mul_cancel₀ Real.pi_ne_zero]; simp
        · have h1' := hmom2 (fun s => s + 1) (fun _ => 1)
          simp only [mul_one, one_mul] at h1'
          rw [h1', show (fun s : ℝ => (s + 1) * Real.exp (-(s ^ 2))) =
              fun s => s * Real.exp (-(s ^ 2)) + Real.exp (-(s ^ 2)) by ext s; ring,
            integral_add hge1 hge, hg1, hg0, zero_add, ← sq, Real.sq_sqrt Real.pi_pos.le]
      rw [hi2, hξk, Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (hm.toLp _) (Complex.I • v₀), MemLp.coeFn_toLp hm,
        Lp.coeFn_smul Complex.I v₀, v₀_coeFn, MemLp.coeFn_toLp (hmem_a 2)]
        with z h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5]
      simp [a, logDerivPsi]; ring
    · have hi3 : inner ℂ v₀ (ξ 3) = 0 := by
        rw [hin]
        have hP : ∀ z : ℝ × ℝ,
            logDerivPsi 3 (0, 0) z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) =
              (-Complex.I) * (((1 * z.2 : ℝ) : ℂ) *
                (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ)) := by
          intro z; simp [logDerivPsi]; ring
        simp_rw [hP, integral_const_mul, ← mul_assoc, mul_comm _ (-Complex.I), mul_assoc]
        rw [gauss2d_real_integral (fun _ t => 1 * t) (r := 0)]
        · simp
        · rw [hmom2 (fun _ => 1) (fun t => t)]; simp [hg1]
      rw [hi3, zero_smul, sub_zero, hξk, Lp.ext_iff]
      filter_upwards [MemLp.coeFn_toLp hm, MemLp.coeFn_toLp (hmem_a 3)] with z h1 h2
      rw [h1, h2]; simp [a, logDerivPsi]
  -- Compute the 4x4 Darboux matrix `ω(j, k) = (inner ℂ (η j) (η k)).im`
  have him : ∀ j k : Fin 4, (inner ℂ (η j) (η k)).im =
      if j = 0 ∧ k = 2 then -(1 / 2 : ℝ)
      else if j = 2 ∧ k = 0 then (1 / 2 : ℝ)
      else if j = 1 ∧ k = 3 then (1 / 2 : ℝ)
      else if j = 3 ∧ k = 1 then -(1 / 2 : ℝ)
      else 0 := by
    have h02 : (inner ℂ (η 0) (η 2)).im = -(1 / 2 : ℝ) := by
      rw [hη_eq 0, hη_eq 2, inner_toLp_vRaw]
      have hP : ∀ z : ℝ × ℝ,
          starRingEnd ℂ (a 0 z) * a 2 z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) =
            Complex.I * ((((z.1 - 1) - (z.1 - 1) ^ 3 - (z.1 - 1) ^ 2 -
              (z.1 - 1) * z.2 ^ 2 : ℝ) : ℂ) *
              (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ)) := by
        intro z; simp only [a, Complex.conj_ofReal]; push_cast; ring
      simp_rw [hP, integral_const_mul, ← mul_assoc, mul_comm _ Complex.I, mul_assoc]
      rw [gauss2d_real_integral (fun s t => s - s ^ 3 - s ^ 2 - s * t ^ 2) (r := -(Real.pi / 2))]
      · have hpr : Real.pi⁻¹ * -(Real.pi / 2) = -(1 / 2 : ℝ) := by
          field_simp [Real.pi_ne_zero]
        rw [hpr]; simp
      · have hsp : (fun z : ℝ × ℝ =>
            (z.1 - z.1 ^ 3 - z.1 ^ 2 - z.1 * z.2 ^ 2) *
              (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2)))) =
            fun z => ((z.1 - z.1 ^ 3 - z.1 ^ 2) * 1) *
              (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))) -
              (z.1 * z.2 ^ 2) * (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))) := by
          ext z; ring
        have hiA : Integrable (fun s : ℝ => (s - s ^ 3 - s ^ 2) * Real.exp (-(s ^ 2))) volume := by
          exact ((hge1.sub hge3).sub hge2).congr (Eventually.of_forall fun s => by
          change (s * Real.exp (-(s ^ 2)) - s ^ 3 * Real.exp (-(s ^ 2))) -
            s ^ 2 * Real.exp (-(s ^ 2)) = (s - s ^ 3 - s ^ 2) * Real.exp (-(s ^ 2))
          ring)
        rw [hsp, Measure.volume_eq_prod,
          integral_sub (by simpa [mul_assoc, mul_left_comm] using hiA.mul_prod hge)
            (by simpa [mul_assoc, mul_left_comm] using hge1.mul_prod hge2),
          ← Measure.volume_eq_prod,
          hmom2 (fun s => s - s ^ 3 - s ^ 2) (fun _ => 1),
          hmom2 (fun s => s) (fun t => t ^ 2)]
        simp only [one_mul, sub_mul]
        have hge13 : Integrable (fun s : ℝ =>
            s * Real.exp (-(s ^ 2)) - s ^ 3 * Real.exp (-(s ^ 2))) volume := hge1.sub hge3
        rw [integral_sub hge13 hge2, integral_sub hge1 hge3, hg0, hg1, hg2, hg3]
        nlinarith [Real.sq_sqrt Real.pi_pos.le]
    have h13 : (inner ℂ (η 1) (η 3)).im = (1 / 2 : ℝ) := by
      rw [hη_eq 1, hη_eq 3, inner_toLp_vRaw]
      have hP : ∀ z : ℝ × ℝ,
          starRingEnd ℂ (a 1 z) * a 3 z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) =
            Complex.I * (((1 * z.2 ^ 2 : ℝ) : ℂ) *
              (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ)) := by
        intro z; simp only [a, Complex.conj_ofReal]; push_cast; ring
      simp_rw [hP, integral_const_mul, ← mul_assoc, mul_comm _ Complex.I, mul_assoc]
      rw [gauss2d_real_integral (fun _ t => 1 * t ^ 2) (r := Real.pi / 2)]
      · have hpr : Real.pi⁻¹ * (Real.pi / 2) = (1 / 2 : ℝ) := by
          field_simp [Real.pi_ne_zero]
        rw [hpr]; simp
      · rw [hmom2 (fun _ => 1) (fun t => t ^ 2)]; simp only [one_mul]; rw [hg0, hg2]
        nlinarith [Real.sq_sqrt Real.pi_pos.le]
    have h01 : (inner ℂ (η 0) (η 1)).im = 0 := by
      rw [hη_eq 0, hη_eq 1, inner_toLp_vRaw]
      have hP : ∀ z : ℝ × ℝ,
          starRingEnd ℂ (a 0 z) * a 1 z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) =
            ((-(1 - (z.1 - 1) * z.1 - z.2 ^ 2) * z.2 *
              Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) := by
        intro z; simp only [a, Complex.conj_ofReal]; push_cast; ring
      simp_rw [hP]
      have hofR : (∫ z : ℝ × ℝ,
          ((-(1 - (z.1 - 1) * z.1 - z.2 ^ 2) * z.2 *
            Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) : ℂ)) =
          ((∫ z : ℝ × ℝ,
            -(1 - (z.1 - 1) * z.1 - z.2 ^ 2) * z.2 *
              Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hofR, ← Complex.ofReal_mul, Complex.ofReal_im]
    have h23 : (inner ℂ (η 2) (η 3)).im = 0 := by
      rw [hη_eq 2, hη_eq 3, inner_toLp_vRaw]
      have hP : ∀ z : ℝ × ℝ,
          starRingEnd ℂ (a 2 z) * a 3 z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) =
            ((-(z.1 - 1) * z.2 * Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) := by
        intro z
        simp only [a, map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [show (-Complex.I) * ((z.1 - 1 : ℝ) : ℂ) * (-Complex.I * (z.2 : ℂ)) =
            (Complex.I ^ 2) * ((z.1 - 1 : ℝ) : ℂ) * (z.2 : ℂ) by ring,
          Complex.I_sq]
        push_cast; ring
      simp_rw [hP]
      have hofR : (∫ z : ℝ × ℝ,
          ((-(z.1 - 1) * z.2 * Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) : ℂ)) =
          ((∫ z : ℝ × ℝ,
            -(z.1 - 1) * z.2 * Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hofR, ← Complex.ofReal_mul, Complex.ofReal_im]
    have h03 : (inner ℂ (η 0) (η 3)).im = 0 := by
      rw [hη_eq 0, hη_eq 3, inner_toLp_vRaw]
      have hP : ∀ z : ℝ × ℝ,
          starRingEnd ℂ (a 0 z) * a 3 z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) =
            (-Complex.I) * ((((1 - (z.1 - 1) ^ 2 - (z.1 - 1)) * z.2 - z.2 ^ 3 : ℝ) : ℂ) *
              (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ)) := by
        intro z; simp only [a, Complex.conj_ofReal]; push_cast; ring
      simp_rw [hP, integral_const_mul, ← mul_assoc, mul_comm _ (-Complex.I), mul_assoc]
      rw [gauss2d_real_integral (fun s t => (1 - s ^ 2 - s) * t - t ^ 3) (r := 0)]
      · simp
      · have hsp : (fun z : ℝ × ℝ =>
            ((1 - z.1 ^ 2 - z.1) * z.2 - z.2 ^ 3) *
              (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2)))) =
            fun z => ((1 - z.1 ^ 2 - z.1) * z.2) *
              (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))) -
              (1 * z.2 ^ 3) * (Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))) := by
          ext z; ring
        have hiA : Integrable (fun s : ℝ => (1 - s ^ 2 - s) * Real.exp (-(s ^ 2))) volume :=
          ((hge.sub hge2).sub hge1).congr (Eventually.of_forall fun s => by
            change (Real.exp (-(s ^ 2)) - s ^ 2 * Real.exp (-(s ^ 2))) -
              s * Real.exp (-(s ^ 2)) = (1 - s ^ 2 - s) * Real.exp (-(s ^ 2))
            ring)
        rw [hsp, Measure.volume_eq_prod,
          integral_sub (by simpa [mul_assoc, mul_left_comm] using hiA.mul_prod hge1)
            (by simpa [one_mul, mul_assoc, mul_left_comm] using hge.mul_prod hge3),
          ← Measure.volume_eq_prod,
          hmom2 (fun s => 1 - s ^ 2 - s) (fun t => t),
          hmom2 (fun _ => 1) (fun t => t ^ 3)]
        simp [hg1, hg3]
    have h12 : (inner ℂ (η 1) (η 2)).im = 0 := by
      rw [hη_eq 1, hη_eq 2, inner_toLp_vRaw]
      have hP : ∀ z : ℝ × ℝ,
          starRingEnd ℂ (a 1 z) * a 2 z * (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ) =
            (-Complex.I) * ((((z.1 - 1) * z.2 : ℝ) : ℂ) *
              (Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2)) : ℝ)) := by
        intro z; simp only [a, Complex.conj_ofReal]; push_cast; ring
      simp_rw [hP, integral_const_mul, ← mul_assoc, mul_comm _ (-Complex.I), mul_assoc]
      rw [gauss2d_real_integral (fun s t => s * t) (r := 0)]
      · simp
      · rw [hmom2 (fun s => s) (fun t => t), hg1]; ring
    have hskew : ∀ p q : Fin 4, (inner ℂ (η q) (η p)).im = -(inner ℂ (η p) (η q)).im := by
      intro p q
      rw [← inner_conj_symm, Complex.conj_im]
    have hdiag : ∀ p : Fin 4, (inner ℂ (η p) (η p)).im = 0 := fun p => by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    intro j k
    fin_cases j <;> fin_cases k
    · exact hdiag 0
    · exact h01
    · exact h02
    · exact h03
    · simpa [h01] using hskew 0 1
    · exact hdiag 1
    · exact h12
    · exact h13
    · simpa [h02] using hskew 0 2
    · simpa [h12] using hskew 1 2
    · exact hdiag 2
    · exact h23
    · simpa [h03] using hskew 0 3
    · simpa [h13] using hskew 1 3
    · simpa [h23] using hskew 2 3
    · exact hdiag 3
  -- Conclude nondegeneracy at `g = 1`
  rw [hrange]
  rintro _ ⟨X, rfl⟩ hzero
  have hpair : ∀ m : Fin 4,
      (inner ℂ (∑ k : Fin 4, c2Coord k X • η k) (η m)).im = 0 := by
    intro m
    have hmem : η m ∈ Set.range (fun Y : ℂ × ℂ => ∑ k : Fin 4, c2Coord k Y • η k) := by
      refine ⟨c2Basis m, ?_⟩
      fin_cases m <;> simp [Fin.sum_univ_four, c2Coord, c2Basis]
    have hz := hzero (η m) (hrange.symm ▸ hmem)
    have h1v : caffRep 1 v₀ = v₀ := by rw [map_one]; rfl
    rw [OMA.S_mo_410472.fubiniStudyForm, h1v, norm_v₀] at hz
    linarith
  have hlin : ∀ m : Fin 4,
      ∑ k : Fin 4, c2Coord k X * (inner ℂ (η k) (η m)).im = 0 := by
    intro m
    have hp := hpair m
    rw [sum_inner, Complex.im_sum] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (c2Coord k X) (η k), inner_smul_left,
      RCLike.conj_ofReal]
    exact (Complex.im_ofReal_mul (c2Coord k X) (inner ℂ (η k) (η m))).symm
  have hc0 : c2Coord 0 X = 0 := by
    have h := hlin 2
    rw [Fin.sum_univ_four, him 0 2, him 1 2, him 2 2, him 3 2] at h; simp at h; linarith
  have hc1 : c2Coord 1 X = 0 := by
    have h := hlin 3
    rw [Fin.sum_univ_four, him 0 3, him 1 3, him 2 3, him 3 3] at h; simp at h; linarith
  have hc2 : c2Coord 2 X = 0 := by
    have h := hlin 0
    rw [Fin.sum_univ_four, him 0 0, him 1 0, him 2 0, him 3 0] at h; simp at h; linarith
  have hc3 : c2Coord 3 X = 0 := by
    have h := hlin 1
    rw [Fin.sum_univ_four, him 0 1, him 1 1, him 2 1, him 3 1] at h; simp at h; linarith
  simp [Fin.sum_univ_four, hc0, hc1, hc2, hc3]

private lemma mfderiv_orbit_left_mul (g x : CAff)
    (X : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    ∃ Z : TangentSpace 𝓘(ℝ, ℂ × ℂ) (g * x),
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => caffRep h v₀) (g * x) Z : 𝓗) =
        caffRep g
          (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => caffRep h v₀) x X : 𝓗) := by
  let orb : CAff → 𝓗 := fun h => caffRep h v₀
  let Ug : 𝓗 →L[ℝ] 𝓗 :=
    (caffRep g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have horb : ∀ y : CAff, HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb y
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb y) := fun y =>
    (isSmoothVector_v₀.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hLgSm : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun h : CAff => g * h) x :=
    contMDiffAt_const.mul contMDiffAt_id
  have hLg : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun h : CAff => g * h) x
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun h : CAff => g * h) x) :=
    (hLgSm.mdifferentiableAt (by simp)).hasMFDerivAt
  have hA := (horb (g * x)).comp x hLg
  have hB : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => Ug (orb h)) x
      (Ug.comp (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb x)) :=
    (Ug.hasFDerivAt.hasMFDerivAt (x := orb x)).comp x (horb x)
  have hA' : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) (fun h : CAff => Ug (orb h)) x
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb (g * x)).comp
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun h : CAff => g * h) x)) :=
    hA.congr_of_eventuallyEq (Eventually.of_forall fun h : CAff => by
      change caffRep g (caffRep h v₀) = caffRep (g * h) v₀
      rw [map_mul]; rfl)
  have heq := hA'.mfderiv.symm.trans hB.mfderiv
  exact ⟨mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun h : CAff => g * h) x X,
    congrArg (fun T => (T X : 𝓗)) heq⟩

private lemma orbitTangentSpace_eq_image (g : CAff) :
    OMA.S_mo_410472.orbitTangentSpace (ℂ × ℂ) caffRep v₀ g =
      (caffRep g) '' OMA.S_mo_410472.orbitTangentSpace (ℂ × ℂ) caffRep v₀ (1 : CAff) := by
  let orb : CAff → 𝓗 := fun h => caffRep h v₀
  have hproj_map : ∀ (w ξ : 𝓗),
      OMA.S_mo_410472.horizontalProj (caffRep g w) (caffRep g ξ) =
        caffRep g (OMA.S_mo_410472.horizontalProj w ξ) := fun w ξ => by
    simp only [OMA.S_mo_410472.horizontalProj, (caffRep g).inner_map_map,
      (caffRep g).norm_map, map_sub, map_smul]
  have hcast : ∀ {g₁ g₂ : CAff}, g₁ = g₂ → ∀ (w : 𝓗),
      (∃ Z : TangentSpace 𝓘(ℝ, ℂ × ℂ) g₁,
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb g₁ Z : 𝓗) = w) →
      (∃ Z : TangentSpace 𝓘(ℝ, ℂ × ℂ) g₂,
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb g₂ Z : 𝓗) = w) := by
    rintro g₁ _ rfl w hw; exact hw
  have h1v : caffRep g (caffRep (1 : CAff) v₀) = caffRep g v₀ := by
    rw [map_one]; rfl
  ext η; constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨Y, hY⟩ := hcast (inv_mul_cancel g) _ (mfderiv_orbit_left_mul g⁻¹ g X)
    have hch : caffRep g (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb (1 : CAff) Y : 𝓗) =
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb g X : 𝓗) := by
      rw [hY]
      change (caffRep g * caffRep g⁻¹) _ = _
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    let w₁ : 𝓗 := (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb (1 : CAff) Y : 𝓗)
    let wg : 𝓗 := (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb g X : 𝓗)
    refine ⟨OMA.S_mo_410472.horizontalProj (caffRep (1 : CAff) v₀) w₁, ⟨Y, rfl⟩, ?_⟩
    exact (hproj_map (caffRep (1 : CAff) v₀) w₁).symm.trans
      (by change OMA.S_mo_410472.horizontalProj (caffRep g (caffRep (1 : CAff) v₀))
            (caffRep g w₁) = OMA.S_mo_410472.horizontalProj (caffRep g v₀) wg
          rw [h1v]; exact congrArg (OMA.S_mo_410472.horizontalProj (caffRep g v₀)) hch)
  · rintro ⟨_, ⟨Y, rfl⟩, rfl⟩
    obtain ⟨X, hX⟩ := hcast (mul_one g) _ (mfderiv_orbit_left_mul g (1 : CAff) Y)
    let w₁ : 𝓗 := (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb (1 : CAff) Y : 𝓗)
    let wg : 𝓗 := (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, 𝓗) orb g X : 𝓗)
    have hXw : wg = caffRep g w₁ := hX
    refine ⟨X, ?_⟩
    change OMA.S_mo_410472.horizontalProj (caffRep g v₀) wg =
      caffRep g (OMA.S_mo_410472.horizontalProj (caffRep (1 : CAff) v₀) w₁)
    rw [hXw, ← h1v]
    exact hproj_map (caffRep (1 : CAff) v₀) w₁

lemma isSymplecticOrbit_v₀ :
    OMA.S_mo_410472.IsSymplecticOrbit (ℂ × ℂ) caffRep v₀ := by
  intro g
  have h1v : caffRep (1 : CAff) v₀ = v₀ := by rw [map_one]; rfl
  rw [orbitTangentSpace_eq_image g]
  rintro _ ⟨η₁, hη₁, rfl⟩ hzero
  have h1 : η₁ = 0 := symplectic_at_one η₁ hη₁ fun η₂ hη₂ => by
    have hz := hzero (caffRep g η₂) ⟨η₂, hη₂, rfl⟩
    simp only [OMA.S_mo_410472.fubiniStudyForm, (caffRep g).inner_map_map,
      (caffRep g).norm_map] at hz
    rw [h1v]; exact hz
  simp [h1]

/-! ### 9. Projective stabilizer and non-simple-connectedness of `CAff ⧸ G_{[v₀]}` -/

private lemma mem_projectiveStabilizer_v₀ (g : CAff) :
    g ∈ OMA.S_mo_410472.projectiveStabilizer caffRep v₀ v₀_ne_zero ↔
      ∃ k : ℤ, g.u = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I ∧ g.b = 0 := by
  constructor
  · intro hg
    change Projectivization.map (caffRep g).toLinearMap (caffRep g).injective
      (Projectivization.mk ℂ v₀ v₀_ne_zero) = Projectivization.mk ℂ v₀ v₀_ne_zero at hg
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff] at hg
    obtain ⟨c, hc⟩ := hg
    have hc' : caffRep g v₀ = (c : ℂ) • v₀ := (show (c : ℂ) • v₀ = caffRep g v₀ from hc).symm
    have hae : actRaw g vRaw =ᵐ[volume] fun z => (c : ℂ) * vRaw z := by
      filter_upwards [(caffRep_coeFn g v₀).symm, (actRaw_ae_congr g v₀_coeFn).symm,
        Lp.coeFn_smul (c : ℂ) v₀, v₀_coeFn] with z h1 h2 h3 h4
      rw [h2, h1, hc', h3, Pi.smul_apply, smul_eq_mul, h4]
    have hcontL : Continuous (actRaw g vRaw) := by
      unfold actRaw phase phaseVal vRaw dilRot dilRotFun; fun_prop
    have hcontR : Continuous (fun z => (c : ℂ) * vRaw z) := by
      unfold vRaw; fun_prop
    have hpt : ∀ z : ℝ × ℝ, actRaw g vRaw z = (c : ℂ) * vRaw z :=
      fun z => congrFun (hcontL.ae_eq_iff_eq volume hcontR |>.mp hae) z
    let lam : ℂ := (c : ℂ)
    have hlam_norm : ‖lam‖ = 1 := by
      have hn : ‖caffRep g v₀‖ = ‖lam • v₀‖ := congrArg norm hc'
      rw [(caffRep g).norm_map, norm_smul, norm_v₀, mul_one] at hn
      exact hn.symm
    have hmod : ∀ z : ℝ × ℝ,
        Real.exp g.u.re * Real.exp (-(((dilRot g.u z).1 - 1) ^ 2 + (dilRot g.u z).2 ^ 2) / 2) =
          Real.exp (-((z.1 - 1) ^ 2 + z.2 ^ 2) / 2) := by
      intro z
      have hn := congrArg norm (hpt z)
      rw [norm_actRaw, norm_mul, hlam_norm, one_mul] at hn
      have hpi : 0 < (Real.sqrt Real.pi)⁻¹ := by positivity
      simp only [vRaw, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hpi,
        abs_of_pos (Real.exp_pos _)] at hn
      exact mul_left_cancel₀ hpi.ne' (by linarith)
    have hlog : ∀ z : ℝ × ℝ,
        g.u.re - (((dilRot g.u z).1 - 1) ^ 2 + (dilRot g.u z).2 ^ 2) / 2 =
          -((z.1 - 1) ^ 2 + z.2 ^ 2) / 2 := by
      intro z
      have := hmod z
      rw [← Real.exp_add] at this
      exact Real.exp_injective (by convert this using 1; ring)
    have hre0 : g.u.re = 0 := by
      have h1 := hlog (1, 0)
      have h2 := hlog (dilRot (-g.u) (1, 0))
      have hinv : dilRot g.u (dilRot (-g.u) (1, 0)) = (1, 0) := (dilRot g.u).right_inv (1, 0)
      rw [hinv] at h2
      have hnn1 : 0 ≤ ((dilRot g.u (1, 0)).1 - 1) ^ 2 + (dilRot g.u (1, 0)).2 ^ 2 := by
        positivity
      have hnn2 : 0 ≤ ((dilRot (-g.u) (1, 0)).1 - 1) ^ 2 + (dilRot (-g.u) (1, 0)).2 ^ 2 := by
        positivity
      linarith
    have hd10 := hlog (1, 0)
    simp only [hre0, zero_sub, sub_self, sq] at hd10
    have hcos1 : Real.cos g.u.im = 1 ∧ Real.sin g.u.im = 0 := by
      have hsum : ((dilRot g.u (1, 0)).1 - 1) ^ 2 + (dilRot g.u (1, 0)).2 ^ 2 = 0 := by
        simp only [sq] at hd10 ⊢; linarith
      have ha : (dilRot g.u (1, 0)).1 - 1 = 0 := by nlinarith [sq_nonneg ((dilRot g.u (1, 0)).2)]
      have hb : (dilRot g.u (1, 0)).2 = 0 := by nlinarith [sq_nonneg ((dilRot g.u (1, 0)).1 - 1)]
      simp only [dilRot, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dilRotFun, hre0,
        Real.exp_zero, one_mul, mul_one, mul_zero, sub_zero, add_zero] at ha hb
      exact ⟨by linarith, hb⟩
    have hexp1 : Complex.exp g.u = 1 := by
      rw [Complex.ext_iff]
      simp [Complex.exp_re, Complex.exp_im, hre0, hcos1.1, hcos1.2]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hphase : ∀ z : ℝ × ℝ, phase g.b z = lam := by
      intro z
      have hz := hpt z
      have hdil : dilRot g.u z = z := by
        ext <;> simp [dilRot, dilRotFun, hre0, hcos1.1, hcos1.2]
      have hvne : vRaw z ≠ 0 := by
        simp only [vRaw, ne_eq, Complex.ofReal_eq_zero]
        exact (by positivity : (0 : ℝ) < _).ne'
      simp only [actRaw, hre0, Real.exp_zero, Complex.ofReal_one, one_mul, hdil] at hz
      exact mul_right_cancel₀ hvne hz
    have hlam1 : lam = 1 := by
      have := hphase (0, 0)
      simpa [phase, phaseVal] using this.symm
    have hbre : g.b.re = 0 := by
      by_contra hne
      have := hphase (Real.pi / g.b.re, 0)
      rw [hlam1] at this
      simp only [phase, phaseVal, mul_zero, sub_zero] at this
      rw [mul_div_cancel₀ _ hne, Complex.exp_pi_mul_I] at this
      norm_num at this
    have hbim : g.b.im = 0 := by
      by_contra hne
      have := hphase (0, -(Real.pi / g.b.im))
      rw [hlam1] at this
      simp only [phase, phaseVal, mul_zero, zero_sub, mul_neg, neg_neg] at this
      rw [mul_div_cancel₀ _ hne, Complex.exp_pi_mul_I] at this
      norm_num at this
    refine ⟨k, ?_, Complex.ext hbre hbim⟩
    rw [hk]; push_cast; ring
  · rintro ⟨k, hu, hb⟩
    change Projectivization.map (caffRep g).toLinearMap (caffRep g).injective
      (Projectivization.mk ℂ v₀ v₀_ne_zero) = Projectivization.mk ℂ v₀ v₀_ne_zero
    rw [Projectivization.map_mk]
    have hre : g.u.re = 0 := by simp [hu]
    have him : g.u.im = (k : ℝ) * (2 * Real.pi) := by simp [hu]; ring
    have hg1 : caffRep g v₀ = v₀ := by
      rw [Lp.ext_iff]
      filter_upwards [caffRep_coeFn g v₀, actRaw_ae_congr g v₀_coeFn, v₀_coeFn]
        with z h1 h2 h3
      rw [h1, h2, h3]
      have hsin : Real.sin (↑k * (2 * Real.pi)) = 0 := by
        rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi (2 * k)
      have hd : dilRot g.u z = z := by
        ext <;> simp [dilRot, dilRotFun, hre, him, Real.cos_int_mul_two_pi, hsin]
      simp [actRaw, hre, hb, phase, phaseVal, hd]
    congr 1

private lemma not_simplyConnected_addCircle :
    ¬ SimplyConnectedSpace (AddCircle (2 * Real.pi)) := by
  intro hsc
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    AddCircle.isCoveringMap_coe (2 * Real.pi)
  let γ : C(I, ℝ) :=
    ⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩
  let loop1 : Path (0 : AddCircle (2 * Real.pi)) 0 :=
    { toFun := fun t => (γ t : AddCircle (2 * Real.pi))
      continuous_toFun := QuotientAddGroup.continuous_mk.comp γ.continuous
      source' := by change ((2 * Real.pi * 0 : ℝ) : AddCircle (2 * Real.pi)) = 0; simp
      target' := by
        change ((2 * Real.pi * 1 : ℝ) : AddCircle (2 * Real.pi)) = 0
        rw [mul_one]
        exact AddCircle.coe_period (2 * Real.pi) }
  let loop0 : Path (0 : AddCircle (2 * Real.pi)) 0 := Path.refl 0
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic loop1 loop0
  have hF0 : ∀ t : I, F.toContinuousMap (0, t) = ((γ t : ℝ) : AddCircle (2 * Real.pi)) :=
    fun t => F.apply_zero t
  let H : C(I × I, ℝ) := hcov.liftHomotopy F.toContinuousMap γ hF0
  have hlifts : ∀ q : I × I, ((H q : ℝ) : AddCircle (2 * Real.pi)) = F.toContinuousMap q :=
    congrFun (hcov.liftHomotopy_lifts F.toContinuousMap γ hF0)
  have hH_left : H (1, 0) = 0 := by
    have hc : Continuous (fun s : I => H (s, 0)) := by fun_prop
    have heq := hcov.const_of_comp hc (fun s₁ s₂ => by
      rw [hlifts, hlifts]
      exact (F.prop' s₁ 0 (Or.inl rfl)).trans (F.prop' s₂ 0 (Or.inl rfl)).symm) 1 0
    rw [heq, hcov.liftHomotopy_zero]
    simp [γ]
  have hH_right : H (1, 1) = 2 * Real.pi := by
    have hc : Continuous (fun s : I => H (s, 1)) := by fun_prop
    have heq := hcov.const_of_comp hc (fun s₁ s₂ => by
      rw [hlifts, hlifts]
      exact (F.prop' s₁ 1 (Or.inr rfl)).trans (F.prop' s₂ 1 (Or.inr rfl)).symm) 1 0
    rw [heq, hcov.liftHomotopy_zero]
    simp [γ]
  have hH_top : H (1, 1) = H (1, 0) := by
    have hc : Continuous (fun t : I => H (1, t)) := by fun_prop
    exact hcov.const_of_comp hc (fun t₁ t₂ => by
      rw [hlifts, hlifts]
      exact (F.apply_one t₁).trans (F.apply_one t₂).symm) 1 0
  linarith [Real.two_pi_pos]

private lemma simplyConnected_of_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (r : X → Y) (s : Y → X) (hr : Continuous r) (hs : Continuous s)
    (hrs : ∀ y : Y, r (s y) = y) : SimplyConnectedSpace Y := by
  rw [simply_connected_iff_unique_homotopic]
  refine ⟨⟨r (Classical.arbitrary X)⟩, fun y₁ y₂ =>
    ⟨{ default := Quot.mk _ (((PathConnectedSpace.somePath (s y₁) (s y₂)).map hr).cast
          (hrs y₁).symm (hrs y₂).symm)
       uniq := fun q => by
         refine @Quot.ind _ _ (fun q => q = _) (fun p₁ => ?_) q
         let p₂ : Path y₁ y₂ :=
           ((PathConnectedSpace.somePath (s y₁) (s y₂)).map hr).cast (hrs y₁).symm (hrs y₂).symm
         apply Quot.sound
         obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (p₁.map hs) (p₂.map hs)
         exact ⟨{
           toFun := fun z => r (F z)
           continuous_toFun := hr.comp F.continuous
           map_zero_left := fun t => (congrArg r (F.apply_zero t)).trans (hrs (p₁ t))
           map_one_left := fun t => (congrArg r (F.apply_one t)).trans (hrs (p₂ t))
           prop' := fun u t ht => by
             rcases ht with rfl | rfl
             · exact (congrArg r (F.prop' u 0 (Or.inl rfl))).trans (hrs (p₁ 0))
             · exact (congrArg r (F.prop' u 1 (Or.inr rfl))).trans (hrs (p₁ 1)) }⟩ }⟩⟩

lemma not_simplyConnected_orbit :
    ¬ SimplyConnectedSpace
      (CAff ⧸ OMA.S_mo_410472.projectiveStabilizer caffRep v₀ v₀_ne_zero) := by
  let H := OMA.S_mo_410472.projectiveStabilizer caffRep v₀ v₀_ne_zero
  let projRaw : CAff → AddCircle (2 * Real.pi) := fun g => (g.u.im : AddCircle (2 * Real.pi))
  have hproj_rel : ∀ a b : CAff, (QuotientGroup.leftRel H).r a b → projRaw a = projRaw b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨k, hk, _⟩ := (mem_projectiveStabilizer_v₀ (a⁻¹ * b)).mp hab
    have him : (-k : ℤ) • (2 * Real.pi) = a.u.im - b.u.im := by
      have h1 := congrArg Complex.im hk
      simp only [caff_mul_u, caff_inv_u, Complex.add_im, Complex.neg_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        add_zero] at h1
      rw [zsmul_eq_mul, Int.cast_neg]
      linarith
    dsimp only [projRaw]
    rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-k, him⟩
  let proj : (CAff ⧸ H) → AddCircle (2 * Real.pi) := Quotient.lift projRaw hproj_rel
  have hproj_cont : Continuous proj := by
    refine continuous_coinduced_dom.mpr ?_
    have hc : Continuous (fun g : CAff => g.u.im) :=
      Complex.continuous_im.comp (continuous_fst.comp caffHomeo.continuous)
    exact QuotientAddGroup.continuous_mk.comp hc
  let sectRaw : ℝ → CAff ⧸ H := fun θ => QuotientGroup.mk (s := H) ⟨(θ : ℂ) * Complex.I, 0⟩
  have hsect_per : Function.Periodic sectRaw (2 * Real.pi) := by
    intro θ
    dsimp only [sectRaw]
    rw [QuotientGroup.eq, mem_projectiveStabilizer_v₀]
    refine ⟨-1, ?_, ?_⟩
    · change -(((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) + (θ : ℂ) * Complex.I = _
      push_cast; ring
    · change -Complex.exp _ * 0 + Complex.exp _ * 0 = 0
      simp
  let sect : AddCircle (2 * Real.pi) → CAff ⧸ H := hsect_per.lift
  have hsect_cont : Continuous sect := by
    refine continuous_coinduced_dom.mpr ?_
    have hc : Continuous (fun θ : ℝ => (⟨(θ : ℂ) * Complex.I, 0⟩ : CAff)) :=
      caffHomeo.symm.continuous.comp
        ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const)
    exact continuous_quot_mk.comp hc
  have hret : ∀ y : AddCircle (2 * Real.pi), proj (sect y) = y := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H θ =>
      change (((θ : ℂ) * Complex.I).im : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi))
      simp
  intro hsc
  exact not_simplyConnected_addCircle
    (simplyConnected_of_retract proj sect hproj_cont hsect_cont hret)

end Mo410472

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410472.main) := fun hmain =>
  Mo410472.not_simplyConnected_orbit
    (hmain Mo410472.CAff (ℂ × ℂ) Mo410472.𝓗 Mo410472.not_finiteDimensional_H
      Mo410472.caffRep Mo410472.isUnitaryRep_caffRep Mo410472.isIrreducibleRep_caffRep
      Mo410472.v₀ Mo410472.v₀_ne_zero Mo410472.isSmoothVector_v₀
      Mo410472.isSymplecticOrbit_v₀)
