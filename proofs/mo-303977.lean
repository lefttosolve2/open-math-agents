import OMAStatements.S_mo_303977
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace NearestGaussian
open MeasureTheory ProbabilityTheory OMA.S_mo_303977
open scoped ENNReal

/-- Transport a coupling along a measurable map on its second marginal. -/
private lemma mapRight {n : ℕ} {μ ν : Measure (Space n)} {π : Measure (Space n × Space n)}
    (hπ : Coupling μ ν π) {T : Space n → Space n} (hT : Measurable T) :
    Coupling μ (ν.map T) (π.map (fun p => (p.1,T p.2))) := by
  have hm : Measurable (fun p : Space n × Space n => (p.1,T p.2)) :=
    measurable_fst.prodMk (hT.comp measurable_snd)
  constructor
  · rw [Measure.map_map measurable_fst hm]
    exact hπ.1
  · rw [Measure.map_map measurable_snd hm, ← hπ.2, Measure.map_map hT measurable_snd]
    rfl

private lemma diagonalCoupling {n : ℕ} (μ : Measure (Space n)) :
    Coupling μ μ (μ.map (fun x => (x,x))) := by
  constructor <;> rw [Measure.map_map (by fun_prop) (by fun_prop)] <;>
    exact Measure.map_id

private lemma costNonneg {n : ℕ} (π : Measure (Space n × Space n)) :
    0 ≤ ∫ q, ‖q.1 - q.2‖^2 ∂π := integral_nonneg (fun _ => sq_nonneg _)

/-- Each nondegenerate Gaussian itself belongs to the approximating family. -/
private theorem gaussianDistanceZero {n : ℕ} {μ : Measure (Space n)} (hμ : GaussianDensityLaw μ) :
    distanceSquared μ = 0 := by
  let S := {s : ℝ | ∃ ν, GaussianDensityLaw ν ∧ ∃ π, Coupling μ ν π ∧
    s = ∫ q, ‖q.1 - q.2‖^2 ∂π}
  have h0 : 0 ∈ S := by
    refine ⟨μ,hμ,_,diagonalCoupling μ,?_⟩
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp
  have hl : ∀ s ∈ S, (0 : ℝ) ≤ s := by
    rintro s ⟨ν,_,π,_,rfl⟩
    exact costNonneg π
  exact le_antisymm (csInf_le ⟨0,hl⟩ h0) (le_csInf ⟨0,h0⟩ hl)

/-- Normalization of any coupling with a nondegenerate Gaussian target. -/
private theorem normalizeCoupling {n : ℕ} {μ ν : Measure (Space n)}
    {π : Measure (Space n × Space n)} (hg : GaussianDensityLaw ν) (hπ : Coupling μ ν π) :
    ∃ (b : Space n) (A : Space n ≃L[ℝ] Space n) (ρ : Measure (Space n × Space n)),
      Coupling μ (stdGaussian (Space n)) ρ ∧
      π = ρ.map (fun p => (p.1,b+A p.2)) := by
  obtain ⟨b,A,rfl⟩ := hg
  let T (x : Space n) := b + A x
  let U (x : Space n) := A.symm (x-b)
  have t : Measurable T := by dsimp [T]; fun_prop
  have u : Measurable U := by dsimp [U]; fun_prop
  have ut : U ∘ T = id := by funext x; simp [U,T]
  have tu (x : Space n) : T (U x) = x := by simp [U,T]
  refine ⟨b,A,π.map (fun p => (p.1,U p.2)),?_,?_⟩
  · have h := mapRight hπ u
    change Coupling μ (((stdGaussian (Space n)).map T).map U) _ at h
    rwa [Measure.map_map u t, ut, Measure.map_id] at h
  · have h1 : Measurable (fun p : Space n × Space n => (p.1,T p.2)) :=
      measurable_fst.prodMk (t.comp measurable_snd)
    have h2 : Measurable (fun p : Space n × Space n => (p.1,U p.2)) :=
      measurable_fst.prodMk (u.comp measurable_snd)
    rw [Measure.map_map h1 h2]
    have hi : (fun p : Space n × Space n => (p.1,T p.2)) ∘ (fun p => (p.1,U p.2)) = id := by
      funext p; simp [Function.comp_def,tu]
    rw [hi,Measure.map_id]

/-- Exact reparametrization of the transport cost by standard-normal latent
variables. Every coupling on either side can be used on the other side. -/
private theorem distanceAsRegression {n : ℕ} (μ : Measure (Space n)) :
    distanceSquared μ = sInf {s : ℝ | ∃ (b : Space n) (A : Space n ≃L[ℝ] Space n)
      (ρ : Measure (Space n × Space n)), Coupling μ (stdGaussian (Space n)) ρ ∧
      s = ∫ p, ‖p.1 - (b + A p.2)‖^2 ∂ρ} := by
  unfold distanceSquared
  congr 1
  ext s
  constructor
  · rintro ⟨ν,hν,π,hπ,rfl⟩
    obtain ⟨b,A,ρ,hρ,rfl⟩ := normalizeCoupling hν hπ
    refine ⟨b,A,ρ,hρ,?_⟩
    rw [integral_map (by fun_prop) (by fun_prop)]
  · rintro ⟨b,A,ρ,hρ,rfl⟩
    let T (x : Space n) := b + A x
    have hm : Measurable T := by dsimp [T]; fun_prop
    refine ⟨_,⟨b,A,rfl⟩,_,mapRight hρ hm,?_⟩
    rw [integral_map (by fun_prop (disch := assumption)) (by fun_prop)]

private lemma normalCoordinateMean {n : ℕ} (i : Fin n) :
    (∫ z : Space n, z i ∂stdGaussian (Space n)) = 0 :=
  integral_strongDual_stdGaussian (EuclideanSpace.proj i)

private lemma normalCoordinateGram {n : ℕ} (i j : Fin n) :
    (∫ z : Space n, z i * z j ∂stdGaussian (Space n)) = if i = j then 1 else 0 := by
  let a := EuclideanSpace.single i (1:ℝ)
  let b := EuclideanSpace.single j (1:ℝ)
  have H := covarianceBilin_apply (IsGaussian.memLp_id (stdGaussian (Space n)) 2 (by simp)) a b
  simp only [integral_id_stdGaussian,sub_zero,covarianceBilin_stdGaussian,
    innerSL_apply_apply] at H
  change inner ℝ a b = _ at H
  by_cases hij : i = j
  · subst j; simpa [a,b,EuclideanSpace.inner_single_left] using H.symm
  · simpa [a,b,EuclideanSpace.inner_single_left,PiLp.single_apply,Pi.single_apply,hij,Ne.symm hij] using H.symm

private lemma latentMemLp {n : ℕ} {μ : Measure (Space n)} {ρ : Measure (Space n × Space n)}
    (hρ : Coupling μ (stdGaussian (Space n)) ρ) (j : Fin n) :
    MemLp (fun q : Space n × Space n => q.2 j) 2 ρ := by
  have h := (IsGaussian.memLp_id (stdGaussian (Space n)) 2 (by simp)).continuousLinearMap_comp
    (EuclideanSpace.proj j : Space n →L[ℝ] ℝ)
  exact h.comp_measurePreserving (show MeasurePreserving Prod.snd ρ (stdGaussian (Space n)) from
    ⟨measurable_snd,hρ.2⟩)

private lemma integralInnerL2 {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂ρ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  simp [hx,hy,real_inner_comm,mul_comm]

private theorem latentOrthonormal {n : ℕ} {μ : Measure (Space n)} {ρ : Measure (Space n × Space n)}
    (hρ : Coupling μ (stdGaussian (Space n)) ρ) :
    Orthonormal ℝ (fun j => (latentMemLp hρ j).toLp _) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [integralInnerL2]
  have H := normalCoordinateGram i j
  rw [← hρ.2,integral_map measurable_snd.aemeasurable (by fun_prop)] at H
  exact H

/-- Completing the square for one response and all the latent regressors.
The same identity applies row by row to a vector-valued response in L². -/
private theorem regressionSquare {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (Y : H) (Z : Fin n → H) (hZ : Orthonormal ℝ Z) (a : Fin n → ℝ) :
    ‖Y - ∑ i, a i • Z i‖^2 =
      ‖Y‖^2 - (∑ i, (inner ℝ Y (Z i))^2) + ∑ i, (a i-inner ℝ Y (Z i))^2 := by
  have normSum : ‖∑ i, a i • Z i‖^2 = ∑ i, (a i)^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl; intro i _
    rw [real_inner_smul_left,hZ.inner_right_fintype]; ring
  rw [norm_sub_sq_real,inner_sum,normSum]
  simp only [real_inner_smul_right]
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← mul_assoc,← Finset.mul_sum]
  ring_nf
  rw [Finset.sum_mul]
  ring

/-- The regression square identity specialized to the standardized
couplings in the original problem; the optimizing coefficients are the
cross moments of the centered coordinate with each normal coordinate. -/
private theorem coordinateRegression {n : ℕ} {μ : Measure (Space n)} {ρ : Measure (Space n × Space n)}
    (hρ : Coupling μ (stdGaussian (Space n)) ρ) (f : Space n × Space n → ℝ)
    (hf : MemLp f 2 ρ) (a : Fin n → ℝ) :
    let Z := fun j => (latentMemLp hρ j).toLp _
    ‖hf.toLp f - ∑ i, a i • Z i‖^2 =
      (∫ q, (f q)^2 ∂ρ) - (∑ i, (∫ q, f q * q.2 i ∂ρ)^2) +
        ∑ i, (a i - ∫ q, f q * q.2 i ∂ρ)^2 := by
  dsimp only
  rw [regressionSquare _ _ (latentOrthonormal hρ) a]
  simp_rw [integralInnerL2]
  rw [← real_inner_self_eq_norm_sq, integralInnerL2]
  simp [sq]

/-- Conservation of kinetic energy by the elastic collision in the statement. -/
private theorem elasticEnergy {n : ℕ} (v w z : Space n) (hz : z ≠ 0) :
    let c := (1/2 : ℝ) • (v+w)
    let u := (‖v-w‖/(2*‖z‖)) • z
    ‖c+u‖^2 + ‖c-u‖^2 = ‖v‖^2 + ‖w‖^2 := by
  dsimp only
  rw [parallelogram_law_with_norm ℝ,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_of_nonneg (by positivity)]
  have hn := norm_ne_zero_iff.mpr hz
  have H := parallelogram_law_with_norm ℝ v w
  field_simp [hn]
  nlinarith [H]

private lemma normalAtomless : NullSingletonClass (stdGaussian (Space 2)) := by
  apply IsGaussian.nullSingletonClass
  intro x he
  have G := normalCoordinateGram (0 : Fin 2) 0
  have M := normalCoordinateMean (0 : Fin 2)
  rw [he] at G M
  simp at G M
  nlinarith

private theorem maxwellProductionZero (c β : ℝ) :
    production (fun v => c * Real.exp (-β * ‖v‖^2)) = 0 := by
  letI := normalAtomless
  unfold production
  have h (v w : Space 2) : (∫⁻ z : Space 2,
      let mid := (1/2 : ℝ) • (v+w)
      let off := (‖v-w‖/(2*‖z‖)) • z
      let f := fun a : Space 2 => c*Real.exp (-β*‖a‖^2)
      let a := f v * f w
      let b := f (mid+off) * f (mid-off)
      ENNReal.ofReal ((a-b)*(Real.log a-Real.log b)) ∂stdGaussian (Space 2)) = 0 := by
    apply (lintegral_congr_ae _).trans (lintegral_zero (μ := stdGaussian (Space 2)))
    have nz : ∀ᵐ z ∂stdGaussian (Space 2), z ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : Space 2))
    filter_upwards [nz] with z hz
    dsimp only
    have energy := elasticEnergy v w z hz
    dsimp only at energy
    have prod (x y : ℝ) : (c*Real.exp x)*(c*Real.exp y) = c^2*Real.exp (x+y) := by
      rw [Real.exp_add]; ring
    rw [prod,prod,show -β*‖v‖^2+-β*‖w‖^2 =
      -β*‖(1/2:ℝ) • (v+w)+(‖v-w‖/(2*‖z‖)) • z‖^2+
      -β*‖(1/2:ℝ) • (v+w)-(‖v-w‖/(2*‖z‖)) • z‖^2 by
        nlinarith [congrArg (fun a : ℝ => β*a) energy]]
    simp
  simpa only [h,lintegral_zero]

private noncomputable def coords : Space 2 ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma coordsVolume : MeasurePreserving coords volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma coordsNormal : MeasurePreserving coords (stdGaussian (Space 2))
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have he : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      (Measure.pi (fun _ => gaussianReal 0 1)) (stdGaussian (Space 2)) :=
    ⟨(MeasurableEquiv.toLp _ _).measurable, map_pi_eq_stdGaussian⟩
  exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).comp he.symm

private noncomputable def productPDF (a b : NNReal) (x : Space 2) : ℝ :=
  gaussianPDFReal 0 a (coords x).1 * gaussianPDFReal 0 b (coords x).2

private lemma coordsProductPDF {a b : NNReal} (ha : a ≠ 0) (hb : b ≠ 0) :
    MeasurePreserving coords (densityLaw (productPDF a b))
      ((gaussianReal 0 a).prod (gaussianReal 0 b)) := by
  refine ⟨coords.measurable,?_⟩
  rw [gaussianReal_of_var_ne_zero 0 ha,gaussianReal_of_var_ne_zero 0 hb,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  ext S hS
  rw [Measure.map_apply coords.measurable hS,withDensity_apply _ hS]
  change (volume.withDensity _) (coords ⁻¹' S) = ∫⁻ z in S, _ ∂(volume : Measure (ℝ × ℝ))
  rw [withDensity_apply _ (coords.measurable hS),← coordsVolume.map_eq,
    setLIntegral_map hS (by fun_prop) coords.measurable]
  apply lintegral_congr
  intro x
  exact ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)

private lemma standardDensity : densityLaw (productPDF 1 1) = stdGaussian (Space 2) := by
  have E := (coordsProductPDF (a := 1) (b := 1) one_ne_zero one_ne_zero).map_eq.trans
    coordsNormal.map_eq.symm
  have H := congrArg (Measure.map coords.symm) E
  simpa using H

private lemma productPDF_pos {a b : NNReal} (ha : a ≠ 0) (hb : b ≠ 0) (x : Space 2) :
    0 < productPDF a b x :=
  mul_pos (gaussianPDFReal_pos _ _ _ ha) (gaussianPDFReal_pos _ _ _ hb)

private lemma productPDF_continuous (a b : NNReal) : Continuous (productPDF a b) := by
  change Continuous (fun x : Space 2 => gaussianPDFReal 0 a (x 0) * gaussianPDFReal 0 b (x 1))
  unfold gaussianPDFReal
  fun_prop

private lemma standardProduction : production (productPDF 1 1) = 0 := by
  have eqn : productPDF 1 1 = fun x : Space 2 =>
      ((Real.sqrt (2 * Real.pi))⁻¹)^2 * Real.exp (-(1/2 : ℝ) * ‖x‖^2) := by
    funext x
    change gaussianPDFReal 0 1 (x 0) * gaussianPDFReal 0 1 (x 1) = _
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [show -(1 / 2 : ℝ) * ((x 0)^2 + (x 1)^2) =
      -(x 0)^2 / 2 + -(x 1)^2 / 2 by ring, Real.exp_add]
    ring
  rw [eqn]
  exact maxwellProductionZero _ _

private lemma standardGaussianLaw : GaussianDensityLaw (densityLaw (productPDF 1 1)) := by
  rw [standardDensity]
  refine ⟨0, ContinuousLinearEquiv.refl ℝ _, ?_⟩
  simp


private lemma anisotropicGaussianLaw : GaussianDensityLaw (densityLaw (productPDF 1 4)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let d : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfUnit (M := ℝ)
    (Units.mk0 (2:ℝ) (by norm_num))).toContinuousLinearEquiv
  let A := (e.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr d)).trans e.symm
  have h2 : MeasurePreserving (fun t : ℝ => 2*t) (gaussianReal 0 1) (gaussianReal 0 4) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1 <;> norm_num <;> rfl
  have hp := (MeasurePreserving.id (gaussianReal 0 1)).prod h2
  have h := (coordsProductPDF (a := 1) (b := 4) one_ne_zero (by norm_num)).symm.comp
    (hp.comp coordsNormal)
  refine ⟨0,A,?_⟩
  rw [← h.map_eq]
  congr 1
  funext z
  simp only [zero_add]
  apply e.injective
  change e (coords.symm _) = e (e.symm _)
  rw [e.apply_symm_apply]
  change coords (coords.symm _) = _
  rw [coords.apply_symm_apply]
  rfl

private lemma stdNormalOpenPos : Measure.IsOpenPosMeasure (stdGaussian (Space 2)) := by
  have h : (volume : Measure (Space 2)) ≪ densityLaw (productPDF 1 1) :=
    withDensity_absolutelyContinuous'
      (ENNReal.continuous_ofReal.comp (productPDF_continuous 1 1)).aemeasurable
      (Filter.Eventually.of_forall fun x =>
        (ENNReal.ofReal_pos.mpr (productPDF_pos one_ne_zero one_ne_zero x)).ne')
  rw [← standardDensity]
  exact ⟨fun U hU hne hzero => hU.measure_ne_zero volume hne (h hzero)⟩

private abbrev Triple := Space 2 × Space 2 × Space 2

private noncomputable def collisionMid (p : Triple) : Space 2 := (1/2 : ℝ) • (p.1 + p.2.1)
private noncomputable def collisionOff (p : Triple) : Space 2 :=
  (‖p.1-p.2.1‖ / (2*‖p.2.2‖)) • p.2.2
private noncomputable def incoming (g : Space 2 → ℝ) (p : Triple) :=
  g p.1 * g p.2.1
private noncomputable def outgoing (g : Space 2 → ℝ) (p : Triple) :=
  g (collisionMid p + collisionOff p) * g (collisionMid p - collisionOff p)
private noncomputable def dissipation (g : Space 2 → ℝ) (p : Triple) :=
  (incoming g p - outgoing g p) * (Real.log (incoming g p) - Real.log (outgoing g p))

private lemma dissipation_measurable {g : Space 2 → ℝ} (hg : Continuous g) :
    Measurable (dissipation g) := by
  unfold dissipation incoming outgoing collisionMid collisionOff
  fun_prop

private lemma dissipation_continuousAt {g : Space 2 → ℝ} (hg : Continuous g)
    (hp : ∀ x, 0 < g x) (p : Triple) (hz : p.2.2 ≠ 0) :
    ContinuousAt (dissipation g) p := by
  have hm : Continuous collisionMid := by unfold collisionMid; fun_prop
  have hoff : ContinuousAt collisionOff p := by
    unfold collisionOff
    fun_prop (disch := exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hz))
  have hi : Continuous (incoming g) := by unfold incoming; fun_prop
  have ho : ContinuousAt (outgoing g) p := by
    exact (hg.continuousAt.comp (hm.continuousAt.add hoff)).mul
      (hg.continuousAt.comp (hm.continuousAt.sub hoff))
  have i0 : 0 < incoming g p := mul_pos (hp _) (hp _)
  have o0 : 0 < outgoing g p := mul_pos (hp _) (hp _)
  exact (hi.continuousAt.sub ho).mul ((hi.continuousAt.log i0.ne').sub (ho.log o0.ne'))

private lemma production_pos_of_collision {g : Space 2 → ℝ} (hg : Continuous g)
    (hp : ∀ x, 0 < g x) (p : Triple) (hz : p.2.2 ≠ 0) (hpos : 0 < dissipation g p) :
    0 < production g := by
  letI : Measure.IsOpenPosMeasure (stdGaussian (Space 2)) := stdNormalOpenPos
  let ν := (volume : Measure (Space 2)).prod (stdGaussian (Space 2))
  let π := (volume : Measure (Space 2)).prod ν
  letI : ν.IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
  letI : π.IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
  let H : Triple → ℝ≥0∞ := fun x => ENNReal.ofReal (dissipation g x)
  have hH : Measurable H := ENNReal.continuous_ofReal.measurable.comp (dissipation_measurable hg)
  have hnh : Function.support H ∈ nhds p := by
    filter_upwards [(dissipation_continuousAt hg hp p hz).eventually (lt_mem_nhds hpos)] with x hx
    exact (ENNReal.ofReal_pos.mpr hx).ne'
  have hnonzero : 0 < ∫⁻ x, H x ∂π :=
    (lintegral_pos_iff_support hH).mpr (Measure.measure_pos_of_mem_nhds π hnh)
  rw [lintegral_prod H hH.aemeasurable] at hnonzero
  change 0 < ∫⁻ v, ∫⁻ w, ∫⁻ z, H (v,w,z) ∂stdGaussian (Space 2) ∂volume ∂volume
  convert hnonzero using 1
  apply lintegral_congr
  intro v
  exact (lintegral_prod (fun q => H (v,q)) (hH.comp (by fun_prop)).aemeasurable).symm



private lemma anisotropicProduction : 0 < production (productPDF 1 4) := by
  let u : Space 2 := EuclideanSpace.single 0 1
  let v : Space 2 := EuclideanSpace.single 1 1
  let g := productPDF 1 4
  have hp (x : Space 2) : 0 < g x := productPDF_pos one_ne_zero (by norm_num) x
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 := by simp [v]
  let p : Triple := (u,-u,v)
  have hm : collisionMid p = 0 := by simp [p,collisionMid]
  have ho : collisionOff p = v := by
    simp only [p,collisionOff,sub_neg_eq_add,← two_smul ℝ u,norm_smul,hu,hv]
    norm_num
  let c := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * 4))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have val (x : Space 2) : g x = c * Real.exp (-(x 0)^2 / 2 - (x 1)^2 / 8) := by
    change gaussianPDFReal 0 1 (x 0) * gaussianPDFReal 0 4 (x 1) = _
    dsimp [gaussianPDFReal,c]
    norm_num only [NNReal.coe_ofNat,NNReal.coe_one,mul_one,sub_zero,show (2:ℝ)*4 = 8 by norm_num]
    rw [sub_eq_add_neg,Real.exp_add]
    ring_nf
  have hneg (x : Space 2) : g (-x) = g x := by rw [val,val]; simp
  have huv : g u < g v := by
    rw [val,val]
    apply mul_lt_mul_of_pos_left _ hc
    apply Real.exp_lt_exp.mpr
    norm_num [u,v,PiLp.single_apply,Pi.single_apply]
  have hi : incoming g p < outgoing g p := by
    change g u * g (-u) < g (collisionMid p + collisionOff p) * g (collisionMid p - collisionOff p)
    rw [hm,ho,zero_add,zero_sub,hneg,hneg]
    exact mul_lt_mul_of_pos_of_nonneg' huv huv.le (hp _) (hp _).le
  apply production_pos_of_collision (productPDF_continuous _ _) hp p
  · change v ≠ 0; intro h; simp [h] at hv
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hi)
      (sub_neg.mpr (Real.log_lt_log (mul_pos (hp _) (hp _)) hi))

private lemma entropyExample :
    ∃ f g : Space 2 → ℝ, Continuous f ∧ Continuous g ∧
      (∀ x, 0 < f x ∧ 0 < g x) ∧ GaussianDensityLaw (densityLaw f) ∧
      GaussianDensityLaw (densityLaw g) ∧ distanceSquared (densityLaw f) = 0 ∧
      distanceSquared (densityLaw g) = 0 ∧ production f = 0 ∧ 0 < production g :=
  ⟨_,_,productPDF_continuous 1 1,productPDF_continuous 1 4,
    fun x => ⟨productPDF_pos one_ne_zero one_ne_zero x,productPDF_pos one_ne_zero (by norm_num) x⟩,
    standardGaussianLaw,anisotropicGaussianLaw,gaussianDistanceZero standardGaussianLaw,
    gaussianDistanceZero anisotropicGaussianLaw,standardProduction,anisotropicProduction⟩



/-- Express the Hilbert space regression formula directly as an integral. -/
private lemma rowIntegral {n : ℕ} {μ : Measure (Space n)} {ρ : Measure (Space n × Space n)}
    (hρ : Coupling μ (stdGaussian (Space n)) ρ) (f : Space n × Space n → ℝ)
    (hf : MemLp f 2 ρ) (a : Fin n → ℝ) :
    (∫ q, (f q - ∑ j, a j * q.2 j)^2 ∂ρ) =
      (∫ q, (f q)^2 ∂ρ) - (∑ j, (∫ q, f q * q.2 j ∂ρ)^2) +
        ∑ j, (a j - ∫ q, f q * q.2 j ∂ρ)^2 := by
  rw [← coordinateRegression hρ f hf a]
  let Z := fun j => (latentMemLp hρ j).toLp _
  let P := ∑ j, a j • Z j
  change _ = ‖hf.toLp f - P‖ ^ 2
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  have hc (j : Fin n) : ∀ᵐ q ∂ρ, (a j • Z j) q = a j * q.2 j := by
    filter_upwards [Lp.coeFn_smul (a j) (Z j),(latentMemLp hρ j).coeFn_toLp] with q hq hz
    change Z j q = _ at hz
    simpa only [hq,Pi.smul_apply,hz,smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) P,Lp.coeFn_fun_finsetSum Finset.univ (fun j => a j • Z j),
    hf.coeFn_toLp,Filter.eventually_all.mpr hc] with q hsub hsum hq hcq
  change P q = _ at hsum
  simp only [hsub,Pi.sub_apply,hq,hsum,hcq,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

private noncomputable def crossRow {n : ℕ} (m : Space n) (ρ : Measure (Space n × Space n))
    (i j : Fin n) := ∫ q, (q.1 i - m i) * q.2 j ∂ρ

private lemma couplingProb {n : ℕ} {μ : Measure (Space n)} {ρ : Measure (Space n × Space n)}
    (hρ : Coupling μ (stdGaussian (Space n)) ρ) : IsProbabilityMeasure ρ := by
  constructor
  have hu := congrArg (fun ν : Measure (Space n) => ν Set.univ) hρ.2
  simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using hu

private lemma sourceRow {n : ℕ} {μ : Measure (Space n)} {ρ : Measure (Space n × Space n)}
    (hρ : Coupling μ (stdGaussian (Space n)) ρ) (hμ : MemLp (id : Space n → Space n) 2 μ)
    (i : Fin n) : MemLp (fun q : Space n × Space n => q.1 i) 2 ρ :=
  (hμ.continuousLinearMap_comp (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)).comp_measurePreserving
    (show MeasurePreserving Prod.fst ρ μ from ⟨measurable_fst,hρ.1⟩)

private lemma centeredCross {n : ℕ} {μ : Measure (Space n)} {ρ : Measure (Space n × Space n)}
    (hρ : Coupling μ (stdGaussian (Space n)) ρ) (hμ : MemLp (id : Space n → Space n) 2 μ)
    (m b : Space n) (i j : Fin n) :
    (∫ q, (q.1 i - b i) * q.2 j ∂ρ) = crossRow m ρ i j := by
  letI := couplingProb hρ
  have hZ := latentMemLp hρ j
  have hz : (∫ q : Space n × Space n, q.2 j ∂ρ) = 0 := by
    have h := normalCoordinateMean j
    rw [← hρ.2,integral_map measurable_snd.aemeasurable (by fun_prop)] at h
    exact h
  have hc (c : ℝ) : (∫ q, (q.1 i - c) * q.2 j ∂ρ) = ∫ q, q.1 i * q.2 j ∂ρ := by
    simp_rw [sub_mul]
    have hs : Integrable (fun q : Space n × Space n => q.1 i * q.2 j) ρ := (sourceRow hρ hμ i).integrable_mul hZ
    rw [integral_sub hs
      ((hZ.integrable (by norm_num)).const_mul c),integral_const_mul,hz,mul_zero,sub_zero]
  exact (hc _).trans (hc _).symm



private lemma rowBias {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {Y : X → ℝ} (hY : MemLp Y 2 ρ) (b : ℝ) :
    (∫ q, (Y q - b)^2 ∂ρ) =
      (∫ q, (Y q - ∫ t, Y t ∂ρ)^2 ∂ρ) + ((∫ t, Y t ∂ρ) - b)^2 := by
  have hf : MemLp (fun q => Y q - b) 2 ρ := hY.sub (memLp_const b)
  have hv := variance_eq_sub hf
  rw [variance_sub_const hY.aestronglyMeasurable, variance_eq_integral hY.aemeasurable] at hv
  change _ = (∫ q, (Y q-b)^2 ∂ρ) - (∫ q, Y q-b ∂ρ)^2 at hv
  rw [integral_sub (hY.integrable (by norm_num)) (integrable_const b)] at hv
  simpa using (sub_eq_iff_eq_add.mp hv.symm)

private lemma rowMean {n : ℕ} {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    {ρ : Measure (Space n × Space n)} (hρ : Coupling μ (stdGaussian (Space n)) ρ)
    (hμ : MemLp (id : Space n → Space n) 2 μ) (i : Fin n) :
    (∫ q, q.1 i ∂ρ) = (∫ x, x ∂μ) i := by
  have h := (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).integral_comp_comm (hμ.integrable (by norm_num))
  change (∫ x, x i ∂μ) = (∫ x, x ∂μ) i at h
  rw [← hρ.1,integral_map measurable_fst.aemeasurable (by fun_prop)] at h
  rw [hρ.1] at h
  exact h

private lemma affineRow {n : ℕ} {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    {ρ : Measure (Space n × Space n)} (hρ : Coupling μ (stdGaussian (Space n)) ρ)
    (hμ : MemLp (id : Space n → Space n) 2 μ) (i : Fin n) (b : Space n) (a : Fin n → ℝ) :
    let m := ∫ x, x ∂μ
    (∫ q, (q.1 i - b i - ∑ j, a j * q.2 j)^2 ∂ρ) =
      (∫ q, (q.1 i - m i)^2 ∂ρ) + (m i - b i)^2 - (∑ j, (crossRow m ρ i j)^2) +
        ∑ j, (a j - crossRow m ρ i j)^2 := by
  dsimp only
  letI := couplingProb hρ
  have hf : MemLp (fun q : Space n × Space n => q.1 i - b i) 2 ρ :=
    (sourceRow hρ hμ i).sub (memLp_const _)
  rw [rowIntegral hρ _ hf a]
  simp only [centeredCross hρ hμ (∫ x, x ∂μ) b i]
  have h := rowBias (sourceRow hρ hμ i) (b i)
  rw [rowMean hρ hμ i] at h
  rw [h]



private noncomputable abbrev basis (n : ℕ) := PiLp.basisFun 2 ℝ (Fin n)
private noncomputable abbrev coefficients {n : ℕ} (A : Module.End ℝ (Space n)) :=
  LinearMap.toMatrix (basis n) (basis n) A

private lemma matrixAction {n : ℕ} (A : Module.End ℝ (Space n)) (x : Space n) (i : Fin n) :
    A x i = ∑ j, coefficients A i j * x j := by
  exact (congrFun (A.toMatrix_mulVec_repr (basis n) (basis n) x) i).symm

private lemma vectorSquares {n : ℕ} {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {f : X → Space n} (hf : MemLp f 2 ρ) :
    (∫ x, ‖f x‖^2 ∂ρ) = ∑ i, ∫ x, (f x i)^2 ∂ρ := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  apply integral_finsetSum
  intro i _
  exact (hf.continuousLinearMap_comp (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)).integrable_sq

private noncomputable def fitError {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j - C i j)^2

private lemma fitError_nonneg {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ fitError A C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private noncomputable def affineCost {n : ℕ} (ρ : Measure (Space n × Space n))
    (b : Space n) (A : Module.End ℝ (Space n)) := ∫ q, ‖q.1 - (b + A q.2)‖^2 ∂ρ

private lemma affineFormula {n : ℕ} {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    {ρ : Measure (Space n × Space n)} (hρ : Coupling μ (stdGaussian (Space n)) ρ)
    (hμ : MemLp (id : Space n → Space n) 2 μ) (b : Space n) (A : Module.End ℝ (Space n)) :
    let m := ∫ x, x ∂μ
    affineCost ρ b A = (∫ x, ‖x-m‖^2 ∂μ) + ‖m-b‖^2 -
      correlationSquared m ρ + fitError (coefficients A) (crossRow m ρ) := by
  let m := ∫ x, x ∂μ
  letI := couplingProb hρ
  have hfst : MeasurePreserving Prod.fst ρ μ := ⟨measurable_fst,hρ.1⟩
  have hsnd : MeasurePreserving Prod.snd ρ (stdGaussian (Space n)) := ⟨measurable_snd,hρ.2⟩
  have hx : MemLp (Prod.fst : Space n × Space n → Space n) 2 ρ := hμ.comp_measurePreserving hfst
  have hz : MemLp (Prod.snd : Space n × Space n → Space n) 2 ρ :=
    (IsGaussian.memLp_id (stdGaussian (Space n)) 2 (by simp)).comp_measurePreserving hsnd
  have hres : MemLp (fun q : Space n × Space n => q.1 - (b + A q.2)) 2 ρ :=
    hx.sub ((memLp_const b).add (hz.continuousLinearMap_comp (LinearMap.toContinuousLinearMap A)))
  have hcen : MemLp (fun x : Space n => x-m) 2 μ := hμ.sub (memLp_const m)
  have hi (i : Fin n) : (∫ q, ((q.1 - (b + A q.2)) i)^2 ∂ρ) =
      (∫ x, ((x-m) i)^2 ∂μ) + ((m-b) i)^2 - (∑ j, (crossRow m ρ i j)^2) +
        ∑ j, (coefficients A i j - crossRow m ρ i j)^2 := by
    change (∫ q, (q.1 i - (b i + A q.2 i))^2 ∂ρ) = _
    simp_rw [matrixAction A _ i, ← sub_sub]
    rw [affineRow hρ hμ i b]
    have he : (∫ q, (q.1 i - m i)^2 ∂ρ) = ∫ x : Space n, (x i - m i)^2 ∂μ := by
      conv_rhs => rw [← hρ.1,integral_map measurable_fst.aemeasurable (by fun_prop)]
    change (∫ q, (q.1 i - m i)^2 ∂ρ) + _ - _ + _ = _
    rw [he]
    rfl
  change (∫ q, ‖q.1 - (b+A q.2)‖^2 ∂ρ) = (∫ x, ‖x-m‖^2 ∂μ) + ‖m-b‖^2 - _ + _
  rw [vectorSquares hres,vectorSquares hcen,EuclideanSpace.real_norm_sq_eq]
  simp_rw [hi]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rfl



private lemma distance_le_affine {n : ℕ} {μ : Measure (Space n)} {ρ : Measure (Space n × Space n)}
    (hρ : Coupling μ (stdGaussian (Space n)) ρ) (b : Space n) (A : Space n ≃L[ℝ] Space n) :
    distanceSquared μ ≤ affineCost ρ b A.toLinearEquiv.toLinearMap := by
  rw [distanceAsRegression]
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨b',A',ρ',_,rfl⟩
    exact integral_nonneg (fun _ => sq_nonneg _)
  · exact ⟨b,A,ρ,hρ,rfl⟩

private lemma optimalMatrix {n : ℕ} {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    {ρ : Measure (Space n × Space n)} (hρ : Coupling μ (stdGaussian (Space n)) ρ)
    (hμ : MemLp (id : Space n → Space n) 2 μ) :
    let m := ∫ x, x ∂μ
    0 ≤ (∫ x, ‖x-m‖^2 ∂μ) - correlationSquared m ρ ∧
    distanceSquared μ ≤ (∫ x, ‖x-m‖^2 ∂μ) - correlationSquared m ρ := by
  let m := ∫ x, x ∂μ
  let C : Matrix (Fin n) (Fin n) ℝ := crossRow m ρ
  let T := C.toLin (basis n) (basis n)
  let s := (∫ x, ‖x-m‖^2 ∂μ) - correlationSquared m ρ
  have hT : coefficients T = C := LinearMap.toMatrix_toLin _ _ _
  have hopt : affineCost ρ m T = s := by
    rw [affineFormula hρ hμ]
    change _ + ‖m-m‖^2 - _ + fitError (coefficients T) C = _
    simp [s,m,hT,fitError]
  constructor
  · change 0 ≤ s
    rw [← hopt]
    exact integral_nonneg (fun _ => sq_nonneg _)
  · let B (t : ℝ) : Module.End ℝ (Space n) := t • LinearMap.id + T
    let Q (t : ℝ) := s + fitError (coefficients (B t)) C
    have hQ : Continuous Q := by
      change Continuous (fun t : ℝ => s + ∑ i, ∑ j, ((coefficients (t • LinearMap.id + T)) i j - C i j)^2)
      simp only [coefficients,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      fun_prop
    have hzero : Q 0 = s := by simp [Q,B,hT,fitError]
    have ha : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, t ∉ spectrum ℝ (-T) :=
      (nhdsNE_le_cofinite (0:ℝ)) (Module.End.finite_spectrum (-T)).compl_mem_cofinite
    change distanceSquared μ ≤ s
    rw [← hzero]
    apply ge_of_tendsto (x := nhdsWithin (0:ℝ) {(0:ℝ)}ᶜ) (hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [ha] with t ht
    have hi : IsUnit (B t) := by
      simpa only [sub_neg_eq_add,Module.algebraMap_end_eq_smul_id] using spectrum.notMem_iff.mp ht
    let A := (LinearMap.GeneralLinearGroup.toLinearEquiv hi.unit).toContinuousLinearEquiv
    have hA : A.toLinearEquiv.toLinearMap = B t := by
      change (hi.unit : Module.End ℝ (Space n)) = _
      exact hi.unit_spec
    have h := distance_le_affine hρ m A
    rw [hA,affineFormula hρ hμ] at h
    change distanceSquared μ ≤ _ + ‖m-m‖^2 - _ + _ at h
    simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using h

private theorem variational {n : ℕ} (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Space n → Space n) 2 μ) :
    let m := ∫ x, x ∂μ
    distanceSquared μ = (∫ x, ‖x-m‖^2 ∂μ) -
      sSup {t | ∃ ρ, Coupling μ (stdGaussian (Space n)) ρ ∧ t = correlationSquared m ρ} := by
  let m := ∫ x, x ∂μ
  let S := ∫ x, ‖x-m‖^2 ∂μ
  let U := {t | ∃ ρ, Coupling μ (stdGaussian (Space n)) ρ ∧ t = correlationSquared m ρ}
  let γ := stdGaussian (Space n)
  have hprod : Coupling μ γ (μ.prod γ) :=
    ⟨measurePreserving_fst.map_eq, measurePreserving_snd.map_eq⟩
  have hne : U.Nonempty := ⟨_,μ.prod γ,hprod,rfl⟩
  have hb : BddAbove U := by
    refine ⟨S,?_⟩
    rintro _ ⟨ρ,hρ,rfl⟩
    exact sub_nonneg.mp (optimalMatrix hρ hμ).1
  change distanceSquared μ = S - sSup U
  apply le_antisymm
  · have h : sSup U ≤ S - distanceSquared μ := by
      apply csSup_le hne
      rintro _ ⟨ρ,hρ,rfl⟩
      have H := (optimalMatrix hρ hμ).2
      change distanceSquared μ ≤ S - correlationSquared m ρ at H
      linarith
    linarith
  · rw [distanceAsRegression]
    refine le_csInf ⟨_,m,ContinuousLinearEquiv.refl ℝ _,_,hprod,rfl⟩ ?_
    rintro _ ⟨b,A,ρ,hρ,rfl⟩
    have H : correlationSquared m ρ ≤ sSup U := le_csSup hb ⟨ρ,hρ,rfl⟩
    change S - sSup U ≤ affineCost ρ b A.toLinearEquiv.toLinearMap
    rw [affineFormula hρ hμ]
    change S - sSup U ≤ S + ‖m-b‖^2 - correlationSquared m ρ + _
    linarith [fitError_nonneg (coefficients A.toLinearEquiv.toLinearMap) (crossRow m ρ),
      sq_nonneg ‖m-b‖]

theorem fullSolution : type_of% @OMA.S_mo_303977.main := by
  refine ⟨?_,entropyExample⟩
  intro n μ hμ hm
  letI := hμ
  exact variational μ hm


end NearestGaussian

theorem OMA.solution : type_of% @OMA.S_mo_303977.main := NearestGaussian.fullSolution
