import OMAStatements.S_mo_477360
import Mathlib

/-!
# Gaussian data for the exponential kernel on a Euclidean ball

Boby asked the structural question on MathOverflow. Mateusz Kwaśnicki gave
the one-dimensional answer. The analysis of exponential potentials of balls
by Barceló and Carbery provides context for the differential inverse.

We prove uniqueness on the support by a full-support spectral measure.
Invariance identifies the boundary component. A second convolution with the
normalized exponential kernel turns the inverse Fourier multiplier into an
integer power of the Helmholtz operator. For interior regularity, separate a
compact smooth extension of the data from a source at positive distance.
Rationalizing the distance expresses the far-field integral as an average
of a smooth function over bounded parameters, even for unbounded sources.

Source: https://mathoverflow.net/questions/477360
Related work: https://arxiv.org/abs/1507.02502
Credit: @manolosake (Lean proof)
-/

namespace BallPotentialCovariance
open MeasureTheory

noncomputable def transportedParts {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (ν : SignedMeasure X) : JordanDecomposition Y where
  posPart := ν.toJordanDecomposition.posPart.map e
  negPart := ν.toJordanDecomposition.negPart.map e
  mutuallySingular := e.measurableEmbedding.mutuallySingular_map ν.toJordanDecomposition.mutuallySingular

theorem jordan_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (ν : SignedMeasure X) :
    SignedMeasure.toJordanDecomposition (ν.map e) = transportedParts e ν := by
  apply SignedMeasure.toJordanDecomposition_eq
  ext1 s hs
  rw [VectorMeasure.map_apply ν e.measurable hs,
      ν.apply_eq_posPart_real_sub_negPart_real (e.measurable hs),
      JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs]
  simp only [transportedParts, map_measureReal_apply e.measurable hs]

theorem variation_map_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (ν : SignedMeasure X) {s : Set Y} (hs : MeasurableSet s) :
    SignedMeasure.totalVariation (ν.map e) s = ν.totalVariation (e ⁻¹' s) := by
  simp only [SignedMeasure.totalVariation, jordan_map, transportedParts,
    Measure.add_apply, Measure.map_apply e.measurable hs]

noncomputable def exponentialPotential {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (ν : SignedMeasure X) (rate : ℝ) (x : X) : ℝ :=
  (∫ y, Real.exp (-rate * dist x y) ∂ν.toJordanDecomposition.posPart) -
    (∫ y, Real.exp (-rate * dist x y) ∂ν.toJordanDecomposition.negPart)

theorem potential_map_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y) (he : Isometry e)
    (ν : SignedMeasure X) (rate : ℝ) (x : X) :
    exponentialPotential (ν.map e) rate (e x) = exponentialPotential ν rate x := by
  simp only [exponentialPotential, jordan_map, transportedParts, integral_map_equiv,
    he.dist_eq]

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- For the precise ball and Gaussian of the proposed statement, uniqueness
among supported solutions implies invariance under every orthogonal map. -/
theorem orthogonal_invariance_of_unique {n : ℕ} (R rate : ℝ) (ν : SignedMeasure (Space n))
    (support : ν.totalVariation (Metric.closedBall (0 : Space n) R)ᶜ = 0)
    (data : ∀ x ∈ Metric.closedBall (0 : Space n) R,
      exponentialPotential ν rate x = Real.exp (-(‖x‖ ^ 2) / 2))
    (unique : ∀ η : SignedMeasure (Space n),
      η.totalVariation (Metric.closedBall (0 : Space n) R)ᶜ = 0 →
      (∀ x ∈ Metric.closedBall (0 : Space n) R,
        exponentialPotential η rate x = Real.exp (-(‖x‖ ^ 2) / 2)) → η = ν)
    (T : Space n ≃ₗᵢ[ℝ] Space n) : ν.map T = ν := by
  let e : Space n ≃ᵐ Space n := T.toHomeomorph.toMeasurableEquiv
  change ν.map e = ν
  apply unique
  · rw [variation_map_apply e ν Metric.isClosed_closedBall.measurableSet.compl]
    have hpre : e ⁻¹' (Metric.closedBall (0 : Space n) R)ᶜ =
        (Metric.closedBall (0 : Space n) R)ᶜ := by
      ext x
      change (¬ T x ∈ Metric.closedBall (0 : Space n) R) ↔ ¬ x ∈ Metric.closedBall (0 : Space n) R
      simp [Metric.mem_closedBall, dist_zero_right]
    rwa [hpre]
  · intro x hx
    have hmem : T.symm x ∈ Metric.closedBall (0 : Space n) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hpotential := potential_map_isometry e T.isometry ν rate (T.symm x)
    change exponentialPotential (ν.map e) rate (T (T.symm x)) = _ at hpotential
    rw [T.apply_symm_apply] at hpotential
    rw [hpotential, data _ hmem, T.symm.norm_map]

/-- Zero spectral energy for a strictly positive multiplier distinguishes
all finite measures. The spectral integral is taken over Euclidean volume. -/
theorem measures_eq_of_zero_fourier_energy {n : ℕ}
    (μ η : Measure (Space n)) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (weight : Space n → ℝ) (positive : ∀ᵐ ξ ∂volume, 0 < weight ξ)
    (finiteEnergy : Integrable (fun ξ => weight ξ * ‖charFun μ ξ - charFun η ξ‖^2))
    (zeroEnergy : (∫ ξ, weight ξ * ‖charFun μ ξ - charFun η ξ‖^2) = 0) :
    μ = η := by
  have hn : 0 ≤ᵐ[volume] fun ξ => weight ξ * ‖charFun μ ξ - charFun η ξ‖^2 := by
    filter_upwards [positive] with ξ hξ
    exact mul_nonneg hξ.le (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn finiteEnergy).mp zeroEnergy
  have hchar : charFun μ =ᵐ[volume] charFun η := by
    filter_upwards [positive,hz] with ξ hw hξ
    have hsq : ‖charFun μ ξ - charFun η ξ‖^2 = 0 :=
      (mul_eq_zero.mp hξ).resolve_left hw.ne'
    simpa [sub_eq_zero] using hsq
  exact Measure.ext_of_charFun
    (Measure.eq_of_ae_eq hchar continuous_charFun continuous_charFun)

/-- In particular, a signed measure with zero energy of its Jordan difference is zero. -/
theorem signed_eq_zero_of_fourier_energy {n : ℕ} (ν : SignedMeasure (Space n))
    (weight : Space n → ℝ) (positive : ∀ᵐ ξ ∂volume, 0 < weight ξ)
    (finiteEnergy : Integrable (fun ξ => weight ξ *
      ‖charFun ν.toJordanDecomposition.posPart ξ - charFun ν.toJordanDecomposition.negPart ξ‖^2))
    (zeroEnergy : (∫ ξ, weight ξ *
      ‖charFun ν.toJordanDecomposition.posPart ξ - charFun ν.toJordanDecomposition.negPart ξ‖^2) = 0) :
    ν = 0 := by
  have parts := measures_eq_of_zero_fourier_energy _ _ weight positive finiteEnergy zeroEnergy
  ext1 s hs
  rw [ν.apply_eq_posPart_real_sub_negPart_real hs, parts, sub_self, zero_apply]

end BallPotentialCovariance

namespace BallKernelEnergy
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem integral_charFun_swap {n : ℕ} (μ σ : Measure (Space n))
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    (∫ x, charFun σ x ∂μ) = ∫ t, charFun μ t ∂σ := by
  let f := fun (x t : Space n) => Complex.exp (↑⟪t,x⟫ * Complex.I)
  have hint : Integrable (Function.uncurry f) (μ.prod σ) := by
    apply (integrable_const (1 : ℝ)).mono'
    · dsimp [f, Function.uncurry]
      fun_prop
    · apply ae_of_all
      intro v
      simp [f, Function.uncurry, Complex.norm_exp_ofReal_mul_I]
  change (∫ x, ∫ t, f x t ∂σ ∂μ) = _
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [f, charFun_apply, real_inner_comm t]

theorem cross_kernel_energy {n : ℕ} (μ η σ : Measure (Space n))
    [IsFiniteMeasure μ] [IsFiniteMeasure η] [IsFiniteMeasure σ] :
    (∫ x, ∫ y, charFun σ (x-y) ∂η ∂μ) =
      ∫ t, charFun μ t * conj (charFun η t) ∂σ := by
  let diff := fun u : Space n × Space n => u.1-u.2
  let law := (μ.prod η).map diff
  have hm : Measurable diff := by dsimp [diff]; fun_prop
  have hint : Integrable (fun u => charFun σ (diff u)) (μ.prod η) :=
    (integrable_const (σ.real Set.univ)).mono' (by dsimp [diff]; fun_prop)
      (ae_of_all _ fun _ => norm_charFun_le _)
  have hchar (t : Space n) : charFun law t = charFun μ t * conj (charFun η t) := by
    rw [← charFun_neg]
    change (∫ u, Complex.exp (↑⟪u,t⟫ * Complex.I) ∂(μ.prod η).map diff) = _
    rw [integral_map hm.aemeasurable (by fun_prop)]
    have factor (x y : Space n) :
        Complex.exp (↑⟪x-y,t⟫ * Complex.I) =
        Complex.exp (↑⟪x,t⟫ * Complex.I) * Complex.exp (↑⟪y,-t⟫ * Complex.I) := by
      rw [← Complex.exp_add, inner_sub_left, inner_neg_right]
      congr 1
      push_cast
      ring
    simp only [diff, factor, charFun_apply]
    exact integral_prod_mul (μ := μ) (ν := η)
      (fun x => Complex.exp (↑⟪x,t⟫ * Complex.I)) (fun y => Complex.exp (↑⟪y,-t⟫ * Complex.I))
  calc
    _ = ∫ u, charFun σ (diff u) ∂(μ.prod η) := (integral_prod _ hint).symm
    _ = ∫ x, charFun σ x ∂law := (integral_map hm.aemeasurable (by fun_prop)).symm
    _ = ∫ t, charFun law t ∂σ := integral_charFun_swap law σ
    _ = _ := integral_congr_ae (ae_of_all _ hchar)

/-- Potentials of the kernel charFun σ distinguish finite positive measures
when they agree almost everywhere for each measure and σ has full support. -/
theorem eq_of_same_kernel_potential {n : ℕ} (μ η σ : Measure (Space n))
    [IsFiniteMeasure μ] [IsFiniteMeasure η] [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (agreeμ : ∀ᵐ x ∂μ, (∫ y, charFun σ (x-y) ∂μ) = ∫ y, charFun σ (x-y) ∂η)
    (agreeη : ∀ᵐ x ∂η, (∫ y, charFun σ (x-y) ∂μ) = ∫ y, charFun σ (x-y) ∂η) :
    μ = η := by
  have hμ := integral_congr_ae agreeμ
  have hη := integral_congr_ae agreeη
  rw [cross_kernel_energy, cross_kernel_energy] at hμ hη
  have pair (A B : Measure (Space n)) [IsFiniteMeasure A] [IsFiniteMeasure B] :
      Integrable (fun t => charFun A t * conj (charFun B t)) σ := by
    apply (integrable_const (A.real Set.univ * B.real Set.univ)).mono' (by fun_prop)
    apply ae_of_all
    intro t
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (by positivity)
  let f := fun t => charFun μ t - charFun η t
  have expand (t) : f t * conj (f t) =
      (charFun μ t * conj (charFun μ t) - charFun μ t * conj (charFun η t)) -
      (charFun η t * conj (charFun μ t) - charFun η t * conj (charFun η t)) := by
    simp only [f, map_sub, sub_mul, mul_sub]
    ring
  have integrable : Integrable (fun t => f t * conj (f t)) σ := by
    simp_rw [expand]
    exact ((pair μ μ).sub (pair μ η)).sub ((pair η μ).sub (pair η η))
  have zero : (∫ t, f t * conj (f t) ∂σ) = 0 := by
    simp_rw [expand]
    have outer := integral_sub ((pair μ μ).sub (pair μ η)) ((pair η μ).sub (pair η η))
    simp only [Pi.sub_apply] at outer
    rw [outer, integral_sub (pair μ μ) (pair μ η), integral_sub (pair η μ) (pair η η), hμ, hη]
    ring
  have normZero : (∫ t, ‖f t‖^2 ∂σ) = 0 := by
    calc
      _ = ∫ t, (f t * conj (f t)).re ∂σ := by simp [Complex.mul_conj, Complex.sq_norm]
      _ = (∫ t, f t * conj (f t) ∂σ).re := integral_re integrable
      _ = 0 := by simp [zero]
  have normInt : Integrable (fun t => ‖f t‖^2) σ := by
    simpa [Complex.mul_conj, Complex.sq_norm] using integrable.re
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all σ (fun t => sq_nonneg ‖f t‖))
    normInt).mp normZero
  apply Measure.ext_of_charFun
  apply Measure.eq_of_ae_eq (μ := σ) _ continuous_charFun continuous_charFun
  filter_upwards [hz] with t ht
  simpa [f, sub_eq_zero] using ht

noncomputable def signedKernelPotential {n : ℕ} (σ : Measure (Space n))
    (ν : SignedMeasure (Space n)) (x : Space n) : ℂ :=
  (∫ y, charFun σ (x-y) ∂ν.toJordanDecomposition.posPart) -
    ∫ y, charFun σ (x-y) ∂ν.toJordanDecomposition.negPart

theorem signed_unique_on_support {n : ℕ} (σ : Measure (Space n))
    [IsFiniteMeasure σ] [σ.IsOpenPosMeasure] (ν ρ : SignedMeasure (Space n)) (S : Set (Space n))
    (hν : ν.totalVariation Sᶜ = 0) (hρ : ρ.totalVariation Sᶜ = 0)
    (same : ∀ x ∈ S, signedKernelPotential σ ν x = signedKernelPotential σ ρ x) : ν = ρ := by
  let A := ν.toJordanDecomposition.posPart + ρ.toJordanDecomposition.negPart
  let B := ν.toJordanDecomposition.negPart + ρ.toJordanDecomposition.posPart
  have supp (τ : SignedMeasure (Space n)) (h : τ.totalVariation Sᶜ = 0) :
      τ.toJordanDecomposition.posPart Sᶜ = 0 ∧ τ.toJordanDecomposition.negPart Sᶜ = 0 := by
    simpa [SignedMeasure.totalVariation,Measure.add_apply] using h
  have hA : ∀ᵐ x ∂A, x ∈ S := by
    rw [ae_iff]
    change A Sᶜ = 0
    simp [A,Measure.add_apply,(supp ν hν).1,(supp ρ hρ).2]
  have hB : ∀ᵐ x ∂B, x ∈ S := by
    rw [ae_iff]
    change B Sᶜ = 0
    simp [B,Measure.add_apply,(supp ν hν).2,(supp ρ hρ).1]
  have integ (μ : Measure (Space n)) [IsFiniteMeasure μ] (x : Space n) :
      Integrable (fun y => charFun σ (x-y)) μ :=
    (integrable_const (σ.real Set.univ)).mono' (by fun_prop) (ae_of_all _ fun _ => norm_charFun_le _)
  have agree (x : Space n) (hx : x ∈ S) :
      (∫ y, charFun σ (x-y) ∂A) = ∫ y, charFun σ (x-y) ∂B := by
    dsimp [A,B]
    rw [integral_add_measure (integ _ x) (integ _ x), integral_add_measure (integ _ x) (integ _ x)]
    have eq := same x hx
    unfold signedKernelPotential at eq
    linear_combination eq
  have equality := eq_of_same_kernel_potential A B σ (hA.mono agree) (hB.mono agree)
  ext1 s hs
  rw [ν.apply_eq_posPart_real_sub_negPart_real hs, ρ.apply_eq_posPart_real_sub_negPart_real hs]
  have values := congrArg (fun m : Measure (Space n) => m.real s) equality
  simp only [A,B] at values
  rw [measureReal_add_apply (μ₁ := ν.toJordanDecomposition.posPart) (μ₂ := ρ.toJordanDecomposition.negPart),
      measureReal_add_apply (μ₁ := ν.toJordanDecomposition.negPart) (μ₂ := ρ.toJordanDecomposition.posPart)] at values
  linarith

/-- A full-support finite spectral measure with characteristic function
exp(-rate*norm) suffices for uniqueness with the real, signed ball potential. -/
theorem exp_unique_of_spectrum {n : ℕ} (rate : ℝ) (σ : Measure (Space n))
    [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (spectrum : ∀ t, charFun σ t = (Real.exp (-rate*‖t‖) : ℂ))
    (ν ρ : SignedMeasure (Space n)) (S : Set (Space n))
    (hν : ν.totalVariation Sᶜ = 0) (hρ : ρ.totalVariation Sᶜ = 0)
    (same : ∀ x ∈ S,
      (∫ y, Real.exp (-rate*dist x y) ∂ν.toJordanDecomposition.posPart) -
        (∫ y, Real.exp (-rate*dist x y) ∂ν.toJordanDecomposition.negPart) =
      (∫ y, Real.exp (-rate*dist x y) ∂ρ.toJordanDecomposition.posPart) -
        (∫ y, Real.exp (-rate*dist x y) ∂ρ.toJordanDecomposition.negPart)) : ν = ρ := by
  apply signed_unique_on_support σ ν ρ S hν hρ
  intro x hx
  simpa only [signedKernelPotential,spectrum,← dist_eq_norm,integral_complex_ofReal,Complex.ofReal_sub]
    using congrArg (fun a : ℝ => (a : ℂ)) (same x hx)

end BallKernelEnergy

namespace BallExponentialSpectrum
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace

noncomputable def boole (b x : ℝ) : ℝ := x - b/x
private noncomputable def leftRoot (b t : ℝ) := (t - Real.sqrt (t^2+4*b))/2
private noncomputable def rightRoot (b t : ℝ) := (t + Real.sqrt (t^2+4*b))/2

private theorem root_sides {b : ℝ} (hb : 0 < b) (t : ℝ) :
    leftRoot b t < 0 ∧ 0 < rightRoot b t := by
  have gap : |t| < Real.sqrt (t^2+4*b) := by
    rw [← Real.sqrt_sq_eq_abs t]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  dsimp [leftRoot,rightRoot]
  constructor <;> linarith [le_abs_self t,neg_le_abs t]

private theorem root_images {b : ℝ} (hb : 0 < b) (t : ℝ) :
    boole b (leftRoot b t) = t ∧ boole b (rightRoot b t) = t := by
  have equation (u : ℝ) (hne : u ≠ 0) (h : u^2 - t*u - b = 0) : boole b u = t := by
    dsimp [boole]
    field_simp
    nlinarith
  have sq := Real.sq_sqrt (show 0 ≤ t^2+4*b by positivity)
  constructor
  · apply equation _ (root_sides hb t).1.ne
    dsimp [leftRoot]
    nlinarith
  · apply equation _ (root_sides hb t).2.ne'
    dsimp [rightRoot]
    nlinarith

private theorem increasing_on_branch {b x y : ℝ} (hb : 0 < b) (h : x < y)
    (hxy : 0 < x*y) : boole b x < boole b y := by
  have hx : x ≠ 0 := fun e => by simp [e] at hxy
  have hy : y ≠ 0 := fun e => by simp [e] at hxy
  have fact : boole b y - boole b x = (y-x)*(1+b/(x*y)) := by
    dsimp [boole]
    field_simp
    ring
  exact sub_pos.mp (fact ▸ mul_pos (sub_pos.mpr h) (by positivity))

/-- Boole's two inverse branches have interval lengths adding to the
length of the original interval. The value at the pole is irrelevant. -/
theorem boole_preserves_volume {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (boole b) volume volume := by
  have hm : Measurable (boole b) := by unfold boole; fun_prop
  have neg : StrictMonoOn (boole b) (Iio 0) :=
    fun _ hx _ hy h => increasing_on_branch hb h (mul_pos_of_neg_of_neg hx hy)
  have pos : StrictMonoOn (boole b) (Ioi 0) :=
    fun _ hx _ hy h => increasing_on_branch hb h (mul_pos hx hy)
  refine ⟨hm,(Measure.ext_of_Ioc volume _ ?_).symm⟩
  intro a c hac
  have images := root_images hb
  have sides := root_sides hb
  have hl := neg.lt_iff_lt (sides a).1 (sides c).1
  have hr := pos.lt_iff_lt (sides a).2 (sides c).2
  rw [(images a).1,(images c).1] at hl
  rw [(images a).2,(images c).2] at hr
  have pre : boole b ⁻¹' Ioc a c =ᵐ[volume]
      ((Ioc (leftRoot b a) (leftRoot b c) ∪ Ioc (rightRoot b a) (rightRoot b c)) : Set ℝ) := by
    have nz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [nz] with x hx
    apply propext
    change (a < boole b x ∧ boole b x ≤ c) ↔
      (leftRoot b a < x ∧ x ≤ leftRoot b c) ∨ (rightRoot b a < x ∧ x ≤ rightRoot b c)
    rcases lt_or_gt_of_ne hx with hn | hp
    · have low := neg.lt_iff_lt (sides a).1 hn
      have high := neg.le_iff_le hn (sides c).1
      rw [(images a).1] at low
      rw [(images c).1] at high
      have hother : ¬ rightRoot b a < x := by linarith [(sides a).2]
      tauto
    · have low := pos.lt_iff_lt (sides a).2 hp
      have high := pos.le_iff_le hp (sides c).2
      rw [(images a).2] at low
      rw [(images c).2] at high
      have hother : ¬ x ≤ leftRoot b c := by linarith [(sides c).1]
      tauto
  have dis : Disjoint (Ioc (leftRoot b a) (leftRoot b c)) (Ioc (rightRoot b a) (rightRoot b c)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    linarith [hx.2,hy.1,(sides c).1,(sides a).2]
  rw [Measure.map_apply hm measurableSet_Ioc,measure_congr pre,measure_union dis measurableSet_Ioc,
    Real.volume_Ioc,Real.volume_Ioc,Real.volume_Ioc,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (hl.mp hac).le) (sub_nonneg.mpr (hr.mp hac).le)]
  congr 1
  dsimp [leftRoot,rightRoot]
  ring

/-- Averaging a Gaussian Fourier multiplier over an inverse normal scale. -/
theorem scalar_mixture (b : ℝ) (hb : 0 ≤ b) :
    (∫ s, Real.exp (-(b/s)^2/2) ∂gaussianReal 0 1) = Real.exp (-b) := by
  rcases hb.eq_or_lt with e | hb
  · simp [← e]
  have hp := boole_preserves_volume hb
  have mass : (∫ s, gaussianPDFReal 0 1 (boole b s)) = 1 := by
    rw [← integral_map hp.measurable.aemeasurable (measurable_gaussianPDFReal 0 1).aestronglyMeasurable,
      hp.map_eq,integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  calc
    _ = ∫ s, Real.exp (-b) * gaussianPDFReal 0 1 (boole b s) := by
      apply integral_congr_ae
      have nz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
      filter_upwards [nz] with s hs
      have he : Real.exp (-s^2/2) * Real.exp (-(b/s)^2/2) =
          Real.exp (-b) * Real.exp (-(boole b s)^2/2) := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        dsimp [boole]
        field_simp
        ring
      simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
      rw [mul_assoc,he]
      ring
    _ = _ := by rw [integral_const_mul,mass,mul_one]

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def ratio {n : ℕ} (rate : ℝ) (q : ℝ × Space n) : Space n := (rate/q.1) • q.2
noncomputable def spectrum (n : ℕ) (rate : ℝ) : Measure (Space n) :=
  ((gaussianReal 0 1).prod (stdGaussian (Space n))).map (ratio rate)

private theorem measurable_ratio {n : ℕ} (rate : ℝ) :
    Measurable (ratio (n := n) rate) := by unfold ratio; fun_prop

instance spectrum_probability (n : ℕ) (rate : ℝ) : IsProbabilityMeasure (spectrum n rate) :=
  Measure.isProbabilityMeasure_map (measurable_ratio rate).aemeasurable

theorem spectrum_charFun {n : ℕ} (rate : ℝ) (hr : 0 ≤ rate) (t : Space n) :
    charFun (spectrum n rate) t = (Real.exp (-rate*‖t‖) : ℂ) := by
  have hint : Integrable (fun q : ℝ × Space n => Complex.exp (↑⟪ratio rate q,t⟫ * Complex.I))
      ((gaussianReal 0 1).prod (stdGaussian (Space n))) := by
    apply (integrable_const (1 : ℝ)).mono'
    · unfold ratio
      fun_prop
    · exact ae_of_all _ fun q => by simp [Complex.norm_exp_ofReal_mul_I]
  have inside (s : ℝ) : (∫ x : Space n, Complex.exp (↑⟪ratio rate (s,x),t⟫ * Complex.I)
      ∂stdGaussian (Space n)) = (Real.exp (-((rate*‖t‖)/s)^2/2) : ℂ) := by
    calc
      _ = charFun (stdGaussian (Space n)) ((rate/s) • t) := by
        simp only [ratio,charFun_apply,real_inner_smul_left,real_inner_smul_right]
      _ = _ := by
        rw [charFun_stdGaussian,Complex.ofReal_exp]
        congr 1
        rw [norm_smul,Real.norm_eq_abs]
        have he : -(|rate / s| * ‖t‖)^2 / 2 = -((rate * ‖t‖) / s)^2 / 2 := by
          rw [mul_pow,sq_abs]
          ring
        exact_mod_cast he
  rw [charFun_apply,spectrum,integral_map (measurable_ratio rate).aemeasurable (by fun_prop),
    integral_prod _ hint]
  simp_rw [inside]
  rw [integral_complex_ofReal,scalar_mixture _ (mul_nonneg hr (norm_nonneg _)), neg_mul]

theorem spectrum_full_support {n : ℕ} (rate : ℝ) (hr : 0 < rate) :
    (spectrum n rate).IsOpenPosMeasure := by
  let : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).isOpenPosMeasure
  let : (stdGaussian (Space n)).IsOpenPosMeasure := by
    rw [← map_pi_eq_stdGaussian]
    exact (PiLp.continuous_toLp _ _).isOpenPosMeasure_map (WithLp.toLp_surjective _)
  refine ⟨fun U hU hnonempty => ?_⟩
  obtain ⟨y,hy⟩ := hnonempty
  rw [spectrum,Measure.map_apply (measurable_ratio rate) hU.measurableSet]
  let q : ℝ × Space n := (1,rate⁻¹ • y)
  have him : ratio rate q = y := by
    simp [q,ratio,smul_smul,hr.ne']
  have hcont : ContinuousAt (ratio rate) q := by
    unfold ratio
    have hs : ContinuousAt (fun p : ℝ × Space n => rate/p.1) q :=
      continuousAt_const.div continuous_fst.continuousAt (by simp [q])
    exact hs.smul (continuous_snd.continuousAt (x := q))
  exact (Measure.measure_pos_of_mem_nhds _ (hcont.preimage_mem_nhds (hU.mem_nhds (him ▸ hy)))).ne'

/-- Supported finite signed measures are uniquely determined by their exponential
potentials on their common supporting set, in every Euclidean dimension. -/
theorem unique_exponential_on_support {n : ℕ} (rate : ℝ) (hr : 0 < rate)
    (ν ρ : SignedMeasure (Space n)) (S : Set (Space n))
    (hν : ν.totalVariation Sᶜ = 0) (hρ : ρ.totalVariation Sᶜ = 0)
    (same : ∀ x ∈ S, BallPotentialCovariance.exponentialPotential ν rate x =
      BallPotentialCovariance.exponentialPotential ρ rate x) : ν = ρ := by
  let := spectrum_full_support (n := n) rate hr
  exact BallKernelEnergy.exp_unique_of_spectrum rate (spectrum n rate) (spectrum_charFun rate hr.le)
    ν ρ S hν hρ same

/-- The complete orthogonal invariance conclusion of the proposed Boby statement. -/
theorem ball_gaussian_orthogonal {n : ℕ} (R rate : ℝ) (hr : 0 < rate)
    (ν : SignedMeasure (Space n)) (supp : ν.totalVariation (Metric.closedBall (0 : Space n) R)ᶜ = 0)
    (data : ∀ x ∈ Metric.closedBall (0 : Space n) R,
      BallPotentialCovariance.exponentialPotential ν rate x = Real.exp (-(‖x‖^2)/2))
    (T : Space n ≃ₗᵢ[ℝ] Space n) : ν.map T = ν := by
  apply BallPotentialCovariance.orthogonal_invariance_of_unique R rate ν supp data _ T
  intro η suppη dataη
  exact unique_exponential_on_support rate hr η ν _ suppη supp
    (fun x hx => (dataη x hx).trans (data x hx).symm)

end BallExponentialSpectrum

namespace BallBoundaryRigidity
open MeasureTheory Set Metric
open scoped Pointwise RealInnerProductSpace
open BallPotentialCovariance (exponentialPotential)
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def restrictedParts {X : Type*} [MeasurableSpace X]
    (ν : SignedMeasure X) (A : Set X) : JordanDecomposition X where
  posPart := ν.toJordanDecomposition.posPart.restrict A
  negPart := ν.toJordanDecomposition.negPart.restrict A
  mutuallySingular := ν.toJordanDecomposition.mutuallySingular.mono
    Measure.restrict_le_self Measure.restrict_le_self

theorem variation_restrict {X : Type*} [MeasurableSpace X]
    (ν : SignedMeasure X) {A : Set X} (hA : MeasurableSet A) :
    SignedMeasure.totalVariation (ν.restrict A) = ν.totalVariation.restrict A := by
  have jordan : SignedMeasure.toJordanDecomposition (ν.restrict A) = restrictedParts ν A := by
    apply SignedMeasure.toJordanDecomposition_eq
    ext1 s hs
    rw [VectorMeasure.restrict_apply _ hA hs, ν.apply_eq_posPart_real_sub_negPart_real (hs.inter hA),
      JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs]
    simp only [restrictedParts, measureReal_restrict_apply hs]
  simp only [SignedMeasure.totalVariation, jordan, restrictedParts, Measure.restrict_add]

private theorem variation_null_of_restrict_zero {X : Type*} [MeasurableSpace X]
    (ν : SignedMeasure X) {A : Set X} (hA : MeasurableSet A) (hz : ν.restrict A = 0) :
    ν.totalVariation A = 0 := by
  apply Measure.restrict_eq_zero.mp
  rw [← variation_restrict ν hA, hz, SignedMeasure.totalVariation_zero]

theorem potential_smul {n : ℕ} (ν : SignedMeasure (Space n)) (c rate : ℝ) (x : Space n) :
    exponentialPotential (c • ν) rate x = c * exponentialPotential ν rate x := by
  simp only [exponentialPotential, SignedMeasure.toJordanDecomposition_smul_real]
  rcases le_or_gt 0 c with hc | hc
  · rw [JordanDecomposition.real_smul_posPart_nonneg _ _ hc,
      JordanDecomposition.real_smul_negPart_nonneg _ _ hc]
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hc]
    ring
  · rw [JordanDecomposition.real_smul_posPart_neg _ _ hc,
      JordanDecomposition.real_smul_negPart_neg _ _ hc]
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (neg_nonneg.mpr hc.le)]
    ring

theorem radial_potential {n : ℕ} (ν : SignedMeasure (Space n))
    (inv : ∀ T : Space n ≃ₗᵢ[ℝ] Space n, ν.map T = ν)
    (rate : ℝ) {x y : Space n} (hn : ‖x‖ = ‖y‖) :
    exponentialPotential ν rate x = exponentialPotential ν rate y := by
  let T : Space n ≃ₗᵢ[ℝ] Space n := Submodule.reflection (ℝ ∙ (x-y))ᗮ
  have he : T x = y := Submodule.reflection_sub hn
  have hp := BallPotentialCovariance.potential_map_isometry T.toHomeomorph.toMeasurableEquiv T.isometry ν rate x
  change exponentialPotential (ν.map T) rate (T x) = _ at hp
  rw [inv T, he] at hp
  exact hp.symm

abbrev UnitSphere (n : ℕ) := sphere (0 : Space n) 1
noncomputable def dilate {n : ℕ} (R : ℝ) (u : UnitSphere n) : Space n := R • (u : Space n)
noncomputable def shell (n : ℕ) (R : ℝ) : SignedMeasure (Space n) :=
  (volume : Measure (Space n)).toSphere.toSignedMeasure.map (dilate R)
private theorem measurable_dilate {n : ℕ} (R : ℝ) : Measurable (dilate (n := n) R) := by
  unfold dilate
  fun_prop

private noncomputable def onUnit {n : ℕ} (T : Space n ≃ₗᵢ[ℝ] Space n) (u : UnitSphere n) : UnitSphere n :=
  ⟨T (u : Space n), mem_sphere_zero_iff_norm.mpr (T.norm_map _ |>.trans (mem_sphere_zero_iff_norm.mp u.2))⟩

/-- Orthogonal maps take the truncated cone under a measurable patch to the
truncated cone under the transformed patch. -/
private theorem cone_preimage {n : ℕ} (T : Space n ≃ₗᵢ[ℝ] Space n)
    (R : ℝ) (U : Set (Space n)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (dilate R ⁻¹' (T ⁻¹' U))) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' (dilate R ⁻¹' U))) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨r,hr,_,⟨onUnit T u,?_,rfl⟩,?_⟩
    · change R • T (u : Space n) ∈ U
      simpa only [mem_preimage, dilate, map_smul] using hu
    · simp [onUnit]
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,he⟩
    refine ⟨r,hr,_,⟨onUnit T.symm u,?_,rfl⟩,?_⟩
    · change T (R • T.symm (u : Space n)) ∈ U
      simpa only [mem_preimage, dilate, map_smul, T.apply_symm_apply] using hu
    · apply T.injective
      simpa [onUnit] using he

theorem shell_invariant {n : ℕ} (R : ℝ) (T : Space n ≃ₗᵢ[ℝ] Space n) :
    (shell n R).map T = shell n R := by
  ext1 s hs
  have hm := measurable_dilate (n := n) R
  rw [VectorMeasure.map_apply _ T.continuous.measurable hs, shell,
    VectorMeasure.map_apply _ hm (T.continuous.measurable hs), VectorMeasure.map_apply _ hm hs,
    Measure.toSignedMeasure_apply_measurable (hm (T.continuous.measurable hs)),
    Measure.toSignedMeasure_apply_measurable (hm hs)]
  unfold Measure.real
  rw [Measure.toSphere_apply' _ (hm (T.continuous.measurable hs)), Measure.toSphere_apply' _ (hm hs),
    cone_preimage T R s, T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding]

theorem shell_supported {n : ℕ} (R : ℝ) (hR : 0 ≤ R) :
    (shell n R).totalVariation (sphere (0 : Space n) R)ᶜ = 0 := by
  apply variation_null_of_restrict_zero _ isClosed_sphere.measurableSet.compl
  rw [shell, VectorMeasure.restrict_map _ (measurable_dilate R) isClosed_sphere.measurableSet.compl]
  have empty : dilate (n := n) R ⁻¹' (sphere (0 : Space n) R)ᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u
    simp [dilate, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR,
      mem_sphere_zero_iff_norm.mp u.2]
  rw [empty, VectorMeasure.restrict_empty]
  simp

theorem shell_nonzero {n : ℕ} (hn : 0 < n) (R : ℝ) : shell n R ≠ 0 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro e
  have zero := congrArg (fun μ : SignedMeasure (Space n) => μ univ) e
  simp only [shell, VectorMeasure.map_apply _ (measurable_dilate R) MeasurableSet.univ,
    preimage_univ, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, zero_apply] at zero
  have positive : (0 : ℝ) < (volume : Measure (Space n)).toSphere.real univ :=
    ENNReal.toReal_pos (fun h => (volume : Measure (Space n)).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h))
      (measure_ne_top _ _)
  linarith

private theorem restrict_zero_of_variation_null {X : Type*} [MeasurableSpace X]
    (ν : SignedMeasure X) {A : Set X} (hA : MeasurableSet A) (hz : ν.totalVariation A = 0) :
    ν.restrict A = 0 := by
  ext1 s hs
  rw [VectorMeasure.restrict_apply _ hA hs, zero_apply]
  exact ν.null_of_totalVariation_zero (measure_mono_null inter_subset_right hz)

/-- Every invariant signed measure concentrated on one sphere is a scalar
multiple of the reference surface measure. The coefficient is unique. -/
theorem invariant_on_sphere {n : ℕ} (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R)
    (ν : SignedMeasure (Space n)) (supp : ν.totalVariation (sphere (0 : Space n) R)ᶜ = 0)
    (inv : ∀ T : Space n ≃ₗᵢ[ℝ] Space n, ν.map T = ν) :
    ∃! c : ℝ, ν = c • shell n R := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space n))).mpr hR
  let S := sphere (0 : Space n) R
  let σ := shell n R
  have hσ : σ.totalVariation Sᶜ = 0 := shell_supported R hR
  have normEq (y : Space n) (hy : y ∈ S) : ‖y‖ = ‖x‖ :=
    (mem_sphere_zero_iff_norm.mp hy).trans (mem_sphere_zero_iff_norm.mp hx).symm
  have hrσ (y : Space n) (hy : y ∈ S) : exponentialPotential σ 1 y = exponentialPotential σ 1 x :=
    radial_potential σ (shell_invariant R) 1 (normEq y hy)
  have hp : exponentialPotential σ 1 x ≠ 0 := by
    intro hz
    apply shell_nonzero hn R
    apply BallExponentialSpectrum.unique_exponential_on_support 1 one_pos σ 0 S hσ
    · simp [SignedMeasure.totalVariation_zero]
    · intro y hy
      rw [hrσ y hy, hz]
      simp [exponentialPotential, SignedMeasure.toJordanDecomposition_zero]
  let c := exponentialPotential ν 1 x / exponentialPotential σ 1 x
  have scaled : SignedMeasure.totalVariation (c • σ) Sᶜ = 0 := by
    apply variation_null_of_restrict_zero _ isClosed_sphere.measurableSet.compl
    rw [VectorMeasure.restrict_smul, restrict_zero_of_variation_null σ isClosed_sphere.measurableSet.compl hσ,
      smul_zero]
  have hv : ν = c • σ := by
    apply BallExponentialSpectrum.unique_exponential_on_support 1 one_pos ν (c • σ) S supp scaled
    intro y hy
    rw [potential_smul, hrσ y hy, radial_potential ν inv 1 (normEq y hy)]
    exact (div_mul_cancel₀ _ hp).symm
  exact ⟨c,hv,fun d hd => smul_left_injective ℝ (shell_nonzero hn R) (hd.symm.trans hv)⟩

/-- The boundary trace of any orthogonally invariant measure is uniform. -/
theorem boundary_uniform {n : ℕ} (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R)
    (ν : SignedMeasure (Space n)) (inv : ∀ T : Space n ≃ₗᵢ[ℝ] Space n, ν.map T = ν) :
    ∃! c : ℝ, ν.restrict (sphere (0 : Space n) R) = c • shell n R := by
  apply invariant_on_sphere hn R hR
  · rw [variation_restrict _ isClosed_sphere.measurableSet, Measure.restrict_apply isClosed_sphere.measurableSet.compl]
    simp
  · intro T
    have pre : T ⁻¹' sphere (0 : Space n) R = sphere (0 : Space n) R := by
      ext x
      simp only [mem_preimage, mem_sphere_zero_iff_norm, T.norm_map]
    calc
      _ = (ν.map T).restrict (sphere (0 : Space n) R) := by
        rw [VectorMeasure.restrict_map _ T.continuous.measurable isClosed_sphere.measurableSet, pre]
      _ = _ := by rw [inv T]

theorem ball_split {n : ℕ} (R : ℝ) (ν : SignedMeasure (Space n))
    (supp : ν.totalVariation (closedBall (0 : Space n) R)ᶜ = 0) :
    ν = ν.restrict (ball (0 : Space n) R) + ν.restrict (sphere (0 : Space n) R) := by
  have hclosed : ν.restrict (closedBall (0 : Space n) R) = ν := by
    have part := VectorMeasure.restrict_add_restrict_compl (v := ν) (isClosed_closedBall (x := (0 : Space n)) (ε := R)).measurableSet
    rwa [restrict_zero_of_variation_null ν isClosed_closedBall.measurableSet.compl supp, add_zero] at part
  rw [← VectorMeasure.restrict_union (v := ν) sphere_disjoint_ball.symm isOpen_ball.measurableSet isClosed_sphere.measurableSet,
    ball_union_sphere, hclosed]

/-- For every solution with Gaussian data, the boundary coefficient is unique
and all remaining measure is the restriction to the open ball. -/
theorem gaussian_boundary {n : ℕ} (hn : 0 < n) (R rate : ℝ) (hR : 0 < R) (hr : 0 < rate)
    (ν : SignedMeasure (Space n)) (supp : ν.totalVariation (closedBall (0 : Space n) R)ᶜ = 0)
    (data : ∀ x ∈ closedBall (0 : Space n) R, exponentialPotential ν rate x = Real.exp (-(‖x‖^2)/2)) :
    ∃! c : ℝ, ν = ν.restrict (ball (0 : Space n) R) + c • shell n R := by
  obtain ⟨c,hc,hu⟩ := boundary_uniform hn R hR.le ν (BallExponentialSpectrum.ball_gaussian_orthogonal R rate hr ν supp data)
  have split := ball_split R ν supp
  refine ⟨c,split.trans (congrArg _ hc),?_⟩
  intro d hd
  exact hu d (add_left_cancel (split.symm.trans hd))

/-- Reduction of the entire original conjunction to absolute continuity
of the total variation in the open ball. -/
theorem gaussian_decomposition_of_interior_ac {n : ℕ} (hn : 0 < n) (R rate : ℝ)
    (hR : 0 < R) (hr : 0 < rate) (ν : SignedMeasure (Space n))
    (supp : ν.totalVariation (closedBall (0 : Space n) R)ᶜ = 0)
    (data : ∀ x ∈ closedBall (0 : Space n) R, exponentialPotential ν rate x = Real.exp (-(‖x‖^2)/2))
    (interior : ν.totalVariation.restrict (ball (0 : Space n) R) ≪ volume) :
    (∀ T : Space n ≃ₗᵢ[ℝ] Space n, ν.map T = ν) ∧
      ∃ (ac : SignedMeasure (Space n)) (c : ℝ), ac.totalVariation ≪ volume ∧ ν = ac + c • shell n R := by
  obtain ⟨c,hc,_⟩ := gaussian_boundary hn R rate hR hr ν supp data
  exact ⟨BallExponentialSpectrum.ball_gaussian_orthogonal R rate hr ν supp data,
    ν.restrict (ball (0 : Space n) R),c,variation_restrict ν isOpen_ball.measurableSet ▸ interior,hc⟩

end BallBoundaryRigidity

namespace BallFourierMultiplier
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def osc {n : ℕ} (ξ x : Space n) : ℂ :=
  Complex.exp ((⟪ξ,x⟫ : ℝ) * Complex.I)
noncomputable def transform {n : ℕ} (rate : ℝ) (ξ : Space n) : ℂ :=
  ∫ x : Space n, (Real.exp (-rate * ‖x‖) : ℂ) * osc ξ x
private noncomputable def gaussianMass (n : ℕ) : ℂ := (2 * (Real.pi : ℂ)) ^ ((n : ℂ)/2)

private theorem osc_norm {n : ℕ} (ξ x : Space n) : ‖osc ξ x‖ = 1 := by
  simp [osc, Complex.norm_exp_ofReal_mul_I]

theorem integrable_exponential {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate) :
    Integrable (fun x : Space n => Real.exp (-rate * ‖x‖)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply (integrable_fun_norm_addHaar volume (f := fun t => Real.exp (-rate*t))).mpr
  simpa [Real.rpow_natCast, smul_eq_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((n-1 : ℕ) : ℝ)) (p := 1)
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) one_pos hr)

private theorem gaussian_osc {n : ℕ} (ξ : Space n) :
    (∫ x : Space n, (Real.exp (-‖x‖^2/2) : ℂ) * osc ξ x) =
      gaussianMass n * (Real.exp (-‖ξ‖^2/2) : ℂ) := by
  have base := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (1/2 : ℂ)) (by norm_num) Complex.I ξ
  calc
    _ = ∫ x : Space n, Complex.exp (-(1/2 : ℂ) * ‖x‖ ^ 2 + Complex.I * ⟪ξ,x⟫) := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      dsimp only
      rw [Complex.ofReal_exp, osc, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [base]
      simp only [gaussianMass, finrank_euclideanSpace_fin, Complex.I_sq, Complex.ofReal_exp]
      push_cast
      congr 2 <;> ring

private theorem slice_osc {n : ℕ} (ξ : Space n) {s : ℝ} (hs : s ≠ 0) :
    (∫ x : Space n, (Real.exp (-(‖x‖/s)^2/2) : ℂ) * osc ξ x) =
      ((|s|^n : ℝ) : ℂ) * gaussianMass n * (Real.exp (-(s*‖ξ‖)^2/2) : ℂ) := by
  let f := fun x : Space n => (Real.exp (-‖x‖^2/2) : ℂ) * osc (s • ξ) x
  have eq (x : Space n) : (Real.exp (-(‖x‖/s)^2/2) : ℂ) * osc ξ x = f (s⁻¹ • x) := by
    have hn : ‖s⁻¹ • x‖^2 = (‖x‖/s)^2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hi : ⟪s • ξ,s⁻¹ • x⟫ = ⟪ξ,x⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    simp only [f, osc, hn, hi]
  simp_rw [eq]
  rw [Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin]
  change _ • (∫ x : Space n, (Real.exp (-‖x‖^2/2) : ℂ) * osc (s • ξ) x) = _
  rw [gaussian_osc, norm_smul, Real.norm_eq_abs]
  have hk : (|s| * ‖ξ‖)^2 = (s*‖ξ‖)^2 := by rw [mul_pow, sq_abs, mul_pow]
  rw [hk, ← abs_pow, Complex.real_smul]
  ring

private noncomputable def normalMoment (n : ℕ) (u : ℝ) : ℝ :=
  ∫ s, |s|^n * Real.exp (-(s*u)^2/2) ∂(gaussianReal 0 1)

private theorem transform_as_moment {n : ℕ} (hn : 0 < n) (ξ : Space n) :
    transform 1 ξ = (normalMoment n ‖ξ‖ : ℂ) * gaussianMass n := by
  let F := fun (x : Space n) (s : ℝ) => (Real.exp (-(‖x‖/s)^2/2) : ℂ) * osc ξ x
  have normF (x : Space n) (s : ℝ) : ‖F x s‖ = Real.exp (-(‖x‖/s)^2/2) := by
    simp only [F, norm_mul, osc_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hi : Integrable (Function.uncurry F) (volume.prod (gaussianReal 0 1)) := by
    refine (integrable_prod_iff (by dsimp [F, osc, Function.uncurry]; fun_prop)).mpr ⟨?_,?_⟩
    · apply ae_of_all
      intro x
      apply (integrable_const (1 : ℝ)).mono' (by dsimp [F,osc]; fun_prop)
      apply ae_of_all
      intro s
      change ‖F x s‖ ≤ 1
      rw [normF, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    · change Integrable (fun x : Space n => ∫ s, ‖F x s‖ ∂gaussianReal 0 1)
      simp_rw [normF, BallExponentialSpectrum.scalar_mixture _ (norm_nonneg _)]
      simpa using integrable_exponential hn 1 one_pos
  have inner (x : Space n) : (∫ s, F x s ∂gaussianReal 0 1) = (Real.exp (-‖x‖) : ℂ) * osc ξ x := by
    rw [show (∫ s, F x s ∂gaussianReal 0 1) = _ from integral_mul_const _ _,
      integral_complex_ofReal, BallExponentialSpectrum.scalar_mixture _ (norm_nonneg _)]
  calc
    _ = ∫ x : Space n, ∫ s, F x s ∂gaussianReal 0 1 := by simp [transform,inner]
    _ = ∫ s, ∫ x : Space n, F x s ∂volume ∂gaussianReal 0 1 := integral_integral_swap hi
    _ = ∫ s, ((|s|^n * Real.exp (-(s*‖ξ‖)^2/2) : ℝ) : ℂ) * gaussianMass n ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      have nz : ∀ᵐ s : ℝ ∂gaussianReal 0 1, s ≠ 0 := by
        rw [ae_iff]
        simpa using (gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : NNReal) ≠ 0)
          (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {0} = 0))
      filter_upwards [nz] with s hs
      rw [show (∫ x : Space n, F x s) = _ from slice_osc ξ hs, Complex.ofReal_mul]
      ring
    _ = _ := by rw [integral_mul_const, integral_complex_ofReal, normalMoment]

private theorem normalMoment_ratio (n : ℕ) (u : ℝ) :
    normalMoment n u = ((Real.sqrt (1+u^2))^(n+1))⁻¹ * normalMoment n 0 := by
  let a := Real.sqrt (1+u^2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a^2 = 1+u^2 := Real.sq_sqrt (by positivity)
  let g := fun s : ℝ => |s|^n * Real.exp (-s^2/2)
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹
  have form (s : ℝ) : gaussianPDFReal 0 1 s * (|s|^n * Real.exp (-(s*u)^2/2)) =
      c * (a^n)⁻¹ * g (a*s) := by
    dsimp [g,c,gaussianPDFReal]
    simp only [mul_one, sub_zero, abs_mul, abs_of_pos ha, mul_pow]
    have hexp : Real.exp (-s^2/2) * Real.exp (-(s*u)^2/2) = Real.exp (-(a^2*s^2)/2) := by
      rw [← Real.exp_add, ha2]
      congr 1
      ring
    rw [← hexp, mul_pow s u]
    field_simp [ha.ne']
  have flat : normalMoment n 0 = c * ∫ s, g s := by
    unfold normalMoment
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0), ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro s
    simp [c,g,gaussianPDFReal,smul_eq_mul]
    ring
  rw [flat, normalMoment, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp_rw [smul_eq_mul, form]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  change _ = (a^(n+1))⁻¹ * _
  rw [pow_succ, mul_inv_rev]
  ring

/-- Ratio to the value at zero eliminates the Fourier normalization. -/
theorem unit_multiplier {n : ℕ} (hn : 0 < n) (ξ : Space n) :
    transform 1 ξ = (((Real.sqrt (1+‖ξ‖^2))^(n+1))⁻¹ : ℝ) • transform 1 (0 : Space n) := by
  rw [transform_as_moment hn ξ, transform_as_moment hn 0, norm_zero, normalMoment_ratio n ‖ξ‖,
    Complex.ofReal_mul, Complex.real_smul]
  ring

private theorem transform_dilate {n : ℕ} (rate : ℝ) (hr : 0 < rate) (ξ : Space n) :
    transform rate ξ = (rate^n)⁻¹ • transform 1 (rate⁻¹ • ξ) := by
  let f := fun x : Space n => (Real.exp (-(1:ℝ) * ‖x‖) : ℂ) * osc (rate⁻¹ • ξ) x
  have eq (x : Space n) : (Real.exp (-rate*‖x‖) : ℂ) * osc ξ x = f (rate • x) := by
    have he : ⟪rate⁻¹ • ξ,rate • x⟫ = ⟪ξ,x⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    simp [f,osc,he,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  unfold transform
  simp_rw [eq]
  exact (Measure.integral_comp_smul_of_nonneg volume f rate (hR := hr.le)).trans (by simp [f])

noncomputable def inverseWeight {n : ℕ} (rate : ℝ) (ξ : Space n) : ℝ :=
  (Real.sqrt (1+(‖ξ‖/rate)^2))^(n+1)

theorem inverseWeight_pos {n : ℕ} (rate : ℝ) (ξ : Space n) : 0 < inverseWeight rate ξ := by
  unfold inverseWeight
  positivity

theorem multiplier {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate) (ξ : Space n) :
    transform rate ξ = (inverseWeight rate ξ)⁻¹ • transform rate (0 : Space n) := by
  rw [transform_dilate rate hr ξ, transform_dilate rate hr 0, smul_zero, unit_multiplier hn,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  rw [mul_comm rate⁻¹, ← div_eq_mul_inv]
  exact smul_comm _ _ _

theorem transform_zero_pos {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate) :
    0 < (transform rate (0 : Space n)).re := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have mass : transform rate (0 : Space n) = ((∫ x : Space n, Real.exp (-rate*‖x‖)) : ℝ) := by
    have hz (x : Space n) : osc 0 x = 1 := by simp [osc]
    simp only [transform, hz, mul_one, integral_complex_ofReal]
  rw [mass]
  exact integral_exp_pos (integrable_exponential hn rate hr)

private noncomputable def row {n : ℕ} (rate : ℝ) (ξ : Space n) (x y : Space n) : ℂ :=
  (Real.exp (-rate * dist x y) : ℂ) * osc ξ x

private theorem row_integrable {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate)
    (ξ : Space n) (μ : Measure (Space n)) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry (row rate ξ)) (volume.prod μ) := by
  have hrn (x y : Space n) : ‖row rate ξ x y‖ = Real.exp (-rate * ‖x-y‖) := by
    simp only [row, dist_eq_norm, norm_mul, osc_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hm : AEStronglyMeasurable (Function.uncurry (row rate ξ)) (volume.prod μ) := by
    change AEStronglyMeasurable (fun p : Space n × Space n =>
      (Real.exp (-rate * dist p.1 p.2) : ℂ) * Complex.exp ((⟪ξ,p.1⟫ : ℝ) * Complex.I)) _
    fun_prop
  apply (integrable_prod_iff' hm).mpr
  constructor
  · apply ae_of_all
    intro y
    apply ((integrable_exponential hn rate hr).comp_sub_right y).mono' (by
      change AEStronglyMeasurable (fun x : Space n =>
        (Real.exp (-rate * dist x y) : ℂ) * Complex.exp ((⟪ξ,x⟫ : ℝ) * Complex.I)) _
      fun_prop)
    exact ae_of_all _ fun x => (hrn x y).le
  · change Integrable (fun y : Space n => ∫ x, ‖row rate ξ x y‖) μ
    simp_rw [hrn, integral_sub_right_eq_self (fun x : Space n => Real.exp (-rate*‖x‖))]
    exact integrable_const _

private theorem row_factor {n : ℕ} (rate : ℝ) (ξ y : Space n) :
    (∫ x : Space n, row rate ξ x y) = transform rate ξ * osc ξ y := by
  let f := fun x : Space n => (Real.exp (-rate*‖x‖) : ℂ) * osc ξ x
  have eq (x : Space n) : row rate ξ x y = f (x-y) * osc ξ y := by
    have he : osc ξ x = osc ξ (x-y) * osc ξ y := by
      simp only [osc, ← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
      congr 1
      ring
    simp only [row, dist_eq_norm, f, mul_assoc]
    rw [← he]
  simp_rw [eq]
  rw [integral_mul_const, integral_sub_right_eq_self]
  rfl

private noncomputable def integratedRow {n : ℕ} (rate : ℝ) (ξ : Space n)
    (μ : Measure (Space n)) (x : Space n) : ℂ := ∫ y, row rate ξ x y ∂μ

private theorem positive_transform {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate)
    (ξ : Space n) (μ : Measure (Space n)) [IsFiniteMeasure μ] :
    (∫ x, integratedRow rate ξ μ x) = transform rate ξ * charFun μ ξ := by
  change (∫ x, ∫ y, row rate ξ x y ∂μ) = _
  rw [integral_integral_swap (row_integrable hn rate hr ξ μ)]
  simp_rw [row_factor]
  rw [integral_const_mul]
  congr 1
  simp only [charFun_apply, osc, real_inner_comm ξ]

/-- A finite signed source is recovered in frequency space from its potential.
The denominator at frequency zero has strictly positive real part. -/
theorem signed_inverse_identity {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate)
    (ξ : Space n) (ν : SignedMeasure (Space n)) :
    (inverseWeight rate ξ : ℂ) *
      (∫ x, (BallPotentialCovariance.exponentialPotential ν rate x : ℂ) * osc ξ x) =
      transform rate (0 : Space n) *
        (charFun ν.toJordanDecomposition.posPart ξ - charFun ν.toJordanDecomposition.negPart ξ) := by
  let μ := ν.toJordanDecomposition.posPart
  let η := ν.toJordanDecomposition.negPart
  have eq (x : Space n) : (BallPotentialCovariance.exponentialPotential ν rate x : ℂ) * osc ξ x =
      integratedRow rate ξ μ x - integratedRow rate ξ η x := by
    simp only [μ,η,integratedRow,row,integral_mul_const,integral_complex_ofReal,
      BallPotentialCovariance.exponentialPotential, Complex.ofReal_sub, sub_mul]
  simp_rw [eq]
  have im : Integrable (integratedRow rate ξ μ) := (row_integrable hn rate hr ξ μ).integral_prod_left
  have ie : Integrable (integratedRow rate ξ η) := (row_integrable hn rate hr ξ η).integral_prod_left
  rw [integral_sub im ie,
    positive_transform hn rate hr ξ μ,positive_transform hn rate hr ξ η,
    ← mul_sub, multiplier hn rate hr ξ, Complex.real_smul, Complex.ofReal_inv]
  have nonzero : (inverseWeight rate ξ : ℂ) ≠ 0 := by exact_mod_cast (inverseWeight_pos rate ξ).ne'
  field_simp [nonzero]
  rfl

theorem potential_integrable {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate)
    (ν : SignedMeasure (Space n)) :
    Integrable (fun x => (BallPotentialCovariance.exponentialPotential ν rate x : ℂ)) := by
  let μ := ν.toJordanDecomposition.posPart
  let η := ν.toJordanDecomposition.negPart
  have im : Integrable (integratedRow rate 0 μ) := (row_integrable hn rate hr 0 μ).integral_prod_left
  have ie : Integrable (integratedRow rate 0 η) := (row_integrable hn rate hr 0 η).integral_prod_left
  apply (im.sub ie).congr
  apply ae_of_all
  intro x
  have hz (y : Space n) : osc 0 y = 1 := by simp [osc]
  simp only [Pi.sub_apply, integratedRow, row, hz, mul_one, integral_complex_ofReal, μ, η,
    BallPotentialCovariance.exponentialPotential, Complex.ofReal_sub]

end BallFourierMultiplier

namespace BallPotentialDuality
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open BallFourierMultiplier
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def synthesize {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ξ, g ξ * osc ξ x

private theorem norm_osc {n : ℕ} (ξ x : Space n) : ‖osc ξ x‖ = 1 := by
  simp [osc, Complex.norm_exp_ofReal_mul_I]

theorem oscillatory_pair {n : ℕ} (μ : Measure (Space n)) [SFinite μ]
    (f g : Space n → ℂ) (hf : Integrable f μ) (hg : Integrable g) :
    (∫ x, f x * synthesize g x ∂μ) = ∫ ξ, g ξ * (∫ x, f x * osc ξ x ∂μ) := by
  let H := fun (x ξ : Space n) => (f x*g ξ)*osc ξ x
  have hm : AEStronglyMeasurable (fun p : Space n × Space n => osc p.2 p.1) (μ.prod volume) := by
    unfold osc
    fun_prop
  have jointly : AEStronglyMeasurable (Function.uncurry H) (μ.prod volume) :=
    (hf.mul_prod hg).aestronglyMeasurable.mul hm
  have h : Integrable (Function.uncurry H) (μ.prod volume) := by
    apply (hf.norm.mul_prod hg.norm).mono' jointly
    apply ae_of_all
    rintro ⟨x,ξ⟩
    simp only [Function.uncurry, H, norm_mul, norm_osc, mul_one, le_refl]
  have inner (x : Space n) : f x * synthesize g x = ∫ ξ, H x ξ := by
    rw [synthesize, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => (mul_assoc (f x) (g ξ) _).symm
  have outer (ξ : Space n) : (∫ x, H x ξ ∂μ) = g ξ * ∫ x, f x * osc ξ x ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change (f x*g ξ)*osc ξ x = _
    ring
  simp_rw [inner]
  rw [integral_integral_swap h]
  simp_rw [outer]

private theorem pair_source {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (g : Space n → ℂ) (hg : Integrable g) :
    (∫ x, synthesize g x ∂μ) = ∫ ξ, g ξ * charFun μ ξ := by
  have hc (ξ : Space n) : (∫ x, osc ξ x ∂μ) = charFun μ ξ := by
    simp only [osc, charFun_apply, real_inner_comm ξ]
  simpa only [one_mul, hc] using oscillatory_pair μ (fun _ => (1:ℂ)) g (integrable_const 1) hg

private theorem source_integrable {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (g : Space n → ℂ) (hg : Integrable g) : Integrable (fun ξ => g ξ * charFun μ ξ) := by
  apply (hg.norm.mul_const (μ.real univ)).mono'
    (hg.aestronglyMeasurable.mul continuous_charFun.aestronglyMeasurable)
  apply ae_of_all
  intro ξ
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_charFun_le _) (norm_nonneg _)

/-- An integrable spatial function with a given Fourier multiplier yields
the corresponding weak reconstruction on inverse Fourier integrals. -/
theorem weak_of_multiplier {n : ℕ} (V : Space n → ℂ) (hi : Integrable V)
    (W : Space n → ℝ) (M : ℂ) (ν : SignedMeasure (Space n))
    (spectral : ∀ ξ, (W ξ : ℂ) * (∫ x, V x * osc ξ x) =
      M * (charFun ν.toJordanDecomposition.posPart ξ - charFun ν.toJordanDecomposition.negPart ξ))
    (g : Space n → ℂ) (hg : Integrable g) (hw : Integrable (fun ξ => (W ξ : ℂ)*g ξ)) :
    (∫ x, V x * synthesize (fun ξ => (W ξ : ℂ)*g ξ) x) =
      M * ((∫ x, synthesize g x ∂ν.toJordanDecomposition.posPart) -
        ∫ x, synthesize g x ∂ν.toJordanDecomposition.negPart) := by
  let μ := ν.toJordanDecomposition.posPart
  let η := ν.toJordanDecomposition.negPart
  rw [oscillatory_pair volume V _ hi hw, pair_source μ g hg, pair_source η g hg,
    ← integral_sub (source_integrable μ g hg) (source_integrable η g hg), ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  change (W ξ : ℂ)*g ξ*(∫ x, V x*osc ξ x) = M*(g ξ*charFun μ ξ-g ξ*charFun η ξ)
  linear_combination g ξ * spectral ξ

/-- With the angular-frequency convention, multiplying the frequency test by
the inverse symbol transfers the potential back to its signed source. -/
theorem weak_reconstruction {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate)
    (ν : SignedMeasure (Space n)) (g : Space n → ℂ) (hg : Integrable g)
    (hw : Integrable (fun ξ => (inverseWeight rate ξ : ℂ)*g ξ)) :
    (∫ x, (BallPotentialCovariance.exponentialPotential ν rate x : ℂ) *
      synthesize (fun ξ => (inverseWeight rate ξ : ℂ)*g ξ) x) =
    transform rate (0 : Space n) *
      ((∫ x, synthesize g x ∂ν.toJordanDecomposition.posPart) -
        ∫ x, synthesize g x ∂ν.toJordanDecomposition.negPart) := by
  exact weak_of_multiplier _ (potential_integrable hn rate hr ν) (inverseWeight rate)
    (transform rate 0) ν (fun ξ => signed_inverse_identity hn rate hr ξ ν) g hg hw

open FourierTransform
open scoped SchwartzMap

private theorem growth {n : ℕ} (rate : ℝ) (hr : 0 < rate) :
    Function.HasTemperateGrowth (inverseWeight (n := n) rate) := by
  let scale := fun x : Space n => rate⁻¹ • x
  have hs : Function.HasTemperateGrowth scale := by dsimp [scale]; fun_prop
  have base := (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (1/2 : ℝ)).comp hs
  have idw : inverseWeight (n := n) rate = fun x => ((1+‖scale x‖^2)^(1/2 : ℝ))^(n+1) := by
    funext x
    simp [inverseWeight,scale,Real.sqrt_eq_rpow,norm_smul,Real.norm_eq_abs,abs_of_pos hr,div_eq_mul_inv,mul_comm]
  rw [idw]
  have h : Function.HasTemperateGrowth (fun x => (1+‖scale x‖^2)^(1/2 : ℝ)) := base
  fun_prop

private noncomputable def dilation (n : ℕ) (a : ℝ) (ha : a ≠ 0) : Space n ≃L[ℝ] Space n where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv x := by simp [smul_smul,ha]
  right_inv x := by simp [smul_smul,ha]
  map_add' := smul_add _
  map_smul' := by intro c x; exact smul_comm _ _ _
  continuous_toFun := continuous_const_smul _
  continuous_invFun := continuous_const_smul _

theorem synthesize_scaled {n : ℕ} (g : 𝓢(Space n, ℂ)) (x : Space n) :
    synthesize g ((2*Real.pi) • x) = (𝓕⁻ g) x := by
  rw [synthesize, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  simp only [osc, real_inner_smul_right, smul_eq_mul]
  ring

theorem represents_schwartz {n : ℕ} (φ : 𝓢(Space n, ℂ)) :
    ∃ g : 𝓢(Space n, ℂ), synthesize g = φ := by
  let c : ℝ := 2*Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let d := dilation n c hc
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ d φ
  refine ⟨𝓕 h,?_⟩
  funext x
  have eq := synthesize_scaled (𝓕 h) (c⁻¹ • x)
  change synthesize ((𝓕 h) : 𝓢(Space n, ℂ)) (c • (c⁻¹ • x)) = _ at eq
  rw [smul_smul,mul_inv_cancel₀ hc, one_smul, FourierTransform.fourierInv_fourier_eq] at eq
  change synthesize ((𝓕 h) : 𝓢(Space n, ℂ)) x = φ (c • (c⁻¹ • x)) at eq
  simpa only [smul_smul,mul_inv_cancel₀ hc,one_smul] using eq

/-- Every prescribed spatial Schwartz test admits the weak reconstruction,
including every smooth compactly supported test. -/
theorem schwartz_reconstruction {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate)
    (ν : SignedMeasure (Space n)) (φ : 𝓢(Space n, ℂ)) :
    ∃ g : 𝓢(Space n, ℂ), synthesize g = φ ∧
      (∫ x, (BallPotentialCovariance.exponentialPotential ν rate x : ℂ) *
        synthesize (fun ξ => (inverseWeight rate ξ : ℂ)*g ξ) x) =
      transform rate (0 : Space n) *
        ((∫ x, φ x ∂ν.toJordanDecomposition.posPart) - ∫ x, φ x ∂ν.toJordanDecomposition.negPart) := by
  obtain ⟨g,he⟩ := represents_schwartz φ
  have hi := (SchwartzMap.smulLeftCLM ℂ (inverseWeight (n := n) rate) g).integrable (μ := volume)
  have hw : Integrable (fun ξ => (inverseWeight rate ξ : ℂ)*g ξ) := by
    simpa only [SchwartzMap.smulLeftCLM_apply (growth rate hr), Pi.smul_def, Complex.real_smul] using hi
  exact ⟨g,he,by simpa only [he] using weak_reconstruction hn rate hr ν g g.integrable hw⟩

end BallPotentialDuality

namespace OMA.S_mo_477360

open MeasureTheory

/-- The sole remaining analytic input in the exact submitted statement. -/
abbrev InteriorRegularity : Prop := ∀ (n : ℕ), 0 < n → ∀ (R rate : ℝ), 0 < R → 0 < rate →
    ∀ (ν : SignedMeasure (Space n)),
    ν.totalVariation (Metric.closedBall (0 : Space n) R)ᶜ = 0 →
    (∀ x ∈ Metric.closedBall (0 : Space n) R,
      potential ν rate x = Real.exp (-(‖x‖ ^ 2) / 2)) →
    ν.totalVariation.restrict (Metric.ball (0 : Space n) R) ≪ (volume : Measure (Space n))

/-- The conclusion and all its hypotheses below are copied from PR #118334. -/
theorem main_of_interior_regularity (regularity : InteriorRegularity) : ∀ (n : ℕ), 0 < n → ∀ (R rate : ℝ), 0 < R → 0 < rate →
    ∀ (ν : SignedMeasure (Space n)),
    ν.totalVariation (Metric.closedBall (0 : Space n) R)ᶜ = 0 →
    (∀ x ∈ Metric.closedBall (0 : Space n) R,
      potential ν rate x = Real.exp (-(‖x‖ ^ 2) / 2)) →
    (∀ T : Space n ≃ₗᵢ[ℝ] Space n, ν.map T = ν) ∧
      ∃ (ac : SignedMeasure (Space n)) (c : ℝ),
        ac.totalVariation ≪ (volume : Measure (Space n)) ∧
          ν = ac + c • shell n R := by
  intro n hn R rate hR hr ν supp data
  exact BallBoundaryRigidity.gaussian_decomposition_of_interior_ac hn R rate hR hr ν supp data
    (regularity n hn R rate hR hr ν supp data)

end OMA.S_mo_477360

namespace BallOddEllipticTests
open MeasureTheory Set Filter FourierTransform
open scoped SchwartzMap Laplacian LineDeriv RealInnerProductSpace Topology
open BallFourierMultiplier (osc transform inverseWeight)
open BallPotentialDuality (synthesize)
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev C : ℝ := 2*Real.pi
private theorem Cpos : 0 < C := by unfold C; positivity

/-- The differential step for the angular inverse multiplier. -/
noncomputable def step {n : ℕ} (rate : ℝ) (φ : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  φ - rate⁻¹^2 • (Δ φ)
noncomputable def differential {n : ℕ} (m : ℕ) (rate : ℝ) (φ : 𝓢(Space n, ℂ)) :=
  (step rate)^[m] φ
private noncomputable def symbol {n : ℕ} (rate : ℝ) (ξ : Space n) : ℝ :=
  1 + (rate⁻¹^2 * C^2) * ‖ξ‖^2
private theorem symbol_growth {n : ℕ} (rate : ℝ) : Function.HasTemperateGrowth (symbol (n := n) rate) := by
  unfold symbol
  fun_prop

private theorem multiplier_add {n : ℕ} (a b : Space n → ℝ)
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth) (φ : 𝓢(Space n, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ (a+b) φ =
      SchwartzMap.fourierMultiplierCLM ℂ a φ + SchwartzMap.fourierMultiplierCLM ℂ b φ := by
  simp only [SchwartzMap.fourierMultiplierCLM_apply, ← FourierTransform.fourierInv_add]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply (ha.add hb), SchwartzMap.smulLeftCLM_apply_apply ha,
    SchwartzMap.smulLeftCLM_apply_apply hb, add_smul]

theorem step_multiplier {n : ℕ} (rate : ℝ) (φ : 𝓢(Space n, ℂ)) :
    step rate φ = SchwartzMap.fourierMultiplierCLM ℂ (symbol rate) φ := by
  have hnorm : Function.HasTemperateGrowth (fun ξ : Space n => ‖ξ‖^2) := by fun_prop
  have he : symbol (n := n) rate = (fun _ => (1 : ℝ)) + (rate⁻¹^2*C^2) • (fun ξ => ‖ξ‖^2) := rfl
  rw [he, multiplier_add _ _ (by fun_prop) (by fun_prop), SchwartzMap.fourierMultiplierCLM_const,
    SchwartzMap.fourierMultiplierCLM_smul hnorm,step,SchwartzMap.laplacian_eq_fourierMultiplierCLM]
  simp [C,smul_smul,sub_eq_add_neg]

theorem differential_multiplier {n : ℕ} (m : ℕ) (rate : ℝ) (φ : 𝓢(Space n, ℂ)) :
    differential m rate φ = SchwartzMap.fourierMultiplierCLM ℂ ((symbol rate)^m) φ := by
  induction m with
  | zero => simp [differential, Pi.one_def]
  | succ m ih =>
    have h := symbol_growth (n := n) rate
    rw [differential,Function.iterate_succ_apply', ← differential,ih,step_multiplier,
      SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply h (by fun_prop),pow_succ']
    
theorem laplacian_support {n : ℕ} (φ : 𝓢(Space n, ℂ)) :
    tsupport (Δ φ : 𝓢(Space n, ℂ)) ⊆ tsupport φ := by
  let b := stdOrthonormalBasis ℝ (Space n)
  rw [SchwartzMap.laplacian_eq_sum b]
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra outside
  apply hx
  simp only [sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => outside <| (SchwartzMap.tsupport_lineDerivOp_subset _ _)
    ((SchwartzMap.tsupport_lineDerivOp_subset _ _) h)

theorem differential_support {n : ℕ} (m : ℕ) (rate : ℝ) (φ : 𝓢(Space n, ℂ)) :
    tsupport (differential m rate φ) ⊆ tsupport φ := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [differential, Function.iterate_succ_apply', ← differential]
    let h := differential m rate φ
    change tsupport (step rate h) ⊆ tsupport φ
    unfold step
    refine (tsupport_sub _ _).trans (union_subset ih ?_)
    exact (tsupport_smul_subset_right (fun _ => rate⁻¹^2) _).trans ((laplacian_support h).trans ih)

/-- Conversion between the two Fourier conventions, with explicit Jacobian. -/
private theorem synthesis_rescale {n : ℕ} (g : 𝓢(Space n, ℂ)) (x : Space n) :
    synthesize (fun ξ => g (C⁻¹ • ξ)) x = (C^n : ℝ) • (𝓕⁻ g) x := by
  let f := fun ξ : Space n => g ξ * osc ξ (C • x)
  have eq (ξ : Space n) : g (C⁻¹ • ξ) * osc ξ x = f (C⁻¹ • ξ) := by
    have e : ⟪C⁻¹ • ξ,C • x⟫ = ⟪ξ,x⟫ := by
      rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ Cpos.ne',one_mul]
    simp only [f, osc,e]
  unfold synthesize
  simp_rw [eq]
  rw [Measure.integral_comp_inv_smul,finrank_euclideanSpace_fin,abs_of_pos (pow_pos Cpos _)]
  congr 1
  exact BallPotentialDuality.synthesize_scaled g x

/-- Polynomial inverse symbols become local differential operators in every
dimension, for any integrable spatial function satisfying the spectral equation. -/
theorem differential_weak_of_multiplier {n : ℕ} (m : ℕ) (rate : ℝ) (V : Space n → ℂ)
    (hi : Integrable V) (M : ℂ) (ν : SignedMeasure (Space n))
    (spectral : ∀ ξ, (((1+(‖ξ‖/rate)^2)^m : ℝ) : ℂ) * (∫ x, V x * osc ξ x) =
      M * (charFun ν.toJordanDecomposition.posPart ξ - charFun ν.toJordanDecomposition.negPart ξ))
    (φ : 𝓢(Space n, ℂ)) :
    (∫ x, V x * differential m rate φ x) = M * ((∫ x, φ x ∂ν.toJordanDecomposition.posPart) -
      ∫ x, φ x ∂ν.toJordanDecomposition.negPart) := by
  let g : 𝓢(Space n, ℂ) := 𝓕 φ
  let a := (symbol (n := n) rate)^m
  have ha : Function.HasTemperateGrowth a := by
    have hs := symbol_growth (n := n) rate
    dsimp [a]
    fun_prop
  let h := SchwartzMap.smulLeftCLM ℂ a g
  have weight (ξ : Space n) : (1+(‖ξ‖/rate)^2)^m = a (C⁻¹ • ξ) := by
    simp only [a,Pi.pow_apply,symbol,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Cpos)]
    congr 1
    field_simp [Cpos.ne']
  have A : (fun ξ : Space n => (((1+(‖ξ‖/rate)^2)^m : ℝ) : ℂ)*g (C⁻¹ • ξ)) = fun ξ => h (C⁻¹ • ξ) := by
    ext ξ
    rw [weight]
    simp only [h,SchwartzMap.smulLeftCLM_apply_apply ha,Complex.real_smul]
  have ig := g.integrable.comp_smul (μ := volume) (inv_ne_zero Cpos.ne')
  have ih := h.integrable.comp_smul (μ := volume) (inv_ne_zero Cpos.ne')
  have eq := BallPotentialDuality.weak_of_multiplier V hi (fun ξ => (1+(‖ξ‖/rate)^2)^m) M ν spectral
    (fun ξ => g (C⁻¹ • ξ)) ig (A ▸ ih)
  have G : (𝓕⁻ g) = φ := FourierTransform.fourierInv_fourier_eq φ
  have H : (𝓕⁻ h) = differential m rate φ := (differential_multiplier m rate φ).symm
  rw [A] at eq
  simp_rw [synthesis_rescale, G, H, Complex.real_smul] at eq
  simp only [integral_const_mul] at eq
  have move (x : Space n) : V x *
      ((C^n : ℝ) * differential m rate φ x) =
      (C^n : ℝ) * (V x * differential m rate φ x) := by ring
  simp_rw [move, integral_const_mul, ← mul_sub] at eq
  have cne : ((C^n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos Cpos n).ne'
  apply mul_left_cancel₀ cne
  linear_combination eq

private theorem integrable_product {n : ℕ} (f g : 𝓢(Space n, ℂ)) :
    Integrable (fun x => f x * g x) := (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) f g).integrable

theorem step_adjoint {n : ℕ} (rate : ℝ) (f g : 𝓢(Space n, ℂ)) :
    (∫ x, f x * step rate g x) = ∫ x, step rate f x * g x := by
  let a : ℂ := (rate⁻¹^2 : ℝ)
  have er (x : Space n) : f x * step rate g x = f x*g x - a*(f x * (Δ g) x) := by
    change _ * (g x - (rate⁻¹^2) • (Δ g) x) = _
    rw [Complex.real_smul]
    dsimp [a]
    ring
  have el (x : Space n) : step rate f x * g x = f x*g x - a*((Δ f) x*g x) := by
    change (f x - (rate⁻¹^2) • (Δ f) x) * _ = _
    rw [Complex.real_smul]
    dsimp [a]
    ring
  simp_rw [er,el]
  rw [integral_sub (integrable_product f g) ((integrable_product f (Δ g)).const_mul a),
    integral_sub (integrable_product f g) ((integrable_product (Δ f) g).const_mul a),
    integral_const_mul,integral_const_mul,SchwartzMap.integral_mul_laplacian_right_eq_left f g]

theorem differential_adjoint {n : ℕ} (m : ℕ) (rate : ℝ) (f g : 𝓢(Space n, ℂ)) :
    (∫ x, f x * differential m rate g x) = ∫ x, differential m rate f x * g x := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change (∫ x, f x * (step rate)^[m+1] g x) = ∫ x, (step rate)^[m+1] f x * g x
    rw [Function.iterate_succ_apply' _ _ g,Function.iterate_succ_apply _ _ f]
    exact (step_adjoint rate f (differential m rate g)).trans (ih (step rate f))

end BallOddEllipticTests

namespace BallLocalMeasureTests
open MeasureTheory Set Filter
open scoped ContDiff
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem signed_density_of_tests {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (ν : SignedMeasure (Space n)) (f : Space n → ℝ) (hf : Integrable f)
    (tests : ∀ g : Space n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ x, g x ∂ν.toJordanDecomposition.posPart) - (∫ x, g x ∂ν.toJordanDecomposition.negPart) =
        ∫ x, g x*f x) :
    ν.restrict U = (volume.withDensityᵥ f).restrict U := by
  let μ := ν.toJordanDecomposition.posPart
  let η := ν.toJordanDecomposition.negPart
  let ρ : Measure (Space n) := μ+η+volume
  let : IsLocallyFiniteMeasure ρ := ⟨fun x => by
    obtain ⟨V,hx,hV,hvol⟩ := (volume : Measure (Space n)).exists_isOpen_measure_lt_top x
    refine ⟨V,hV.mem_nhds hx,?_⟩
    simp only [ρ,Measure.add_apply,ENNReal.add_lt_top]
    exact ⟨⟨measure_lt_top μ _,measure_lt_top η _⟩,hvol⟩⟩
  let : SigmaFinite ρ := by dsimp [ρ,μ,η]; infer_instance
  have parts {s : Set (Space n)} (hz : ρ s = 0) : μ s=0 ∧ η s=0 ∧ volume s=0 := by
    simpa only [ρ,Measure.add_apply,add_eq_zero,and_assoc] using hz
  have am : μ ≪ ρ := fun _ hz => (parts hz).1
  have ae : η ≪ ρ := fun _ hz => (parts hz).2.1
  have av : (volume : Measure (Space n)) ≪ ρ := fun _ hz => (parts hz).2.2
  let p := fun x => (μ.rnDeriv ρ x).toReal
  let q := fun x => (η.rnDeriv ρ x).toReal
  let v := fun x => (volume.rnDeriv ρ x).toReal
  let F := fun x => v x * f x
  have ip : Integrable p ρ := Measure.integrable_toReal_rnDeriv
  have iq : Integrable q ρ := Measure.integrable_toReal_rnDeriv
  have iF : Integrable F ρ := (integrable_toReal_rnDeriv_mul_iff av).mpr hf
  let difference := fun x => p x - q x - F x
  have integrableD : Integrable difference ρ := (ip.sub iq).sub iF
  have zero : ∀ᵐ x ∂ρ, x ∈ U → difference x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (integrableD.locallyIntegrable.locallyIntegrableOn U)
    intro g smooth compact supp
    have ig (h : Space n → ℝ) (ih : Integrable h ρ) : Integrable (fun x => h x*g x) ρ := by
      simpa only [smul_eq_mul,mul_comm] using ih.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        smooth.continuous compact
    have prod (x : Space n) : g x • difference x = (p x*g x-q x*g x)-v x*(g x*f x) := by
      dsimp [difference,F,smul_eq_mul]
      ring
    have ib : Integrable (fun x => v x*(g x*f x)) ρ := by
      simpa only [F, mul_assoc, mul_left_comm, mul_comm] using ig F iF
    simp_rw [prod]
    have first := integral_sub ((ig p ip).sub (ig q iq)) ib
    simp only [Pi.sub_apply] at first
    rw [first,integral_sub (ig p ip) (ig q iq),
      integral_toReal_rnDeriv_mul am,integral_toReal_rnDeriv_mul ae,integral_toReal_rnDeriv_mul av,
      tests g smooth compact supp, sub_self]
  ext1 s hs
  let A := s ∩ U
  have hA : MeasurableSet A := hs.inter hU.measurableSet
  have hlocal : ∀ᵐ x ∂ρ.restrict A, difference x = 0 := by
    filter_upwards [ae_restrict_of_ae zero,ae_restrict_mem hA] with x hx hin
    exact hx hin.2
  have hz := integral_eq_zero_of_ae hlocal
  change (∫ x in A, p x - q x - F x ∂ρ) = 0 at hz
  have first := integral_sub (ip.integrableOn (s := A) |>.sub iq.integrableOn) iF.integrableOn
  simp only [Pi.sub_apply] at first
  rw [first,
    integral_sub ip.integrableOn iq.integrableOn,
    Measure.setIntegral_toReal_rnDeriv am A, Measure.setIntegral_toReal_rnDeriv ae A,
    setIntegral_toReal_rnDeriv_mul av hA] at hz
  rw [VectorMeasure.restrict_apply _ hU.measurableSet hs,VectorMeasure.restrict_apply _ hU.measurableSet hs,
    withDensityᵥ_apply hf hA,ν.apply_eq_posPart_real_sub_negPart_real hA]
  exact sub_eq_zero.mp hz

theorem variation_ac_of_signed_density {n : ℕ} {U : Set (Space n)} (hU : MeasurableSet U)
    (ν : SignedMeasure (Space n)) (f : Space n → ℝ)
    (repr : ν.restrict U = (volume.withDensityᵥ f).restrict U) :
    ν.totalVariation.restrict U ≪ volume := by
  rw [← BallBoundaryRigidity.variation_restrict ν hU, repr,
    BallBoundaryRigidity.variation_restrict _ hU]
  have ac := (SignedMeasure.absolutelyContinuous_ennreal_iff
    (volume.withDensityᵥ f) (volume : Measure (Space n)).toENNRealVectorMeasure).mp
    (Measure.withDensityᵥ_absolutelyContinuous volume f)
  exact Measure.restrict_le_self.absolutelyContinuous.trans (by simpa using ac)

end BallLocalMeasureTests

namespace BallOddInterior
open MeasureTheory Set Filter Metric
open scoped SchwartzMap ContDiff
open BallOddEllipticTests (differential)
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def mass (n : ℕ) (rate : ℝ) : ℝ := ∫ x : Space n, Real.exp (-rate*‖x‖)

theorem transform_zero {n : ℕ} (rate : ℝ) : BallFourierMultiplier.transform rate (0 : Space n) =
    (mass n rate : ℂ) := by
  have hz (x : Space n) : BallFourierMultiplier.osc 0 x=1 := by simp [BallFourierMultiplier.osc]
  simp only [BallFourierMultiplier.transform,hz,mul_one,integral_complex_ofReal,mass]

theorem mass_pos {n : ℕ} (hn : 0 < n) (rate : ℝ) (hr : 0 < rate) : 0 < mass n rate := by
  simpa only [transform_zero,Complex.ofReal_re] using BallFourierMultiplier.transform_zero_pos hn rate hr

noncomputable def interiorDensity {n : ℕ} (m : ℕ) (rate : ℝ) (F : 𝓢(Space n,ℂ))
    (x : Space n) : ℝ := (differential m rate F x).re / mass n rate

theorem density_integrable {n : ℕ} (m : ℕ) (rate : ℝ) (F : 𝓢(Space n, ℂ)) :
    Integrable (interiorDensity m rate F) := (differential m rate F).integrable.re.div_const _

theorem density_smooth {n : ℕ} (m : ℕ) (rate : ℝ) (F : 𝓢(Space n, ℂ)) :
    ContDiff ℝ ∞ (interiorDensity m rate F) := by
  have h : ContDiff ℝ ∞ (fun x => (differential m rate F x).re) :=
    Complex.reCLM.contDiff.comp ((differential m rate F).smooth ⊤)
  change ContDiff ℝ ∞ (fun x => (differential m rate F x).re / mass n rate)
  simpa only [div_eq_mul_inv] using h.mul (contDiff_const (c := (mass n rate)⁻¹))

/-- Any integrable-potential model with the given differential identity
has the specified signed density wherever it agrees with a smooth extension. -/
theorem density_of_weak_identity {n : ℕ} (hn : 0 < n) (m : ℕ) (rate : ℝ) (hr : 0 < rate)
    (ν : SignedMeasure (Space n)) (V : Space n → ℂ)
    (weak : ∀ φ : 𝓢(Space n, ℂ), (∫ x, V x * differential m rate φ x) =
      BallFourierMultiplier.transform rate (0 : Space n) * ((∫ x, φ x ∂ν.toJordanDecomposition.posPart) -
        ∫ x, φ x ∂ν.toJordanDecomposition.negPart))
    {U : Set (Space n)} (hU : IsOpen U) (F : 𝓢(Space n, ℂ)) (data : ∀ x ∈ U, V x = F x) :
    ν.restrict U = (volume.withDensityᵥ (interiorDensity m rate F)).restrict U := by
  apply BallLocalMeasureTests.signed_density_of_tests hU ν _ (density_integrable m rate F)
  intro g smooth compact supp
  have hcompact : HasCompactSupport (fun x => (g x : ℂ)) :=
    compact.comp_left (g := (Complex.ofReal : ℝ → ℂ)) (by simp)
  let φ := hcompact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp smooth)
  have inside : tsupport φ ⊆ U := by
    exact (closure_mono (Function.support_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) (by simp) g)).trans supp
  have pair :
      (∫ x, differential m rate F x * φ x) = BallFourierMultiplier.transform rate (0 : Space n) *
        ((∫ x, φ x ∂ν.toJordanDecomposition.posPart) - ∫ x, φ x ∂ν.toJordanDecomposition.negPart) := by
    rw [← BallOddEllipticTests.differential_adjoint, ← weak φ]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ U
    · simp only [data x hx]
    · have hz : differential m rate φ x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (inside (BallOddEllipticTests.differential_support m rate φ h)))
      simp only [hz,mul_zero]
  change (∫ x, differential m rate F x * (g x : ℂ)) =
    BallFourierMultiplier.transform rate (0 : Space n) * ((∫ x, (g x : ℂ) ∂ν.toJordanDecomposition.posPart) -
      ∫ x, (g x : ℂ) ∂ν.toJordanDecomposition.negPart) at pair
  rw [transform_zero, integral_complex_ofReal,integral_complex_ofReal,
    ← Complex.ofReal_sub,← Complex.ofReal_mul] at pair
  have complexInt : Integrable (fun x => differential m rate F x * (g x : ℂ)) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) (differential m rate F) φ).integrable
  have raw := (Complex.reCLM.integral_comp_comm complexInt).trans (congrArg Complex.re pair)
  change (∫ x, (differential m rate F x * (g x : ℂ)).re) = _ at raw
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at raw
  have scale : (∫ x, g x * interiorDensity m rate F x) =
      (∫ x, (differential m rate F x).re*g x) / mass n rate := by
    rw [← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change g x * ((differential m rate F x).re / mass n rate) = _
    ring
  rw [scale,raw,mul_div_cancel_left₀ _ (mass_pos hn rate hr).ne']

end BallOddInterior

namespace BallEvenGaussianFilter
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
open BallFourierMultiplier (osc)
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def filtered {n : ℕ} (μ : Measure (Space n)) (f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y, f (x-y) ∂μ

private theorem shift_integrable {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {f : Space n → ℂ} (hm : Measurable f) (hf : Integrable f) :
    Integrable (fun p : Space n × Space n => f (p.1-p.2)) (volume.prod μ) := by
  apply (integrable_prod_iff' ((hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)).mpr
  constructor
  · exact ae_of_all _ fun y => hf.comp_sub_right y
  · change Integrable (fun y : Space n => ∫ x, ‖f (x-y)‖) μ
    simp_rw [integral_sub_right_eq_self (fun x => ‖f x‖)]
    exact integrable_const _

theorem filtered_integrable {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {f : Space n → ℂ} (hm : Measurable f) (hf : Integrable f) : Integrable (filtered μ f) :=
  (shift_integrable μ hm hf).integral_prod_left

/-- The filtered function is a genuine spatial convolution. -/
theorem filtered_transform {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {f : Space n → ℂ} (hm : Measurable f) (hf : Integrable f) (ξ : Space n) :
    (∫ x, filtered μ f x * osc ξ x) = (∫ x, f x * osc ξ x) * charFun μ ξ := by
  let H := fun (x y : Space n) => f (x-y) * osc ξ x
  have he (x y : Space n) : osc ξ x = osc ξ (x-y)*osc ξ y := by
    simp only [osc, ← Complex.exp_add,inner_sub_right,Complex.ofReal_sub]
    congr 1
    ring
  have hi : Integrable (Function.uncurry H) (volume.prod μ) := by
    apply (shift_integrable μ hm hf).norm.mono'
    · change AEStronglyMeasurable (fun p : Space n × Space n => f (p.1-p.2) * osc ξ p.1) _
      apply ((hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      unfold osc
      fun_prop
    · apply ae_of_all
      rintro ⟨x,y⟩
      simp [H,Function.uncurry,osc,Complex.norm_exp_ofReal_mul_I]
  have inner (y : Space n) : (∫ x, H x y) = (∫ x, f x * osc ξ x)*osc ξ y := by
    have row (x : Space n) : H x y = (f (x-y)*osc ξ (x-y))*osc ξ y := by
      change f (x-y)*osc ξ x=_
      rw [he x y,mul_assoc]
    simp_rw [row]
    rw [integral_mul_const,integral_sub_right_eq_self (fun x => f x * osc ξ x)]
  have outer (x : Space n) : filtered μ f x * osc ξ x = ∫ y, H x y ∂μ := by
    rw [show (∫ y, H x y ∂μ) = _ from integral_mul_const _ _]
    rfl
  simp_rw [outer]
  rw [integral_integral_swap hi]
  simp_rw [inner]
  rw [integral_const_mul]
  simp only [osc,charFun_apply,real_inner_comm ξ]

noncomputable def potential {n : ℕ} (ν : SignedMeasure (Space n)) (rate : ℝ) (x : Space n) : ℂ :=
  (BallPotentialCovariance.exponentialPotential ν rate x : ℂ)

theorem potential_measurable {n : ℕ} (ν : SignedMeasure (Space n)) (rate : ℝ) :
    Measurable (potential ν rate) := by
  have joint : StronglyMeasurable (fun p : Space n × Space n => Real.exp (-rate*dist p.1 p.2)) := by
    fun_prop
  have part (μ : Measure (Space n)) [IsFiniteMeasure μ] :
      Measurable (fun x : Space n => ∫ y, Real.exp (-rate*dist x y) ∂μ) :=
    (joint.integral_prod_right' (ν := μ)).measurable
  exact Complex.measurable_ofReal.comp ((part ν.toJordanDecomposition.posPart).sub (part ν.toJordanDecomposition.negPart))

end BallEvenGaussianFilter

namespace BallEvenInterior
open MeasureTheory Set Filter Metric
open scoped SchwartzMap ContDiff Topology
open BallOddEllipticTests (differential)
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Smoothness is required only on the open set, with no control up to its boundary. -/
theorem local_schwartz_extension {n : ℕ} {V : Space n → ℂ} {U : Set (Space n)} (hU : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ V U) {x : Space n} (hx : x ∈ U) :
    ∃ W : Set (Space n), IsOpen W ∧ x ∈ W ∧ ∃ F : 𝓢(Space n,ℂ), ∀ y ∈ W, V y = F y := by
  obtain ⟨r,hr,hin⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have support : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show b.rOut < r by change r/2<r; linarith)).trans hin
  let f := fun z : Space n => (b z) • V z
  have hc : HasCompactSupport f := b.hasCompactSupport.smul_right
  have hs : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact b.contDiff.contDiffAt.smul ((smooth z hz).contDiffAt (hU.mem_nhds hz))
    · have out : z ∉ tsupport b := fun p => hz (support p)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds out] with t ht
      simp [f,image_eq_zero_of_notMem_tsupport (show t ∉ tsupport b from ht)]
  refine ⟨ball x b.rIn,isOpen_ball,mem_ball_self b.rIn_pos,hc.toSchwartzMap hs,?_⟩
  intro y hy
  change V y = b y • V y
  rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]

/-- Local absolute continuity glues on an open set by a countable subcover. -/
theorem ac_of_local {n : ℕ} {U : Set (Space n)} (μ : Measure (Space n))
    (nearby : ∀ x ∈ U, ∃ W : Set (Space n), IsOpen W ∧ x ∈ W ∧ μ.restrict W ≪ volume) :
    μ.restrict U ≪ volume := by
  choose W ho hx ha using nearby
  obtain ⟨I,countable,cover⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover' W
    (fun x h => (ho x h).mem_nhds (hx x h))
  refine Measure.AbsolutelyContinuous.mk fun A hA zero => ?_
  rw [Measure.restrict_apply hA]
  apply measure_mono_null (t := ⋃ x ∈ I, A ∩ W x x.2)
  · intro z hz
    obtain ⟨j,rest⟩ := mem_iUnion.mp (cover hz.2)
    obtain ⟨hj,hW⟩ := mem_iUnion.mp rest
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hz.1,hW⟩⟩
  · apply (measure_biUnion_null_iff countable).mpr
    intro j _
    simpa only [Measure.restrict_apply hA] using ha j j.2 zero

end BallEvenInterior

namespace BallDoublePotential
open MeasureTheory Set Filter Metric
open scoped SchwartzMap ContDiff RealInnerProductSpace
open BallFourierMultiplier (osc transform inverseWeight)
open BallEvenGaussianFilter (filtered potential)
open BallOddInterior (mass)
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def density {n : ℕ} (rate : ℝ) (x : Space n) :=
  Real.exp (-rate*‖x‖)/mass n rate
noncomputable def kernel (n : ℕ) (rate : ℝ) : Measure (Space n) :=
  volume.withDensity (fun x : Space n => ENNReal.ofReal (density rate x))

theorem finite_kernel {n : ℕ} (hn : 0<n) (rate : ℝ) (hr : 0<rate) :
    IsFiniteMeasure (kernel n rate) :=
  isFiniteMeasure_withDensity_ofReal ((BallFourierMultiplier.integrable_exponential hn rate hr).div_const _).2

theorem kernel_integral {n : ℕ} (hn : 0<n) (rate : ℝ) (hr : 0<rate) (f : Space n → ℂ) :
    (∫ x, f x ∂kernel n rate) = ∫ x, (density rate x : ℂ)*f x := by
  rw [kernel,integral_withDensity_eq_integral_toReal_smul (by unfold density; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpos (x : Space n) : 0 ≤ density rate x := div_nonneg (Real.exp_pos _).le (BallOddInterior.mass_pos hn rate hr).le
  simp only [ENNReal.toReal_ofReal (hpos _),Complex.real_smul]

theorem kernel_charFun {n : ℕ} (hn : 0<n) (rate : ℝ) (hr : 0<rate) (ξ : Space n) :
    charFun (kernel n rate) ξ = ((inverseWeight rate ξ)⁻¹ : ℝ) := by
  rw [charFun_apply,kernel_integral hn rate hr]
  have row (x : Space n) : (density rate x : ℂ) * Complex.exp (↑⟪x,ξ⟫ * Complex.I) =
      ((mass n rate : ℂ)⁻¹) * ((Real.exp (-rate*‖x‖) : ℂ) * osc ξ x) := by
    simp only [density,osc,real_inner_comm x ξ,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
    ring
  simp_rw [row]
  rw [integral_const_mul,← transform,BallFourierMultiplier.multiplier hn rate hr,
    BallOddInterior.transform_zero,Complex.real_smul]
  have hm : (mass n rate : ℂ) ≠ 0 := by exact_mod_cast (BallOddInterior.mass_pos hn rate hr).ne'
  field_simp


theorem double_inverse {n : ℕ} (hn : 0<n) (rate : ℝ) (hr : 0<rate) (ν : SignedMeasure (Space n))
    (ξ : Space n) :
    (((1+(‖ξ‖/rate)^2)^(n+1) : ℝ) : ℂ) * (∫ x, filtered (kernel n rate) (potential ν rate) x * osc ξ x) =
      transform rate (0 : Space n) *
        (charFun ν.toJordanDecomposition.posPart ξ - charFun ν.toJordanDecomposition.negPart ξ) := by
  let := finite_kernel hn rate hr
  rw [BallEvenGaussianFilter.filtered_transform _ (BallEvenGaussianFilter.potential_measurable ν rate)
    (BallFourierMultiplier.potential_integrable hn rate hr ν),kernel_charFun hn rate hr,
    ← BallFourierMultiplier.signed_inverse_identity hn rate hr ξ ν]
  have hW : ((1+(‖ξ‖/rate)^2)^(n+1) : ℝ) = (inverseWeight rate ξ)^2 := by
    simp only [inverseWeight,← pow_mul]
    rw [Nat.mul_comm, pow_mul,Real.sq_sqrt (by positivity)]
  rw [hW,Complex.ofReal_pow,Complex.ofReal_inv]
  have hnz : (inverseWeight rate ξ : ℂ) ≠ 0 := by exact_mod_cast (BallFourierMultiplier.inverseWeight_pos rate ξ).ne'
  change (inverseWeight rate ξ : ℂ)^2 * ((_ : ℂ) * (inverseWeight rate ξ : ℂ)⁻¹) =
    (inverseWeight rate ξ : ℂ) * _
  field_simp
  rfl

theorem double_weak {n : ℕ} (hn : 0<n) (rate : ℝ) (hr : 0<rate) (ν : SignedMeasure (Space n))
    (φ : 𝓢(Space n,ℂ)) :
    (∫ x, filtered (kernel n rate) (potential ν rate) x * BallOddEllipticTests.differential (n+1) rate φ x) =
      transform rate (0 : Space n) * ((∫ x, φ x ∂ν.toJordanDecomposition.posPart) -
        ∫ x, φ x ∂ν.toJordanDecomposition.negPart) := by
  let := finite_kernel hn rate hr
  exact BallOddEllipticTests.differential_weak_of_multiplier (n+1) rate _
    (BallEvenGaussianFilter.filtered_integrable _ (BallEvenGaussianFilter.potential_measurable ν rate)
      (BallFourierMultiplier.potential_integrable hn rate hr ν)) _ ν (double_inverse hn rate hr ν) φ

theorem ac_of_smooth_double {n : ℕ} (hn : 0<n) (rate : ℝ) (hr : 0<rate) (ν : SignedMeasure (Space n))
    {U : Set (Space n)} (hU : IsOpen U) (smooth : ContDiffOn ℝ ∞ (filtered (kernel n rate) (potential ν rate)) U) :
    ν.totalVariation.restrict U ≪ volume := by
  apply BallEvenInterior.ac_of_local
  intro x hx
  obtain ⟨W,ho,hin,F,repr⟩ := BallEvenInterior.local_schwartz_extension hU smooth hx
  refine ⟨W,ho,hin,BallLocalMeasureTests.variation_ac_of_signed_density ho.measurableSet ν
    (BallOddInterior.interiorDensity (n+1) rate F) ?_⟩
  exact BallOddInterior.density_of_weak_identity hn (n+1) rate hr ν _ (double_weak hn rate hr ν) ho F repr

end BallDoublePotential

namespace BallSeparatedSources
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace Convolution
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {D P Z : Type*} [MeasurableSpace D]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Integrating a globally smooth joint function against a finite measure
through parameters in a bounded finite-dimensional set preserves smoothness. -/
theorem smooth_average (μ : Measure D) [IsFiniteMeasure μ] (θ : D → Z) (hm : Measurable θ)
    {R : ℝ} (hR : 0<R) (bound : ∀ᵐ y ∂μ, ‖θ y‖ ≤ R) (H : P × Z → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun x : P => ∫ y, H (x,θ y) ∂μ) := by
  let b : ContDiffBump (0 : Z) := ⟨R,R+1,hR,by linarith⟩
  let g := fun (x : P) (z : Z) => b z * H (x,-z)
  have gs : ContDiff ℝ ∞ (Function.uncurry g) :=
    (b.contDiff.comp contDiff_snd).mul (hH.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have zero (p : P) (z : Z) (_ : p ∈ (univ : Set P)) (hz : z ∉ closedBall (0 : Z) b.rOut) : g p z=0 := by
    have h : z ∉ tsupport b := by rwa [b.tsupport_eq]
    simp only [g,image_eq_zero_of_notMem_tsupport h,zero_mul]
  have h := contDiffOn_convolution_right_with_param_comp (μ := μ.map θ) (ContinuousLinearMap.mul ℝ ℝ)
    (v := fun _ : P => (0 : Z)) contDiffOn_const isOpen_univ (isCompact_closedBall 0 b.rOut) zero
    ((integrable_const (1 : ℝ) (μ := μ.map θ)).locallyIntegrable) gs.contDiffOn
  apply contDiffOn_univ.mp
  apply h.congr
  intro x _
  change (∫ y, H (x,θ y) ∂μ) = ∫ z, (1 : ℝ)*g x (0-z) ∂μ.map θ
  simp only [one_mul,zero_sub,g,neg_neg]
  have meas : AEStronglyMeasurable (fun z : Z => b (-z)*H (x,z)) (μ.map θ) :=
    ((b.continuous.comp continuous_neg).mul (hH.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  rw [integral_map hm.aemeasurable meas]
  apply integral_congr_ae
  filter_upwards [bound] with y hy
  rw [b.one_of_mem_closedBall (show -θ y ∈ closedBall (0 : Z) R by simpa using hy),one_mul]

private noncomputable def core {n : ℕ} : ContDiffBump (0 : Space n) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩
noncomputable def regularNorm {n : ℕ} (u : Space n) : ℝ := Real.sqrt (‖u‖^2 + core u)

theorem regularNorm_smooth {n : ℕ} : ContDiff ℝ ∞ (regularNorm (n := n)) := by
  apply ((contDiff_norm_sq ℝ).add (core (n := n)).contDiff).sqrt
  intro u
  by_cases hu : u=0
  · subst u
    simp [core.one_of_mem_closedBall (mem_closedBall_self core.rIn_pos.le)]
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hu)) core.nonneg).ne'

private theorem regularNorm_eq {n : ℕ} {u : Space n} (h : 1/2 ≤ ‖u‖) : regularNorm u=‖u‖ := by
  have out : u ∉ Function.support (core (n := n)) := by
    rw [core.support_eq]
    simpa [mem_ball,dist_zero_right,core] using not_lt.mpr h
  have hz : core u=0 := not_ne_iff.mp out
  simp [regularNorm,hz]

abbrev Param (n : ℕ) := ℝ × Space n × ℝ
noncomputable def parameters {n : ℕ} (rate : ℝ) (y : Space n) : Param n :=
  (‖y‖⁻¹, ‖y‖⁻¹ • y, Real.exp (-rate*‖y‖))
noncomputable def amplitude {n : ℕ} (rate : ℝ) (q : Space n × Param n) : ℝ :=
  q.2.2.2 * Real.exp (rate * ((2*⟪q.2.2.1,q.1⟫-q.2.1*‖q.1‖^2) /
    (1+regularNorm (q.2.2.1-q.2.1 • q.1))))

theorem amplitude_smooth {n : ℕ} (rate : ℝ) : ContDiff ℝ ∞ (amplitude (n := n) rate) := by
  have hA : ContDiff ℝ ∞ (fun q : Space n × Param n => regularNorm (q.2.2.1-q.2.1 • q.1)) :=
    regularNorm_smooth.comp (by fun_prop)
  have hD : ∀ q : Space n × Param n, 1+regularNorm (q.2.2.1-q.2.1 • q.1) ≠ 0 :=
    fun _ => (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
  have hi : ContDiff ℝ ∞ (fun q : Space n × Param n => ⟪q.2.2.1,q.1⟫) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ contDiff_fst
  unfold amplitude
  apply ContDiff.mul (by fun_prop)
  apply ContDiff.exp
  apply ContDiff.mul contDiff_const
  exact ((contDiff_const.mul hi).sub ((by fun_prop : ContDiff ℝ ∞ (fun q : Space n × Param n => q.2.1)).mul
    ((contDiff_norm_sq ℝ).comp contDiff_fst))).div (contDiff_const.add hA) hD

theorem amplitude_eq {n : ℕ} (rate : ℝ) {y z : Space n} (hy : 0<‖y‖) (hz : ‖z‖ ≤ ‖y‖/2) :
    amplitude rate (z,parameters rate y) = Real.exp (-rate*‖y-z‖) := by
  have d : ‖‖y‖⁻¹ • y - ‖y‖⁻¹ • z‖ = ‖y‖⁻¹*‖y-z‖ := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy)]
  have sep : 1/2 ≤ ‖‖y‖⁻¹ • y - ‖y‖⁻¹ • z‖ := by
    rw [d,← div_eq_inv_mul,le_div_iff₀ hy]
    linarith [norm_sub_norm_le y z]
  have alg : (2*⟪‖y‖⁻¹ • y,z⟫-‖y‖⁻¹*‖z‖^2)/(1+‖y‖⁻¹*‖y-z‖) = ‖y‖-‖y-z‖ := by
    rw [real_inner_smul_left, div_eq_iff (show 1 + ‖y‖⁻¹*‖y-z‖ ≠ 0 by positivity)]
    field_simp
    nlinarith [norm_sub_sq_real y z]
  simp only [amplitude,parameters,regularNorm_eq sep,d,alg,← Real.exp_add]
  congr 1
  ring

/-- A finite positive source separated from the origin has a smooth potential
on the concentric ball of half the separating radius. -/
theorem separated_smooth {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (rate : ℝ) (hr : 0≤rate) (r : ℝ) (hradius : 0<r) (sep : ∀ᵐ y ∂μ, r≤‖y‖) :
    ContDiffOn ℝ ∞ (fun z : Space n => ∫ y, Real.exp (-rate*‖y-z‖) ∂μ) (ball 0 (r/2)) := by
  have hm : Measurable (parameters (n := n) rate) := by unfold parameters; fun_prop
  have bound : ∀ᵐ y ∂μ, ‖parameters rate y‖ ≤ max r⁻¹ 1 := by
    filter_upwards [sep] with y hy
    have yp := hradius.trans_le hy
    simp only [parameters,Prod.norm_def,Real.norm_eq_abs,norm_smul,
      abs_of_pos (inv_pos.mpr yp),inv_mul_cancel₀ yp.ne',abs_of_pos (Real.exp_pos _),max_le_iff]
    exact ⟨(inv_anti₀ hradius hy).trans (le_max_left _ _),
      le_max_right _ _, (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) yp.le)).trans
        (le_max_right _ _)⟩
  have smooth := smooth_average μ (parameters rate) hm (lt_of_lt_of_le one_pos (le_max_right r⁻¹ 1))
    bound (amplitude rate) (amplitude_smooth rate)
  apply smooth.contDiffOn.congr
  intro z hz
  apply integral_congr_ae
  filter_upwards [sep] with y hy
  apply (amplitude_eq rate (hradius.trans_le hy) _).symm
  have h : ‖z‖ <r/2 := by simpa using hz
  linarith

end BallSeparatedSources

namespace BallBobyConclusion
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology Convolution
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def laplace (rate : ℝ) {n : ℕ} (x : Space n) := Real.exp (-rate*‖x‖)
noncomputable def spatial (rate : ℝ) {n : ℕ} (f : Space n → ℝ) (z : Space n) :=
  ∫ y, f y * laplace rate (z-y)

private theorem bounded_kernel {n : ℕ} (rate : ℝ) (hr : 0≤rate) (z y : Space n) :
    ‖laplace rate (z-y)‖ ≤ 1 := by
  rw [laplace,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (norm_nonneg _)

private theorem product_integrable {n : ℕ} (rate : ℝ) (hr : 0≤rate) {f : Space n → ℝ}
    (hf : Integrable f) (z : Space n) : Integrable (fun y => f y*laplace rate (z-y)) :=
  hf.mul_bdd (by unfold laplace; fun_prop) (ae_of_all _ (bounded_kernel rate hr z))

private theorem separated_at {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (rate : ℝ) (hr : 0≤rate) (x : Space n) (r : ℝ) (hR : 0<r) (outside : ∀ᵐ y ∂μ, r≤‖y-x‖) :
    ContDiffAt ℝ ∞ (fun z : Space n => ∫ y, laplace rate (z-y) ∂μ) x := by
  let shift := fun z : Space n => z-x
  have hm : Measurable shift := measurable_id.sub measurable_const
  have away : ∀ᵐ a ∂μ.map shift, r≤‖a‖ := (ae_map_iff hm.aemeasurable (by measurability)).mpr outside
  have field := BallSeparatedSources.separated_smooth (μ.map shift) rate hr r hR away
  have hs := (field 0 (mem_ball_self (half_pos hR))).contDiffAt
    (ball_mem_nhds (0 : Space n) (half_pos hR))
  have atx : ContDiffAt ℝ ∞ shift x := contDiffAt_id.sub contDiffAt_const
  have origin : shift x=0 := sub_self _
  rw [← origin] at hs
  apply (hs.comp x atx).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  change (∫ y, laplace rate (z-y) ∂μ) = ∫ y, Real.exp (-rate*‖y-(z-x)‖) ∂μ.map shift
  rw [integral_map hm.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only [laplace,shift]
  rw [sub_sub_sub_cancel_right,norm_sub_rev y z]

private noncomputable def positive {n : ℕ} (f : Space n → ℝ) : Measure (Space n) :=
  volume.withDensity (fun y => ENNReal.ofReal (f y))

private theorem positive_pair {n : ℕ} {f : Space n → ℝ} (hm : Measurable f) (rate : ℝ) (z : Space n) :
    (∫ y, laplace rate (z-y) ∂positive f) = ∫ y, max (f y) 0 * laplace rate (z-y) := by
  rw [positive,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]

private theorem separated_density {n : ℕ} {f : Space n → ℝ} (hm : Measurable f)
    (hf : Integrable f) (rate : ℝ) (hr : 0≤rate) (x : Space n) (r : ℝ) (hR : 0<r)
    (zero : ∀ y ∈ ball x r, f y=0) : ContDiffAt ℝ ∞ (spatial rate f) x := by
  have piece {g : Space n → ℝ} (hg : Measurable g) (hi : Integrable g) (vanish : ∀ y ∈ ball x r, g y=0) :
      ContDiffAt ℝ ∞ (fun z : Space n => ∫ y, laplace rate (z-y) ∂positive g) x := by
    let : IsFiniteMeasure (positive g) := isFiniteMeasure_withDensity_ofReal hi.2
    apply separated_at _ rate hr x r hR
    apply (ae_withDensity_iff hg.ennreal_ofReal).mpr
    apply ae_of_all
    intro y hy
    by_contra! hlt
    have hz := vanish y (mem_ball_iff_norm.mpr hlt)
    simp [hz] at hy
  have A := piece hm hf zero
  have B := piece hm.neg hf.neg (fun y hy => by simp [zero y hy])
  apply (A.sub B).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  change (∫ y, f y*laplace rate (z-y)) =
    (∫ y, laplace rate (z-y) ∂positive f) - (∫ y, laplace rate (z-y) ∂positive (-f))
  rw [positive_pair hm,positive_pair hm.neg,← integral_sub (product_integrable rate hr hf.pos_part z)
    (product_integrable rate hr hf.neg.pos_part z)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change f y*laplace rate (z-y)=max (f y) 0*laplace rate (z-y)-max (-f y) 0*laplace rate (z-y)
  rw [← sub_mul]
  congr 1
  by_cases h : 0≤f y
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]

/-- A smooth compact model of the prescribed data recovers smoothness of
the second potential on precisely the open set where the model applies. -/
theorem smooth_on_of_model {n : ℕ} (hn : 0<n) (rate : ℝ) (hr : 0<rate)
    {f F : Space n → ℝ} (hm : Measurable f) (hf : Integrable f) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) {U : Set (Space n)} (ho : IsOpen U) (data : EqOn f F U) :
    ContDiffOn ℝ ∞ (spatial rate f) U := by
  have hiF := hF.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have near : ContDiff ℝ ∞ (spatial rate F) :=
    hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hF
      (BallFourierMultiplier.integrable_exponential hn rate hr).locallyIntegrable
  intro x hx
  obtain ⟨r,hR,hin⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have far := separated_density (hm.sub hF.continuous.measurable) (hf.sub hiF) rate hr.le x r hR
    (fun y hy => sub_eq_zero.mpr (data (hin hy)))
  apply ((near.contDiffAt.add far).congr_of_eventuallyEq ?_).contDiffWithinAt
  apply Filter.Eventually.of_forall
  intro z
  change (∫ y, f y*laplace rate (z-y)) =
    (∫ y, F y*laplace rate (z-y)) + (∫ y, (f y-F y)*laplace rate (z-y))
  simp_rw [sub_mul]
  rw [integral_sub (product_integrable rate hr.le hf z) (product_integrable rate hr.le hiF z)]
  ring

theorem filtered_as_spatial {n : ℕ} (hn : 0<n) (rate : ℝ) (hr : 0<rate) (ν : SignedMeasure (Space n))
    (x : Space n) :
    BallEvenGaussianFilter.filtered (BallDoublePotential.kernel n rate) (BallEvenGaussianFilter.potential ν rate) x =
      ((spatial rate (BallPotentialCovariance.exponentialPotential ν rate) x / BallOddInterior.mass n rate : ℝ) : ℂ) := by
  rw [BallEvenGaussianFilter.filtered,BallDoublePotential.kernel_integral hn rate hr]
  let f := BallPotentialCovariance.exponentialPotential ν rate
  have swap : spatial rate f x = ∫ y, f (x-y)*laplace rate y :=
    convolution_mul_swap (f := f) (g := laplace rate)
  change _ = ((spatial rate f x / BallOddInterior.mass n rate : ℝ) : ℂ)
  rw [swap,← integral_div,← integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change ((laplace rate y / BallOddInterior.mass n rate : ℝ) : ℂ)*(f (x-y) : ℂ) = _
  push_cast
  ring

theorem gaussian_double_smooth {n : ℕ} (hn : 0<n) (R rate : ℝ) (hR : 0<R) (hr : 0<rate)
    (ν : SignedMeasure (Space n)) (data : ∀ x ∈ closedBall (0 : Space n) R,
      OMA.S_mo_477360.potential ν rate x = Real.exp (-(‖x‖^2)/2)) :
    ContDiffOn ℝ ∞ (BallEvenGaussianFilter.filtered (BallDoublePotential.kernel n rate)
      (BallEvenGaussianFilter.potential ν rate)) (ball (0 : Space n) R) := by
  let b : ContDiffBump (0 : Space n) := ⟨R,R+1,hR,by linarith⟩
  let F := fun x : Space n => b x * Real.exp (-(‖x‖^2)/2)
  have gs : ContDiff ℝ ∞ F := b.contDiff.mul (((contDiff_norm_sq ℝ).neg.div_const (2 : ℝ)).exp)
  let f := BallPotentialCovariance.exponentialPotential ν rate
  have hm : Measurable f := Complex.continuous_re.measurable.comp (BallEvenGaussianFilter.potential_measurable ν rate)
  have hi : Integrable f := (BallFourierMultiplier.potential_integrable hn rate hr ν).re
  have h := smooth_on_of_model hn rate hr hm hi gs b.hasCompactSupport.mul_right isOpen_ball (by
    intro x hx
    change OMA.S_mo_477360.potential ν rate x = b x * Real.exp (-(‖x‖^2)/2)
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul,data x (ball_subset_closedBall hx)])
  apply (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.div_const _)).congr
  intro x _
  exact filtered_as_spatial hn rate hr ν x

/-- Full decomposition and orthogonal invariance, with the exact quantifiers
and definitions appearing in the proposed official statement. -/
theorem boby_all : ∀ (n : ℕ), 0 < n → ∀ (R rate : ℝ), 0 < R → 0 < rate →
    ∀ ν : SignedMeasure (OMA.S_mo_477360.Space n),
    ν.totalVariation (closedBall (0 : OMA.S_mo_477360.Space n) R)ᶜ = 0 →
    (∀ x ∈ closedBall (0 : OMA.S_mo_477360.Space n) R,
      OMA.S_mo_477360.potential ν rate x = Real.exp (-(‖x‖^2)/2)) →
    (∀ T : OMA.S_mo_477360.Space n ≃ₗᵢ[ℝ] OMA.S_mo_477360.Space n, ν.map T=ν) ∧
      ∃ (ac : SignedMeasure (OMA.S_mo_477360.Space n)) (c : ℝ),
        ac.totalVariation ≪ volume ∧ ν=ac+c • OMA.S_mo_477360.shell n R := by
  apply OMA.S_mo_477360.main_of_interior_regularity
  intro n hn R rate hR hr ν _ data
  exact BallDoublePotential.ac_of_smooth_double hn rate hr ν isOpen_ball
    (gaussian_double_smooth hn R rate hR hr ν data)

end BallBobyConclusion

theorem OMA.solution : type_of% @OMA.S_mo_477360.main := BallBobyConclusion.boby_all
