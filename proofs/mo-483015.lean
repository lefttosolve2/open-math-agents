import OMAStatements.S_mo_483015

/-!
# Disproof of `mo-483015`

We prove that **no** character of the bi-`SO(2)`-invariant convolution algebra `M` of `G = SL₂(ℝ)`
associated to a complementary series representation can be the pullback along the integrated
left-regular representation `π' : M → B(L²(G))` of a character (nontrivial multiplicative
`ℂ`-linear functional) on the operator-norm closure `A = closure (π'(M)) ⊆ B(L²(G))`.

## Proof outline
1. **Automatic norm-1 bound on characters of `A`**: Integrating with respect to finite complex
   Borel measures via Jordan decomposition is `ℂ`-linear and multiplicative under convolution, so
   `π'(M)` and its norm closure `A` are closed under addition, `ℂ`-scaling, and operator
   composition. For any character `ω` on `A` and any `T ∈ A`, `‖ω T‖ ≤ ‖T‖`: if `‖T‖ < ‖ω T‖`,
   then `S := (ω T)⁻¹ • T ∈ A` has `‖S‖ < 1` and `ω S = 1`, so the convergent Neumann series
   `R := ∑'_{n ≥ 0} S^(n + 1) ∈ A` satisfies `S + S * R = R`, yielding `1 + ω R = ω R`, impossible.
2. **Uniqueness of `m_K` and spherical functional equation for `φ_0`**: Every normalized Haar
   measure `m_K` on `K = SO(2)` equals the pushforward `rotHaar` of `(2π)⁻¹ · Leb|_{(0, 2π]}` along
   the standard rotation homomorphism `θ ↦ rot θ`. The Harish-Chandra base spherical function
   `φ_0(g) = ∫_K ‖g⁻¹ k e₁‖₂⁻¹ dm_K(k)` is continuous, strictly positive, bi-`K`-invariant, and
   satisfies Harish-Chandra's product formula `∫_K φ_0(x k y) dm_K(k) = φ_0(x) φ_0(y)`.
3. **Herz–Schur operator-norm bound `‖π'(m_K * δ_{g₀} * m_K)‖ ≤ φ_0(g₀)`**: For
   `g₀ = diag(2, 1/2) ∈ SL₂(ℝ)` we have `g₀⁻¹ = rot(π/2) g₀ rot(-π/2)`, so `φ_0(g₀⁻¹) = φ_0(g₀)`
   and the probability measure `ν₀ = m_K * δ_{g₀} * m_K` satisfies both
   `∫ φ_0(y⁻¹ x) dν₀(y) = φ_0(g₀) φ_0(x)` and `∫ φ_0(y x) dν₀(y) = φ_0(g₀) φ_0(x)`. Weighted
   Cauchy–Schwarz on `ν₀ × μ_G` together with left-invariance of `μ_G` and Riesz representation
   yields an operator `T₀ ∈ π'(M) ⊆ A` implementing `π'(m_K * δ_{g₀} * m_K)` with `‖T₀‖ ≤ φ_0(g₀)`.
4. **Strict non-temperedness `φ_0(g₀) < φ_s(g₀)` for all `s ∈ (0, 1)`**: The diffeomorphism
   `θ ↦ arctan(4 tan θ)` of `(0, π/2)` with Jacobian `r(θ)⁻²` (where
   `r(θ) = √((cos θ / 2)² + (2 sin θ)²)`) shows `φ_{-s}(g₀) = φ_s(g₀)`. Therefore
   `φ_s(g₀) - φ_0(g₀) = (1/π) ∫_0^{π/2} r(θ)⁻¹ (r(θ)^{-s/2} - r(θ)^{s/2})² dθ > 0`
   since the continuous nonnegative integrand is strictly positive at `θ = 0` (`r(0) = 1/2 ≠ 1`).
   For any complementary series representation `(σ, v)` of parameter `s ∈ (0, 1)` and putative
   character `ω` on `A` pulling back to `χ_{σ, v}`, evaluating at `T₀` gives
   `ω T₀ = χ_{σ, v}(m_K * δ_{g₀} * m_K) = φ_s(g₀)`, hence `φ_s(g₀) ≤ ‖T₀‖ ≤ φ_0(g₀) < φ_s(g₀)`,
   a contradiction.
-/

namespace MO483015

open MeasureTheory Filter Topology Matrix Set OMA.S_mo_483015
open scoped ENNReal NNReal

instance instSecondCountableSL2R : SecondCountableTopology SL2R := by
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

instance instLocallyCompactSL2R : LocallyCompactSpace SL2R := by
  haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have hcl : IsClosed (Set.range (Subtype.val : SL2R → Matrix (Fin 2) (Fin 2) ℝ)) := by
    have heq : Set.range (Subtype.val : SL2R → Matrix (Fin 2) (Fin 2) ℝ) =
        {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1} := by
      ext A; exact ⟨by rintro ⟨g, rfl⟩; exact g.2, fun h => ⟨⟨A, h⟩, rfl⟩⟩
    rw [heq]
    exact isClosed_eq continuous_id.matrix_det continuous_const
  exact (Topology.IsClosedEmbedding.mk ⟨Topology.IsInducing.subtypeVal, Subtype.val_injective⟩
    hcl).locallyCompactSpace

/-! ### Section 1: Automatic norm bound for characters on closed non-unital subalgebras -/

lemma char_norm_le {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {A : Set B} (hA_closed : IsClosed A)
    (hA_add : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A)
    (hA_smul : ∀ (c : ℂ), ∀ a ∈ A, c • a ∈ A)
    (hA_mul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    {ω : B → ℂ} (hω : IsCharacterOn A ω) {T : B} (hT : T ∈ A) :
    ‖ω T‖ ≤ ‖T‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ‖ω T‖ := lt_of_le_of_lt (norm_nonneg T) hlt
  have hne : ω T ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  set S : B := (ω T)⁻¹ • T
  have hS_mem : S ∈ A := hA_smul (ω T)⁻¹ T hT
  have hωS : ω S = 1 := by rw [hω.map_smul _ T hT, inv_mul_cancel₀ hne]
  have hS_norm : ‖S‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ hpos).mpr (by simpa using hlt)
  have hpow_mem : ∀ k : ℕ, S ^ (k + 1) ∈ A := by
    intro k
    induction k with
    | zero => simpa using hS_mem
    | succ k ih => rw [pow_succ]; exact hA_mul _ ih _ hS_mem
  let p : ℕ → B := fun n => ∑ k ∈ Finset.range n, S ^ (k + 1)
  have hp_mem : ∀ n : ℕ, p (n + 1) ∈ A := by
    intro n
    induction n with
    | zero => simpa [p] using hS_mem
    | succ n ih =>
      rw [show p (n + 2) = p (n + 1) + S ^ (n + 2) from Finset.sum_range_succ _ (n + 1)]
      exact hA_add _ ih _ (hpow_mem (n + 1))
  have hsum : Summable (fun k : ℕ => S ^ (k + 1)) := by
    have hgeom : Summable (fun k : ℕ => ‖S‖ ^ (k + 1)) :=
      (summable_geometric_of_lt_one (norm_nonneg S) hS_norm).comp_injective Nat.succ_injective
    exact Summable.of_norm_bounded hgeom fun k => norm_pow_le' S (Nat.succ_pos k)
  set R : B := ∑' k : ℕ, S ^ (k + 1)
  have htend : Tendsto p atTop (𝓝 R) := hsum.hasSum.tendsto_sum_nat
  have htend1 : Tendsto (fun n : ℕ => p (n + 1)) atTop (𝓝 R) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hR_mem : R ∈ A := hA_closed.mem_of_tendsto htend1 (Eventually.of_forall hp_mem)
  have hp_rec : ∀ n : ℕ, p (n + 1) = S + S * p n := fun n => by
    simp only [p, Finset.sum_range_succ' (fun k => S ^ (k + 1)) n, zero_add, pow_one,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => pow_succ' S (k + 1)
  have htend_rhs : Tendsto (fun n : ℕ => S + S * p n) atTop (𝓝 (S + S * R)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul htend)
  have hrec_eq : R = S + S * R :=
    tendsto_nhds_unique htend1 (by simpa only [hp_rec] using htend_rhs)
  have hSR_mem : S * R ∈ A := hA_mul S hS_mem R hR_mem
  have hωR : ω R = 1 + ω R := by
    conv_lhs => rw [hrec_eq]
    rw [hω.map_add S hS_mem (S * R) hSR_mem, hω.map_mul S hS_mem R hR_mem, hωS, one_mul]
  have h01 : (0 : ℂ) = 1 := by linear_combination hωR
  exact zero_ne_one h01

/-! ### Section 2: Complex measure integration, convolution, and subalgebra closure of `A` -/

/-- Bounded strongly measurable `ℂ`-valued functions on `SL₂(ℝ)`. -/
def IsBoundedMeas (f : SL2R → ℂ) : Prop :=
  StronglyMeasurable f ∧ ∃ C : ℝ, ∀ g : SL2R, ‖f g‖ ≤ C

lemma IsBoundedMeas.integrable {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    (μ : Measure SL2R) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hsm, C, hC⟩ := hf
  exact Integrable.of_bound hsm.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Integral against a finite signed measure on `SL₂(ℝ)` via Jordan decomposition. -/
noncomputable def signedMeasureIntegral (f : SL2R → ℂ) (s : SignedMeasure SL2R) : ℂ :=
  (∫ g, f g ∂s.toJordanDecomposition.posPart) - (∫ g, f g ∂s.toJordanDecomposition.negPart)

lemma measure_eq_of_toSignedMeasure_eq {μ ν : Measure SL2R}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ.toSignedMeasure = ν.toSignedMeasure) : μ = ν := by
  ext E hE
  have hreal : μ.real E = ν.real E := by
    have := congrArg (fun s : SignedMeasure SL2R => s E) h
    simpa [Measure.toSignedMeasure_apply_measurable hE, measureReal_def] using this
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E),
    ← ENNReal.ofReal_toReal (measure_ne_top ν E)]
  simpa only [measureReal_def] using congrArg ENNReal.ofReal hreal

lemma toSignedMeasure_add (μ ν : Measure SL2R) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ + ν).toSignedMeasure = μ.toSignedMeasure + ν.toSignedMeasure := by
  ext E hE
  simp [VectorMeasure.add_apply, Measure.toSignedMeasure_apply_measurable hE,
    ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top ν E)]

lemma signedMeasureIntegral_of_diff {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    {s : SignedMeasure SL2R} {μ ν : Measure SL2R} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hs : s = μ.toSignedMeasure - ν.toSignedMeasure) :
    signedMeasureIntegral f s = (∫ g, f g ∂μ) - (∫ g, f g ∂ν) := by
  let j := s.toJordanDecomposition
  have hj : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  have hadd_s : (j.posPart + ν).toSignedMeasure = (μ + j.negPart).toSignedMeasure := by
    rw [toSignedMeasure_add, toSignedMeasure_add]
    ext E hE
    have h1 := congrArg (fun t : SignedMeasure SL2R => t E) (hj.trans hs)
    simp only [VectorMeasure.add_apply, VectorMeasure.sub_apply] at h1 ⊢
    linarith
  have hadd : j.posPart + ν = μ + j.negPart := measure_eq_of_toSignedMeasure_eq hadd_s
  have hint := congrArg (fun ρ : Measure SL2R => ∫ g, f g ∂ρ) hadd
  rw [integral_add_measure (hf.integrable j.posPart) (hf.integrable ν),
    integral_add_measure (hf.integrable μ) (hf.integrable j.negPart)] at hint
  simp only [signedMeasureIntegral, j]
  linear_combination hint

lemma signedMeasureIntegral_toSignedMeasure {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    (μ : Measure SL2R) [IsFiniteMeasure μ] :
    signedMeasureIntegral f μ.toSignedMeasure = ∫ g, f g ∂μ := by
  have := signedMeasureIntegral_of_diff hf (s := μ.toSignedMeasure) (μ := μ) (ν := 0) (by simp)
  simpa using this

lemma signedMeasureIntegral_zero (f : SL2R → ℂ) :
    signedMeasureIntegral f 0 = 0 := by
  simp [signedMeasureIntegral, SignedMeasure.toJordanDecomposition_zero]

lemma signedMeasureIntegral_add {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    (s t : SignedMeasure SL2R) :
    signedMeasureIntegral f (s + t) = signedMeasureIntegral f s + signedMeasureIntegral f t := by
  let js := s.toJordanDecomposition
  let jt := t.toJordanDecomposition
  have hst : s + t = (js.posPart + jt.posPart).toSignedMeasure -
      (js.negPart + jt.negPart).toSignedMeasure := by
    rw [← s.toSignedMeasure_toJordanDecomposition, ← t.toSignedMeasure_toJordanDecomposition]
    simp only [JordanDecomposition.toSignedMeasure, toSignedMeasure_add, js, jt]
    abel
  rw [signedMeasureIntegral_of_diff hf hst,
    integral_add_measure (hf.integrable js.posPart) (hf.integrable jt.posPart),
    integral_add_measure (hf.integrable js.negPart) (hf.integrable jt.negPart)]
  simp only [signedMeasureIntegral, js, jt]
  ring

lemma signedMeasureIntegral_sub {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    (s t : SignedMeasure SL2R) :
    signedMeasureIntegral f (s - t) = signedMeasureIntegral f s - signedMeasureIntegral f t := by
  have h := signedMeasureIntegral_add hf (s - t) t
  rw [sub_add_cancel] at h
  linear_combination -h

lemma signedMeasureIntegral_smul {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    (r : ℝ) (s : SignedMeasure SL2R) :
    signedMeasureIntegral f (r • s) = (r : ℂ) * signedMeasureIntegral f s := by
  let j := s.toJordanDecomposition
  have hnn : ∀ a : ℝ≥0, ∀ μ : Measure SL2R, [IsFiniteMeasure μ] →
      (a • μ).toSignedMeasure = (a : ℝ) • μ.toSignedMeasure := by
    intro a μ _
    ext E hE
    simp [Measure.toSignedMeasure_apply_measurable hE, NNReal.smul_def]
  by_cases hr : 0 ≤ r
  · let a : ℝ≥0 := ⟨r, hr⟩
    have ha : (a : ℝ) = r := rfl
    have heq : r • s = (a • j.posPart).toSignedMeasure - (a • j.negPart).toSignedMeasure := by
      conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
      simp only [JordanDecomposition.toSignedMeasure, hnn, ha, smul_sub, j]
    rw [signedMeasureIntegral_of_diff hf heq, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    simp only [signedMeasureIntegral, j, NNReal.smul_def, Complex.real_smul, ha]
    ring
  · push_neg at hr
    let a : ℝ≥0 := ⟨-r, by linarith⟩
    have ha : (a : ℝ) = -r := rfl
    have heq : r • s = (a • j.negPart).toSignedMeasure - (a • j.posPart).toSignedMeasure := by
      conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
      simp only [JordanDecomposition.toSignedMeasure, hnn, ha, j]
      ext E hE
      simp only [VectorMeasure.smul_apply, VectorMeasure.sub_apply, smul_eq_mul]
      ring
    rw [signedMeasureIntegral_of_diff hf heq, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    simp only [signedMeasureIntegral, j, NNReal.smul_def, Complex.real_smul, ha,
      Complex.ofReal_neg]
    ring

lemma cintegral_eq (f : SL2R → ℂ) (μ : ComplexMeasure SL2R) :
    complexMeasureIntegral f μ =
      signedMeasureIntegral f μ.re + Complex.I * signedMeasureIntegral f μ.im := rfl

lemma cintegral_measureToComplex {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    (μ : Measure SL2R) [IsFiniteMeasure μ] :
    complexMeasureIntegral f (measureToComplex μ) = ∫ g, f g ∂μ := by
  have hre : (measureToComplex μ).re = μ.toSignedMeasure :=
    SignedMeasure.re_toComplexMeasure μ.toSignedMeasure 0
  have him : (measureToComplex μ).im = 0 :=
    SignedMeasure.im_toComplexMeasure μ.toSignedMeasure 0
  rw [cintegral_eq, hre, him, signedMeasureIntegral_toSignedMeasure hf,
    signedMeasureIntegral_zero, mul_zero, add_zero]

lemma cintegral_add {f : SL2R → ℂ} (hf : IsBoundedMeas f) (μ ν : ComplexMeasure SL2R) :
    complexMeasureIntegral f (μ + ν) =
      complexMeasureIntegral f μ + complexMeasureIntegral f ν := by
  simp only [cintegral_eq, map_add, signedMeasureIntegral_add hf]
  ring

lemma complexMeasure_re_smul (c : ℂ) (μ : ComplexMeasure SL2R) :
    (c • μ).re = c.re • μ.re - c.im • μ.im := by
  ext E hE; change ((c • μ) E).re = c.re * (μ E).re - c.im * (μ E).im; simp [Complex.mul_re]

lemma complexMeasure_im_smul (c : ℂ) (μ : ComplexMeasure SL2R) :
    (c • μ).im = c.re • μ.im + c.im • μ.re := by
  ext E hE; change ((c • μ) E).im = c.re * (μ E).im + c.im * (μ E).re; simp [Complex.mul_im]

lemma cintegral_smul {f : SL2R → ℂ} (hf : IsBoundedMeas f) (c : ℂ) (μ : ComplexMeasure SL2R) :
    complexMeasureIntegral f (c • μ) = c * complexMeasureIntegral f μ := by
  simp only [cintegral_eq, complexMeasure_re_smul, complexMeasure_im_smul,
    signedMeasureIntegral_sub hf, signedMeasureIntegral_add hf, signedMeasureIntegral_smul hf]
  conv_rhs => rw [← Complex.re_add_im c]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (signedMeasureIntegral f μ.im * (c.im : ℂ)) * (-hI2)

lemma isBoundedMeas_sintegral_left {F : SL2R → SL2R → ℂ}
    (hF_sm : StronglyMeasurable (Function.uncurry F))
    (hF_bd : ∃ C : ℝ, ∀ x y : SL2R, ‖F x y‖ ≤ C)
    (t : SignedMeasure SL2R) :
    IsBoundedMeas (fun x => signedMeasureIntegral (F x) t) := by
  obtain ⟨C, hC⟩ := hF_bd
  let C' := max C 0
  let jt := t.toJordanDecomposition
  have hsm : StronglyMeasurable (fun x => signedMeasureIntegral (F x) t) :=
    hF_sm.integral_prod_right.sub hF_sm.integral_prod_right
  refine ⟨hsm, C' * (jt.posPart.real univ + jt.negPart.real univ), fun x => ?_⟩
  have hle : ∀ ρ : Measure SL2R, [IsFiniteMeasure ρ] → ‖∫ y, F x y ∂ρ‖ ≤ C' * ρ.real univ := by
    intro ρ _
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y =>
      (hC x y).trans (le_max_left C 0))
  calc ‖signedMeasureIntegral (F x) t‖
      ≤ ‖∫ y, F x y ∂jt.posPart‖ + ‖∫ y, F x y ∂jt.negPart‖ := norm_sub_le _ _
    _ ≤ C' * jt.posPart.real univ + C' * jt.negPart.real univ :=
        add_le_add (hle jt.posPart) (hle jt.negPart)
    _ = C' * (jt.posPart.real univ + jt.negPart.real univ) := by ring

lemma integral_measureConv {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    (μ ν : Measure SL2R) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∫ z, f z ∂measureConv μ ν = ∫ x, (∫ y, f (x * y) ∂ν) ∂μ := by
  have hmul : Measurable (fun p : SL2R × SL2R => p.1 * p.2) := continuous_mul.measurable
  rw [measureConv, integral_map hmul.aemeasurable hf.1.aestronglyMeasurable]
  obtain ⟨hsm, C, hC⟩ := hf
  have hint : Integrable (fun p : SL2R × SL2R => f (p.1 * p.2)) (μ.prod ν) :=
    Integrable.of_bound (hsm.comp_measurable hmul).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC (p.1 * p.2))
  exact integral_prod _ hint

lemma signedMeasureIntegral_conv {f : SL2R → ℂ} (hf : IsBoundedMeas f)
    (s t : SignedMeasure SL2R) :
    signedMeasureIntegral f (signedMeasureConv s t) =
      signedMeasureIntegral (fun x => signedMeasureIntegral (fun y => f (x * y)) t) s := by
  rcases hf with ⟨hsm, C, hC⟩
  have hf : IsBoundedMeas f := ⟨hsm, C, hC⟩
  have hF_sm : StronglyMeasurable (Function.uncurry fun x y : SL2R => f (x * y)) :=
    hsm.comp_measurable continuous_mul.measurable
  have hbm_y : ∀ ρ : Measure SL2R, [IsFiniteMeasure ρ] →
      IsBoundedMeas (fun x => ∫ y, f (x * y) ∂ρ) := fun ρ _ => by
    let C' := max C 0
    refine ⟨hF_sm.integral_prod_right, C' * ρ.real univ, fun x =>
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun y =>
        (hC (x * y)).trans (le_max_left C 0))⟩
  let js := s.toJordanDecomposition
  let jt := t.toJordanDecomposition
  rw [signedMeasureIntegral_of_diff hf (rfl : signedMeasureConv s t = _)]
  simp only [integral_add_measure (hf.integrable _) (hf.integrable _), integral_measureConv hf,
    signedMeasureIntegral, js, jt]
  have hsub : ∀ ρ : Measure SL2R, [IsFiniteMeasure ρ] →
      ∫ x, ((∫ y, f (x * y) ∂jt.posPart) - ∫ y, f (x * y) ∂jt.negPart) ∂ρ =
        (∫ x, (∫ y, f (x * y) ∂jt.posPart) ∂ρ) - ∫ x, (∫ y, f (x * y) ∂jt.negPart) ∂ρ :=
    fun ρ _ => integral_sub ((hbm_y jt.posPart).integrable ρ) ((hbm_y jt.negPart).integrable ρ)
  rw [hsub js.posPart, hsub js.negPart]
  ring

lemma cintegral_conv {f : SL2R → ℂ} (hf : IsBoundedMeas f) (μ ν : ComplexMeasure SL2R) :
    complexMeasureIntegral f (complexMeasureConv μ ν) =
      complexMeasureIntegral (fun x => complexMeasureIntegral (fun y => f (x * y)) ν) μ := by
  rcases hf with ⟨hsm, C, hC⟩
  have hf : IsBoundedMeas f := ⟨hsm, C, hC⟩
  have hF_sm : StronglyMeasurable (Function.uncurry fun x y : SL2R => f (x * y)) :=
    hsm.comp_measurable continuous_mul.measurable
  have hF_bd : ∃ C : ℝ, ∀ x y : SL2R, ‖f (x * y)‖ ≤ C := ⟨C, fun x y => hC (x * y)⟩
  have hre : IsBoundedMeas (fun x => signedMeasureIntegral (fun y => f (x * y)) ν.re) :=
    isBoundedMeas_sintegral_left hF_sm hF_bd ν.re
  have him : IsBoundedMeas (fun x => signedMeasureIntegral (fun y => f (x * y)) ν.im) :=
    isBoundedMeas_sintegral_left hF_sm hF_bd ν.im
  have hsm_I : ∀ s : SignedMeasure SL2R,
      signedMeasureIntegral
        (fun x => Complex.I * signedMeasureIntegral (fun y => f (x * y)) ν.im) s =
      Complex.I * signedMeasureIntegral
        (fun x => signedMeasureIntegral (fun y => f (x * y)) ν.im) s := fun s => by
    simp only [signedMeasureIntegral, integral_const_mul]; ring
  have hadd_s : ∀ s : SignedMeasure SL2R,
      signedMeasureIntegral (fun x => complexMeasureIntegral (fun y => f (x * y)) ν) s =
      signedMeasureIntegral (fun x => signedMeasureIntegral (fun y => f (x * y)) ν.re) s +
        Complex.I * signedMeasureIntegral
          (fun x => signedMeasureIntegral (fun y => f (x * y)) ν.im) s := fun s => by
    let j := s.toJordanDecomposition
    have hIbm : IsBoundedMeas
        (fun x => Complex.I * signedMeasureIntegral (fun y => f (x * y)) ν.im) := by
      obtain ⟨h1, M, hM⟩ := him
      exact ⟨h1.const_mul Complex.I, M, fun x => by simpa using hM x⟩
    have hpos : ∫ g, complexMeasureIntegral (fun y => f (g * y)) ν ∂j.posPart =
        (∫ g, signedMeasureIntegral (fun y => f (g * y)) ν.re ∂j.posPart) +
          Complex.I * ∫ g, signedMeasureIntegral (fun y => f (g * y)) ν.im ∂j.posPart := by
      simp_rw [cintegral_eq]
      rw [integral_add (hre.integrable j.posPart) (hIbm.integrable j.posPart), integral_const_mul]
    have hneg : ∫ g, complexMeasureIntegral (fun y => f (g * y)) ν ∂j.negPart =
        (∫ g, signedMeasureIntegral (fun y => f (g * y)) ν.re ∂j.negPart) +
          Complex.I * ∫ g, signedMeasureIntegral (fun y => f (g * y)) ν.im ∂j.negPart := by
      simp_rw [cintegral_eq]
      rw [integral_add (hre.integrable j.negPart) (hIbm.integrable j.negPart), integral_const_mul]
    change (∫ g, complexMeasureIntegral (fun y => f (g * y)) ν ∂j.posPart) -
        (∫ g, complexMeasureIntegral (fun y => f (g * y)) ν ∂j.negPart) = _
    rw [hpos, hneg]
    simp only [signedMeasureIntegral, j]
    ring
  have hcre : (complexMeasureConv μ ν).re =
      signedMeasureConv μ.re ν.re - signedMeasureConv μ.im ν.im :=
    SignedMeasure.re_toComplexMeasure _ _
  have hcim : (complexMeasureConv μ ν).im =
      signedMeasureConv μ.re ν.im + signedMeasureConv μ.im ν.re :=
    SignedMeasure.im_toComplexMeasure _ _
  rw [cintegral_eq, hcre, hcim, signedMeasureIntegral_sub hf, signedMeasureIntegral_add hf]
  simp only [signedMeasureIntegral_conv hf]
  rw [cintegral_eq, hadd_s μ.re, hadd_s μ.im]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    signedMeasureIntegral (fun x => signedMeasureIntegral (fun y => f (x * y)) ν.im) μ.im *
      (-hI2)

/-! ### Left-regular representation properties and closure of `A` -/

lemma isBoundedMeas_matrixCoeff (μG : Measure SL2R) [Measure.IsHaarMeasure μG]
    (ψ φ : L2SL2R μG) :
    IsBoundedMeas (fun g : SL2R => @inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG g φ)) := by
  have hsm_ψ : StronglyMeasurable (ψ : SL2R → ℂ) := Lp.stronglyMeasurable ψ
  have hsm_φ : StronglyMeasurable (φ : SL2R → ℂ) := Lp.stronglyMeasurable φ
  have hact : Measurable (fun p : SL2R × SL2R => p.1⁻¹ * p.2) :=
    (continuous_fst.inv.mul continuous_snd).measurable
  have hjoint : StronglyMeasurable
      (fun p : SL2R × SL2R => @inner ℂ ℂ _ (ψ p.2) (φ (p.1⁻¹ * p.2))) := by
    have : (fun p : SL2R × SL2R => @inner ℂ ℂ _ (ψ p.2) (φ (p.1⁻¹ * p.2))) =
        fun p => φ (p.1⁻¹ * p.2) * starRingEnd ℂ (ψ p.2) := by
      ext p; simp [RCLike.inner_apply]
    rw [this]
    exact (hsm_φ.comp_measurable hact).mul
      (Complex.continuous_conj.comp_stronglyMeasurable (hsm_ψ.comp_measurable measurable_snd))
  have heq : (fun g : SL2R => @inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG g φ)) =
      fun g : SL2R => ∫ x, @inner ℂ ℂ _ (ψ x) (φ (g⁻¹ * x)) ∂μG := by
    ext g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving φ
      (measurePreserving_mul_left μG g⁻¹)] with x hx
    change @inner ℂ ℂ _ (ψ x) ((Lp.compMeasurePreserving _ _ φ) x) = _
    rw [hx]; rfl
  refine ⟨heq ▸ hjoint.integral_prod_right, ‖ψ‖ * ‖φ‖, fun g => ?_⟩
  calc ‖@inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG g φ)‖
      ≤ ‖ψ‖ * ‖leftRegularOp μG g φ‖ := norm_inner_le_norm _ _
    _ = ‖ψ‖ * ‖φ‖ := by
        rw [leftRegularOp, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]

lemma leftRegularOp_mul (μG : Measure SL2R) [Measure.IsHaarMeasure μG]
    (x y : SL2R) (φ : L2SL2R μG) :
    leftRegularOp μG (x * y) φ = leftRegularOp μG x (leftRegularOp μG y φ) := by
  rw [Lp.ext_iff]
  have h1 := Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_left μG (x * y)⁻¹)
  have h2 := Lp.coeFn_compMeasurePreserving (leftRegularOp μG y φ)
    (measurePreserving_mul_left μG x⁻¹)
  have h3 := (measurePreserving_mul_left μG x⁻¹).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_left μG y⁻¹))
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  change (Lp.compMeasurePreserving _ _ φ) z =
    (Lp.compMeasurePreserving _ _ (leftRegularOp μG y φ)) z
  rw [hz1, hz2]
  have hz3' : (leftRegularOp μG y φ) (x⁻¹ * z) = φ (y⁻¹ * (x⁻¹ * z)) := hz3
  dsimp only [Function.comp_apply]
  rw [hz3', _root_.mul_inv_rev, mul_assoc]

lemma leftRegularOp_adj (μG : Measure SL2R) [Measure.IsHaarMeasure μG]
    (x : SL2R) (ψ ξ : L2SL2R μG) :
    @inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG x ξ) =
      @inner ℂ (L2SL2R μG) _ (leftRegularOp μG x⁻¹ ψ) ξ := by
  have hmp := measurePreserving_mul_left μG x
  rw [L2.inner_def, L2.inner_def]
  have hL : ∫ z, @inner ℂ ℂ _ (ψ z) ((leftRegularOp μG x ξ) z) ∂μG =
      ∫ z, @inner ℂ ℂ _ (ψ z) (ξ (x⁻¹ * z)) ∂μG := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving ξ (measurePreserving_mul_left μG x⁻¹)]
      with z hz
    change @inner ℂ ℂ _ (ψ z) ((Lp.compMeasurePreserving _ _ ξ) z) = _
    rw [hz]; rfl
  have hR : ∫ z, @inner ℂ ℂ _ ((leftRegularOp μG x⁻¹ ψ) z) (ξ z) ∂μG =
      ∫ z, @inner ℂ ℂ _ (ψ (x * z)) (ξ z) ∂μG := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving ψ (measurePreserving_mul_left μG x⁻¹⁻¹)]
      with z hz
    change @inner ℂ ℂ _ ((Lp.compMeasurePreserving _ _ ψ) z) (ξ z) = _
    rw [hz]; simp
  have hme : MeasurableEmbedding (fun z : SL2R => x * z) :=
    (Homeomorph.mulLeft x).isClosedEmbedding.measurableEmbedding
  rw [hL, hR, ← hmp.integral_comp hme (fun z : SL2R => @inner ℂ ℂ _ (ψ z) (ξ (x⁻¹ * z)))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [inv_mul_cancel_left]

lemma regularImage_add {μG mK : Measure SL2R} [Measure.IsHaarMeasure μG] [IsProbabilityMeasure mK]
    {T₁ T₂ : L2SL2R μG →L[ℂ] L2SL2R μG}
    (h₁ : T₁ ∈ regularImage μG mK) (h₂ : T₂ ∈ regularImage μG mK) :
    T₁ + T₂ ∈ regularImage μG mK := by
  rcases h₁ with ⟨μ₁, hμ₁, hT₁⟩
  rcases h₂ with ⟨μ₂, hμ₂, hT₂⟩
  refine ⟨μ₁ + μ₂, .add hμ₁ hμ₂, fun ψ φ => ?_⟩
  rw [ContinuousLinearMap.add_apply, inner_add_right, hT₁ ψ φ, hT₂ ψ φ,
    ← cintegral_add (isBoundedMeas_matrixCoeff μG ψ φ)]

lemma regularImage_smul {μG mK : Measure SL2R} [Measure.IsHaarMeasure μG] [IsProbabilityMeasure mK]
    (c : ℂ) {T : L2SL2R μG →L[ℂ] L2SL2R μG} (h : T ∈ regularImage μG mK) :
    c • T ∈ regularImage μG mK := by
  rcases h with ⟨μ, hμ, hT⟩
  refine ⟨c • μ, .smul c hμ, fun ψ φ => ?_⟩
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, hT ψ φ,
    ← cintegral_smul (isBoundedMeas_matrixCoeff μG ψ φ)]

lemma regularImage_mul {μG mK : Measure SL2R} [Measure.IsHaarMeasure μG] [IsProbabilityMeasure mK]
    {T₁ T₂ : L2SL2R μG →L[ℂ] L2SL2R μG}
    (h₁ : T₁ ∈ regularImage μG mK) (h₂ : T₂ ∈ regularImage μG mK) :
    T₁ * T₂ ∈ regularImage μG mK := by
  rcases h₁ with ⟨μ₁, hμ₁, hT₁⟩
  rcases h₂ with ⟨μ₂, hμ₂, hT₂⟩
  refine ⟨complexMeasureConv μ₁ μ₂, .conv hμ₁ hμ₂, fun ψ φ => ?_⟩
  rw [ContinuousLinearMap.mul_apply, hT₁ ψ (T₂ φ),
    cintegral_conv (isBoundedMeas_matrixCoeff μG ψ φ)]
  congr 1; ext x
  rw [leftRegularOp_adj μG x ψ (T₂ φ), hT₂ (leftRegularOp μG x⁻¹ ψ) φ]
  congr 1; ext y
  rw [← leftRegularOp_adj μG x ψ (leftRegularOp μG y φ), ← leftRegularOp_mul μG x y φ]

lemma closure_regularImage_add {μG mK : Measure SL2R} [Measure.IsHaarMeasure μG]
    [IsProbabilityMeasure mK] {a b : L2SL2R μG →L[ℂ] L2SL2R μG}
    (ha : a ∈ closure (regularImage μG mK)) (hb : b ∈ closure (regularImage μG mK)) :
    a + b ∈ closure (regularImage μG mK) := by
  obtain ⟨u, hu, hua⟩ := mem_closure_iff_seq_limit.mp ha
  obtain ⟨v, hv, hvb⟩ := mem_closure_iff_seq_limit.mp hb
  exact mem_closure_iff_seq_limit.mpr
    ⟨fun n => u n + v n, fun n => regularImage_add (hu n) (hv n), hua.add hvb⟩

lemma closure_regularImage_smul {μG mK : Measure SL2R} [Measure.IsHaarMeasure μG]
    [IsProbabilityMeasure mK] (c : ℂ) {a : L2SL2R μG →L[ℂ] L2SL2R μG}
    (ha : a ∈ closure (regularImage μG mK)) :
    c • a ∈ closure (regularImage μG mK) := by
  obtain ⟨u, hu, hua⟩ := mem_closure_iff_seq_limit.mp ha
  exact mem_closure_iff_seq_limit.mpr
    ⟨fun n => c • u n, fun n => regularImage_smul c (hu n), hua.const_smul c⟩

lemma closure_regularImage_mul {μG mK : Measure SL2R} [Measure.IsHaarMeasure μG]
    [IsProbabilityMeasure mK] {a b : L2SL2R μG →L[ℂ] L2SL2R μG}
    (ha : a ∈ closure (regularImage μG mK)) (hb : b ∈ closure (regularImage μG mK)) :
    a * b ∈ closure (regularImage μG mK) := by
  obtain ⟨u, hu, hua⟩ := mem_closure_iff_seq_limit.mp ha
  obtain ⟨v, hv, hvb⟩ := mem_closure_iff_seq_limit.mp hb
  exact mem_closure_iff_seq_limit.mpr
    ⟨fun n => u n * v n, fun n => regularImage_mul (hu n) (hv n), hua.mul hvb⟩

/-! ### Section 3: Rotation parameterization of `SO(2)` and uniqueness of normalized Haar measure -/

noncomputable def rot (θ : ℝ) : SL2R :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    simp [Matrix.det_fin_two]
    linear_combination Real.cos_sq_add_sin_sq θ⟩

lemma rot_mem_SO2 (θ : ℝ) : rot θ ∈ SO2 := by
  change (rot θ).1.transpose * (rot θ).1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq,
      Real.sin_sq_add_cos_sq] <;> ring

lemma rot_add (α β : ℝ) : rot (α + β) = rot α * rot β := by
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rot_neg (θ : ℝ) : rot (-θ) = (rot θ)⁻¹ := by
  apply mul_left_cancel (a := rot θ)
  rw [← rot_add, add_neg_cancel, mul_inv_cancel]
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_periodic : Function.Periodic rot (2 * Real.pi) := fun θ => by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma continuous_rot : Continuous rot := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp [rot] <;> continuity

lemma exists_rot_of_mem_SO2 {k : SL2R} (hk : k ∈ SO2) : ∃ θ : ℝ, rot θ = k := by
  have ht : k.1.transpose * k.1 = 1 := hk
  have hd : k.1.det = 1 := k.2
  have h00 : k.1 0 0 * k.1 0 0 + k.1 1 0 * k.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun ht 0) 0
  have h01 : k.1 0 0 * k.1 0 1 + k.1 1 0 * k.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun ht 0) 1
  have hdet : k.1 0 0 * k.1 1 1 - k.1 0 1 * k.1 1 0 = 1 := by
    rwa [Matrix.det_fin_two] at hd
  have h11 : k.1 1 1 = k.1 0 0 := by
    linear_combination k.1 1 1 * (-h00) + k.1 0 0 * hdet + k.1 1 0 * h01
  have h10 : k.1 0 1 = -k.1 1 0 := by
    linear_combination k.1 0 1 * (-h00) - k.1 1 0 * hdet + k.1 0 0 * h01
  let z : ℂ := ⟨k.1 0 0, k.1 1 0⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, h00, Real.sqrt_one]
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨z.arg, ?_⟩
  have hc : Real.cos z.arg = k.1 0 0 := by rw [Complex.cos_arg hz0, hnorm, div_one]
  have hs : Real.sin z.arg = k.1 1 0 := by rw [Complex.sin_arg, hnorm, div_one]
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, hc, hs, h10, h11]

lemma SO2_mul_comm {k₁ k₂ : SL2R} (h₁ : k₁ ∈ SO2) (h₂ : k₂ ∈ SO2) : k₁ * k₂ = k₂ * k₁ := by
  obtain ⟨α, rfl⟩ := exists_rot_of_mem_SO2 h₁
  obtain ⟨β, rfl⟩ := exists_rot_of_mem_SO2 h₂
  rw [← rot_add, ← rot_add, add_comm]

/-- Canonical normalized interval measure `(2π)⁻¹ · Leb|_{(0, 2π]}` on `ℝ`. -/
noncomputable def angleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))

instance instIsProbAngle : IsProbabilityMeasure angleMeasure := by
  refine ⟨?_⟩
  simp only [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

/-- Explicit normalized Haar measure on `SO(2)`. -/
noncomputable def rotHaar : Measure SL2R := Measure.map rot angleMeasure

instance instIsProbRotHaar : IsProbabilityMeasure rotHaar :=
  Measure.isProbabilityMeasure_map continuous_rot.aemeasurable

lemma rotHaar_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SL2R → E} (hf : StronglyMeasurable f) :
    ∫ k, f k ∂rotHaar = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (rot θ) := by
  rw [rotHaar, integral_map continuous_rot.aemeasurable hf.aestronglyMeasurable,
    angleMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

lemma rotHaar_left_inv {k : SL2R} (hk : k ∈ SO2) :
    Measure.map (fun g : SL2R => k * g) rotHaar = rotHaar := by
  obtain ⟨α, rfl⟩ := exists_rot_of_mem_SO2 hk
  ext E hE
  have hreal : (Measure.map (fun g : SL2R => rot α * g) rotHaar).real E = rotHaar.real E := by
    let f : SL2R → ℝ := E.indicator (fun _ => (1 : ℝ))
    have hf : StronglyMeasurable f := stronglyMeasurable_const.indicator hE
    have hmapL : (Measure.map (fun g : SL2R => rot α * g) rotHaar).real E =
        ∫ g, f (rot α * g) ∂rotHaar := by
      rw [← integral_indicator_one hE]
      exact integral_map (φ := fun g : SL2R => rot α * g) (continuous_mul_left _).aemeasurable
        hf.aestronglyMeasurable
    have hmapR : rotHaar.real E = ∫ g, f g ∂rotHaar := (integral_indicator_one hE).symm
    rw [hmapL, hmapR, rotHaar_integral (f := fun g => f (rot α * g))
        (hf.comp_measurable (continuous_mul_left _).measurable),
      rotHaar_integral hf]
    simp only [smul_eq_mul, ← rot_add, add_comm α]
    have hper : Function.Periodic (fun θ : ℝ => f (rot θ)) (2 * Real.pi) :=
      fun θ => congrArg f (rot_periodic θ)
    congr 1
    rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ => f (rot θ)) α, zero_add,
      add_comm (2 * Real.pi) α]
    simpa only [zero_add] using hper.intervalIntegral_add_eq α 0
  haveI : IsProbabilityMeasure (Measure.map (fun g : SL2R => rot α * g) rotHaar) :=
    Measure.isProbabilityMeasure_map (continuous_mul_left _).aemeasurable
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ E),
    ← ENNReal.ofReal_toReal (measure_ne_top rotHaar E)]
  simpa only [measureReal_def] using congrArg ENNReal.ofReal hreal

lemma rotHaar_inv : Measure.map (fun g : SL2R => g⁻¹) rotHaar = rotHaar := by
  ext E hE
  let f : SL2R → ℝ := E.indicator (fun _ => (1 : ℝ))
  have hf : StronglyMeasurable f := stronglyMeasurable_const.indicator hE
  have hreal : (Measure.map (fun g : SL2R => g⁻¹) rotHaar).real E = rotHaar.real E := by
    rw [← integral_indicator_one hE, ← integral_indicator_one hE]
    change ∫ g, f g ∂Measure.map (fun g : SL2R => g⁻¹) rotHaar = ∫ g, f g ∂rotHaar
    rw [integral_map (φ := fun g : SL2R => g⁻¹) continuous_inv.aemeasurable hf.aestronglyMeasurable,
      rotHaar_integral (f := fun g => f g⁻¹) (hf.comp_measurable continuous_inv.measurable),
      rotHaar_integral hf]
    simp only [smul_eq_mul, ← rot_neg]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (fun θ : ℝ => f (rot θ)) (2 * Real.pi)
      (a := 0) (b := 2 * Real.pi)
    rw [sub_self, sub_zero] at hsub
    refine (intervalIntegral.integral_congr fun θ _ => ?_).trans hsub
    show f (rot (-θ)) = f (rot (2 * Real.pi - θ))
    rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, rot_periodic (-θ)]
  haveI : IsProbabilityMeasure (Measure.map (fun g : SL2R => g⁻¹) rotHaar) :=
    Measure.isProbabilityMeasure_map continuous_inv.aemeasurable
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ E),
    ← ENNReal.ofReal_toReal (measure_ne_top rotHaar E)]
  simpa only [measureReal_def] using congrArg ENNReal.ofReal hreal

lemma isClosed_SO2 : IsClosed (SO2 : Set SL2R) :=
  isClosed_eq (continuous_subtype_val.matrix_transpose.mul continuous_subtype_val) continuous_const

lemma rotHaar_compl_SO2 : rotHaar (SO2 : Set SL2R)ᶜ = 0 := by
  rw [rotHaar, Measure.map_apply continuous_rot.measurable isClosed_SO2.measurableSet.compl]
  have hpre : rot ⁻¹' (SO2 : Set SL2R)ᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun θ hθ => hθ (rot_mem_SO2 θ)
  simp [hpre]

lemma eq_rotHaar_of_isNormalizedSO2Haar {mK : Measure SL2R} (hmK : IsNormalizedSO2Haar mK) :
    mK = rotHaar := by
  obtain ⟨hprob, hsupp, hinv⟩ := hmK
  haveI : IsProbabilityMeasure mK := hprob
  have hmeasK : MeasurableSet (SO2 : Set SL2R) := isClosed_SO2.measurableSet
  have hae_rot : ∀ᵐ k ∂rotHaar, k ∈ SO2 := (ae_iff.mpr rotHaar_compl_SO2)
  have hae_mK : ∀ᵐ g ∂mK, g ∈ SO2 := (ae_iff.mpr hsupp)
  ext E hE
  have hmul_meas : Measurable (fun p : SL2R × SL2R => p.1 * p.2) := continuous_mul.measurable
  have h1 : mK E = ∫⁻ k, mK ((fun g => k * g) ⁻¹' E) ∂rotHaar := by
    have : ∫⁻ k, mK ((fun g => k * g) ⁻¹' E) ∂rotHaar = ∫⁻ _, mK E ∂rotHaar := by
      refine lintegral_congr_ae (hae_rot.mono fun k hk => ?_)
      dsimp only; rw [← Measure.map_apply (f := fun g : SL2R => k * g) (continuous_mul_left k).measurable hE, hinv k hk]
    rw [this, lintegral_const, measure_univ, mul_one]
  have h2 : ∫⁻ k, mK ((fun g => k * g) ⁻¹' E) ∂rotHaar =
      ∫⁻ k, (∫⁻ g, E.indicator 1 (k * g) ∂mK) ∂rotHaar := by
    refine lintegral_congr fun k => ?_
    rw [← lintegral_indicator_one ((continuous_mul_left k).measurable hE)]
    rfl
  have h3 : ∫⁻ k, (∫⁻ g, E.indicator 1 (k * g) ∂mK) ∂rotHaar =
      ∫⁻ g, (∫⁻ k, E.indicator 1 (k * g) ∂rotHaar) ∂mK :=
    lintegral_lintegral_swap ((measurable_const.indicator hE).comp hmul_meas).aemeasurable
  have h4 : ∫⁻ g, (∫⁻ k, E.indicator 1 (k * g) ∂rotHaar) ∂mK = rotHaar E := by
    have : ∫⁻ g, (∫⁻ k, E.indicator 1 (k * g) ∂rotHaar) ∂mK = ∫⁻ _, rotHaar E ∂mK := by
      refine lintegral_congr_ae (hae_mK.mono fun g hg => ?_)
      have hcomm : ∫⁻ k, E.indicator 1 (k * g) ∂rotHaar =
          ∫⁻ k, E.indicator 1 (g * k) ∂rotHaar :=
        lintegral_congr_ae (hae_rot.mono fun k hk => by dsimp only; rw [SO2_mul_comm hk hg])
      dsimp only
      rw [hcomm]
      change ∫⁻ k, ((fun k => g * k) ⁻¹' E).indicator 1 k ∂rotHaar = rotHaar E
      rw [lintegral_indicator_one ((continuous_mul_left g).measurable hE),
        ← Measure.map_apply (f := fun k : SL2R => g * k) (continuous_mul_left g).measurable hE,
        rotHaar_left_inv hg]
    rw [this, lintegral_const, measure_univ, mul_one]
  exact h1.trans (h2.trans (h3.trans h4))

/-! ### Section 4: Harish-Chandra spherical function `φ_0` and Herz–Schur norm bound -/

/-- Euclidean norm on `ℝ²` (`Fin 2 → ℝ`). -/
noncomputable def eNorm (v : Fin 2 → ℝ) : ℝ := Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)

lemma eNorm_nonneg (v : Fin 2 → ℝ) : 0 ≤ eNorm v := Real.sqrt_nonneg _

lemma eNorm_smul_pos {c : ℝ} (hc : 0 < c) (v : Fin 2 → ℝ) :
    eNorm (c • v) = c * eNorm v := by
  unfold eNorm
  have : (c * v 0) ^ 2 + (c * v 1) ^ 2 = c ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
  simp only [Pi.smul_apply, smul_eq_mul, this, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le]

lemma eNorm_pos_of_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < eNorm v := by
  apply Real.sqrt_pos.mpr
  by_contra h
  push_neg at h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact hv (funext fun i => by fin_cases i <;> assumption)

lemma eNorm_mulVec_pos (g : SL2R) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < eNorm (g.1.mulVec v) := by
  refine eNorm_pos_of_ne_zero fun h => hv ?_
  have : (g⁻¹.1 * g.1).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have hinv : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rwa [hinv, Matrix.one_mulVec] at this

lemma eNorm_mulVec_SO2 {k : SL2R} (hk : k ∈ SO2) (v : Fin 2 → ℝ) :
    eNorm (k.1.mulVec v) = eNorm v := by
  obtain ⟨θ, rfl⟩ := exists_rot_of_mem_SO2 hk
  unfold eNorm
  congr 1
  simp only [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

def e0 : Fin 2 → ℝ := ![1, 0]

lemma e0_ne_zero : e0 ≠ 0 := fun h => one_ne_zero (congrFun h 0)

lemma eNorm_e0 : eNorm e0 = 1 := by simp [eNorm, e0]

lemma col0_eq_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    A i 0 = A.mulVec e0 i := by
  fin_cases i <;> simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma exists_rot_mulVec_of_unit {u : Fin 2 → ℝ} (hu : eNorm u = 1) :
    ∃ k ∈ SO2, k.1.mulVec e0 = u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu
    rwa [eNorm, Real.sq_sqrt (by positivity), one_pow] at this
  let z : ℂ := ⟨u 0, u 1⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    simpa [sq] using congrArg Real.sqrt hsq
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨rot z.arg, rot_mem_SO2 z.arg, ?_⟩
  ext i; rw [← col0_eq_mulVec]
  fin_cases i
  · simp [rot, Complex.cos_arg hz0, hnorm, z]
  · simp [rot, Complex.sin_arg, hnorm, z]

lemma spherical_integrand_eq (s : ℝ) (g k : SL2R) :
    (Real.sqrt (((g⁻¹.1 * k.1) 0 0) ^ 2 + ((g⁻¹.1 * k.1) 1 0) ^ 2)) ^ (-(1 + s)) =
      (eNorm (g⁻¹.1.mulVec (k.1.mulVec e0))) ^ (-(1 + s)) := by
  rw [col0_eq_mulVec (g⁻¹.1 * k.1) 0, col0_eq_mulVec (g⁻¹.1 * k.1) 1, Matrix.mulVec_mulVec]; rfl

lemma continuousOn_spherical_integrand (s : ℝ) :
    ContinuousOn (fun p : SL2R × SL2R =>
      (eNorm (p.1⁻¹.1.mulVec (p.2.1.mulVec e0))) ^ (-(1 + s))) (univ ×ˢ (SO2 : Set SL2R)) := by
  have hvec : Continuous (fun p : SL2R × SL2R => p.1⁻¹.1.mulVec (p.2.1.mulVec e0)) := by
    rw [continuous_pi_iff]; intro i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] <;>
      fun_prop
  have hnorm : Continuous (fun p : SL2R × SL2R => eNorm (p.1⁻¹.1.mulVec (p.2.1.mulVec e0))) := by
    unfold eNorm
    exact Real.continuous_sqrt.comp
      (((continuous_apply 0).comp hvec).pow 2 |>.add (((continuous_apply 1).comp hvec).pow 2))
  refine ContinuousOn.rpow_const hnorm.continuousOn fun p hp => Or.inl ?_
  have hkne : p.2.1.mulVec e0 ≠ 0 := by
    intro h
    have := eNorm_mulVec_SO2 hp.2 e0
    rw [h, eNorm_e0] at this
    simp [eNorm] at this
  exact (eNorm_mulVec_pos p.1⁻¹ hkne).ne'

lemma continuous_spherical_rot (s : ℝ) (g : SL2R) :
    Continuous (fun θ : ℝ => (eNorm (g⁻¹.1.mulVec ((rot θ).1.mulVec e0))) ^ (-(1 + s))) := by
  have hr : Continuous (fun θ : ℝ => (rot θ).1) := continuous_subtype_val.comp continuous_rot
  have hv : Continuous (fun θ : ℝ => g⁻¹.1.mulVec ((rot θ).1.mulVec e0)) := by
    refine continuous_pi fun i => ?_
    have heq : (fun θ : ℝ => (g⁻¹.1.mulVec ((rot θ).1.mulVec e0)) i) =
        fun θ => g⁻¹.1 i 0 * (rot θ).1 0 0 + g⁻¹.1 i 1 * (rot θ).1 1 0 := by
      ext θ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0]
    rw [heq]
    exact (continuous_const.mul (((continuous_apply 0).comp ((continuous_apply 0).comp hr)))).add
      (continuous_const.mul (((continuous_apply 0).comp ((continuous_apply 1).comp hr))))
  have hn : Continuous (fun θ : ℝ => eNorm (g⁻¹.1.mulVec ((rot θ).1.mulVec e0))) :=
    Real.continuous_sqrt.comp
      ((((continuous_apply 0).comp hv).pow 2).add (((continuous_apply 1).comp hv).pow 2))
  refine hn.rpow_const fun θ => Or.inl (eNorm_mulVec_pos g⁻¹ fun h => ?_).ne'
  have := eNorm_mulVec_SO2 (rot_mem_SO2 θ) e0
  rw [h, eNorm_e0] at this; simp [eNorm] at this

lemma spherical_bound_on_SO2 (s : ℝ) (g : SL2R) :
    ∃ M : ℝ, ∀ k ∈ SO2,
      ‖(eNorm (g⁻¹.1.mulVec (k.1.mulVec e0))) ^ (-(1 + s))‖ ≤ M := by
  have hcomp : IsCompact (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩
  let F : ℝ → ℝ := fun θ => ‖(eNorm (g⁻¹.1.mulVec ((rot θ).1.mulVec e0))) ^ (-(1 + s))‖
  obtain ⟨θ₀, _, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_spherical_rot s g).norm.continuousOn
  refine ⟨F θ₀, fun k hk => ?_⟩
  obtain ⟨θ, rfl⟩ := exists_rot_of_mem_SO2 hk
  have hp : 0 < 2 * Real.pi := Real.two_pi_pos
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  let φ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have hφ_mem : φ ∈ Icc 0 (2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hp).mp (Int.floor_le (θ / (2 * Real.pi)))
      linarith
    · have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      linarith
  have hrotφ : rot φ = rot θ := rot_periodic.sub_int_mul_eq m
  change F θ ≤ F θ₀
  rw [show F θ = F φ by dsimp only [F]; rw [hrotφ]]
  exact hmax hφ_mem

lemma integrable_spherical (s : ℝ) (g : SL2R) :
    Integrable (fun k : SL2R => (eNorm (g⁻¹.1.mulVec (k.1.mulVec e0))) ^ (-(1 + s))) rotHaar := by
  obtain ⟨M, hM⟩ := spherical_bound_on_SO2 s g
  have hmeas : Measurable (fun k : SL2R =>
      (eNorm (g⁻¹.1.mulVec (k.1.mulVec e0))) ^ (-(1 + s))) := by
    have hv : Continuous (fun k : SL2R => g⁻¹.1.mulVec (k.1.mulVec e0)) := by
      rw [continuous_pi_iff]; intro i
      fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] <;> fun_prop
    have hn : Continuous (fun k : SL2R => eNorm (g⁻¹.1.mulVec (k.1.mulVec e0))) :=
      Real.continuous_sqrt.comp
        (((continuous_apply 0).comp hv).pow 2 |>.add (((continuous_apply 1).comp hv).pow 2))
    exact hn.measurable.pow_const (-(1 + s))
  exact Integrable.of_bound hmeas.aestronglyMeasurable M
    ((ae_iff.mpr rotHaar_compl_SO2).mono hM)

/-- Shorthand for `φ_0(g) = sphericalFunction rotHaar 0 g`. -/
noncomputable def phi0 (g : SL2R) : ℝ := sphericalFunction rotHaar 0 g

lemma sphericalFunction_eq_interval (s : ℝ) (g : SL2R) :
    sphericalFunction rotHaar s g =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (eNorm (g⁻¹.1.mulVec ((rot θ).1.mulVec e0))) ^ (-(1 + s)) := by
  unfold sphericalFunction
  simp_rw [spherical_integrand_eq]
  have hmeas : StronglyMeasurable (fun k : SL2R =>
      (eNorm (g⁻¹.1.mulVec (k.1.mulVec e0))) ^ (-(1 + s))) :=
    (integrable_spherical s g).1.stronglyMeasurable_mk |> fun _ => by
      have hv : Continuous (fun k : SL2R => g⁻¹.1.mulVec (k.1.mulVec e0)) := by
        rw [continuous_pi_iff]; intro i
        fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] <;> fun_prop
      exact (Real.continuous_sqrt.comp
        (((continuous_apply 0).comp hv).pow 2 |>.add
          (((continuous_apply 1).comp hv).pow 2))).measurable.pow_const _
        |>.stronglyMeasurable
  rw [rotHaar_integral hmeas, smul_eq_mul]

lemma phi0_pos (g : SL2R) : 0 < phi0 g := by
  rw [phi0, sphericalFunction_eq_interval]
  refine mul_pos (inv_pos.mpr Real.two_pi_pos) ?_
  refine intervalIntegral.integral_pos Real.two_pi_pos (continuous_spherical_rot 0 g).continuousOn
    (fun θ _ => Real.rpow_nonneg (eNorm_nonneg _) _) ?_
  refine ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, Real.rpow_pos_of_pos ?_ _⟩
  refine eNorm_mulVec_pos g⁻¹ fun h => ?_
  have := eNorm_mulVec_SO2 (rot_mem_SO2 0) e0
  rw [h, eNorm_e0] at this; simp [eNorm] at this

lemma sphericalFunction_biInvariant (s : ℝ) {k₁ k₂ : SL2R} (h₁ : k₁ ∈ SO2) (h₂ : k₂ ∈ SO2)
    (g : SL2R) :
    sphericalFunction rotHaar s (k₁ * g * k₂) = sphericalFunction rotHaar s g := by
  unfold sphericalFunction
  simp_rw [spherical_integrand_eq]
  have hstep : ∀ k : SL2R,
      eNorm ((k₁ * g * k₂)⁻¹.1.mulVec (k.1.mulVec e0)) =
        eNorm (g⁻¹.1.mulVec ((k₁⁻¹ * k).1.mulVec e0)) := fun k => by
    have hinv : (k₁ * g * k₂)⁻¹.1 = k₂⁻¹.1 * (g⁻¹.1 * k₁⁻¹.1) := by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev]
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [hinv, ← Matrix.mulVec_mulVec, eNorm_mulVec_SO2 (SO2.inv_mem h₂),
      Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  simp_rw [hstep]
  have hmap := rotHaar_left_inv (SO2.inv_mem h₁)
  have hmeas : StronglyMeasurable (fun k : SL2R =>
      (eNorm (g⁻¹.1.mulVec (k.1.mulVec e0))) ^ (-(1 + s))) := by
    have hv : Continuous (fun k : SL2R => g⁻¹.1.mulVec (k.1.mulVec e0)) := by
      rw [continuous_pi_iff]; intro i
      fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] <;> fun_prop
    exact (Real.continuous_sqrt.comp
      (((continuous_apply 0).comp hv).pow 2 |>.add
        (((continuous_apply 1).comp hv).pow 2))).measurable.pow_const _ |>.stronglyMeasurable
  rw [← integral_map (φ := fun k : SL2R => k₁⁻¹ * k) (continuous_mul_left _).aemeasurable
    hmeas.aestronglyMeasurable, hmap]

lemma phi0_measurable : Measurable phi0 := by
  have hF : Measurable (fun p : SL2R × SL2R =>
      (eNorm (p.1⁻¹.1.mulVec (p.2.1.mulVec e0))) ^ (-(1 + (0 : ℝ)))) := by
    have hv : Continuous (fun p : SL2R × SL2R => p.1⁻¹.1.mulVec (p.2.1.mulVec e0)) := by
      rw [continuous_pi_iff]; intro i
      fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] <;> fun_prop
    exact (Real.continuous_sqrt.comp
      (((continuous_apply 0).comp hv).pow 2 |>.add
        (((continuous_apply 1).comp hv).pow 2))).measurable.pow_const _
  have heq : phi0 = fun g =>
      ∫ k, (eNorm (g⁻¹.1.mulVec (k.1.mulVec e0))) ^ (-(1 + (0 : ℝ))) ∂rotHaar := by
    ext g; unfold phi0 sphericalFunction; simp_rw [spherical_integrand_eq]
  rw [heq]
  exact hF.stronglyMeasurable.integral_prod_right.measurable

/-- Harish-Chandra product formula `∫_K φ_0(x k y) dm_K(k) = φ_0(x) φ_0(y)`. -/
lemma phi0_product_formula (x y : SL2R) :
    ∫ k, phi0 (x * k * y) ∂rotHaar = phi0 x * phi0 y := by
  let G : SL2R → SL2R → ℝ := fun k u =>
    (eNorm ((x * k * y)⁻¹.1.mulVec (u.1.mulVec e0))) ^ (-(1 : ℝ))
  have hG_eq : ∀ k, phi0 (x * k * y) = ∫ u, G k u ∂rotHaar := fun k => by
    unfold phi0 sphericalFunction; simp_rw [spherical_integrand_eq, G]; norm_num
  simp_rw [hG_eq]
  have hG_meas : Measurable (Function.uncurry G) := by
    have hv : Continuous (fun p : SL2R × SL2R =>
        (x * p.1 * y)⁻¹.1.mulVec (p.2.1.mulVec e0)) := by
      rw [continuous_pi_iff]; intro i
      fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] <;> fun_prop
    exact (Real.continuous_sqrt.comp
      (((continuous_apply 0).comp hv).pow 2 |>.add
        (((continuous_apply 1).comp hv).pow 2))).measurable.pow_const _
  -- Uniform bound on `SO2 × SO2` by compactness of `Icc 0 (2π) × Icc 0 (2π)`
  have hG_int : Integrable (Function.uncurry G) (rotHaar.prod rotHaar) := by
    have hcont2 : Continuous (fun p : ℝ × ℝ => G (rot p.1) (rot p.2)) := by
      have h1 : Continuous (fun p : ℝ × ℝ => (x * rot p.1 * y)⁻¹.1) :=
        continuous_subtype_val.comp
          (((continuous_const.mul (continuous_rot.comp continuous_fst)).mul continuous_const).inv)
      have h2 : Continuous (fun p : ℝ × ℝ => (rot p.2).1) :=
        continuous_subtype_val.comp (continuous_rot.comp continuous_snd)
      have hv : Continuous (fun p : ℝ × ℝ =>
          (x * rot p.1 * y)⁻¹.1.mulVec ((rot p.2).1.mulVec e0)) := by
        refine continuous_pi fun i => ?_
        have heq : (fun p : ℝ × ℝ => ((x * rot p.1 * y)⁻¹.1.mulVec ((rot p.2).1.mulVec e0)) i) =
            fun p => (x * rot p.1 * y)⁻¹.1 i 0 * (rot p.2).1 0 0 +
              (x * rot p.1 * y)⁻¹.1 i 1 * (rot p.2).1 1 0 := by
          ext p; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0]
        rw [heq]
        exact ((((continuous_apply 0).comp ((continuous_apply i).comp h1))).mul
            (((continuous_apply 0).comp ((continuous_apply 0).comp h2)))).add
          ((((continuous_apply 1).comp ((continuous_apply i).comp h1))).mul
            (((continuous_apply 0).comp ((continuous_apply 1).comp h2))))
      have hn : Continuous (fun p : ℝ × ℝ =>
          eNorm ((x * rot p.1 * y)⁻¹.1.mulVec ((rot p.2).1.mulVec e0))) :=
        Real.continuous_sqrt.comp
          ((((continuous_apply 0).comp hv).pow 2).add (((continuous_apply 1).comp hv).pow 2))
      refine hn.rpow_const fun p => Or.inl (eNorm_mulVec_pos _ fun h => ?_).ne'
      have := eNorm_mulVec_SO2 (rot_mem_SO2 p.2) e0
      rw [h, eNorm_e0] at this; simp [eNorm] at this
    let Q : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)
    obtain ⟨p₀, _, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(0, 0), left_mem_Icc.mpr Real.two_pi_pos.le, left_mem_Icc.mpr Real.two_pi_pos.le⟩
      hcont2.norm.continuousOn
    have hae : ∀ᵐ p ∂rotHaar.prod rotHaar, p.1 ∈ SO2 ∧ p.2 ∈ SO2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr rotHaar_compl_SO2)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr rotHaar_compl_SO2))
    refine Integrable.of_bound hG_meas.aestronglyMeasurable ‖G (rot p₀.1) (rot p₀.2)‖
      (hae.mono fun ⟨k, u⟩ ⟨hk, hu⟩ => ?_)
    obtain ⟨θ₁, rfl⟩ := exists_rot_of_mem_SO2 hk
    obtain ⟨θ₂, rfl⟩ := exists_rot_of_mem_SO2 hu
    have hp : 0 < 2 * Real.pi := Real.two_pi_pos
    let red : ℝ → ℝ := fun θ => θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
    have hred_mem : ∀ θ, red θ ∈ Icc 0 (2 * Real.pi) := fun θ =>
      ⟨by linarith [(le_div_iff₀ hp).mp (Int.floor_le (θ / (2 * Real.pi)))],
       by linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]⟩
    have hrot_eq : ∀ θ, rot (red θ) = rot θ := fun θ =>
      rot_periodic.sub_int_mul_eq ⌊θ / (2 * Real.pi)⌋
    have hmem : (red θ₁, red θ₂) ∈ Q := ⟨hred_mem θ₁, hred_mem θ₂⟩
    have hle := hmax hmem
    change ‖G (rot (red θ₁)) (rot (red θ₂))‖ ≤ _ at hle
    rwa [hrot_eq θ₁, hrot_eq θ₂] at hle
  rw [integral_integral_swap hG_int]
  have hinner : ∀ u ∈ SO2, ∫ k, G k u ∂rotHaar =
      (eNorm (x⁻¹.1.mulVec (u.1.mulVec e0))) ^ (-(1 : ℝ)) * phi0 y := by
    intro u hu
    have hune : u.1.mulVec e0 ≠ 0 := by
      intro h; have := eNorm_mulVec_SO2 hu e0; rw [h, eNorm_e0] at this; simp [eNorm] at this
    set r := eNorm (x⁻¹.1.mulVec (u.1.mulVec e0))
    have hr : 0 < r := eNorm_mulVec_pos x⁻¹ hune
    let w : Fin 2 → ℝ := r⁻¹ • (x⁻¹.1.mulVec (u.1.mulVec e0))
    have hw_unit : eNorm w = 1 := by
      rw [eNorm_smul_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    obtain ⟨k₀, hk₀, hwk₀⟩ := exists_rot_mulVec_of_unit hw_unit
    have hsplit : ∀ k : SL2R, G k u =
        r ^ (-(1 : ℝ)) * (eNorm (y⁻¹.1.mulVec ((k⁻¹ * k₀).1.mulVec e0))) ^ (-(1 : ℝ)) :=
      fun k => by
        have hv : (x * k * y)⁻¹.1.mulVec (u.1.mulVec e0) =
            r • (y⁻¹.1.mulVec ((k⁻¹ * k₀).1.mulVec e0)) := by
          have hxu : x⁻¹.1.mulVec (u.1.mulVec e0) = r • (k₀.1.mulVec e0) := by
            calc x⁻¹.1.mulVec (u.1.mulVec e0) = r • w := by
                  dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
              _ = r • (k₀.1.mulVec e0) := by rw [hwk₀]
          have hinv : (x * k * y)⁻¹.1 = y⁻¹.1 * (k⁻¹.1 * x⁻¹.1) := by
            rw [_root_.mul_inv_rev, _root_.mul_inv_rev]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
          rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxu,
            Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.SpecialLinearGroup.coe_mul,
            ← Matrix.mulVec_mulVec]
        simp only [G, hv, eNorm_smul_pos hr]
        rw [Real.mul_rpow hr.le (eNorm_nonneg _)]
    simp_rw [hsplit, integral_const_mul]
    congr 1
    -- `k ↦ k⁻¹ * k₀ = (k₀⁻¹ * k)⁻¹` preserves `rotHaar`
    have hmp : Measure.map (fun k : SL2R => k⁻¹ * k₀) rotHaar = rotHaar := by
      have hfn : (fun k : SL2R => k⁻¹ * k₀) = (fun g : SL2R => g⁻¹) ∘ (fun k => k₀⁻¹ * k) := by
        ext k; simp [_root_.mul_inv_rev]
      rw [hfn, ← Measure.map_map continuous_inv.measurable (continuous_mul_left _).measurable,
        rotHaar_left_inv (SO2.inv_mem hk₀), rotHaar_inv]
    have hmeas_y : StronglyMeasurable (fun k : SL2R =>
        (eNorm (y⁻¹.1.mulVec (k.1.mulVec e0))) ^ (-(1 : ℝ))) := by
      have hv : Continuous (fun k : SL2R => y⁻¹.1.mulVec (k.1.mulVec e0)) := by
        rw [continuous_pi_iff]; intro i
        fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] <;> fun_prop
      exact (Real.continuous_sqrt.comp
        (((continuous_apply 0).comp hv).pow 2 |>.add
          (((continuous_apply 1).comp hv).pow 2))).measurable.pow_const _ |>.stronglyMeasurable
    rw [← integral_map (φ := fun k : SL2R => k⁻¹ * k₀)
      (continuous_inv.mul continuous_const).aemeasurable hmeas_y.aestronglyMeasurable, hmp]
    unfold phi0 sphericalFunction; simp_rw [spherical_integrand_eq]; norm_num
  have hcongr : ∫ u, (∫ k, G k u ∂rotHaar) ∂rotHaar =
      ∫ u, (eNorm (x⁻¹.1.mulVec (u.1.mulVec e0))) ^ (-(1 : ℝ)) * phi0 y ∂rotHaar :=
    integral_congr_ae ((ae_iff.mpr rotHaar_compl_SO2).mono hinner)
  rw [hcongr, integral_mul_const]
  congr 1
  unfold phi0 sphericalFunction; simp_rw [spherical_integrand_eq]; norm_num

/-- The hyperbolic test element `g₀ = diag(2, 1/2) ∈ SL₂(ℝ)`. -/
noncomputable def g0 : SL2R :=
  ⟨!![2, 0; 0, (1 : ℝ) / 2], by simp [Matrix.det_fin_two]⟩

lemma g0_inv_eq_conj : g0⁻¹ = rot (Real.pi / 2) * g0 * rot (-(Real.pi / 2)) := by
  apply mul_left_cancel (a := g0)
  rw [mul_inv_cancel]
  apply Subtype.ext; ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;>
    simp [g0, rot, Matrix.mul_apply, Fin.sum_univ_two]

lemma phi0_g0_inv : phi0 g0⁻¹ = phi0 g0 := by
  rw [g0_inv_eq_conj]
  exact sphericalFunction_biInvariant 0 (rot_mem_SO2 _) (rot_mem_SO2 _) g0

/-- Raw probability double-coset measure `ν₀ = rotHaar * δ_{g₀} * rotHaar`. -/
noncomputable def nu0 : Measure SL2R :=
  measureConv (measureConv rotHaar (Measure.dirac g0)) rotHaar

instance instIsProbNu0 : IsProbabilityMeasure nu0 := by
  unfold nu0 measureConv
  haveI : IsProbabilityMeasure (Measure.map (fun p : SL2R × SL2R => p.1 * p.2)
      (rotHaar.prod (Measure.dirac g0))) :=
    Measure.isProbabilityMeasure_map continuous_mul.aemeasurable
  exact Measure.isProbabilityMeasure_map continuous_mul.aemeasurable

lemma lintegral_nu0 (f : SL2R → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂nu0 = ∫⁻ k₁, (∫⁻ k₂, f (k₁ * g0 * k₂) ∂rotHaar) ∂rotHaar := by
  have hm : Measurable (fun p : SL2R × SL2R => p.1 * p.2) := continuous_mul.measurable
  unfold nu0 measureConv
  rw [lintegral_map hf hm, lintegral_prod (f := fun p : SL2R × SL2R => f (p.1 * p.2))
    (hf.comp hm).aemeasurable]
  have houter : Measurable (fun z : SL2R => ∫⁻ k₂, f (z * k₂) ∂rotHaar) :=
    (hf.comp hm).lintegral_prod_right'
  rw [lintegral_map houter hm, lintegral_prod (f := fun p : SL2R × SL2R => ∫⁻ k₂, f (p.1 * p.2 * k₂) ∂rotHaar)
    (houter.comp hm).aemeasurable]
  refine lintegral_congr fun k₁ => ?_
  exact lintegral_dirac' g0 (houter.comp (continuous_mul_left k₁).measurable)

lemma lintegral_phi0_inv_mul (x : SL2R) :
    ∫⁻ y, ENNReal.ofReal (phi0 (y⁻¹ * x)) ∂nu0 = ENNReal.ofReal (phi0 g0 * phi0 x) := by
  have hm : Measurable (fun y : SL2R => ENNReal.ofReal (phi0 (y⁻¹ * x))) :=
    (phi0_measurable.comp (continuous_inv.mul continuous_const).measurable).ennreal_ofReal
  rw [lintegral_nu0 _ hm]
  have hae : ∀ᵐ k₁ ∂rotHaar, k₁ ∈ SO2 := ae_iff.mpr rotHaar_compl_SO2
  have hstep : ∫⁻ k₁, (∫⁻ k₂, ENNReal.ofReal (phi0 ((k₁ * g0 * k₂)⁻¹ * x)) ∂rotHaar) ∂rotHaar =
      ∫⁻ k₁, ENNReal.ofReal (phi0 (g0⁻¹ * k₁⁻¹ * x)) ∂rotHaar := by
    refine lintegral_congr_ae (hae.mono fun k₁ _ => ?_)
    have h2 : ∫⁻ k₂, ENNReal.ofReal (phi0 ((k₁ * g0 * k₂)⁻¹ * x)) ∂rotHaar =
        ∫⁻ _, ENNReal.ofReal (phi0 (g0⁻¹ * k₁⁻¹ * x)) ∂rotHaar := by
      refine lintegral_congr_ae (hae.mono fun k₂ hk₂ => ?_)
      have hinv : (k₁ * g0 * k₂)⁻¹ * x = k₂⁻¹ * (g0⁻¹ * k₁⁻¹ * x) * 1 := by group
      dsimp only; rw [hinv]; unfold phi0; rw [sphericalFunction_biInvariant 0 (SO2.inv_mem hk₂) SO2.one_mem]
    dsimp only; rw [h2, lintegral_const, measure_univ, mul_one]
  rw [hstep]
  have hmap : ∫⁻ k₁, ENNReal.ofReal (phi0 (g0⁻¹ * k₁⁻¹ * x)) ∂rotHaar =
      ∫⁻ k, ENNReal.ofReal (phi0 (g0⁻¹ * k * x)) ∂rotHaar := by
    have hm2 : Measurable (fun k : SL2R => ENNReal.ofReal (phi0 (g0⁻¹ * k * x))) :=
      (phi0_measurable.comp
        ((continuous_const.mul continuous_id).mul continuous_const).measurable).ennreal_ofReal
    rw [← lintegral_map hm2 continuous_inv.measurable, rotHaar_inv]
  rw [hmap]
  have hint : Integrable (fun k : SL2R => phi0 (g0⁻¹ * k * x)) rotHaar := by
    -- Bounded by `∫⁻ < ∞` or directly via product formula positive function
    have hnn : ∀ k, 0 ≤ phi0 (g0⁻¹ * k * x) := fun k => (phi0_pos _).le
    have hmeas : Measurable (fun k : SL2R => phi0 (g0⁻¹ * k * x)) :=
      phi0_measurable.comp ((continuous_const.mul continuous_id).mul continuous_const).measurable
    -- Obtain bound on `SO2` using the same continuous integrand bound
    obtain ⟨M₁, hM₁⟩ := spherical_bound_on_SO2 0 g0⁻¹
    obtain ⟨M₂, hM₂⟩ := spherical_bound_on_SO2 0 x
    refine Integrable.of_bound hmeas.aestronglyMeasurable (M₁ * M₂) (hae.mono fun k hk => ?_)
    rw [Real.norm_of_nonneg (hnn k)]
    unfold phi0 sphericalFunction
    simp_rw [spherical_integrand_eq]
    have hle : ∀ u ∈ SO2,
        (eNorm ((g0⁻¹ * k * x)⁻¹.1.mulVec (u.1.mulVec e0))) ^ (-(1 + (0 : ℝ))) ≤ M₁ * M₂ := by
      intro u hu
      have hune : u.1.mulVec e0 ≠ 0 := by
        intro h; have := eNorm_mulVec_SO2 hu e0; rw [h, eNorm_e0] at this; simp [eNorm] at this
      let v := (g0⁻¹)⁻¹.1.mulVec (u.1.mulVec e0)
      have hr : 0 < eNorm v := eNorm_mulVec_pos (g0⁻¹)⁻¹ hune
      obtain ⟨k₀, hk₀, hwk₀⟩ := exists_rot_mulVec_of_unit (u := (eNorm v)⁻¹ • v)
        (by rw [eNorm_smul_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'])
      have hv_eq : (g0⁻¹ * k * x)⁻¹.1.mulVec (u.1.mulVec e0) =
          (eNorm v) • (x⁻¹.1.mulVec ((k⁻¹ * k₀).1.mulVec e0)) := by
        have h1 : v = (eNorm v) • (k₀.1.mulVec e0) := by
          calc v = eNorm v • ((eNorm v)⁻¹ • v) := by
                rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
            _ = eNorm v • (k₀.1.mulVec e0) := by rw [hwk₀]
        have hinv : (g0⁻¹ * k * x)⁻¹.1 = x⁻¹.1 * (k⁻¹.1 * (g0⁻¹)⁻¹.1) := by
          rw [_root_.mul_inv_rev, _root_.mul_inv_rev]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change x⁻¹.1.mulVec (k⁻¹.1.mulVec v) = _
        calc x⁻¹.1.mulVec (k⁻¹.1.mulVec v)
            = x⁻¹.1.mulVec (k⁻¹.1.mulVec (eNorm v • (k₀.1.mulVec e0))) := congrArg (fun w => x⁻¹.1.mulVec (k⁻¹.1.mulVec w)) h1
          _ = eNorm v • (x⁻¹.1.mulVec ((k⁻¹ * k₀).1.mulVec e0)) := by
              simp only [Matrix.mulVec_smul, Matrix.SpecialLinearGroup.coe_mul,
                Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hv_eq, eNorm_smul_pos hr, Real.mul_rpow hr.le (eNorm_nonneg _)]
      have hb1 : (eNorm v) ^ (-(1 + (0 : ℝ))) ≤ M₁ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, v] using hM₁ u hu)
      have hb2 : (eNorm (x⁻¹.1.mulVec ((k⁻¹ * k₀).1.mulVec e0))) ^ (-(1 + (0 : ℝ))) ≤ M₂ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM₂ (k⁻¹ * k₀) (SO2.mul_mem (SO2.inv_mem hk) hk₀))
      exact mul_le_mul hb1 hb2 (Real.rpow_nonneg (eNorm_nonneg _) _)
        ((Real.rpow_nonneg (eNorm_nonneg _) _).trans hb1)
    calc ∫ u, (eNorm ((g0⁻¹ * k * x)⁻¹.1.mulVec (u.1.mulVec e0))) ^ (-(1 + (0 : ℝ))) ∂rotHaar
        ≤ ∫ _, M₁ * M₂ ∂rotHaar :=
          integral_mono_ae (integrable_spherical 0 _) (integrable_const _) (hae.mono hle)
      _ = M₁ * M₂ := by simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun k => (phi0_pos _).le),
    phi0_product_formula g0⁻¹ x, phi0_g0_inv]

lemma lintegral_phi0_mul (x : SL2R) :
    ∫⁻ y, ENNReal.ofReal (phi0 (y * x)) ∂nu0 = ENNReal.ofReal (phi0 g0 * phi0 x) := by
  have hm : Measurable (fun y : SL2R => ENNReal.ofReal (phi0 (y * x))) :=
    (phi0_measurable.comp (continuous_id.mul continuous_const).measurable).ennreal_ofReal
  rw [lintegral_nu0 _ hm]
  have hae : ∀ᵐ k ∂rotHaar, k ∈ SO2 := ae_iff.mpr rotHaar_compl_SO2
  have hstep : ∫⁻ k₁, (∫⁻ k₂, ENNReal.ofReal (phi0 (k₁ * g0 * k₂ * x)) ∂rotHaar) ∂rotHaar =
      ∫⁻ k₂, ENNReal.ofReal (phi0 (g0 * k₂ * x)) ∂rotHaar := by
    have : ∫⁻ k₁, (∫⁻ k₂, ENNReal.ofReal (phi0 (k₁ * g0 * k₂ * x)) ∂rotHaar) ∂rotHaar =
        ∫⁻ _, (∫⁻ k₂, ENNReal.ofReal (phi0 (g0 * k₂ * x)) ∂rotHaar) ∂rotHaar := by
      refine lintegral_congr_ae (hae.mono fun k₁ hk₁ => lintegral_congr fun k₂ => ?_)
      have hassoc : k₁ * g0 * k₂ * x = k₁ * (g0 * k₂ * x) * 1 := by group
      rw [hassoc]; unfold phi0; rw [sphericalFunction_biInvariant 0 hk₁ SO2.one_mem]
    rw [this, lintegral_const, measure_univ, mul_one]
  rw [hstep]
  -- Reuse the exact same calculation via `g0 = (g0⁻¹)⁻¹` and `phi0_product_formula g0 x`
  have hint : Integrable (fun k : SL2R => phi0 (g0 * k * x)) rotHaar := by
    have hmeas : Measurable (fun k : SL2R => phi0 (g0 * k * x)) :=
      phi0_measurable.comp ((continuous_const.mul continuous_id).mul continuous_const).measurable
    obtain ⟨M₁, hM₁⟩ := spherical_bound_on_SO2 0 g0
    obtain ⟨M₂, hM₂⟩ := spherical_bound_on_SO2 0 x
    refine Integrable.of_bound hmeas.aestronglyMeasurable (M₁ * M₂) (hae.mono fun k hk => ?_)
    rw [Real.norm_of_nonneg (phi0_pos _).le]
    unfold phi0 sphericalFunction; simp_rw [spherical_integrand_eq]
    have hle : ∀ u ∈ SO2,
        (eNorm ((g0 * k * x)⁻¹.1.mulVec (u.1.mulVec e0))) ^ (-(1 + (0 : ℝ))) ≤ M₁ * M₂ := by
      intro u hu
      have hune : u.1.mulVec e0 ≠ 0 := by
        intro h; have := eNorm_mulVec_SO2 hu e0; rw [h, eNorm_e0] at this; simp [eNorm] at this
      let v := g0⁻¹.1.mulVec (u.1.mulVec e0)
      have hr : 0 < eNorm v := eNorm_mulVec_pos g0⁻¹ hune
      obtain ⟨k₀, hk₀, hwk₀⟩ := exists_rot_mulVec_of_unit (u := (eNorm v)⁻¹ • v)
        (by rw [eNorm_smul_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'])
      have hv_eq : (g0 * k * x)⁻¹.1.mulVec (u.1.mulVec e0) =
          (eNorm v) • (x⁻¹.1.mulVec ((k⁻¹ * k₀).1.mulVec e0)) := by
        have h1 : v = (eNorm v) • (k₀.1.mulVec e0) := by
          calc v = eNorm v • ((eNorm v)⁻¹ • v) := by
                rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
            _ = eNorm v • (k₀.1.mulVec e0) := by rw [hwk₀]
        have hinv : (g0 * k * x)⁻¹.1 = x⁻¹.1 * (k⁻¹.1 * g0⁻¹.1) := by
          rw [_root_.mul_inv_rev, _root_.mul_inv_rev]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change x⁻¹.1.mulVec (k⁻¹.1.mulVec v) = _
        calc x⁻¹.1.mulVec (k⁻¹.1.mulVec v)
            = x⁻¹.1.mulVec (k⁻¹.1.mulVec (eNorm v • (k₀.1.mulVec e0))) := congrArg (fun w => x⁻¹.1.mulVec (k⁻¹.1.mulVec w)) h1
          _ = eNorm v • (x⁻¹.1.mulVec ((k⁻¹ * k₀).1.mulVec e0)) := by
              simp only [Matrix.mulVec_smul, Matrix.SpecialLinearGroup.coe_mul,
                Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hv_eq, eNorm_smul_pos hr, Real.mul_rpow hr.le (eNorm_nonneg _)]
      have hb1 : (eNorm v) ^ (-(1 + (0 : ℝ))) ≤ M₁ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, v] using hM₁ u hu)
      have hb2 : (eNorm (x⁻¹.1.mulVec ((k⁻¹ * k₀).1.mulVec e0))) ^ (-(1 + (0 : ℝ))) ≤ M₂ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM₂ (k⁻¹ * k₀) (SO2.mul_mem (SO2.inv_mem hk) hk₀))
      exact mul_le_mul hb1 hb2 (Real.rpow_nonneg (eNorm_nonneg _) _)
        ((Real.rpow_nonneg (eNorm_nonneg _) _).trans hb1)
    calc ∫ u, (eNorm ((g0 * k * x)⁻¹.1.mulVec (u.1.mulVec e0))) ^ (-(1 + (0 : ℝ))) ∂rotHaar
        ≤ ∫ _, M₁ * M₂ ∂rotHaar :=
          integral_mono_ae (integrable_spherical 0 _) (integrable_const _) (hae.mono hle)
      _ = M₁ * M₂ := by simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun k => (phi0_pos _).le),
    phi0_product_formula g0 x]

/-- Herz–Schur matrix coefficient estimate `‖∫ ⟪ψ, π(y) φ⟫ dν₀(y)‖ ≤ φ_0(g₀) ‖ψ‖ ‖φ‖`. -/
lemma herz_schur_bound (μG : Measure SL2R) [Measure.IsHaarMeasure μG] (ψ φ : L2SL2R μG) :
    ‖∫ y, @inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG y φ) ∂nu0‖ ≤
      phi0 g0 * ‖ψ‖ * ‖φ‖ := by
  -- Use `L²` norm identity `∫⁻ x, ofReal (‖f x‖ ^ 2) ∂μG = ofReal (‖f‖ ^ 2)`
  have hL2_sq : ∀ f : L2SL2R μG,
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μG = ENNReal.ofReal (‖f‖ ^ 2) := fun f => by
    have hmem : MemLp f 2 μG := Lp.memLp f
    have hint : Integrable (fun x => ‖f x‖ ^ 2) μG := hmem.integrable_norm_pow (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    have := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μG) f f
    have h1 : (‖f‖ : ℝ) ^ 2 = RCLike.re (@inner ℂ (L2SL2R μG) _ f f) := by
      rw [inner_self_eq_norm_sq (𝕜 := ℂ) f]
    rw [h1, this]
    have hint_c : Integrable (fun x => @inner ℂ ℂ _ (f x) (f x)) μG := L2.integrable_inner f f
    change _ = RCLike.reCLM (∫ a, @inner ℂ ℂ _ (f a) (f a) ∂μG)
    rw [← RCLike.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  have hmeas_ψ : Measurable (fun x : SL2R => ‖(ψ : SL2R → ℂ) x‖) :=
    (Lp.stronglyMeasurable ψ).norm.measurable
  have hmeas_φ : Measurable (fun x : SL2R => ‖(φ : SL2R → ℂ) x‖) :=
    (Lp.stronglyMeasurable φ).norm.measurable
  let A : SL2R × SL2R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖ψ p.2‖ * Real.sqrt (phi0 (p.1⁻¹ * p.2) / phi0 p.2))
  let B : SL2R × SL2R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖φ (p.1⁻¹ * p.2)‖ * Real.sqrt (phi0 p.2 / phi0 (p.1⁻¹ * p.2)))
  have hact_m : Measurable (fun p : SL2R × SL2R => p.1⁻¹ * p.2) :=
    (continuous_fst.inv.mul continuous_snd).measurable
  have hA_m : Measurable A :=
    ((hmeas_ψ.comp measurable_snd).mul
      (((phi0_measurable.comp hact_m).div (phi0_measurable.comp measurable_snd)).sqrt)).ennreal_ofReal
  have hB_m : Measurable B :=
    ((hmeas_φ.comp hact_m).mul
      (((phi0_measurable.comp measurable_snd).div (phi0_measurable.comp hact_m)).sqrt)).ennreal_ofReal
  have hAB : ∀ p : SL2R × SL2R,
      ENNReal.ofReal (‖ψ p.2‖ * ‖φ (p.1⁻¹ * p.2)‖) = A p * B p := fun ⟨y, x⟩ => by
    have hpx : 0 < phi0 x := phi0_pos x
    have hpy : 0 < phi0 (y⁻¹ * x) := phi0_pos (y⁻¹ * x)
    dsimp only [A, B]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : Real.sqrt (phi0 (y⁻¹ * x) / phi0 x) * Real.sqrt (phi0 x / phi0 (y⁻¹ * x)) = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hpx.ne', div_self hpy.ne',
        Real.sqrt_one]
    calc ‖ψ x‖ * ‖φ (y⁻¹ * x)‖
        = ‖ψ x‖ * ‖φ (y⁻¹ * x)‖ *
            (Real.sqrt (phi0 (y⁻¹ * x) / phi0 x) * Real.sqrt (phi0 x / phi0 (y⁻¹ * x))) := by
          rw [hsq, mul_one]
      _ = _ := by ring
  -- Evaluate `∫⁻ A^2` and `∫⁻ B^2`
  have hA2 : ∫⁻ p, A p ^ (2 : ℝ) ∂nu0.prod μG = ENNReal.ofReal (phi0 g0 * ‖ψ‖ ^ 2) := by
    have hpow : ∀ p : SL2R × SL2R, A p ^ (2 : ℝ) =
        ENNReal.ofReal (‖ψ p.2‖ ^ 2 / phi0 p.2) * ENNReal.ofReal (phi0 (p.1⁻¹ * p.2)) :=
      fun ⟨y, x⟩ => by
        have hpx : 0 < phi0 x := phi0_pos x
        have hpy : 0 < phi0 (y⁻¹ * x) := phi0_pos (y⁻¹ * x)
        dsimp only [A]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.rpow_two, mul_pow,
          Real.sq_sqrt (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    simp_rw [hpow]
    rw [lintegral_prod_symm _ ((hA_m.pow_const (2 : ℝ)).aemeasurable |> fun h => by
      simpa only [hpow] using h)]
    have hstep : ∀ x : SL2R,
        ∫⁻ y, ENNReal.ofReal (‖ψ x‖ ^ 2 / phi0 x) * ENNReal.ofReal (phi0 (y⁻¹ * x)) ∂nu0 =
          ENNReal.ofReal (phi0 g0) * ENNReal.ofReal (‖ψ x‖ ^ 2) := fun x => by
      have hpx : 0 < phi0 x := phi0_pos x
      have hmy : Measurable (fun y : SL2R => ENNReal.ofReal (phi0 (y⁻¹ * x))) :=
        (phi0_measurable.comp (continuous_inv.mul continuous_const).measurable).ennreal_ofReal
      rw [lintegral_const_mul _ hmy,
        lintegral_phi0_inv_mul x, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (phi0_pos g0).le]
      congr 1; field_simp
    simp_rw [hstep]
    rw [lintegral_const_mul _ (hmeas_ψ.pow_const 2).ennreal_ofReal, hL2_sq ψ,
      ← ENNReal.ofReal_mul (phi0_pos g0).le]
  have hB2 : ∫⁻ p, B p ^ (2 : ℝ) ∂nu0.prod μG = ENNReal.ofReal (phi0 g0 * ‖φ‖ ^ 2) := by
    have hpow : ∀ p : SL2R × SL2R, B p ^ (2 : ℝ) =
        ENNReal.ofReal (‖φ (p.1⁻¹ * p.2)‖ ^ 2 * (phi0 p.2 / phi0 (p.1⁻¹ * p.2))) :=
      fun ⟨y, x⟩ => by
        dsimp only [B]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.rpow_two, mul_pow,
          Real.sq_sqrt (div_nonneg (phi0_pos x).le (phi0_pos _).le)]
    rw [lintegral_prod _ (hB_m.pow_const (2 : ℝ)).aemeasurable]
    have hshift : ∀ y : SL2R,
        ∫⁻ x, B (y, x) ^ (2 : ℝ) ∂μG =
          ∫⁻ z, ENNReal.ofReal (‖φ z‖ ^ 2 / phi0 z) * ENNReal.ofReal (phi0 (y * z)) ∂μG :=
      fun y => by
        simp_rw [hpow]
        have hmp := measurePreserving_mul_left μG y
        have hg : Measurable (fun x : SL2R =>
            ENNReal.ofReal (‖φ (y⁻¹ * x)‖ ^ 2 * (phi0 x / phi0 (y⁻¹ * x)))) :=
          (((hmeas_φ.comp (continuous_const.mul continuous_id).measurable).pow_const 2).mul
            (phi0_measurable.div
              (phi0_measurable.comp (continuous_const.mul continuous_id).measurable))).ennreal_ofReal
        rw [← hmp.lintegral_comp hg]
        refine lintegral_congr fun z => ?_
        simp only [inv_mul_cancel_left]
        rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (phi0_pos z).le)]
        congr 1; ring
    simp_rw [hshift]
    have hjoint2 : Measurable (fun p : SL2R × SL2R =>
        ENNReal.ofReal (‖φ p.2‖ ^ 2 / phi0 p.2) * ENNReal.ofReal (phi0 (p.1 * p.2))) :=
      (((hmeas_φ.comp measurable_snd).pow_const 2).div
        (phi0_measurable.comp measurable_snd)).ennreal_ofReal.mul
        (phi0_measurable.comp continuous_mul.measurable).ennreal_ofReal
    rw [lintegral_lintegral_swap hjoint2.aemeasurable]
    have hstep : ∀ z : SL2R,
        ∫⁻ y, ENNReal.ofReal (‖φ z‖ ^ 2 / phi0 z) * ENNReal.ofReal (phi0 (y * z)) ∂nu0 =
          ENNReal.ofReal (phi0 g0) * ENNReal.ofReal (‖φ z‖ ^ 2) := fun z => by
      have hpz : 0 < phi0 z := phi0_pos z
      have hmy : Measurable (fun y : SL2R => ENNReal.ofReal (phi0 (y * z))) :=
        (phi0_measurable.comp (continuous_mul_right z).measurable).ennreal_ofReal
      rw [lintegral_const_mul _ hmy,
        lintegral_phi0_mul z, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (phi0_pos g0).le]
      congr 1; field_simp
    simp_rw [hstep]
    rw [lintegral_const_mul _ (hmeas_φ.pow_const 2).ennreal_ofReal, hL2_sq φ,
      ← ENNReal.ofReal_mul (phi0_pos g0).le]
  -- Apply Hölder (`p = q = 2`) on `nu0.prod μG`
  have hholder : ∫⁻ p, ENNReal.ofReal (‖ψ p.2‖ * ‖φ (p.1⁻¹ * p.2)‖) ∂nu0.prod μG ≤
      ENNReal.ofReal (phi0 g0 * ‖ψ‖ * ‖φ‖) := by
    simp_rw [hAB]
    calc ∫⁻ p, A p * B p ∂nu0.prod μG
        ≤ (∫⁻ p, A p ^ (2 : ℝ) ∂nu0.prod μG) ^ (1 / (2 : ℝ)) *
            (∫⁻ p, B p ^ (2 : ℝ) ∂nu0.prod μG) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (nu0.prod μG) .two_two hA_m.aemeasurable
            hB_m.aemeasurable
      _ = ENNReal.ofReal (phi0 g0 * ‖ψ‖ * ‖φ‖) := by
          have hg0 : 0 ≤ phi0 g0 := (phi0_pos g0).le
          rw [hA2, hB2,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hg0 (sq_nonneg _)) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hg0 (sq_nonneg _)) (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            Real.sqrt_mul hg0, Real.sqrt_mul hg0,
            Real.sqrt_sq (norm_nonneg ψ), Real.sqrt_sq (norm_nonneg φ)]
          congr 1
          calc (Real.sqrt (phi0 g0) * ‖ψ‖) * (Real.sqrt (phi0 g0) * ‖φ‖)
              = (Real.sqrt (phi0 g0) * Real.sqrt (phi0 g0)) * ‖ψ‖ * ‖φ‖ := by ring
            _ = phi0 g0 * ‖ψ‖ * ‖φ‖ := by rw [Real.mul_self_sqrt hg0]
  -- Compare `ENNReal.ofReal ‖∫ y, ⟪ψ, π(y) φ⟫ dν₀‖` with the product lintegral
  have hpoint : ∀ y : SL2R,
      ENNReal.ofReal ‖@inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG y φ)‖ ≤
        ∫⁻ x, ENNReal.ofReal (‖ψ x‖ * ‖φ (y⁻¹ * x)‖) ∂μG := fun y => by
    rw [L2.inner_def]
    have hint_i : Integrable (fun x => @inner ℂ ℂ _ (ψ x) ((leftRegularOp μG y φ) x)) μG :=
      L2.integrable_inner ψ (leftRegularOp μG y φ)
    calc ENNReal.ofReal ‖∫ x, @inner ℂ ℂ _ (ψ x) ((leftRegularOp μG y φ) x) ∂μG‖
        ≤ ENNReal.ofReal (∫ x, ‖@inner ℂ ℂ _ (ψ x) ((leftRegularOp μG y φ) x)‖ ∂μG) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = ∫⁻ x, ENNReal.ofReal ‖@inner ℂ ℂ _ (ψ x) ((leftRegularOp μG y φ) x)‖ ∂μG :=
          ofReal_integral_eq_lintegral_ofReal hint_i.norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫⁻ x, ENNReal.ofReal (‖ψ x‖ * ‖φ (y⁻¹ * x)‖) ∂μG := by
          refine lintegral_congr_ae ?_
          filter_upwards [Lp.coeFn_compMeasurePreserving φ
            (measurePreserving_mul_left μG y⁻¹)] with x hx
          change ENNReal.ofReal ‖@inner ℂ ℂ _ (ψ x) ((Lp.compMeasurePreserving _ _ φ) x)‖ = _
          rw [hx]; dsimp only [Function.comp_apply]
          rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
  have hint_mc := (isBoundedMeas_matrixCoeff μG ψ φ).integrable nu0
  have henn : ENNReal.ofReal ‖∫ y, @inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG y φ) ∂nu0‖ ≤
      ENNReal.ofReal (phi0 g0 * ‖ψ‖ * ‖φ‖) := by
    calc ENNReal.ofReal ‖∫ y, @inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG y φ) ∂nu0‖
        ≤ ENNReal.ofReal (∫ y, ‖@inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG y φ)‖ ∂nu0) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = ∫⁻ y, ENNReal.ofReal ‖@inner ℂ (L2SL2R μG) _ ψ (leftRegularOp μG y φ)‖ ∂nu0 :=
          ofReal_integral_eq_lintegral_ofReal hint_mc.norm
            (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ ∫⁻ y, (∫⁻ x, ENNReal.ofReal (‖ψ x‖ * ‖φ (y⁻¹ * x)‖) ∂μG) ∂nu0 :=
          lintegral_mono hpoint
      _ = ∫⁻ p, ENNReal.ofReal (‖ψ p.2‖ * ‖φ (p.1⁻¹ * p.2)‖) ∂nu0.prod μG :=
          (lintegral_prod _
            (((hmeas_ψ.comp measurable_snd).mul (hmeas_φ.comp hact_m)).ennreal_ofReal.aemeasurable)).symm
      _ ≤ ENNReal.ofReal (phi0 g0 * ‖ψ‖ * ‖φ‖) := hholder
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (phi0_pos g0).le (norm_nonneg ψ)) (norm_nonneg φ))).mp henn

/-- Existence of the integrated operator `T₀ = π'(m_K * δ_{g₀} * m_K)` with `‖T₀‖ ≤ φ_0(g₀)`. -/
lemma exists_integratedOp_g0 (μG : Measure SL2R) [Measure.IsHaarMeasure μG] :
    ∃ T₀ : L2SL2R μG →L[ℂ] L2SL2R μG,
      IsIntegratedRegularOp μG (doubleCosetMeasure rotHaar g0) T₀ ∧ ‖T₀‖ ≤ phi0 g0 := by
  let H := L2SL2R μG
  have hconj : ∀ ψ φ : H,
      star (∫ y, @inner ℂ H _ ψ (leftRegularOp μG y φ) ∂nu0) =
        ∫ y, @inner ℂ H _ (leftRegularOp μG y φ) ψ ∂nu0 := fun ψ φ => by
    change (starRingEnd ℂ) _ = _
    rw [← integral_conj]; exact integral_congr_ae (Eventually.of_forall fun y => inner_conj_symm _ _)
  let ell : H → H →L[ℂ] ℂ := fun φ =>
    LinearMap.mkContinuous
      { toFun := fun ψ => star (∫ y, @inner ℂ H _ ψ (leftRegularOp μG y φ) ∂nu0)
        map_add' := fun ψ₁ ψ₂ => by
          simp only [hconj, inner_add_right]
          have hi1 : Integrable (fun y => @inner ℂ H _ (leftRegularOp μG y φ) ψ₁) nu0 :=
            ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp
              ((isBoundedMeas_matrixCoeff μG ψ₁ φ).integrable nu0)).congr
              (Eventually.of_forall fun y => inner_conj_symm _ _)
          have hi2 : Integrable (fun y => @inner ℂ H _ (leftRegularOp μG y φ) ψ₂) nu0 :=
            ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp
              ((isBoundedMeas_matrixCoeff μG ψ₂ φ).integrable nu0)).congr
              (Eventually.of_forall fun y => inner_conj_symm _ _)
          refine (integral_congr_ae (Eventually.of_forall fun y => inner_add_right _ _ _)).trans
            (integral_add hi1 hi2)
        map_smul' := fun c ψ => by
          simp only [hconj, inner_smul_right, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      (phi0 g0 * ‖φ‖)
      (fun ψ => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
        calc ‖∫ y, @inner ℂ H _ ψ (leftRegularOp μG y φ) ∂nu0‖
            ≤ phi0 g0 * ‖ψ‖ * ‖φ‖ := herz_schur_bound μG ψ φ
          _ = phi0 g0 * ‖φ‖ * ‖ψ‖ := by ring)
  let raw : H → H := fun φ => (InnerProductSpace.toDual ℂ H).symm (ell φ)
  have hraw_inner : ∀ ψ φ : H,
      @inner ℂ H _ ψ (raw φ) = ∫ y, @inner ℂ H _ ψ (leftRegularOp μG y φ) ∂nu0 := fun ψ φ => by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := H) (x := ψ) (y := ell φ)
    -- `⟪raw φ, ψ⟫ = ell φ ψ = star (∫ ...)`
    have h1 : @inner ℂ H _ ψ (raw φ) = star (@inner ℂ H _ (raw φ) ψ) :=
      (inner_conj_symm ψ (raw φ)).symm
    rw [h1, h]
    change star (star (∫ y, @inner ℂ H _ ψ (leftRegularOp μG y φ) ∂nu0)) = _
    exact star_star _
  have hraw_norm : ∀ φ : H, ‖raw φ‖ ≤ phi0 g0 * ‖φ‖ := fun φ => by
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (phi0_pos g0).le (norm_nonneg φ)) _
  let Tlin : H →ₗ[ℂ] H :=
    { toFun := raw
      map_add' := fun φ₁ φ₂ => ext_inner_left ℂ fun ψ => by
        change @inner ℂ H _ ψ (raw (φ₁ + φ₂)) = @inner ℂ H _ ψ (raw φ₁ + raw φ₂)
        rw [inner_add_right, hraw_inner, hraw_inner, hraw_inner,
          ← integral_add ((isBoundedMeas_matrixCoeff μG ψ φ₁).integrable nu0)
            ((isBoundedMeas_matrixCoeff μG ψ φ₂).integrable nu0)]
        refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [map_add, inner_add_right])
      map_smul' := fun c φ => ext_inner_left ℂ fun ψ => by
        change @inner ℂ H _ ψ (raw (c • φ)) = @inner ℂ H _ ψ (c • raw φ)
        simp only [inner_smul_right, hraw_inner, map_smul, integral_const_mul] }
  let T₀ : H →L[ℂ] H := Tlin.mkContinuous (phi0 g0) hraw_norm
  refine ⟨T₀, fun ψ φ => ?_, LinearMap.mkContinuous_norm_le _ (phi0_pos g0).le _⟩
  unfold doubleCosetMeasure
  rw [cintegral_measureToComplex (isBoundedMeas_matrixCoeff μG ψ φ)]
  exact hraw_inner ψ φ

/-! ### Section 5: Strict inequality `φ_0(g₀) < φ_s(g₀)` for `0 < s < 1` and `OMA.disproof` -/

/-- Radial factor `r(θ) = √((cos θ / 2)² + (2 sin θ)²)` for `g₀⁻¹ = diag(1/2, 2)`. -/
noncomputable def rfn (θ : ℝ) : ℝ :=
  Real.sqrt ((Real.cos θ / 2) ^ 2 + (2 * Real.sin θ) ^ 2)

lemma rfn_pos (θ : ℝ) : 0 < rfn θ := by
  apply Real.sqrt_pos.mpr
  have hcs := Real.cos_sq_add_sin_sq θ
  have h1 : 0 ≤ (Real.cos θ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Real.sin θ) ^ 2 := sq_nonneg _
  nlinarith

lemma continuous_rfn : Continuous rfn := by
  unfold rfn; continuity

lemma eNorm_g0_inv_rot (θ : ℝ) :
    eNorm (g0⁻¹.1.mulVec ((rot θ).1.mulVec e0)) = rfn θ := by
  have hginv : g0⁻¹.1 = !![(1 : ℝ) / 2, 0; 0, 2] := by
    have hmul : g0.1 * !![(1 : ℝ) / 2, 0; 0, 2] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g0, Matrix.mul_apply, Fin.sum_univ_two]
    exact left_inv_eq_right_inv (congrArg Subtype.val (inv_mul_cancel g0)) hmul
  rw [hginv]
  unfold eNorm rfn
  congr 1
  simp [rot, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma rfn_quarter_period (t : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (rfn θ) ^ t =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (rfn θ) ^ t := by
  have hcont : Continuous (fun θ : ℝ => (rfn θ) ^ t) :=
    continuous_rfn.rpow_const fun θ => Or.inl (rfn_pos θ).ne'
  have hpi : ∀ θ : ℝ, rfn (θ + Real.pi) = rfn θ := fun θ => by
    unfold rfn; congr 1; simp [Real.cos_add_pi, Real.sin_add_pi]; ring
  have hsym : ∀ θ : ℝ, rfn (Real.pi - θ) = rfn θ := fun θ => by
    unfold rfn; congr 1; simp [Real.cos_pi_sub, Real.sin_pi_sub]; ring
  have hsplit1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (rfn θ) ^ t =
      (∫ θ in (0 : ℝ)..Real.pi, (rfn θ) ^ t) +
        ∫ θ in Real.pi..(2 * Real.pi), (rfn θ) ^ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsecond : ∫ θ in Real.pi..(2 * Real.pi), (rfn θ) ^ t =
      ∫ θ in (0 : ℝ)..Real.pi, (rfn θ) ^ t := by
    have := intervalIntegral.integral_comp_add_right (fun θ : ℝ => (rfn θ) ^ t) Real.pi
      (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at this
    rw [← this]; exact intervalIntegral.integral_congr fun θ _ => by rw [hpi]
  have hsplit2 : ∫ θ in (0 : ℝ)..Real.pi, (rfn θ) ^ t =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), (rfn θ) ^ t) +
        ∫ θ in (Real.pi / 2)..Real.pi, (rfn θ) ^ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hhalf : ∫ θ in (Real.pi / 2)..Real.pi, (rfn θ) ^ t =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (rfn θ) ^ t := by
    have := intervalIntegral.integral_comp_sub_left (fun θ : ℝ => (rfn θ) ^ t) Real.pi
      (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this
    rw [← this]; exact intervalIntegral.integral_congr fun θ _ => by rw [hsym]
  rw [hsplit1, hsecond, hsplit2, hhalf]; ring

/-- Weyl-group functional equation `φ_{-s}(g₀) = φ_s(g₀)` via `α(θ) = arctan(4 tan θ)`. -/
lemma spherical_g0_symm (s : ℝ) :
    sphericalFunction rotHaar (-s) g0 = sphericalFunction rotHaar s g0 := by
  simp only [sphericalFunction_eq_interval, eNorm_g0_inv_rot, rfn_quarter_period]
  congr 2
  -- Substitute `α(θ) = π/2 - arctan(4 tan θ)` on `(0, π/2)`, with `α'(θ) = -rfn(θ)⁻²`
  -- and `rfn(α(θ)) = rfn(θ)⁻¹`.
  let φ : ℝ → ℝ := fun θ => Real.arctan (4 * Real.tan θ)
  let ralt : ℝ → ℝ := fun α => Real.sqrt ((2 * Real.cos α) ^ 2 + (Real.sin α / 2) ^ 2)
  have hralt_pos : ∀ α : ℝ, 0 < ralt α := fun α => by
    apply Real.sqrt_pos.mpr
    have hcs := Real.cos_sq_add_sin_sq α
    nlinarith [sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)]
  -- Step 1: `∫_0^{π/2} rfn(θ)^{-(1-s)} = ∫_0^{π/2} ralt(α)^{-(1-s)}` via `θ ↦ π/2 - θ`
  have hstep1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (rfn θ) ^ (-(1 + -s)) =
      ∫ α in (0 : ℝ)..(Real.pi / 2), (ralt α) ^ (-(1 - s)) := by
    have := intervalIntegral.integral_comp_sub_left (fun θ : ℝ => (rfn θ) ^ (-(1 - s)))
      (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at this
    rw [show -(1 + -s) = -(1 - s) by ring, ← this]
    refine intervalIntegral.integral_congr fun α _ => ?_
    congr 1; unfold rfn ralt; congr 1
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; ring
  rw [hstep1]
  -- Step 2: Change of variables `α = φ(θ) = arctan(4 tan θ)` on `Ioo 0 (π/2)`
  let J : Set ℝ := Ioo 0 (Real.pi / 2)
  have hcos_pos : ∀ θ ∈ J, 0 < Real.cos θ :=
    fun θ hθ => Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hderiv : ∀ θ ∈ J, HasDerivAt φ ((rfn θ) ^ (-(2 : ℝ))) θ := fun θ hθ => by
    have hc : (Real.cos θ) ≠ 0 := (hcos_pos θ hθ).ne'
    have ht : HasDerivAt (fun x => 4 * Real.tan x) (4 * (1 / Real.cos θ ^ 2)) θ :=
      (Real.hasDerivAt_tan hc).const_mul 4
    have ha := (Real.hasDerivAt_arctan (4 * Real.tan θ)).comp θ ht
    change HasDerivAt φ _ θ at ha
    refine ha.congr_deriv ?_
    have hr2 : rfn θ ^ 2 = (Real.cos θ / 2) ^ 2 + (2 * Real.sin θ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hpow : (rfn θ) ^ (-(2 : ℝ)) = (rfn θ ^ 2)⁻¹ := by
      rw [Real.rpow_neg (rfn_pos θ).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hpow, hr2, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  have hralt_comp : ∀ θ ∈ J, ralt (φ θ) = (rfn θ)⁻¹ := fun θ hθ => by
    have hc : 0 < Real.cos θ := hcos_pos θ hθ
    have hsq_pos : 0 < 1 + (4 * Real.tan θ) ^ 2 := by positivity
    have hinv_eq : (rfn θ)⁻¹ = Real.sqrt ((rfn θ ^ 2)⁻¹) := by
      rw [Real.sqrt_inv, Real.sqrt_sq (rfn_pos θ).le]
    rw [show ralt (φ θ) = Real.sqrt ((2 * Real.cos (φ θ)) ^ 2 + (Real.sin (φ θ) / 2) ^ 2) from rfl,
      Real.cos_arctan, Real.sin_arctan, hinv_eq]
    congr 1
    have hr2 : rfn θ ^ 2 = (Real.cos θ / 2) ^ 2 + (2 * Real.sin θ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h1 : (1 / Real.sqrt (1 + (4 * Real.tan θ) ^ 2)) ^ 2 =
        (1 + (4 * Real.tan θ) ^ 2)⁻¹ := by
      rw [one_div, inv_pow, Real.sq_sqrt hsq_pos.le]
    have h2 : (4 * Real.tan θ / Real.sqrt (1 + (4 * Real.tan θ) ^ 2)) ^ 2 =
        (4 * Real.tan θ) ^ 2 * (1 + (4 * Real.tan θ) ^ 2)⁻¹ := by
      rw [div_pow, Real.sq_sqrt hsq_pos.le, div_eq_mul_inv]
    have hcs := Real.cos_sq_add_sin_sq θ
    have h3 : (2 * (1 / Real.sqrt (1 + (4 * Real.tan θ) ^ 2))) ^ 2 +
        (4 * Real.tan θ / Real.sqrt (1 + (4 * Real.tan θ) ^ 2) / 2) ^ 2 =
        (4 + 4 * (Real.tan θ) ^ 2) * (1 + (4 * Real.tan θ) ^ 2)⁻¹ := by
      linear_combination 4 * h1 + (1 / 4 : ℝ) * h2
    rw [h3]
    have hne1 : 1 + (4 * Real.tan θ) ^ 2 ≠ 0 := hsq_pos.ne'
    have hne2 : (Real.cos θ / 2) ^ 2 + (2 * Real.sin θ) ^ 2 ≠ 0 := by
      nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
    have hcne : Real.cos θ ≠ 0 := hc.ne'
    rw [hr2, Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [hcs, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have hinj : InjOn φ J := fun x hx y hy hxy => by
    have h4 : 4 * Real.tan x = 4 * Real.tan y := Real.arctan_injective hxy
    have ht : Real.tan x = Real.tan y := by linarith
    exact Real.injOn_tan
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ ht
  have himg : φ '' J = J := by
    ext α; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
      exact ⟨Real.arctan_pos.mpr (by linarith), Real.arctan_lt_pi_div_two _⟩
    · intro hα
      have htan : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
      refine ⟨Real.arctan (Real.tan α / 4),
        ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩, ?_⟩
      simp only [φ, Real.tan_arctan]
      rw [show 4 * (Real.tan α / 4) = Real.tan α by ring]
      exact Real.arctan_tan (by linarith [hα.1, Real.pi_pos]) hα.2
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  -- note `integral_Ioc_eq_integral_Ioo` gives `∫ in Ioc = ∫ in Ioo`
  change ∫ α in J, (ralt α) ^ (-(1 - s)) = ∫ θ in J, (rfn θ) ^ (-(1 + s))
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ hθ => (hderiv θ hθ).hasDerivWithinAt) hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hr : 0 < rfn θ := rfn_pos θ
  rw [abs_of_pos (Real.rpow_pos_of_pos hr _), smul_eq_mul, hralt_comp θ hθ,
    ← Real.rpow_neg_one (rfn θ), ← Real.rpow_mul hr.le, mul_comm ((rfn θ) ^ (-(2 : ℝ))),
    ← Real.rpow_add hr]
  congr 1; ring

/-- Strict inequality `φ_0(g₀) < φ_s(g₀)` for every complementary series parameter `s ∈ (0, 1)`. -/
lemma phi0_lt_spherical_g0 {s : ℝ} (hs : 0 < s) :
    phi0 g0 < sphericalFunction rotHaar s g0 := by
  have hsym := spherical_g0_symm s
  have hdiff : sphericalFunction rotHaar s g0 - phi0 g0 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((rfn θ) ^ (-(1 : ℝ)) * ((rfn θ) ^ (-(s / 2)) - (rfn θ) ^ (s / 2)) ^ 2) / 2 := by
    have half_eq : sphericalFunction rotHaar s g0 - phi0 g0 =
        (sphericalFunction rotHaar s g0 + sphericalFunction rotHaar (-s) g0) / 2 - phi0 g0 := by
      rw [hsym]; ring
    rw [half_eq, phi0]
    rw [sphericalFunction_eq_interval, sphericalFunction_eq_interval, sphericalFunction_eq_interval]
    simp_rw [eNorm_g0_inv_rot]
    have hc : ∀ t : ℝ, IntervalIntegrable (fun θ : ℝ => (rfn θ) ^ t) volume 0 (2 * Real.pi) :=
      fun t => (continuous_rfn.rpow_const fun θ => Or.inl (rfn_pos θ).ne').intervalIntegrable _ _
    have hsub := intervalIntegral.integral_sub
      (((hc (-(1 + s))).add (hc (-(1 + -s)))).div_const 2) (hc (-(1 + (0 : ℝ))))
    have hdiv := intervalIntegral.integral_div (μ := volume) (a := 0) (b := 2 * Real.pi)
      (2 : ℝ) (fun θ => (rfn θ) ^ (-(1 + s)) + (rfn θ) ^ (-(1 + -s)))
    have hadd := intervalIntegral.integral_add (hc (-(1 + s))) (hc (-(1 + -s)))
    rw [show (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (rfn θ) ^ (-(1 + s))) +
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (rfn θ) ^ (-(1 + -s))) / 2 -
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (rfn θ) ^ (-(1 + (0 : ℝ))) =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((rfn θ) ^ (-(1 + s)) + (rfn θ) ^ (-(1 + -s))) / 2 - (rfn θ) ^ (-(1 + (0 : ℝ)))) by
      rw [hsub, hdiv, hadd]; ring]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hr : 0 < rfn θ := rfn_pos θ
    have h1 : (rfn θ) ^ (-(1 : ℝ)) * ((rfn θ) ^ (-(s / 2))) ^ 2 = (rfn θ) ^ (-(1 + s)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]; congr 1; ring
    have h2 : (rfn θ) ^ (-(1 : ℝ)) * ((rfn θ) ^ (s / 2)) ^ 2 = (rfn θ) ^ (-(1 + -s)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]; congr 1; ring
    have h3 : (rfn θ) ^ (-(s / 2)) * (rfn θ) ^ (s / 2) = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    have h0 : (rfn θ) ^ (-(1 + (0 : ℝ))) = (rfn θ) ^ (-(1 : ℝ)) := by norm_num
    rw [h0]
    linear_combination -h1 / 2 - h2 / 2 + (rfn θ) ^ (-(1 : ℝ)) * h3
  suffices hpos : 0 < sphericalFunction rotHaar s g0 - phi0 g0 by linarith
  rw [hdiff]
  refine mul_pos (inv_pos.mpr Real.two_pi_pos) ?_
  have hcont : Continuous (fun θ : ℝ =>
      ((rfn θ) ^ (-(1 : ℝ)) * ((rfn θ) ^ (-(s / 2)) - (rfn θ) ^ (s / 2)) ^ 2) / 2) := by
    have hc : ∀ t : ℝ, Continuous (fun θ : ℝ => (rfn θ) ^ t) :=
      fun t => continuous_rfn.rpow_const fun θ => Or.inl (rfn_pos θ).ne'
    exact ((hc _).mul (((hc _).sub (hc _)).pow 2)).div_const 2
  refine intervalIntegral.integral_pos Real.two_pi_pos hcont.continuousOn
    (fun θ _ => div_nonneg
      (mul_nonneg (Real.rpow_nonneg (rfn_pos θ).le _) (sq_nonneg _)) (by norm_num)) ?_
  refine ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, ?_⟩
  have hr0 : rfn 0 = 1 / 2 := by
    unfold rfn; simp
  have hlt1 : (1 / 2 : ℝ) ^ (s / 2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hgt1 : 1 < (1 / 2 : ℝ) ^ (-(s / 2)) := by
    rw [Real.rpow_neg (by norm_num)]
    exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos (by norm_num) _, hlt1⟩
  have hne : (rfn 0) ^ (-(s / 2)) - (rfn 0) ^ (s / 2) ≠ 0 := by rw [hr0]; linarith
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (rfn_pos 0) _) (sq_pos_of_ne_zero hne))
    (by norm_num)

/-- Evaluation of `associatedCharacter σ v` on the double-coset generator `m_K * δ_{g₀} * m_K`. -/
lemma associatedCharacter_doubleCoset_g0 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : UnitaryRep SL2R H} {v : H} {s : ℝ}
    (hv_fix : ∀ k ∈ SO2, σ.op k v = v)
    (hsph : ∀ g : SL2R, @inner ℂ H _ v (σ.op g v) = ((sphericalFunction rotHaar s g : ℝ) : ℂ)) :
    associatedCharacter σ v (doubleCosetMeasure rotHaar g0) =
      ((sphericalFunction rotHaar s g0 : ℝ) : ℂ) := by
  have hbm : IsBoundedMeas (fun g : SL2R => @inner ℂ H _ v (σ.op g v)) := by
    have hcont : Continuous (fun g : SL2R => @inner ℂ H _ v (σ.op g v)) :=
      continuous_const.inner (σ.continuous_op v)
    refine ⟨hcont.stronglyMeasurable, ‖v‖ * ‖v‖, fun g => ?_⟩
    calc ‖@inner ℂ H _ v (σ.op g v)‖
        ≤ ‖v‖ * ‖σ.op g v‖ := norm_inner_le_norm _ _
      _ = ‖v‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
  rw [associatedCharacter, doubleCosetMeasure, cintegral_measureToComplex hbm,
    integral_measureConv hbm]
  have hbm2 : IsBoundedMeas (fun z : SL2R => ∫ k₂, @inner ℂ H _ v (σ.op (z * k₂) v) ∂rotHaar) := by
    have hjoint : Continuous (fun p : SL2R × SL2R => @inner ℂ H _ v (σ.op (p.1 * p.2) v)) :=
      continuous_const.inner ((σ.continuous_op v).comp continuous_mul)
    refine ⟨hjoint.stronglyMeasurable.integral_prod_right, ‖v‖ * ‖v‖, fun z => ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := rotHaar)
      (f := fun k₂ => @inner ℂ H _ v (σ.op (z * k₂) v))
      (C := ‖v‖ * ‖v‖) (Eventually.of_forall fun k₂ => hbm.2.choose_spec (z * k₂) |> fun _ => by
        calc ‖@inner ℂ H _ v (σ.op (z * k₂) v)‖
            ≤ ‖v‖ * ‖σ.op (z * k₂) v‖ := norm_inner_le_norm _ _
          _ = ‖v‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map])
    simpa using this
  rw [integral_measureConv hbm2]
  have hae : ∀ᵐ k ∂rotHaar, k ∈ SO2 := ae_iff.mpr rotHaar_compl_SO2
  have hinv_coeff : ∀ k₁ ∈ SO2, ∀ k₂ ∈ SO2,
      @inner ℂ H _ v (σ.op (k₁ * g0 * k₂) v) = @inner ℂ H _ v (σ.op g0 v) := by
    intro k₁ hk₁ k₂ hk₂
    have hmul : ∀ a b : SL2R, ∀ w : H, σ.op (a * b) w = σ.op a (σ.op b w) :=
      fun a b w => by rw [map_mul]; rfl
    rw [hmul, hmul, hv_fix k₂ hk₂]
    have h1 : v = σ.op k₁ (σ.op k₁⁻¹ v) := by
      rw [← hmul, mul_inv_cancel, map_one]; rfl
    calc @inner ℂ H _ v ((σ.op k₁) ((σ.op g0) v))
        = @inner ℂ H _ ((σ.op k₁) ((σ.op k₁⁻¹) v)) ((σ.op k₁) ((σ.op g0) v)) := by rw [← h1]
      _ = @inner ℂ H _ v ((σ.op g0) v) := by
          rw [LinearIsometryEquiv.inner_map_map, hv_fix k₁⁻¹ (SO2.inv_mem hk₁)]
  have heval : ∫ k₁, (∫ y, (∫ k₂, @inner ℂ H _ v (σ.op ((k₁ * y) * k₂) v) ∂rotHaar)
      ∂Measure.dirac g0) ∂rotHaar = ∫ _, @inner ℂ H _ v (σ.op g0 v) ∂rotHaar := by
    refine integral_congr_ae (hae.mono fun k₁ hk₁ => ?_)
    dsimp only; rw [integral_dirac]
    have : ∫ k₂, @inner ℂ H _ v (σ.op (k₁ * g0 * k₂) v) ∂rotHaar =
        ∫ _, @inner ℂ H _ v (σ.op g0 v) ∂rotHaar :=
      integral_congr_ae (hae.mono fun k₂ hk₂ => hinv_coeff k₁ hk₁ k₂ hk₂)
    rw [this]; simp
  rw [heval, integral_const, probReal_univ, one_smul, hsph g0]

end MO483015

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483015.main) := by
  rintro ⟨μG, mK, hHaar, hProb, hmK, H, hNACG, hIPS, hComp, σ, v, hCS, ω, hω, hpull⟩
  letI : MeasureTheory.Measure.IsHaarMeasure μG := hHaar
  letI : MeasureTheory.IsProbabilityMeasure mK := hProb
  letI : NormedAddCommGroup H := hNACG
  letI : InnerProductSpace ℂ H := hIPS
  letI : CompleteSpace H := hComp
  have hmK_eq : mK = MO483015.rotHaar := MO483015.eq_rotHaar_of_isNormalizedSO2Haar hmK
  subst hmK_eq
  rcases hCS with ⟨_, _, hv_fix, s, hs0, _, hsph⟩
  obtain ⟨T₀, hT₀_op, hT₀_norm⟩ := MO483015.exists_integratedOp_g0 μG
  have hT₀_mem : T₀ ∈ closure (OMA.S_mo_483015.regularImage μG MO483015.rotHaar) :=
    subset_closure ⟨_, .gen MO483015.g0, hT₀_op⟩
  have hω_le : ‖ω T₀‖ ≤ ‖T₀‖ :=
    MO483015.char_norm_le isClosed_closure
      (fun _ ha _ hb => MO483015.closure_regularImage_add ha hb)
      (fun c _ ha => MO483015.closure_regularImage_smul c ha)
      (fun _ ha _ hb => MO483015.closure_regularImage_mul ha hb)
      hω hT₀_mem
  have hω_eq : ω T₀ = ((OMA.S_mo_483015.sphericalFunction MO483015.rotHaar s MO483015.g0 : ℝ) : ℂ) :=
    (hpull _ (.gen MO483015.g0) T₀ hT₀_op).trans
      (MO483015.associatedCharacter_doubleCoset_g0 hv_fix hsph)
  have hstrict : MO483015.phi0 MO483015.g0 <
      OMA.S_mo_483015.sphericalFunction MO483015.rotHaar s MO483015.g0 :=
    MO483015.phi0_lt_spherical_g0 hs0
  have hpos_s : 0 < OMA.S_mo_483015.sphericalFunction MO483015.rotHaar s MO483015.g0 :=
    lt_trans (MO483015.phi0_pos MO483015.g0) hstrict
  have hnorm_s : OMA.S_mo_483015.sphericalFunction MO483015.rotHaar s MO483015.g0 = ‖ω T₀‖ := by
    rw [hω_eq, Complex.norm_real, Real.norm_of_nonneg hpos_s.le]
  linarith
