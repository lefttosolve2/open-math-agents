import OMAStatements.S_mo_57617
import Mathlib

/-!
Proof of MathOverflow 57617.

1. Andréief's identity gives the Laplace transform of `squaredDistance` under the
   U(n) eigenangle density as the `n × n` Toeplitz determinant `toeplitzLaplace n t`:
   write `eigenangleWeight θ = |det(e^{i j θ_k})|²` via `Matrix.det_vandermonde`,
   expand both determinants, integrate termwise over `[-π, π]^n` by Fubini, note
   that the odd sine part vanishes, and reindex `τ = π * σ` to produce `n!` copies
   of the Toeplitz determinant.
2. Differentiating `unitaryMean n (fun θ => exp (-t * squaredDistance θ))` under
   the integral sign `m` times over the compact box `angleBox n` yields
   `(-1)^m iteratedDeriv m (toeplitzLaplace n) t = unitaryMean n (fun θ => S(θ)^m exp(-t S(θ)))`.
   Using the 1D fractional Laplace identity
   `∫_{0}^∞ (1 - exp(-a t)) / t^(3/2) dt = 2 √(π a)` (proved by integration by parts
   and `integral_gaussian_Ioi`) and Fubini on `angleBox n × Ioi 0` yields both
   integrability and the odd-moment formula.
3. The rank-one SU(2) and SO(2) formulas follow by elementary interval integration.
-/

namespace OMA.P_mo_57617

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

noncomputable section

abbrev angleBox := OMA.S_mo_57617.angleBox
abbrev eigenangleWeight := @OMA.S_mo_57617.eigenangleWeight
abbrev squaredDistance := @OMA.S_mo_57617.squaredDistance
abbrev unitaryMean := OMA.S_mo_57617.unitaryMean
abbrev toeplitzLaplace := OMA.S_mo_57617.toeplitzLaplace
abbrev oddMomentIntegrand := OMA.S_mo_57617.oddMomentIntegrand
abbrev specialUnitaryTwoMoment := OMA.S_mo_57617.specialUnitaryTwoMoment
abbrev specialOrthogonalTwoMoment := OMA.S_mo_57617.specialOrthogonalTwoMoment

private lemma integral_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, ((f x : ℝ) : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  by_cases hf : Integrable f μ
  · exact Complex.ofRealCLM.integral_comp_comm hf
  · have hfc : ¬ Integrable (fun x => ((f x : ℝ) : ℂ)) μ := fun hc =>
      hf (by simpa using Complex.reCLM.integrable_comp hc)
    rw [integral_undef hf, integral_undef hfc, Complex.ofReal_zero]

/-! ### Part 1: Andréief's identity -/

private lemma angleBox_isCompact (n : ℕ) : IsCompact (angleBox n) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

private lemma angleBox_measurableSet (n : ℕ) : MeasurableSet (angleBox n) :=
  (angleBox_isCompact n).measurableSet

private lemma angleBox_measure_lt_top (n : ℕ) : volume (angleBox n) < ⊤ :=
  (angleBox_isCompact n).measure_lt_top

private lemma norm_sq_exp_sub (x y : ℝ) :
    (Complex.exp ((y : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)) *
      (Complex.exp (-(y : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) =
      ((2 - 2 * Real.cos (x - y) : ℝ) : ℂ) := by
  have h1 : Complex.exp ((y : ℂ) * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have h3 : Complex.exp ((y : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) +
      Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I) =
      2 * ((Real.cos (x - y) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have ha : (y : ℂ) * Complex.I + -(x : ℂ) * Complex.I = ((-(x - y) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : (x : ℂ) * Complex.I + -(y : ℂ) * Complex.I = ((x - y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  calc (Complex.exp ((y : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)) *
        (Complex.exp (-(y : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I))
      = Complex.exp ((y : ℂ) * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I) +
          Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) -
          (Complex.exp ((y : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) +
            Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I)) := by ring
    _ = 1 + 1 - 2 * ((Real.cos (x - y) : ℝ) : ℂ) := by rw [h1, h2, h3]
    _ = ((2 - 2 * Real.cos (x - y) : ℝ) : ℂ) := by push_cast; ring

/-- Complex Vandermonde expansion of `eigenangleWeight θ`. -/
private lemma eigenangleWeight_complex_expand' {n : ℕ} (θ : Fin n → ℝ) :
    ((eigenangleWeight θ : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin n, Complex.exp (((((σ i).val : ℝ) - ((τ i).val : ℝ)) * θ i : ℝ) * Complex.I) := by
  let z : Fin n → ℂ := fun i => Complex.exp ((θ i : ℂ) * Complex.I)
  let zb : Fin n → ℂ := fun i => Complex.exp (-(θ i : ℂ) * Complex.I)
  have hprod : ((eigenangleWeight θ : ℝ) : ℂ) =
      (Matrix.vandermonde z).transpose.det * (Matrix.vandermonde zb).transpose.det := by
    rw [Matrix.det_transpose, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_vandermonde]
    simp only [eigenangleWeight, OMA.S_mo_57617.eigenangleWeight, Complex.ofReal_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hfilt : Finset.univ.filter (i < ·) = Finset.Ioi i := by
      ext j; simp [Finset.mem_Ioi]
    rw [hfilt, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact (norm_sq_exp_sub (θ i) (θ j)).symm
  rw [hprod, Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hmul : (∏ i : Fin n, z i ^ (σ i).val) * (∏ i : Fin n, zb i ^ (τ i).val) =
      ∏ i : Fin n, Complex.exp (((((σ i).val : ℝ) - ((τ i).val : ℝ)) * θ i : ℝ) * Complex.I) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [z, zb]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast; ring
  calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin n, z i ^ (σ i).val) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * (∏ i : Fin n, zb i ^ (τ i).val))
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ((∏ i : Fin n, z i ^ (σ i).val) * (∏ i : Fin n, zb i ^ (τ i).val)) := by ring
    _ = _ := by rw [hmul]

/-- Complex 1D Fourier-Gaussian integral on `[-π, π]` reduces to the real cosine integral. -/
private lemma oneD_exp_integral (t c : ℝ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi,
      ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (((c * x : ℝ) : ℂ) * Complex.I) =
      ((∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.cos (c * x) : ℝ) : ℂ) := by
  have hsplit : ∀ x : ℝ,
      ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (((c * x : ℝ) : ℂ) * Complex.I) =
        ((Real.exp (-t * x ^ 2) * Real.cos (c * x) : ℝ) : ℂ) +
        ((Real.exp (-t * x ^ 2) * Real.sin (c * x) : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [hsplit]
  have hcont1 : Continuous (fun x : ℝ => Real.exp (-t * x ^ 2) * Real.cos (c * x)) := by fun_prop
  have hcont2 : Continuous (fun x : ℝ => Real.exp (-t * x ^ 2) * Real.sin (c * x)) := by fun_prop
  have hint1 : IntegrableOn (fun x : ℝ => ((Real.exp (-t * x ^ 2) * Real.cos (c * x) : ℝ) : ℂ))
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (Complex.continuous_ofReal.comp hcont1).continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun x : ℝ => ((Real.exp (-t * x ^ 2) * Real.sin (c * x) : ℝ) : ℂ) * Complex.I)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    ((Complex.continuous_ofReal.comp hcont2).mul continuous_const).continuousOn.integrableOn_Icc
  rw [integral_add hint1 hint2, integral_mul_const, integral_ofReal_eq, integral_ofReal_eq]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hodd : ∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.sin (c * x) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun x : ℝ => Real.exp (-t * x ^ 2) * Real.sin (c * x))
    have hsimp : (∫ x in (-Real.pi)..Real.pi, Real.exp (-t * (-x) ^ 2) * Real.sin (c * (-x))) =
        -(∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.sin (c * x)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp [neg_sq, mul_neg, Real.sin_neg]
    simp only [neg_neg] at hneg
    linarith
  rw [hodd]
  simp

/-- Fubini product integral over `angleBox n`. -/
private lemma setIntegral_angleBox_prod {n : ℕ} (f : Fin n → ℝ → ℂ) :
    ∫ θ in angleBox n, ∏ i : Fin n, f i (θ i) =
      ∏ i : Fin n, ∫ x in Set.Icc (-Real.pi) Real.pi, f i x := by
  rw [← integral_indicator (angleBox_measurableSet n)]
  have hind : ∀ θ : Fin n → ℝ,
      (angleBox n).indicator (fun θ => ∏ i : Fin n, f i (θ i)) θ =
        ∏ i : Fin n, (Set.Icc (-Real.pi) Real.pi).indicator (f i) (θ i) := by
    intro θ
    by_cases hθ : θ ∈ angleBox n
    · rw [Set.indicator_of_mem hθ]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Set.indicator_of_mem (hθ i trivial)]
    · rw [Set.indicator_of_notMem hθ]
      have hex : ∃ i : Fin n, θ i ∉ Set.Icc (-Real.pi) Real.pi := by
        by_contra hall
        push Not at hall
        exact hθ (fun i _ => hall i)
      obtain ⟨i, hi⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))
  simp_rw [hind]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact integral_indicator measurableSet_Icc

/-- Part 1 of MO 57617: Andréief's Toeplitz determinant identity. -/
private lemma part1 (n : ℕ) (t : ℝ) :
    unitaryMean n (fun θ => Real.exp (-t * squaredDistance θ)) = toeplitzLaplace n t := by
  let A : Fin n → Fin n → ℝ := fun i j =>
    ∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.cos (((i.val : ℝ) - j.val) * x)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of A
  have hmain_int :
      ((∫ θ in angleBox n, Real.exp (-t * squaredDistance θ) * eigenangleWeight θ : ℝ) : ℂ) =
        ((n.factorial : ℝ) : ℂ) * ((Matrix.det M : ℝ) : ℂ) := by
    rw [← integral_ofReal_eq]
    have hpt : ∀ θ : Fin n → ℝ,
        ((Real.exp (-t * squaredDistance θ) * eigenangleWeight θ : ℝ) : ℂ) =
          ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin n,
                (((Real.exp (-t * (θ i) ^ 2) : ℝ) : ℂ) *
                  Complex.exp (((((σ i).val : ℝ) - ((τ i).val : ℝ)) * θ i : ℝ) * Complex.I)) := by
      intro θ
      rw [Complex.ofReal_mul, eigenangleWeight_complex_expand' θ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      have hexp : ((Real.exp (-t * squaredDistance θ) : ℝ) : ℂ) =
          ∏ i : Fin n, ((Real.exp (-t * (θ i) ^ 2) : ℝ) : ℂ) := by
        simp only [squaredDistance, OMA.S_mo_57617.squaredDistance, Finset.mul_sum,
          Real.exp_sum, Complex.ofReal_prod]
      rw [hexp, ← mul_assoc, mul_comm (∏ i : Fin n, _), mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [hpt]
    have hint_term : ∀ σ τ : Equiv.Perm (Fin n),
        IntegrableOn
          (fun θ : Fin n → ℝ =>
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin n,
                (((Real.exp (-t * (θ i) ^ 2) : ℝ) : ℂ) *
                  Complex.exp (((((σ i).val : ℝ) - ((τ i).val : ℝ)) * θ i : ℝ) * Complex.I)))
          (angleBox n) volume := by
      intro σ τ
      refine ContinuousOn.integrableOn_compact (angleBox_isCompact n) ?_
      exact (by fun_prop : Continuous _).continuousOn
    rw [integral_finset_sum _ (fun σ _ =>
      integrable_finset_sum _ (fun τ _ => hint_term σ τ))]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∫ θ in angleBox n,
          ∑ τ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin n,
                (((Real.exp (-t * (θ i) ^ 2) : ℝ) : ℂ) *
                  Complex.exp (((((σ i).val : ℝ) - ((τ i).val : ℝ)) * θ i : ℝ) * Complex.I)) =
          ((Matrix.det M : ℝ) : ℂ) := by
      intro σ
      rw [integral_finset_sum _ (fun τ _ => hint_term σ τ)]
      have hterm : ∀ τ : Equiv.Perm (Fin n),
          ∫ θ in angleBox n,
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin n,
                (((Real.exp (-t * (θ i) ^ 2) : ℝ) : ℂ) *
                  Complex.exp (((((σ i).val : ℝ) - ((τ i).val : ℝ)) * θ i : ℝ) * Complex.I)) =
            ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : ℂ) * ∏ j : Fin n, ((A j ((τ * σ⁻¹) j) : ℝ) : ℂ) := by
        intro τ
        rw [integral_const_mul,
          setIntegral_angleBox_prod (fun i x =>
            ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) *
              Complex.exp (((((σ i).val : ℝ) - ((τ i).val : ℝ)) * x : ℝ) * Complex.I))]
        have h1d : ∏ i : Fin n, ∫ x in Set.Icc (-Real.pi) Real.pi,
            (((Real.exp (-t * x ^ 2) : ℝ) : ℂ) *
              Complex.exp (((((σ i).val : ℝ) - ((τ i).val : ℝ)) * x : ℝ) * Complex.I)) =
            ∏ j : Fin n, ((A j ((τ * σ⁻¹) j) : ℝ) : ℂ) := by
          simp_rw [oneD_exp_integral]
          rw [← Equiv.prod_comp σ⁻¹]
          refine Finset.prod_congr rfl (fun j _ => ?_)
          simp [A, Equiv.Perm.mul_apply]
        rw [h1d]
        congr 1
        have hs : Equiv.Perm.sign (τ * σ⁻¹) = Equiv.Perm.sign σ * Equiv.Perm.sign τ := by
          rw [map_mul, map_inv, mul_comm, Int.units_inv_eq_self]
        rw [hs, Units.val_mul, Int.cast_mul]
      simp_rw [hterm]
      -- Reindex τ ↦ τ * σ⁻¹
      let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight σ⁻¹
      have hsum := Equiv.sum_comp e (fun ρ : Equiv.Perm (Fin n) =>
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ j : Fin n, ((A j (ρ j) : ℝ) : ℂ))
      rw [show (∑ τ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : ℂ) * ∏ j : Fin n, ((A j ((τ * σ⁻¹) j) : ℝ) : ℂ)) =
          ∑ ρ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ j : Fin n, ((A j (ρ j) : ℝ) : ℂ) from hsum]
      rw [← Matrix.det_transpose M, Matrix.det_apply M.transpose]
      push_cast
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      simp [M, Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have hreal : (∫ θ in angleBox n, Real.exp (-t * squaredDistance θ) * eigenangleWeight θ) =
      (n.factorial : ℝ) * Matrix.det M := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_mul] using hmain_int
  have hdet_scale : toeplitzLaplace n t = Matrix.det M / (2 * Real.pi) ^ n := by
    have hmat : ((fun i j : Fin n =>
        (∫ θ in (-Real.pi)..Real.pi,
          Real.exp (-t * θ ^ 2) * Real.cos (((i.val : ℝ) - j.val) * θ)) / (2 * Real.pi)) :
          Matrix (Fin n) (Fin n) ℝ) =
        ((2 * Real.pi)⁻¹) • M := by
      ext i j; simp [M, A, Matrix.of_apply, smul_eq_mul, div_eq_inv_mul]
    rw [toeplitzLaplace, OMA.S_mo_57617.toeplitzLaplace, hmat, Matrix.det_smul, Fintype.card_fin]
    rw [inv_pow, div_eq_inv_mul]
  rw [unitaryMean, OMA.S_mo_57617.unitaryMean, hreal, hdet_scale]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpi : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  field_simp [hfac, hpi]

/-! ### Part 2: Differentiating under the integral sign and fractional Laplace integral -/

private lemma eigenangleWeight_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ eigenangleWeight θ := by
  refine Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => ?_))
  linarith [Real.cos_le_one (θ i - θ j)]

private lemma squaredDistance_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ squaredDistance θ :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

private lemma squaredDistance_le {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ angleBox n) :
    squaredDistance θ ≤ (n : ℝ) * Real.pi ^ 2 := by
  calc squaredDistance θ = ∑ i : Fin n, (θ i) ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, Real.pi ^ 2 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hi := hθ i trivial
        have habs : |θ i| ≤ Real.pi := abs_le.mpr hi
        nlinarith [sq_abs (θ i), abs_nonneg (θ i), Real.pi_pos]
    _ = (n : ℝ) * Real.pi ^ 2 := by simp

private lemma eigenangleWeight_le {n : ℕ} (θ : Fin n → ℝ) :
    eigenangleWeight θ ≤ (4 : ℝ) ^ (n * n) := by
  have h1 : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.filter (i < ·), (2 - 2 * Real.cos (θ i - θ j))) ≤ (4 : ℝ) ^ n := by
    intro i
    calc (∏ j ∈ Finset.univ.filter (i < ·), (2 - 2 * Real.cos (θ i - θ j)))
        ≤ ∏ _j ∈ Finset.univ.filter (i < ·), (4 : ℝ) := by
          refine Finset.prod_le_prod (fun j _ => by linarith [Real.cos_le_one (θ i - θ j)])
            (fun j _ => by linarith [Real.neg_one_le_cos (θ i - θ j)])
      _ = (4 : ℝ) ^ (Finset.univ.filter (i < ·)).card := Finset.prod_const _
      _ ≤ (4 : ℝ) ^ n := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          exact (Finset.card_le_univ _).trans (by simp)
  calc eigenangleWeight θ
      ≤ ∏ _i : Fin n, (4 : ℝ) ^ n :=
        Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun j _ =>
          by linarith [Real.cos_le_one (θ i - θ j)])) (fun i _ => h1 i)
    _ = ((4 : ℝ) ^ n) ^ n := by simp
    _ = (4 : ℝ) ^ (n * n) := by rw [← pow_mul]

private lemma continuous_squaredDistance (n : ℕ) : Continuous (@squaredDistance n) := by
  unfold squaredDistance OMA.S_mo_57617.squaredDistance
  fun_prop

private lemma continuous_eigenangleWeight (n : ℕ) : Continuous (@eigenangleWeight n) := by
  unfold eigenangleWeight OMA.S_mo_57617.eigenangleWeight
  fun_prop

/-- Differentiating `t ↦ ∫_{angleBox n} S(θ)^m e^{-t S(θ)} w(θ)` under the integral sign. -/
private lemma hasDerivAt_laplace_moment (n m : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => unitaryMean n (fun θ => (squaredDistance θ) ^ m * Real.exp (-s * squaredDistance θ)))
      (-unitaryMean n (fun θ => (squaredDistance θ) ^ (m + 1) * Real.exp (-t * squaredDistance θ)))
      t := by
  let F : ℝ → (Fin n → ℝ) → ℝ := fun s θ =>
    (squaredDistance θ) ^ m * Real.exp (-s * squaredDistance θ) * eigenangleWeight θ
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun s θ =>
    -((squaredDistance θ) ^ (m + 1) * Real.exp (-s * squaredDistance θ) * eigenangleWeight θ)
  let M : ℝ := (n : ℝ) * Real.pi ^ 2
  let bound : (Fin n → ℝ) → ℝ := fun _ =>
    M ^ (m + 1) * Real.exp ((|t| + 1) * M) * (4 : ℝ) ^ (n * n)
  have hF_cont : ∀ s : ℝ, Continuous (F s) := fun s =>
    (((continuous_squaredDistance n).pow m).mul
      (Real.continuous_exp.comp ((continuous_const (y := -s)).mul (continuous_squaredDistance n)))).mul
      (continuous_eigenangleWeight n)
  have hF'_cont : ∀ s : ℝ, Continuous (F' s) := fun s =>
    ((((continuous_squaredDistance n).pow (m + 1)).mul
      (Real.continuous_exp.comp ((continuous_const (y := -s)).mul (continuous_squaredDistance n)))).mul
      (continuous_eigenangleWeight n)).neg
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict (angleBox n)) :=
    Filter.Eventually.of_forall (fun s => (hF_cont s).aestronglyMeasurable)
  have hF_int : Integrable (F t) (volume.restrict (angleBox n)) :=
    ContinuousOn.integrableOn_compact (angleBox_isCompact n) (hF_cont t).continuousOn
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (angleBox n)) :=
    (hF'_cont t).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (angleBox n)) :=
    integrableOn_const (angleBox_measure_lt_top n).ne
  have hdom : ∀ᵐ θ ∂(volume.restrict (angleBox n)),
      ∀ s ∈ Metric.ball t 1, ‖F' s θ‖ ≤ bound θ := by
    rw [ae_restrict_iff' (angleBox_measurableSet n)]
    refine ae_of_all _ (fun θ hθ s hs => ?_)
    have hS_nn : 0 ≤ squaredDistance θ := squaredDistance_nonneg θ
    have hS_le : squaredDistance θ ≤ M := squaredDistance_le hθ
    have hs_abs : -s ≤ |t| + 1 := by
      have hd : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have h1 : -s ≤ |s| := neg_le_abs s
      have h2 : |s| ≤ |t| + |s - t| := by
        have := abs_add_le t (s - t)
        simpa using this
      linarith
    have hexp_le : Real.exp (-s * squaredDistance θ) ≤ Real.exp ((|t| + 1) * M) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -s * squaredDistance θ ≤ (|t| + 1) * squaredDistance θ :=
        mul_le_mul_of_nonneg_right hs_abs hS_nn
      have h2 : (|t| + 1) * squaredDistance θ ≤ (|t| + 1) * M :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
      linarith
    have hpow_le : (squaredDistance θ) ^ (m + 1) ≤ M ^ (m + 1) :=
      pow_le_pow_left₀ hS_nn hS_le (m + 1)
    have hnn : 0 ≤ (squaredDistance θ) ^ (m + 1) * Real.exp (-s * squaredDistance θ) * eigenangleWeight θ :=
      mul_nonneg (mul_nonneg (pow_nonneg hS_nn _) (Real.exp_pos _).le) (eigenangleWeight_nonneg θ)
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
    exact mul_le_mul (mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (pow_nonneg (by positivity) _))
      (eigenangleWeight_le θ) (eigenangleWeight_nonneg θ) (by positivity)
  have hdiff : ∀ᵐ θ ∂(volume.restrict (angleBox n)),
      ∀ s ∈ Metric.ball t 1, HasDerivAt (fun r => F r θ) (F' s θ) s := by
    refine ae_of_all _ (fun θ s _ => ?_)
    have hlin : HasDerivAt (fun r : ℝ => -r * squaredDistance θ) (-squaredDistance θ) s := by
      simpa using (hasDerivAt_id s).neg.mul_const (squaredDistance θ)
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-r * squaredDistance θ))
        (Real.exp (-s * squaredDistance θ) * (-squaredDistance θ)) s :=
      hlin.exp
    have hmul := (hexp.const_mul ((squaredDistance θ) ^ m)).mul_const (eigenangleWeight θ)
    have hder : (squaredDistance θ) ^ m * (Real.exp (-s * squaredDistance θ) * (-squaredDistance θ)) *
        eigenangleWeight θ = F' s θ := by
      dsimp only [F']
      rw [pow_succ]; ring
    exact hder ▸ hmul
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    hF_meas hF_int hF'_meas hdom hbound_int hdiff).2
  have hdiv := hmain.div_const ((2 * Real.pi) ^ n * (n.factorial : ℝ))
  have h2 : (∫ θ in angleBox n, F' t θ) / ((2 * Real.pi) ^ n * (n.factorial : ℝ)) =
      -unitaryMean n (fun θ => (squaredDistance θ) ^ (m + 1) * Real.exp (-t * squaredDistance θ)) := by
    simp only [unitaryMean, OMA.S_mo_57617.unitaryMean, F', integral_neg, neg_div]
  exact h2 ▸ hdiv

private lemma iteratedDeriv_toeplitzLaplace (n m : ℕ) :
    iteratedDeriv m (toeplitzLaplace n) =
      fun t : ℝ => (-1 : ℝ) ^ m *
        unitaryMean n (fun θ => (squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ)) := by
  induction m with
  | zero =>
      ext t
      simp [iteratedDeriv_zero, ← part1 n t]
  | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      have hd := (hasDerivAt_laplace_moment n m t).const_mul ((-1 : ℝ) ^ m)
      rw [hd.deriv, pow_succ]
      ring

private lemma oddMomentIntegrand_eq (n m : ℕ) (t : ℝ) :
    oddMomentIntegrand n m t =
      unitaryMean n (fun θ =>
        (squaredDistance θ) ^ m * ((1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ))) := by
  have h0 : (-1 : ℝ) ^ m * iteratedDeriv m (toeplitzLaplace n) 0 =
      unitaryMean n (fun θ => (squaredDistance θ) ^ m) := by
    rw [iteratedDeriv_toeplitzLaplace]
    simp [← mul_assoc, ← mul_pow]
  have ht : (-1 : ℝ) ^ m * iteratedDeriv m (toeplitzLaplace n) t =
      unitaryMean n (fun θ => (squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ)) := by
    rw [iteratedDeriv_toeplitzLaplace]
    simp [← mul_assoc, ← mul_pow]
  rw [oddMomentIntegrand, OMA.S_mo_57617.oddMomentIntegrand, mul_sub, h0, ht]
  simp only [unitaryMean, OMA.S_mo_57617.unitaryMean]
  have hint1 : IntegrableOn (fun θ : Fin n → ℝ => (squaredDistance θ) ^ m * eigenangleWeight θ)
      (angleBox n) volume :=
    ContinuousOn.integrableOn_compact (angleBox_isCompact n)
      (((continuous_squaredDistance n).pow m).mul (continuous_eigenangleWeight n)).continuousOn
  have hint2 : IntegrableOn
      (fun θ : Fin n → ℝ => (squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * eigenangleWeight θ)
      (angleBox n) volume :=
    ContinuousOn.integrableOn_compact (angleBox_isCompact n)
      ((((continuous_squaredDistance n).pow m).mul
        (Real.continuous_exp.comp ((continuous_const (y := -t)).mul (continuous_squaredDistance n)))).mul
        (continuous_eigenangleWeight n)).continuousOn
  rw [← sub_div, ← integral_sub hint1 hint2, div_div, mul_comm ((2 * Real.pi) ^ n * (n.factorial : ℝ)),
    ← div_div, ← integral_div]
  congr 1
  refine setIntegral_congr_fun (angleBox_measurableSet n) (fun θ _ => ?_)
  ring

/-! ### 1D Fractional Laplace Integral `∫_{0}^∞ (1 - e^{-at}) / t^{3/2} dt = 2 √(π a)` -/

private lemma integral_one_sub_exp_div_rpow_one :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) / t ^ (3 / 2 : ℝ)) (Set.Ioi 0) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t)) / t ^ (3 / 2 : ℝ) = 2 * Real.sqrt Real.pi := by
  let f : ℝ → ℝ := fun t => (1 - Real.exp (-t)) / t ^ (3 / 2 : ℝ)
  have hf_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t := fun t ht => by
    have ht0 : 0 < t := ht
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
  -- Compute ∫_{ε}^{R} f t dt via integration by parts + substitution t = u^2
  have hIcc_eq : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      ∫ t in ε..R, f t =
        2 * (1 - Real.exp (-ε)) / Real.sqrt ε - 2 * (1 - Real.exp (-R)) / Real.sqrt R +
          4 * ∫ u in Real.sqrt ε..Real.sqrt R, Real.exp (-u ^ 2) := by
    intro ε R hε hεR
    let F : ℝ → ℝ := fun t => -2 * t ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-t))
    have hF_deriv : ∀ t ∈ Set.uIcc ε R,
        HasDerivAt F (f t - 2 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hε (by rw [Set.uIcc_of_le hεR] at ht; exact ht.1)
      have hd1 : HasDerivAt (fun r : ℝ => r ^ (-(1 / 2 : ℝ)))
          (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
      have hd2 : HasDerivAt (fun r : ℝ => 1 - Real.exp (-r)) (Real.exp (-t)) t := by
        have hneg : HasDerivAt (fun r : ℝ => -r) (-1) t := (hasDerivAt_id t).neg
        have hexp : HasDerivAt (fun r : ℝ => Real.exp (-r)) (Real.exp (-t) * (-1)) t := hneg.exp
        have hsub := (hasDerivAt_const t (1 : ℝ)).sub hexp
        have hval : (0 : ℝ) - Real.exp (-t) * (-1) = Real.exp (-t) := by ring
        rw [hval] at hsub
        exact hsub
      have hprod := (hd1.const_mul (-2)).mul hd2
      have hval : -2 * (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) * (1 - Real.exp (-t)) +
          -2 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) =
          f t - 2 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) := by
        dsimp only [f]
        have hpow : t ^ (-(1 / 2 : ℝ) - 1) = (t ^ (3 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_neg ht_pos.le]
          congr 1; norm_num
        rw [hpow, div_eq_mul_inv]
        ring
      rw [hval] at hprod
      exact hprod
    have hf_cont : ContinuousOn f (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      refine ContinuousOn.div (by fun_prop) (ContinuousOn.rpow_const continuousOn_id
        (fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'))
        (fun t ht => (Real.rpow_pos_of_pos (lt_of_lt_of_le hε ht.1) _).ne')
    have hg_cont : ContinuousOn (fun t : ℝ => 2 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      refine (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id
        (fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'))).mul (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hf_cont.sub hg_cont).intervalIntegrable)
    rw [intervalIntegral.integral_sub hf_cont.intervalIntegrable hg_cont.intervalIntegrable] at hftc
    -- Evaluate ∫_ε^R 2 t^(-1/2) e^(-t) dt = 4 ∫_{√ε}^{√R} e^(-u^2) du via t = u^2
    have hsub : ∫ t in ε..R, 2 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) =
        4 * ∫ u in Real.sqrt ε..Real.sqrt R, Real.exp (-u ^ 2) := by
      let g : ℝ → ℝ := fun t => 2 * (max ε t) ^ (-(1 / 2 : ℝ)) * Real.exp (-t)
      have hg_all : Continuous g :=
        (continuous_const.mul ((continuous_const.max continuous_id).rpow_const
          (fun t => Or.inl (lt_of_lt_of_le hε (le_max_left ε t)).ne'))).mul (by fun_prop)
      have hcomp := intervalIntegral.integral_comp_mul_deriv
        (a := Real.sqrt ε) (b := Real.sqrt R)
        (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
        (g := g)
        (fun u _ => by simpa using hasDerivAt_pow 2 u)
        (by fun_prop : Continuous (fun u : ℝ => 2 * u)).continuousOn
        hg_all
      rw [Real.sq_sqrt hε.le, Real.sq_sqrt (le_trans hε.le hεR)] at hcomp
      have hLHS : ∫ t in ε..R, 2 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) = ∫ t in ε..R, g t := by
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le hεR] at ht
        simp only [g, max_eq_right ht.1]
      rw [hLHS, ← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [Set.uIcc_of_le (Real.sqrt_le_sqrt hεR)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.sqrt_pos.mpr hε) hu.1
      have hu_sq : ε ≤ u ^ 2 := by
        calc ε = (Real.sqrt ε) ^ 2 := (Real.sq_sqrt hε.le).symm
          _ ≤ u ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu.1 2
      have hrp : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
        norm_num
        exact Real.rpow_neg_one u
      dsimp only [Function.comp_apply, g]
      rw [max_eq_right hu_sq, hrp]
      field_simp [hu_pos.ne']
      ring
    have hF_eval : ∀ r : ℝ, 0 < r → F r = -(2 * (1 - Real.exp (-r)) / Real.sqrt r) := fun r hr => by
      dsimp only [F]
      rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      ring
    rw [hF_eval R (lt_of_lt_of_le hε hεR), hF_eval ε hε] at hftc
    linarith
  -- Bound the integral uniformly for integrability and take limits ε → 0+, R → ∞
  have hgauss_int : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2)) (Set.Ioi 0) volume := by
    have h := integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1)
    simpa using h
  have hgauss_val : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
    have h := integral_gaussian_Ioi 1
    simpa using h
  have hlim_sub : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun R : ℝ => ∫ t in ε..R, f t) atTop
        (𝓝 (2 * (1 - Real.exp (-ε)) / Real.sqrt ε +
          4 * ∫ u in Set.Ioi (Real.sqrt ε), Real.exp (-u ^ 2))) := by
    intro ε hε
    have h1 : Tendsto (fun R : ℝ => 2 * (1 - Real.exp (-R)) / Real.sqrt R) atTop (𝓝 0) := by
      have hsq : Tendsto (fun R : ℝ => (2 : ℝ) / Real.sqrt R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun R hR =>
        div_nonneg (mul_nonneg (by norm_num) (by linarith [Real.exp_le_one_iff.mpr (by linarith : -R ≤ 0)]))
          (Real.sqrt_nonneg R)⟩)
        (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩) hsq
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg R)
      linarith [Real.exp_pos (-R)]
    have h2 : Tendsto (fun R : ℝ => ∫ u in Real.sqrt ε..Real.sqrt R, Real.exp (-u ^ 2)) atTop
        (𝓝 (∫ u in Set.Ioi (Real.sqrt ε), Real.exp (-u ^ 2))) := by
      have hint_ge : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2)) (Set.Ioi (Real.sqrt ε)) volume :=
        hgauss_int.mono_set (Set.Ioi_subset_Ioi (Real.sqrt_nonneg ε))
      exact (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (Real.sqrt ε) hint_ge tendsto_id).comp
        Real.tendsto_sqrt_atTop
    have hcomb := ((tendsto_const_nhds (x := 2 * (1 - Real.exp (-ε)) / Real.sqrt ε)).sub h1).add
      (h2.const_mul 4)
    rw [sub_zero] at hcomb
    refine hcomb.congr' (eventually_atTop.mpr ⟨ε, fun R hR => (hIcc_eq ε R hε hR).symm⟩)
  -- For each ε > 0, f is integrable on Ioi ε with exact integral
  have hint_Ioi_eps : ∀ ε : ℝ, 0 < ε →
      IntegrableOn f (Set.Ioi ε) volume ∧
      ∫ t in Set.Ioi ε, f t =
        2 * (1 - Real.exp (-ε)) / Real.sqrt ε +
          4 * ∫ u in Set.Ioi (Real.sqrt ε), Real.exp (-u ^ 2) := by
    intro ε hε
    have hint_loc : ∀ R : ℝ, IntegrableOn f (Set.Ioc ε R) volume := by
      intro R
      rcases le_or_gt ε R with hR | hR
      · have hcont : ContinuousOn f (Set.Icc ε R) :=
          ContinuousOn.div (by fun_prop) (ContinuousOn.rpow_const continuousOn_id
            (fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'))
            (fun t ht => (Real.rpow_pos_of_pos (lt_of_lt_of_le hε ht.1) _).ne')
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · rw [Set.Ioc_eq_empty (not_lt.mpr hR.le)]
        exact integrableOn_empty
    have h_int : IntegrableOn f (Set.Ioi ε) volume :=
      MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_tendsto
        (I := 2 * (1 - Real.exp (-ε)) / Real.sqrt ε +
          4 * ∫ u in Set.Ioi (Real.sqrt ε), Real.exp (-u ^ 2))
        ε
        hint_loc
        tendsto_id
        ((hlim_sub ε hε).congr' (eventually_atTop.mpr ⟨ε, fun R hR => by
          dsimp only [id]
          rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
          refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
          exact (Real.norm_of_nonneg (hf_nn t (lt_trans hε ht.1))).symm⟩))
    have h_eq : ∫ t in Set.Ioi ε, f t =
        2 * (1 - Real.exp (-ε)) / Real.sqrt ε +
          4 * ∫ u in Set.Ioi (Real.sqrt ε), Real.exp (-u ^ 2) :=
      tendsto_nhds_unique
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi ε h_int tendsto_id)
        (hlim_sub ε hε)
    exact ⟨h_int, h_eq⟩
  -- Now let ε = 1/(k+1) → 0+ via monotone convergence in ℝ≥0∞
  have hmono_lim : Tendsto (fun k : ℕ => ∫ t in Set.Ioi (1 / ((k : ℝ) + 1)), f t) atTop
      (𝓝 (2 * Real.sqrt Real.pi)) := by
    have hε_pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
    have hε_tend : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hterm1 : Tendsto (fun k : ℕ =>
        2 * (1 - Real.exp (-(1 / ((k : ℝ) + 1)))) / Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      refine squeeze_zero (fun k =>
        div_nonneg (mul_nonneg (by norm_num)
          (by linarith [Real.exp_le_one_iff.mpr (by linarith [hε_pos k] : -(1 / ((k : ℝ) + 1)) ≤ 0)]))
          (Real.sqrt_nonneg _))
        (fun k => ?_)
        (by
          have h := ((Real.continuous_sqrt.tendsto 0).comp hε_tend).const_mul 2
          rw [Real.sqrt_zero, mul_zero] at h
          exact h)
      have he : 1 - Real.exp (-(1 / ((k : ℝ) + 1))) ≤ 1 / ((k : ℝ) + 1) := by
        have h := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
        linarith
      have hs : 0 < Real.sqrt (1 / ((k : ℝ) + 1)) := Real.sqrt_pos.mpr (hε_pos k)
      calc 2 * (1 - Real.exp (-(1 / ((k : ℝ) + 1)))) / Real.sqrt (1 / ((k : ℝ) + 1))
          ≤ 2 * (1 / ((k : ℝ) + 1)) / Real.sqrt (1 / ((k : ℝ) + 1)) := by
            gcongr
        _ = 2 * Real.sqrt (1 / ((k : ℝ) + 1)) := by
            rw [mul_div_assoc, Real.div_sqrt]
    have hterm2 : Tendsto (fun k : ℕ =>
        4 * ∫ u in Set.Ioi (Real.sqrt (1 / ((k : ℝ) + 1))), Real.exp (-u ^ 2)) atTop
        (𝓝 (2 * Real.sqrt Real.pi)) := by
      have hsqrt_tend : Tendsto (fun k : ℕ => Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        have h := (Real.continuous_sqrt.tendsto 0).comp hε_tend
        rw [Real.sqrt_zero] at h
        exact ⟨h, Eventually.of_forall (fun k => Real.sqrt_pos.mpr (hε_pos k))⟩
      have hint_lim : Tendsto (fun a : ℝ => ∫ u in Set.Ioi a, Real.exp (-u ^ 2)) (𝓝[>] 0)
          (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2))) := by
        have hdom : Tendsto (fun a : ℝ =>
            ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi a).indicator (fun u => Real.exp (-u ^ 2)) u)
            (𝓝[>] 0) (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2))) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun u => Real.exp (-u ^ 2))
            (Eventually.of_forall (fun a => ((by fun_prop : Continuous _).aestronglyMeasurable.indicator measurableSet_Ioi)))
            (Eventually.of_forall (fun a => ae_of_all _ (fun u => by
              by_cases hu : u ∈ Set.Ioi a
              · rw [Set.indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
              · rw [Set.indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le)))
            hgauss_int
            (by
              rw [ae_restrict_iff' measurableSet_Ioi]
              refine ae_of_all _ (fun u (hu : 0 < u) => ?_)
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [Ioo_mem_nhdsGT hu] with a ha
              exact (Set.indicator_of_mem (Set.mem_Ioi.mpr ha.2) (fun u => Real.exp (-u ^ 2))).symm)
        refine hdom.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ha.le)]
      have h4 := (hint_lim.comp hsqrt_tend).const_mul 4
      rw [hgauss_val] at h4
      have hval : 4 * (Real.sqrt Real.pi / 2) = 2 * Real.sqrt Real.pi := by ring
      rwa [hval] at h4
    have hsum := hterm1.add hterm2
    rw [zero_add] at hsum
    exact hsum.congr (fun k => ((hint_Ioi_eps _ (hε_pos k)).2).symm)
  -- Upgrade monotone convergence on Ioi (1/(k+1)) to IntegrableOn f (Ioi 0) and exact value
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn f (Set.Ioi 0) :=
      ContinuousOn.div (by fun_prop)
        (ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht)))
        (fun t ht => (Real.rpow_pos_of_pos ht _).ne')
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hlin_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t) ∂volume =
      ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun k t =>
      (Set.Ioi (1 / ((k : ℝ) + 1))).indicator (fun t => ENNReal.ofReal (f t)) t
    have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k =>
      ((by fun_prop : Measurable f).ennreal_ofReal).indicator measurableSet_Ioi
    have hg_mono : Monotone g := by
      intro m n hmn t
      dsimp only [g]
      by_cases hm : t ∈ Set.Ioi (1 / ((m : ℝ) + 1))
      · have hn : t ∈ Set.Ioi (1 / ((n : ℝ) + 1)) := by
          have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          exact lt_of_le_of_lt hle hm
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hm]
        exact bot_le
    have hg_sup : ∀ t ∈ Set.Ioi (0 : ℝ), (⨆ k : ℕ, g k t) = ENNReal.ofReal (f t) := by
      intro t (ht : 0 < t)
      apply le_antisymm
      · refine iSup_le (fun k => ?_)
        dsimp only [g]
        by_cases hk : t ∈ Set.Ioi (1 / ((k : ℝ) + 1))
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk]; exact bot_le
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht
        refine le_iSup_of_le k ?_
        dsimp only [g]
        have hmem : t ∈ Set.Ioi (1 / ((k : ℝ) + 1)) := hk
        rw [Set.indicator_of_mem hmem]
    have hsupl : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t) ∂volume =
        ⨆ k : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), g k t ∂volume := by
      rw [← lintegral_iSup hg_meas hg_mono]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => (hg_sup t ht).symm)
    have hgk_val : ∀ k : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), g k t ∂volume =
        ENNReal.ofReal (∫ t in Set.Ioi (1 / ((k : ℝ) + 1)), f t) := by
      intro k
      have hk_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      rw [lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hk_pos.le)]
      exact (ofReal_integral_eq_lintegral_ofReal (hint_Ioi_eps _ hk_pos).1
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hf_nn t (lt_trans hk_pos ht)))).symm
    rw [hsupl]
    simp_rw [hgk_val]
    have htend_enn : Tendsto (fun k : ℕ => ENNReal.ofReal (∫ t in Set.Ioi (1 / ((k : ℝ) + 1)), f t))
        atTop (𝓝 (ENNReal.ofReal (2 * Real.sqrt Real.pi))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hmono_lim
    have hmono_enn : Monotone (fun k : ℕ => ENNReal.ofReal (∫ t in Set.Ioi (1 / ((k : ℝ) + 1)), f t)) := by
      intro m n hmn
      dsimp only
      rw [← hgk_val m, ← hgk_val n]
      exact lintegral_mono (hg_mono hmn)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_enn) htend_enn
  have hf_int : IntegrableOn f (Set.Ioi 0) volume := by
    refine ⟨hf_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ t in Set.Ioi (0 : ℝ), ‖f t‖ₑ ∂volume =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn t ht)]
    rw [heq, hlin_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  have hof : ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), f t) = ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn), hlin_eq]
  have hnn_int : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), f t :=
    setIntegral_nonneg measurableSet_Ioi hf_nn
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_int (by positivity)).mp hof

private lemma integral_one_sub_exp_div_rpow (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-a * t)) / t ^ (3 / 2 : ℝ)) (Set.Ioi 0) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-a * t)) / t ^ (3 / 2 : ℝ) =
        2 * Real.sqrt Real.pi * Real.sqrt a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · obtain ⟨h1_int, h1_val⟩ := integral_one_sub_exp_div_rpow_one
    have hcomp := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ)) 0 ha_pos
    rw [mul_zero] at hcomp
    have hscale_int : IntegrableOn (fun t : ℝ => (1 - Real.exp (-(a * t))) / (a * t) ^ (3 / 2 : ℝ))
        (Set.Ioi 0) volume := hcomp.mpr h1_int
    have hrel : ∀ t ∈ Set.Ioi (0 : ℝ),
        (1 - Real.exp (-a * t)) / t ^ (3 / 2 : ℝ) =
          a ^ (3 / 2 : ℝ) * ((1 - Real.exp (-(a * t))) / (a * t) ^ (3 / 2 : ℝ)) := by
      intro t (ht : 0 < t)
      rw [neg_mul, Real.mul_rpow ha_pos.le ht.le]
      field_simp [(Real.rpow_pos_of_pos ha_pos _).ne', (Real.rpow_pos_of_pos ht _).ne']
    have hint : IntegrableOn (fun t : ℝ => (1 - Real.exp (-a * t)) / t ^ (3 / 2 : ℝ)) (Set.Ioi 0) volume :=
      (hscale_int.const_mul (a ^ (3 / 2 : ℝ))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (hrel t ht).symm))
    refine ⟨hint, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hrel, integral_const_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ)) 0 ha_pos
    rw [mul_zero] at hchg
    rw [hchg, h1_val]
    have hpow : a ^ (3 / 2 : ℝ) * a⁻¹ = Real.sqrt a := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one a, ← Real.rpow_add ha_pos]
      congr 1; norm_num
    calc a ^ (3 / 2 : ℝ) * (a⁻¹ * (2 * Real.sqrt Real.pi))
        = 2 * Real.sqrt Real.pi * (a ^ (3 / 2 : ℝ) * a⁻¹) := by ring
      _ = 2 * Real.sqrt Real.pi * Real.sqrt a := by rw [hpow]

/-- Part 2 of MO 57617: integrability and odd-moment formula via Fubini on `angleBox n × Ioi 0`. -/
private lemma part2 (n m : ℕ) :
    IntegrableOn (oddMomentIntegrand n m) (Set.Ioi 0) volume ∧
      unitaryMean n (fun θ => (Real.sqrt (squaredDistance θ)) ^ (2 * m + 1)) =
        (∫ t in Set.Ioi (0 : ℝ), oddMomentIntegrand n m t) / (2 * Real.sqrt Real.pi) := by
  let M : ℝ := (n : ℝ) * Real.pi ^ 2
  let C : ℝ := (2 * Real.pi) ^ n * (n.factorial : ℝ)
  have hC_pos : 0 < C := by positivity
  let G : ℝ × (Fin n → ℝ) → ℝ := fun p =>
    (squaredDistance p.2) ^ m * ((1 - Real.exp (-p.1 * squaredDistance p.2)) / p.1 ^ (3 / 2 : ℝ)) *
      eigenangleWeight p.2
  have hM_int : IntegrableOn (fun t : ℝ => (1 - Real.exp (-M * t)) / t ^ (3 / 2 : ℝ))
      (Set.Ioi 0) volume :=
    (integral_one_sub_exp_div_rpow M (by positivity)).1
  -- Joint integrability of G on Ioi 0 × angleBox n via dominating product function
  have hG_int : Integrable G ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (angleBox n))) := by
    have hdom_t : Integrable (fun t : ℝ => M ^ m * (4 : ℝ) ^ (n * n) *
        ((1 - Real.exp (-M * t)) / t ^ (3 / 2 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      hM_int.const_mul _
    have hdom_θ : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) (volume.restrict (angleBox n)) :=
      integrableOn_const (angleBox_measure_lt_top n).ne
    have hdom_prod : Integrable
        (fun p : ℝ × (Fin n → ℝ) =>
          (M ^ m * (4 : ℝ) ^ (n * n) * ((1 - Real.exp (-M * p.1)) / p.1 ^ (3 / 2 : ℝ))) * 1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (angleBox n))) :=
      hdom_t.mul_prod hdom_θ
    refine hdom_prod.mono' ?_ ?_
    · have hmeas : Measurable G := by
        dsimp only [G]
        exact ((((continuous_squaredDistance n).measurable.comp measurable_snd).pow_const m).mul
          ((measurable_const.sub
            (Real.measurable_exp.comp (measurable_fst.neg.mul
              ((continuous_squaredDistance n).measurable.comp measurable_snd)))).div
            (measurable_fst.pow_const (3 / 2 : ℝ)))).mul
          ((continuous_eigenangleWeight n).measurable.comp measurable_snd)
      exact hmeas.aestronglyMeasurable
    · rw [Measure.prod_restrict,
        ae_restrict_iff' (measurableSet_Ioi.prod (angleBox_measurableSet n))]
      refine ae_of_all _ (fun p hp => ?_)
      have ht : 0 < p.1 := hp.1
      have hθ : p.2 ∈ angleBox n := hp.2
      have hS_nn : 0 ≤ squaredDistance p.2 := squaredDistance_nonneg p.2
      have hS_le : squaredDistance p.2 ≤ M := squaredDistance_le hθ
      have h1 : 0 ≤ 1 - Real.exp (-p.1 * squaredDistance p.2) := by
        linarith [Real.exp_le_one_iff.mpr (by nlinarith : -p.1 * squaredDistance p.2 ≤ 0)]
      have h2 : 1 - Real.exp (-p.1 * squaredDistance p.2) ≤ 1 - Real.exp (-M * p.1) := by
        have : -M * p.1 ≤ -p.1 * squaredDistance p.2 := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
      have hG_nn : 0 ≤ G p :=
        mul_nonneg (mul_nonneg (pow_nonneg hS_nn m) (div_nonneg h1 (Real.rpow_nonneg ht.le _)))
          (eigenangleWeight_nonneg p.2)
      rw [Real.norm_eq_abs, abs_of_nonneg hG_nn, mul_one]
      have hpow : (squaredDistance p.2) ^ m ≤ M ^ m := pow_le_pow_left₀ hS_nn hS_le m
      have hdiv : (1 - Real.exp (-p.1 * squaredDistance p.2)) / p.1 ^ (3 / 2 : ℝ) ≤
          (1 - Real.exp (-M * p.1)) / p.1 ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_right h2 (Real.rpow_nonneg ht.le _)
      have hA : (squaredDistance p.2) ^ m *
          ((1 - Real.exp (-p.1 * squaredDistance p.2)) / p.1 ^ (3 / 2 : ℝ)) ≤
          M ^ m * ((1 - Real.exp (-M * p.1)) / p.1 ^ (3 / 2 : ℝ)) :=
        mul_le_mul hpow hdiv (div_nonneg h1 (Real.rpow_nonneg ht.le _)) (pow_nonneg (by positivity) m)
      have hB := mul_le_mul hA (eigenangleWeight_le p.2) (eigenangleWeight_nonneg p.2)
        (mul_nonneg (pow_nonneg (by positivity) m)
          (div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -M * p.1 ≤ 0)])
            (Real.rpow_nonneg ht.le _)))
      linarith
  have hodd_eq : oddMomentIntegrand n m = fun t => (∫ θ in angleBox n, G (t, θ)) / C := by
    ext t
    rw [oddMomentIntegrand_eq]
    rfl
  have hint_odd : IntegrableOn (oddMomentIntegrand n m) (Set.Ioi 0) volume := by
    rw [hodd_eq]
    exact (hG_int.integral_prod_left).div_const C
  refine ⟨hint_odd, ?_⟩
  rw [hodd_eq, integral_div, MeasureTheory.integral_integral_swap hG_int]
  have hinner : ∀ θ : Fin n → ℝ,
      ∫ t in Set.Ioi (0 : ℝ), G (t, θ) =
        (2 * Real.sqrt Real.pi) * ((Real.sqrt (squaredDistance θ)) ^ (2 * m + 1) * eigenangleWeight θ) := by
    intro θ
    have hpull : ∀ t : ℝ, G (t, θ) =
        ((squaredDistance θ) ^ m * eigenangleWeight θ) *
          ((1 - Real.exp (-squaredDistance θ * t)) / t ^ (3 / 2 : ℝ)) := by
      intro t; dsimp only [G]; ring
    simp_rw [hpull]
    rw [integral_const_mul, (integral_one_sub_exp_div_rpow (squaredDistance θ) (squaredDistance_nonneg θ)).2]
    have hpow : (Real.sqrt (squaredDistance θ)) ^ (2 * m + 1) =
        (squaredDistance θ) ^ m * Real.sqrt (squaredDistance θ) := by
      rw [pow_succ, pow_mul, Real.sq_sqrt (squaredDistance_nonneg θ)]
    rw [hpow]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  have h2pi : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
  simp only [unitaryMean, OMA.S_mo_57617.unitaryMean]
  field_simp [h2pi, hC_pos.ne']
  dsimp only [C]
  ring

/-! ### Part 3 & Part 4: Rank-one SU(2) and SO(2) moments -/

private lemma part3 : specialUnitaryTwoMoment 1 = Real.pi / Real.sqrt 2 := by
  rw [specialUnitaryTwoMoment, OMA.S_mo_57617.specialUnitaryTwoMoment]
  simp only [pow_one]
  have hpull : ∫ θ in (0 : ℝ)..Real.pi, Real.sqrt 2 * θ * (Real.sin θ) ^ 2 =
      Real.sqrt 2 * ∫ θ in (0 : ℝ)..Real.pi, θ * (Real.sin θ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => by ring)
  rw [hpull]
  -- Symmetry θ ↦ π - θ gives 2 * ∫_0^π θ sin²θ = π * ∫_0^π sin²θ
  have hsymm : ∫ θ in (0 : ℝ)..Real.pi, θ * (Real.sin θ) ^ 2 =
      Real.pi * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2) -
        ∫ θ in (0 : ℝ)..Real.pi, θ * (Real.sin θ) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => θ * (Real.sin θ) ^ 2) Real.pi (a := 0) (b := Real.pi)
    simp only [sub_zero, sub_self] at hcomp
    have heq : ∫ θ in (0 : ℝ)..Real.pi, (Real.pi - θ) * (Real.sin (Real.pi - θ)) ^ 2 =
        ∫ θ in (0 : ℝ)..Real.pi, (Real.pi * (Real.sin θ) ^ 2 - θ * (Real.sin θ) ^ 2) := by
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      rw [Real.sin_pi_sub]; ring
    conv_lhs => rw [← hcomp]
    rw [heq, intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  -- ∫_0^π sin²θ = π / 2 using sin²θ = (1 - cos(2θ)) / 2
  have hsin2 : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 = Real.pi / 2 := by
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => x / 2 - Real.sin (2 * x) / 4) ((Real.sin θ) ^ 2) θ := by
      intro θ _
      have hd1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id θ).div_const 2
      have hd2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
        have hmul : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
          simpa using (hasDerivAt_id θ).const_mul 2
        have hsin := (Real.hasDerivAt_sin (2 * θ)).comp θ hmul
        have hdiv := hsin.div_const 4
        have hval : Real.cos (2 * θ) * 2 / 4 = Real.cos (2 * θ) / 2 := by ring
        rwa [hval] at hdiv
      have hsub := hd1.sub hd2
      have htrig : 1 / 2 - Real.cos (2 * θ) / 2 = (Real.sin θ) ^ 2 := by
        rw [Real.cos_two_mul']
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rwa [htrig] at hsub
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [Real.sin_two_mul]
  have hint_val : ∫ θ in (0 : ℝ)..Real.pi, θ * (Real.sin θ) ^ 2 = Real.pi ^ 2 / 4 := by
    rw [hsin2] at hsymm
    linarith
  rw [hint_val]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hs2, hpi]
  nlinarith [hsq]

private lemma part4 (k : ℕ) :
    specialOrthogonalTwoMoment k = (Real.sqrt 2 * Real.pi) ^ k / (k + 1 : ℝ) := by
  rw [specialOrthogonalTwoMoment, OMA.S_mo_57617.specialOrthogonalTwoMoment]
  have hpull : ∫ θ in (0 : ℝ)..Real.pi, (Real.sqrt 2 * θ) ^ k =
      (Real.sqrt 2) ^ k * ∫ θ in (0 : ℝ)..Real.pi, θ ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => by rw [mul_pow])
  rw [hpull, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ, mul_pow]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpi, hk]

end

end OMA.P_mo_57617

theorem OMA.solution : type_of% @OMA.S_mo_57617.main :=
  ⟨OMA.P_mo_57617.part1,
   OMA.P_mo_57617.part2,
   OMA.P_mo_57617.part3,
   OMA.P_mo_57617.part4⟩
