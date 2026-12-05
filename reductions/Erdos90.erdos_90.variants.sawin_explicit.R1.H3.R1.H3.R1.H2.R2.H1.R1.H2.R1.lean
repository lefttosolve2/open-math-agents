import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1.H2.R1 of Louboutin's residue bound to the character factorization and Hecke's
-- functional equation.
-- Credit: @edwardlee23
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Louboutin's residue bound from the functional equation

Let K be a CM field, F its maximal real subfield, d = [F : ℚ], λ the square root of the relative
discriminant, κ the kernel of a product of d Gaussian factors (moment π^(-t/2) Γ(1+t/2) per factor)
and χ the quadratic character of K/F. Write θ_c(x) = Σ c(n)/λ κ(n x/λ). The target is
res ζ_K / res ζ_F ≤ ∫ over (1, ∞) of θ_a(x)(1 + 1/x) dx, with a(n) the ideal counts of F.

* H1: the coefficients b(n) of L(χ) satisfy |b(n)| ≤ a(n) and ζ_K = ζ_F · L(χ) for s > 1.
* H2: Hecke's functional equation θ_b(1/x) = W x θ_b(x) with |W| = 1.

Proof of main: for t > 0 the Mellin transform of θ_b at 1+t is λ^t (π^(-t/2) Γ(1+t/2))^d L(χ, 1+t),
computed term by term. Splitting the integral at 1 and substituting x ↦ 1/x on (0, 1] with H2 gives
|λ^t A(t)^d L(χ, 1+t)| ≤ ∫ over (1, ∞) of θ_a(u)(u^t + u^(-1-t)) du. As t → 0+, L(χ, 1+t) =
ζ_K/ζ_F(1+t) tends to the residue ratio by the class number formula, and the right side tends to
∫ over (1, ∞) of θ_a(u)(1 + 1/u) du by dominated convergence (θ_a(u) u is integrable).

Source: S. Louboutin, J. Number Theory 85 (2000), 263–282,
https://doi.org/10.1006/jnth.2000.2545, Theorem 2 and equation (21).
-/


namespace OMA.HeckeTheta2
open NumberField Real Module Set MeasureTheory Filter
open scoped NumberField

lemma scaled {φ : ℝ → ℝ} {t c M : ℝ} (hc : 0 < c)
    (hi : IntegrableOn (fun x => φ x * x ^ t) (Ioi 0))
    (hv : ∫ x in Ioi (0:ℝ), φ x * x ^ t = M) :
    IntegrableOn (fun x => φ (c * x) * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), φ (c * x) * x ^ t = (c ^ (t+1))⁻¹ * M := by
  set g : ℝ → ℝ := fun u => (c ^ t)⁻¹ * (φ u * u ^ t) with hg
  have hct : (0:ℝ) < c ^ t := Real.rpow_pos_of_pos hc t
  have key : ∀ x ∈ Ioi (0:ℝ), φ (c * x) * x ^ t = g (c * x) := by
    intro x hx
    have hx' : (0:ℝ) ≤ x := le_of_lt hx
    simp only [hg]
    rw [Real.mul_rpow hc.le hx']
    field_simp
  have gi : IntegrableOn g (Ioi 0) := hi.const_mul _
  constructor
  · have := (integrableOn_Ioi_comp_mul_left_iff g 0 hc).mpr (by rwa [mul_zero])
    exact this.congr_fun (fun x hx => (key x hx).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi key, integral_comp_mul_left_Ioi g 0 hc, mul_zero]
    simp only [hg, smul_eq_mul]
    rw [integral_const_mul, hv, Real.rpow_add_one hc.ne']
    field_simp

lemma term_moment (φ : ℝ → ℝ) (a : ℕ → ℝ) (hφ0 : φ 0 = 0) {lam t M : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (hi : IntegrableOn (fun x => φ x * x ^ t) (Ioi 0))
    (hv : ∫ x in Ioi (0:ℝ), φ x * x ^ t = M) (n : ℕ) :
    IntegrableOn (fun x => a n / lam * φ (n * x / lam) * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), a n / lam * φ (n * x / lam) * x ^ t =
      a n * ((n:ℝ) ^ (1 + t))⁻¹ * (lam ^ t * M) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hφ0, Real.zero_rpow (by linarith : (1:ℝ) + t ≠ 0)]
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hc : (0:ℝ) < n / lam := div_pos hn' hlam
    obtain ⟨i1, v1⟩ := scaled hc hi hv
    have e : ∀ x : ℝ, a n / lam * φ (n * x / lam) * x ^ t =
        a n / lam * (φ (n / lam * x) * x ^ t) := by
      intro x
      rw [mul_assoc, show (n:ℝ) * x / lam = n / lam * x by ring]
    simp_rw [e]
    refine ⟨i1.const_mul _, ?_⟩
    rw [integral_const_mul, v1, Real.div_rpow hn'.le hlam.le, Real.rpow_add_one hlam.ne',
      add_comm (1:ℝ) t]
    have h1 : 0 < (n:ℝ) ^ (t + 1) := Real.rpow_pos_of_pos hn' _
    have h2 : 0 < lam ^ t := Real.rpow_pos_of_pos hlam _
    field_simp

lemma theta_moment (φ : ℝ → ℝ) (a : ℕ → ℝ) (hφ0 : φ 0 = 0) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (ha : ∀ n, 0 ≤ a n) (ha1 : a 1 = 1) {lam t M : ℝ} (hlam : 0 < lam) (ht : 0 < t) (hM : 0 < M)
    (hsa : Summable (fun n : ℕ => a n * ((n:ℝ) ^ (1 + t))⁻¹))
    (hi : IntegrableOn (fun x => φ x * x ^ t) (Ioi 0))
    (hv : ∫ x in Ioi (0:ℝ), φ x * x ^ t = M) :
    IntegrableOn (fun x => (∑' n : ℕ, a n / lam * φ (n * x / lam)) * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), (∑' n : ℕ, a n / lam * φ (n * x / lam)) * x ^ t =
      (∑' n : ℕ, a n * ((n:ℝ) ^ (1 + t))⁻¹) * (lam ^ t * M) := by
  set G : ℕ → ℝ → ℝ := fun n x => a n / lam * φ (n * x / lam) * x ^ t with hGdef
  have hG := fun n => term_moment φ a hφ0 hlam ht hi hv n
  have nn : ∀ n, ∀ x ∈ Ioi (0:ℝ), 0 ≤ G n x := fun n x hx => by
    have hx' : (0:ℝ) < x := hx
    exact mul_nonneg (mul_nonneg (div_nonneg (ha n) hlam.le)
      (hφ _ (by positivity))) (Real.rpow_nonneg hx'.le _)
  have vals : (fun n => ∫ x in Ioi (0:ℝ), G n x) =
      fun n => a n * ((n:ℝ) ^ (1 + t))⁻¹ * (lam ^ t * M) := funext fun n => (hG n).2
  have normeq : (fun n => ∫ x in Ioi (0:ℝ), ‖G n x‖) = fun n => ∫ x in Ioi (0:ℝ), G n x :=
    funext fun n => setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => Real.norm_of_nonneg (nn n x hx))
  have hsum : Summable fun n => ∫ x in Ioi (0:ℝ), ‖G n x‖ := by
    rw [normeq, vals]
    exact hsa.mul_right _
  have hs := hasSum_integral_of_summable_integral_norm (fun n => (hG n).1) hsum
  have eqf : (fun x => ∑' n, G n x) = fun x => (∑' n : ℕ, a n / lam * φ (n * x / lam)) * x ^ t := by
    funext x; simp only [hGdef]; rw [tsum_mul_right]
  rw [eqf] at hs
  have val : ∫ x in Ioi (0:ℝ), (∑' n : ℕ, a n / lam * φ (n * x / lam)) * x ^ t =
      (∑' n : ℕ, a n * ((n:ℝ) ^ (1 + t))⁻¹) * (lam ^ t * M) := by
    rw [← hs.tsum_eq, vals, tsum_mul_right]
  refine ⟨Integrable.of_integral_ne_zero ?_, val⟩
  rw [val]
  apply ne_of_gt
  refine mul_pos ?_ (mul_pos (Real.rpow_pos_of_pos hlam _) hM)
  have h1 := hsa.le_tsum 1 (fun j _ => mul_nonneg (ha j)
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  rw [ha1] at h1
  simp only [Nat.cast_one, Real.one_rpow, inv_one, mul_one] at h1
  linarith

lemma construct (h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hn : ∀ x, 0 < x → 0 ≤ h x)
    (hint : IntegrableOn (fun x => h x * x) (Ioi 0))
    (hle : r ≤ ∫ x in Ioi (1:ℝ), h x * (1 + x⁻¹)) :
    ∃ (f g : ℝ → ℂ) (W : ℂ), ‖W‖ = 1 ∧ IntegrableOn f (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f x = W / (x:ℂ) * g x⁻¹) ∧
      (∀ x : ℝ, 1 < x → ‖f x‖ ≤ h x ∧ ‖g x‖ ≤ h x) ∧ (mellin f 1).re = r := by
  have sub : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have meas : AEStronglyMeasurable h (volume.restrict (Ioi (0:ℝ))) := by
    refine (hint.1.mul (measurable_inv.aestronglyMeasurable)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0:ℝ) < x := hx
    simp only [Pi.mul_apply]
    field_simp
  have meas1 : AEStronglyMeasurable h (volume.restrict (Ioi (1:ℝ))) :=
    meas.mono_measure (Measure.restrict_mono sub le_rfl)
  have hI1 : IntegrableOn h (Ioi 1) := by
    refine Integrable.mono' (hint.mono_set sub) meas1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (1:ℝ) < x := hx
    rw [Real.norm_of_nonneg (hn x (by linarith))]
    exact le_mul_of_one_le_right (hn x (by linarith)) hx'.le
  have hI2 : IntegrableOn (fun x => h x * x⁻¹) (Ioi 1) := by
    refine Integrable.mono' hI1 (meas1.mul measurable_inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (1:ℝ) < x := hx
    have h0 := hn x (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg h0 (inv_nonneg.mpr (by linarith)))]
    exact mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ hx'.le)
  set J1 := ∫ x in Ioi (1:ℝ), h x
  set J2 := ∫ x in Ioi (1:ℝ), h x * x⁻¹
  have hJ : ∫ x in Ioi (1:ℝ), h x * (1 + x⁻¹) = J1 + J2 := by
    simp_rw [mul_add, mul_one]
    exact integral_add hI1 hI2
  rw [hJ] at hle
  have hJpos : 0 < J1 + J2 := lt_of_lt_of_le hr hle
  set c := r / (J1 + J2) with hc
  have c0 : 0 ≤ c := div_nonneg hr.le hJpos.le
  have c1 : c ≤ 1 := (div_le_one hJpos).mpr hle
  set k : ℝ → ℝ := (Ioi (1:ℝ)).indicator h with hk
  set F0 : ℝ → ℝ := fun x => k x + x⁻¹ * k x⁻¹ with hF0
  have kint : Integrable k := (integrable_indicator_iff measurableSet_Ioi).mpr hI1
  have kval : ∫ x in Ioi (0:ℝ), k x = J1 := by
    rw [hk, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_of_le_right zero_le_one]
  set G : ℝ → ℝ := (Ioi (1:ℝ)).indicator (fun y => h y * y⁻¹) with hGd
  have Gint : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr hI2
  have Gval : ∫ y in Ioi (0:ℝ), G y = J2 := by
    rw [hGd, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_of_le_right zero_le_one]
  have qeq : ∀ x ∈ Ioi (0:ℝ),
      (|(-1:ℝ)| * x ^ ((-1:ℝ) - 1)) • G (x ^ (-1:ℝ)) = x⁻¹ * k x⁻¹ := by
    intro x hx
    have hx' : (0:ℝ) < x := hx
    rw [Real.rpow_neg_one, show (-1:ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx'.le,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, smul_eq_mul, abs_neg, abs_one,
      one_mul, hGd, hk]
    by_cases hm : x⁻¹ ∈ Ioi (1:ℝ)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      field_simp
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
      simp
  have qint : IntegrableOn (fun x => x⁻¹ * k x⁻¹) (Ioi 0) :=
    ((integrableOn_Ioi_comp_rpow_iff G (by norm_num : (-1:ℝ) ≠ 0)).mpr Gint.integrableOn).congr_fun
      qeq measurableSet_Ioi
  have qval : ∫ x in Ioi (0:ℝ), x⁻¹ * k x⁻¹ = J2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi qeq, integral_comp_rpow_Ioi G (by norm_num), Gval]
  have F0int : IntegrableOn F0 (Ioi 0) := kint.integrableOn.add qint
  have F0val : ∫ x in Ioi (0:ℝ), F0 x = J1 + J2 := by
    rw [hF0, integral_add kint.integrableOn qint, kval, qval]
  have F0big : ∀ x, 1 < x → F0 x = h x := by
    intro x hx
    have hm : x ∈ Ioi (1:ℝ) := hx
    have hm' : x⁻¹ ∉ Ioi (1:ℝ) := fun h' => by
      have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
      exact absurd h' (not_lt.mpr this.le)
    simp only [hF0, hk, Set.indicator_of_mem hm, Set.indicator_of_notMem hm', mul_zero, add_zero]
  have F0small : ∀ x, 1 < x → F0 x⁻¹ = x * h x := by
    intro x hx
    have hm : x ∈ Ioi (1:ℝ) := hx
    have hm' : x⁻¹ ∉ Ioi (1:ℝ) := fun h' => by
      have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
      exact absurd h' (not_lt.mpr this.le)
    simp only [hF0, hk, inv_inv, Set.indicator_of_mem hm, Set.indicator_of_notMem hm', zero_add]
  refine ⟨fun x => ((c * F0 x : ℝ) : ℂ), fun y => ((c * F0 y⁻¹ * y⁻¹ : ℝ) : ℂ), 1, by simp,
    (F0int.const_mul c).ofReal, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    simp only [inv_inv]
    push_cast
    field_simp
  · intro x hx
    have h0 := hn x (by linarith)
    constructor
    · rw [Complex.norm_real, Real.norm_eq_abs, F0big x hx, abs_of_nonneg (mul_nonneg c0 h0)]
      exact mul_le_of_le_one_left h0 c1
    · rw [Complex.norm_real, Real.norm_eq_abs, F0small x hx]
      have hx0 : (0:ℝ) < x := by linarith
      have : c * (x * h x) * x⁻¹ = c * h x := by field_simp
      rw [this, abs_of_nonneg (mul_nonneg c0 h0)]
      exact mul_le_of_le_one_left h0 c1
  · simp only [mellin, sub_self, Complex.cpow_zero, one_smul]
    rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul, F0val, hc]
    field_simp


lemma summable_ideals (F : Type*) [Field F] [NumberField F] {t : ℝ} (ht : 0 < t) :
    LSeriesSummable (fun n => ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) : ℂ))
      ((1 + t : ℝ) : ℂ) := by
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ)) atTop
      (nhds (dedekindZeta_residue F)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ F).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ (fun n => Nat.cast_nonneg _) zero_le_one
    (by rw [Complex.ofReal_re]; linarith)
  exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim)

lemma norm_term_ideals (F : Type*) [Field F] [NumberField F] {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖LSeries.term (fun n => ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) : ℂ))
      ((1 + t : ℝ) : ℂ) n‖ =
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) * ((n:ℝ) ^ (1 + t))⁻¹ := by
  rw [LSeries.norm_term_eq]
  split_ifs with h
  · subst h; simp [Real.zero_rpow (by linarith : (1:ℝ) + t ≠ 0)]
  · rw [Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      div_eq_mul_inv]

lemma summable_real (F : Type*) [Field F] [NumberField F] {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ =>
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) * ((n:ℝ) ^ (1 + t))⁻¹) :=
  (summable_ideals F ht).norm.congr fun n => norm_term_ideals F ht n

lemma zeta_re (F : Type*) [Field F] [NumberField F] {t : ℝ} (ht : 0 < t) :
    (dedekindZeta F (1 + (t:ℂ))).re = ∑' n : ℕ,
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) * ((n:ℝ) ^ (1 + t))⁻¹ := by
  have hx : (1 + (t:ℂ)) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
  have hc : (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) =
      fun n => ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) : ℂ) := by
    funext n; push_cast; rfl
  rw [hx, dedekindZeta, hc, LSeries, Complex.re_tsum (summable_ideals F ht)]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : (1:ℝ) + t ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast n,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_div, Complex.ofReal_re,
      div_eq_mul_inv]

lemma ideals_one (F : Type*) [Field F] [NumberField F] :
    (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 1} : ℝ) = 1 := by
  have : Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 1} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨⊤, Ideal.absNorm_top⟩, fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI)⟩
  simp [this]


lemma kernel_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k x := by
  induction k generalizing x with
  | zero => show 0 ≤ 2 * π * x * exp (-(π * x ^ 2)); positivity
  | succ k ih =>
    show 0 ≤ ∫ y in Ioi (0:ℝ), (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y
    refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
    have hy' : (0:ℝ) < y := hy
    have := ih (div_nonneg hx hy'.le)
    positivity

lemma kernel_zero (k : ℕ) : (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k 0 = 0 := by
  induction k with
  | zero => show 2 * π * 0 * exp (-(π * 0 ^ 2)) = 0; simp
  | succ k ih =>
    show ∫ y in Ioi (0:ℝ), (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k (0 / y) * (2 * π * y * exp (-(π * y ^ 2))) / y = 0
    simp [ih]

end OMA.HeckeTheta2

namespace OMA.HeckeFE2
open Real MeasureTheory Set Filter Topology

lemma g_meas {g : ℝ → ℝ} (hg : ∀ x, g x = 2 * π * x * exp (-(π * x ^ 2))) : Measurable g := by
  have : g = fun x => 2 * π * x * exp (-(π * x ^ 2)) := funext hg
  rw [this]; fun_prop

lemma kern_meas {g : ℝ → ℝ} {κ : ℕ → ℝ → ℝ} (hg : ∀ x, g x = 2 * π * x * exp (-(π * x ^ 2)))
    (h0 : ∀ x, κ 0 x = g x) (hs : ∀ k x, κ (k+1) x = ∫ y in Ioi (0:ℝ), κ k (x / y) * g y / y)
    (k : ℕ) : Measurable (κ k) := by
  induction k with
  | zero => rw [show κ 0 = g from funext h0]; exact g_meas hg
  | succ k ih =>
    have hF : StronglyMeasurable (fun p : ℝ × ℝ => κ k (p.1 / p.2) * g p.2 / p.2) :=
      (((ih.comp (measurable_fst.div measurable_snd)).mul ((g_meas hg).comp measurable_snd)).div
        measurable_snd).stronglyMeasurable
    have := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ))) hF
    rw [show κ (k+1) = fun x => ∫ y, κ k (x / y) * g y / y ∂(volume.restrict (Ioi (0:ℝ))) from
      funext (hs k)]
    exact this.measurable

lemma kern_nonneg {g : ℝ → ℝ} {κ : ℕ → ℝ → ℝ} (hg : ∀ x, g x = 2 * π * x * exp (-(π * x ^ 2)))
    (h0 : ∀ x, κ 0 x = g x) (hs : ∀ k x, κ (k+1) x = ∫ y in Ioi (0:ℝ), κ k (x / y) * g y / y)
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ κ k x := by
  induction k generalizing x with
  | zero => rw [h0, hg]; positivity
  | succ k ih =>
    rw [hs]
    refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
    have hy' : (0:ℝ) < y := hy
    have h1 := ih (div_nonneg hx hy'.le)
    have h2 : 0 ≤ g y := by rw [hg]; positivity
    positivity

lemma kern_zero {g : ℝ → ℝ} {κ : ℕ → ℝ → ℝ} (hg : ∀ x, g x = 2 * π * x * exp (-(π * x ^ 2)))
    (h0 : ∀ x, κ 0 x = g x) (hs : ∀ k x, κ (k+1) x = ∫ y in Ioi (0:ℝ), κ k (x / y) * g y / y)
    (k : ℕ) : κ k 0 = 0 := by
  induction k with
  | zero => rw [h0, hg]; simp
  | succ k ih => rw [hs]; simp [ih]

open OMA.HeckeTheta2

lemma base {g : ℝ → ℝ} (hg : ∀ x, g x = 2 * π * x * exp (-(π * x ^ 2))) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => g x * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), g x * x ^ t = π ^ (-t/2) * Real.Gamma (1 + t/2) := by
  have e : ∀ x ∈ Ioi (0:ℝ), g x * x ^ t = (2 * π) * (x ^ (t + 1) * exp (-π * x ^ (2:ℝ))) := by
    intro x hx
    have hx' : (0:ℝ) < x := hx
    rw [Real.rpow_add_one hx'.ne', Real.rpow_two, hg, neg_mul]
    ring
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := t + 1) (b := π)
    (by linarith) two_pos pi_pos
  constructor
  · exact IntegrableOn.congr_fun (Integrable.const_mul hi (2*π)) (fun x hx => (e x hx).symm)
      measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) pi_pos]
    have h1 : (t + 1 + 1) / 2 = 1 + t/2 := by ring
    have h2 : π ^ (-(t + 1 + 1) / 2) = π ^ (-t/2) * π⁻¹ := by
      rw [show -(t+1+1)/2 = -t/2 + (-1) by ring, Real.rpow_add pi_pos, Real.rpow_neg_one]
    rw [h1, h2]
    field_simp

lemma moments {g : ℝ → ℝ} {κ : ℕ → ℝ → ℝ} (hg : ∀ x, g x = 2 * π * x * exp (-(π * x ^ 2)))
    (h0 : ∀ x, κ 0 x = g x) (hs : ∀ k x, κ (k+1) x = ∫ y in Ioi (0:ℝ), κ k (x / y) * g y / y)
    (k : ℕ) : ∀ t : ℝ, 0 < t →
    IntegrableOn (fun x => κ k x * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), κ k x * x ^ t = (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ (k+1) := by
  induction k with
  | zero =>
    intro t ht
    obtain ⟨h1, h2⟩ := base hg ht
    refine ⟨h1.congr_fun (fun x _ => by rw [h0]) measurableSet_Ioi, ?_⟩
    rw [pow_one, ← h2]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ => by rw [h0])
  | succ k ih =>
    intro t ht
    obtain ⟨hiM, hvM⟩ := ih t ht
    set M := (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ (k+1) with hM
    obtain ⟨hb1, hb2⟩ := base hg ht
    set μ := volume.restrict (Ioi (0:ℝ)) with hμ
    set f : ℝ → ℝ → ℝ := fun x y => κ k (x / y) * g y / y * x ^ t with hf
    have inner : ∀ y : ℝ, 0 < y →
        Integrable (fun x => f x y) μ ∧ ∫ x, f x y ∂μ = M * (g y * y ^ t) := by
      intro y hy
      have hc : 0 < y⁻¹ := inv_pos.mpr hy
      obtain ⟨i1, v1⟩ := scaled hc hiM hvM
      have e : (fun x => f x y) = fun x => (g y / y) * (κ k (y⁻¹ * x) * x ^ t) := by
        funext x
        simp only [hf]
        rw [div_eq_inv_mul x y]
        ring
      rw [e]
      refine ⟨i1.const_mul _, ?_⟩
      rw [integral_const_mul, v1, Real.inv_rpow hy.le, inv_inv, Real.rpow_add_one hy.ne']
      field_simp
    have meas2 : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) := by
      apply Measurable.aestronglyMeasurable
      exact ((((kern_meas hg h0 hs k).comp (measurable_fst.div measurable_snd)).mul
        ((g_meas hg).comp measurable_snd)).div measurable_snd).mul (measurable_fst.pow_const t)
    have hint : Integrable (Function.uncurry f) (μ.prod μ) := by
      rw [integrable_prod_iff' meas2]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact (inner y hy).1
      · have hI : Integrable (fun y => M * (g y * y ^ t)) μ := hb1.const_mul M
        refine hI.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy' : (0:ℝ) < y := hy
        rw [← (inner y hy').2]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : (0:ℝ) < x := hx
        simp only [Function.uncurry_apply_pair]
        have h1 := kern_nonneg hg h0 hs k (div_nonneg hx'.le hy'.le)
        have h2 : 0 ≤ g y := by rw [hg]; positivity
        have h3 : 0 ≤ f x y := by simp only [hf]; positivity
        exact (Real.norm_of_nonneg h3).symm
    have swap := integral_integral_swap hint
    have lhs : (fun x => ∫ y, f x y ∂μ) = fun x => κ (k+1) x * x ^ t := by
      funext x
      simp only [hf]
      rw [integral_mul_const, hs]
    have rhs : ∫ y, ∫ x, f x y ∂μ ∂μ = M * (π ^ (-t/2) * Real.Gamma (1 + t/2)) := by
      rw [← hb2, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => (inner y hy).2)
    refine ⟨?_, ?_⟩
    · have := hint.integral_prod_left
      rw [← lhs]
      exact this
    · calc ∫ x in Ioi (0:ℝ), κ (k+1) x * x ^ t = ∫ x, ∫ y, f x y ∂μ ∂μ := by rw [lhs]
        _ = ∫ y, ∫ x, f x y ∂μ ∂μ := swap
        _ = M * (π ^ (-t/2) * Real.Gamma (1 + t/2)) := rhs
        _ = (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ (k + 1 + 1) := by rw [hM, ← pow_succ]

lemma weighted (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφ0 : φ 0 = 0)
    (c a : ℕ → ℝ) (hca : ∀ n, |c n| ≤ a n) {lam t M : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (hi : IntegrableOn (fun x => φ x * x ^ t) (Ioi 0)) (hv : ∫ x in Ioi (0:ℝ), φ x * x ^ t = M)
    {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) {w : ℝ → ℝ} (hwm : Measurable w)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ x ^ t) (n : ℕ) :
    IntegrableOn (fun x => c n / lam * φ (n * x / lam) * w x) S ∧
    ∫ x in S, ‖c n / lam * φ (n * x / lam) * w x‖ ≤
      ∫ x in S, a n / lam * φ (n * x / lam) * w x ∧
    IntegrableOn (fun x => a n / lam * φ (n * x / lam) * w x) S ∧
    ∫ x in S, a n / lam * φ (n * x / lam) * w x ≤ a n * ((n:ℝ) ^ (1 + t))⁻¹ * (lam ^ t * M) := by
  obtain ⟨ia, va⟩ := term_moment φ a hφ0 hlam ht hi hv n
  have ia' : IntegrableOn (fun x => a n / lam * φ (n * x / lam) * x ^ t) S := ia.mono_set hS0
  have an : 0 ≤ a n := (abs_nonneg _).trans (hca n)
  have pt : ∀ x ∈ S, 0 ≤ φ (n * x / lam) := fun x hx =>
    hφ _ (by have : (0:ℝ) < x := hS0 hx; positivity)
  have measc : ∀ e : ℕ → ℝ,
      AEStronglyMeasurable (fun x => e n / lam * φ (n * x / lam) * w x) (volume.restrict S) :=
    fun e => ((measurable_const.mul (hφm.comp ((measurable_const.mul measurable_id).div_const
      lam))).mul hwm).aestronglyMeasurable
  have boundA : ∀ x ∈ S,
      ‖a n / lam * φ (n * x / lam) * w x‖ ≤ a n / lam * φ (n * x / lam) * x ^ t := by
    intro x hx
    obtain ⟨w0, w1⟩ := hw x hx
    have h1 : 0 ≤ a n / lam * φ (n * x / lam) := mul_nonneg (div_nonneg an hlam.le) (pt x hx)
    rw [Real.norm_of_nonneg (mul_nonneg h1 w0)]
    exact mul_le_mul_of_nonneg_left w1 h1
  have iaw : IntegrableOn (fun x => a n / lam * φ (n * x / lam) * w x) S :=
    Integrable.mono' ia' (measc a) ((ae_restrict_mem hS).mono boundA)
  have boundC : ∀ x ∈ S,
      ‖c n / lam * φ (n * x / lam) * w x‖ ≤ a n / lam * φ (n * x / lam) * w x := by
    intro x hx
    obtain ⟨w0, w1⟩ := hw x hx
    rw [norm_mul, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hlam, abs_of_nonneg (pt x hx), abs_of_nonneg w0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hca n) hlam.le) (pt x hx)) w0
  have icw : IntegrableOn (fun x => c n / lam * φ (n * x / lam) * w x) S :=
    Integrable.mono' iaw (measc c) ((ae_restrict_mem hS).mono boundC)
  refine ⟨icw, setIntegral_mono_on icw.norm iaw hS boundC, iaw, ?_⟩
  rw [← va]
  calc ∫ x in S, a n / lam * φ (n * x / lam) * w x
      ≤ ∫ x in S, a n / lam * φ (n * x / lam) * x ^ t :=
        setIntegral_mono_on iaw ia' hS (fun x hx => (Real.le_norm_self _).trans (boundA x hx))
    _ ≤ ∫ x in Ioi (0:ℝ), a n / lam * φ (n * x / lam) * x ^ t := by
        refine setIntegral_mono_set ia ?_ hS0.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : (0:ℝ) < x := hx
        exact mul_nonneg (mul_nonneg (div_nonneg an hlam.le) (hφ _ (by positivity)))
          (Real.rpow_nonneg hx'.le _)

lemma theta_set (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφ0 : φ 0 = 0)
    (c a : ℕ → ℝ) (hca : ∀ n, |c n| ≤ a n) {lam t M : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (hsa : Summable (fun n : ℕ => a n * ((n:ℝ) ^ (1 + t))⁻¹))
    (hi : IntegrableOn (fun x => φ x * x ^ t) (Ioi 0)) (hv : ∫ x in Ioi (0:ℝ), φ x * x ^ t = M)
    {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) {w : ℝ → ℝ} (hwm : Measurable w)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ x ^ t) :
    HasSum (fun n => ∫ x in S, c n / lam * φ (n * x / lam) * w x)
      (∫ x in S, (∑' n : ℕ, c n / lam * φ (n * x / lam)) * w x) ∧
    |∫ x in S, (∑' n : ℕ, c n / lam * φ (n * x / lam)) * w x| ≤
      ∫ x in S, (∑' n : ℕ, a n / lam * φ (n * x / lam)) * w x := by
  have Wc := fun n => weighted φ hφm hφ hφ0 c a hca hlam ht hi hv hS hS0 hwm hw n
  have aa : ∀ n, |a n| ≤ a n := fun n => le_of_eq (abs_of_nonneg ((abs_nonneg _).trans (hca n)))
  have Wa := fun n => weighted φ hφm hφ hφ0 a a aa hlam ht hi hv hS hS0 hwm hw n
  have nonnegA : ∀ n, 0 ≤ ∫ x in S, a n / lam * φ (n * x / lam) * w x := fun n =>
    setIntegral_nonneg hS fun x hx => by
      have : (0:ℝ) < x := hS0 hx
      exact mul_nonneg (mul_nonneg (div_nonneg ((abs_nonneg _).trans (hca n)) hlam.le)
        (hφ _ (by positivity))) (hw x hx).1
  have sumA : Summable (fun n => ∫ x in S, a n / lam * φ (n * x / lam) * w x) :=
    Summable.of_nonneg_of_le nonnegA (fun n => (Wc n).2.2.2) (hsa.mul_right _)
  have sumC : Summable (fun n => ∫ x in S, ‖c n / lam * φ (n * x / lam) * w x‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (Wc n).2.1) sumA
  have sumAn : Summable (fun n => ∫ x in S, ‖a n / lam * φ (n * x / lam) * w x‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (Wa n).2.1) sumA
  have hsC := hasSum_integral_of_summable_integral_norm (fun n => (Wc n).1) sumC
  have hsA := hasSum_integral_of_summable_integral_norm (fun n => (Wa n).1) sumAn
  have eq : ∀ e : ℕ → ℝ, (fun x => ∑' n : ℕ, e n / lam * φ (n * x / lam) * w x) =
      fun x => (∑' n : ℕ, e n / lam * φ (n * x / lam)) * w x :=
    fun e => funext fun x => tsum_mul_right
  rw [eq c] at hsC
  rw [eq a] at hsA
  refine ⟨hsC, ?_⟩
  rw [← hsC.tsum_eq, ← hsA.tsum_eq]
  have s1 : Summable (fun n => ‖∫ x in S, c n / lam * φ (n * x / lam) * w x‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_integral_le_integral_norm _)
      sumC
  calc |∑' n, ∫ x in S, c n / lam * φ (n * x / lam) * w x|
      = ‖∑' n, ∫ x in S, c n / lam * φ (n * x / lam) * w x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n, ‖∫ x in S, c n / lam * φ (n * x / lam) * w x‖ := norm_tsum_le_tsum_norm s1
    _ ≤ ∑' n, ∫ x in S, a n / lam * φ (n * x / lam) * w x :=
        Summable.tsum_le_tsum (fun n => (norm_integral_le_integral_norm _).trans (Wc n).2.1) s1 sumA

lemma subst (θ : ℝ → ℝ) (W t : ℝ) (hfe : ∀ x : ℝ, 0 < x → θ x⁻¹ = W * x * θ x) :
    ∫ x in Ioc (0:ℝ) 1, θ x * x ^ t = W * ∫ u in Ioi (1:ℝ), θ u * u ^ ((-1:ℝ) - t) := by
  set G : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun x => θ x * x ^ t) with hG
  set F : ℝ → ℝ := (Ici (1:ℝ)).indicator (fun u => W * (θ u * u ^ ((-1:ℝ) - t))) with hF
  have h1 : ∫ x in Ioc (0:ℝ) 1, θ x * x ^ t = ∫ x in Ioi (0:ℝ), G x := by
    rw [hG, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  have h2 := integral_comp_rpow_Ioi G (p := -1) (by norm_num)
  have pw : ∀ u ∈ Ioi (0:ℝ), (|(-1:ℝ)| * u ^ ((-1:ℝ) - 1)) • G (u ^ (-1:ℝ)) = F u := by
    intro u hu
    have hu' : (0:ℝ) < u := hu
    rw [Real.rpow_neg_one, smul_eq_mul, abs_neg, abs_one, one_mul, hG, hF]
    by_cases hu1 : 1 ≤ u
    · have hm : u⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr hu', inv_le_one_of_one_le₀ hu1⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show u ∈ Ici (1:ℝ) from hu1), hfe u hu',
        Real.inv_rpow hu'.le]
      have key : u ^ ((-1:ℝ) - t) = u ^ ((-1:ℝ) - 1) * u * (u ^ t)⁻¹ := by
        rw [← Real.rpow_neg hu'.le, ← Real.rpow_add_one hu'.ne', ← Real.rpow_add hu']
        congr 1; ring
      rw [key]
      ring
    · have hm : u⁻¹ ∉ Ioc (0:ℝ) 1 := fun h => hu1 (by
        have := h.2
        rwa [inv_le_one₀ hu'] at this)
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show u ∉ Ici (1:ℝ) from hu1),
        mul_zero]
  rw [h1, ← h2, setIntegral_congr_fun measurableSet_Ioi pw, hF,
    setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr (Ici_subset_Ioi.mpr zero_lt_one), integral_Ici_eq_integral_Ioi,
    integral_const_mul]

lemma fe_bound (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφ0 : φ 0 = 0)
    (b a : ℕ → ℝ) (hba : ∀ n, |b n| ≤ a n) {lam t M W : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (hW : |W| = 1)
    (hsa : Summable (fun n : ℕ => a n * ((n:ℝ) ^ (1 + t))⁻¹))
    (hi : IntegrableOn (fun x => φ x * x ^ t) (Ioi 0)) (hv : ∫ x in Ioi (0:ℝ), φ x * x ^ t = M)
    (hfe : ∀ x : ℝ, 0 < x → (∑' n : ℕ, b n / lam * φ (n * x⁻¹ / lam)) =
      W * x * ∑' n : ℕ, b n / lam * φ (n * x / lam)) :
    |(∑' n : ℕ, b n * ((n:ℝ) ^ (1 + t))⁻¹) * (lam ^ t * M)| ≤
      (∫ u in Ioi (1:ℝ), (∑' n : ℕ, a n / lam * φ (n * u / lam)) * u ^ t) +
      ∫ u in Ioi (1:ℝ), (∑' n : ℕ, a n / lam * φ (n * u / lam)) * u ^ ((-1:ℝ) - t) := by
  have wt0 : ∀ S : Set ℝ, ∀ x ∈ S, 0 ≤ x → 0 ≤ x ^ t ∧ x ^ t ≤ x ^ t :=
    fun S x _ hx => ⟨Real.rpow_nonneg hx _, le_rfl⟩
  have mt : Measurable (fun x : ℝ => x ^ t) := measurable_id.pow_const t
  have mt2 : Measurable (fun x : ℝ => x ^ ((-1:ℝ) - t)) := measurable_id.pow_const _
  have sIoc : Ioc (0:ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have sIoi : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have wIoc : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ x ^ t ∧ x ^ t ≤ x ^ t := fun x hx => wt0 _ x hx (sIoc hx).le
  have wIoi : ∀ x ∈ Ioi (1:ℝ), 0 ≤ x ^ t ∧ x ^ t ≤ x ^ t := fun x hx => wt0 _ x hx (sIoi hx).le
  have wIoi2 : ∀ x ∈ Ioi (1:ℝ), 0 ≤ x ^ ((-1:ℝ) - t) ∧ x ^ ((-1:ℝ) - t) ≤ x ^ t := by
    intro x hx
    have hx' : (1:ℝ) < x := hx
    refine ⟨Real.rpow_nonneg (by linarith) _, ?_⟩
    exact (Real.rpow_le_one_of_one_le_of_nonpos hx'.le (by linarith)).trans
      (Real.one_le_rpow hx'.le ht.le)
  obtain ⟨hs0, -⟩ := theta_set φ hφm hφ hφ0 b a hba hlam ht hsa hi hv measurableSet_Ioi
    (subset_refl _) mt (fun x hx => wt0 _ x hx (le_of_lt hx))
  obtain ⟨hs1, -⟩ := theta_set φ hφm hφ hφ0 b a hba hlam ht hsa hi hv measurableSet_Ioc sIoc mt wIoc
  obtain ⟨hs2, bd2⟩ := theta_set φ hφm hφ hφ0 b a hba hlam ht hsa hi hv measurableSet_Ioi sIoi mt
    wIoi
  obtain ⟨hs3, bd3⟩ := theta_set φ hφm hφ hφ0 b a hba hlam ht hsa hi hv measurableSet_Ioi sIoi mt2
    wIoi2
  have split : ∀ n : ℕ, ∫ x in Ioi (0:ℝ), b n / lam * φ (n * x / lam) * x ^ t =
      (∫ x in Ioc (0:ℝ) 1, b n / lam * φ (n * x / lam) * x ^ t) +
        ∫ x in Ioi (1:ℝ), b n / lam * φ (n * x / lam) * x ^ t := by
    intro n
    have hint := (term_moment φ b hφ0 hlam ht hi hv n).1
    have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2)
    have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hu]
    exact setIntegral_union hdisj measurableSet_Ioi (hint.mono_set sIoc) (hint.mono_set sIoi)
  have total : (∑' n : ℕ, b n * ((n:ℝ) ^ (1 + t))⁻¹) * (lam ^ t * M) =
      (∫ x in Ioc (0:ℝ) 1, (∑' n : ℕ, b n / lam * φ (n * x / lam)) * x ^ t) +
        ∫ x in Ioi (1:ℝ), (∑' n : ℕ, b n / lam * φ (n * x / lam)) * x ^ t := by
    rw [← tsum_mul_right, ← hs1.tsum_eq, ← hs2.tsum_eq, ← hs1.summable.tsum_add hs2.summable]
    congr 1
    funext n
    rw [← split n, (term_moment φ b hφ0 hlam ht hi hv n).2]
  have sub := subst (fun x => ∑' n : ℕ, b n / lam * φ (n * x / lam)) W t hfe
  rw [total, sub]
  calc |W * (∫ u in Ioi (1:ℝ), (∑' n : ℕ, b n / lam * φ (n * u / lam)) * u ^ ((-1:ℝ) - t)) +
        ∫ x in Ioi (1:ℝ), (∑' n : ℕ, b n / lam * φ (n * x / lam)) * x ^ t|
      ≤ |W * (∫ u in Ioi (1:ℝ), (∑' n : ℕ, b n / lam * φ (n * u / lam)) * u ^ ((-1:ℝ) - t))| +
        |∫ x in Ioi (1:ℝ), (∑' n : ℕ, b n / lam * φ (n * x / lam)) * x ^ t| := abs_add_le _ _
    _ ≤ _ := by
        rw [abs_mul, hW, one_mul, add_comm]
        exact add_le_add bd2 bd3

lemma lseries_re (b : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun n : ℕ => |b n| * ((n:ℝ) ^ (1 + t))⁻¹)) :
    (LSeries (fun n => (b n : ℂ)) ((1 + t : ℝ) : ℂ)).re = ∑' n : ℕ, b n * ((n:ℝ) ^ (1 + t))⁻¹ := by
  have hn : ∀ n : ℕ, ‖LSeries.term (fun n => (b n : ℂ)) ((1 + t : ℝ) : ℂ) n‖ =
      |b n| * ((n:ℝ) ^ (1 + t))⁻¹ := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with h
    · subst h; simp [Real.zero_rpow (by linarith : (1:ℝ) + t ≠ 0)]
    · rw [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
  have hsum : Summable (LSeries.term (fun n => (b n : ℂ)) ((1 + t : ℝ) : ℂ)) :=
    Summable.of_norm (hs.congr fun n => (hn n).symm)
  rw [LSeries, Complex.re_tsum hsum]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Real.zero_rpow (by linarith : (1:ℝ) + t ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast n,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_div, Complex.ofReal_re,
      div_eq_mul_inv]

lemma final_limit (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφ0 : φ 0 = 0)
    (b a : ℕ → ℝ) (hba : ∀ n, |b n| ≤ a n) (ha1 : a 1 = 1) {lam W r : ℝ} (hlam : 0 < lam)
    (hW : |W| = 1) (d : ℕ)
    (hsa : ∀ t : ℝ, 0 < t → Summable (fun n : ℕ => a n * ((n:ℝ) ^ (1 + t))⁻¹))
    (mom : ∀ t : ℝ, 0 < t → IntegrableOn (fun x => φ x * x ^ t) (Ioi 0) ∧
      ∫ x in Ioi (0:ℝ), φ x * x ^ t = (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ d)
    (hfe : ∀ x : ℝ, 0 < x → (∑' n : ℕ, b n / lam * φ (n * x⁻¹ / lam)) =
      W * x * ∑' n : ℕ, b n / lam * φ (n * x / lam))
    (hL : Tendsto (fun t : ℝ => ∑' n : ℕ, b n * ((n:ℝ) ^ (1 + t))⁻¹) (𝓝[>] 0) (𝓝 r)) :
    r ≤ ∫ x in Ioi (1:ℝ), (∑' n : ℕ, a n / lam * φ (n * x / lam)) * (1 + x⁻¹) := by
  have ha : ∀ n, 0 ≤ a n := fun n => (abs_nonneg _).trans (hba n)
  set θ : ℝ → ℝ := fun x => ∑' n : ℕ, a n / lam * φ (n * x / lam) with hθ
  have θm : Measurable θ := Measurable.tsum fun n =>
    measurable_const.mul (hφm.comp ((measurable_const.mul measurable_id).div_const lam))
  have θnn : ∀ x : ℝ, 0 < x → 0 ≤ θ x := fun x hx =>
    tsum_nonneg fun n => mul_nonneg (div_nonneg (ha n) hlam.le) (hφ _ (by positivity))
  -- integrability of θ x * x on (0, ∞)
  have hint1 : IntegrableOn (fun x => θ x * x ^ (1:ℝ)) (Ioi 0) := by
    obtain ⟨hi, hv⟩ := mom 1 one_pos
    have hM : 0 < (π ^ (-(1:ℝ)/2) * Real.Gamma (1 + 1/2)) ^ d :=
      pow_pos (mul_pos (Real.rpow_pos_of_pos pi_pos _) (Real.Gamma_pos_of_pos (by norm_num))) _
    exact (OMA.HeckeTheta2.theta_moment φ a hφ0 hφ ha ha1 hlam one_pos hM (hsa 1 one_pos) hi hv).1
  have bint : IntegrableOn (fun x => θ x * x) (Ioi 1) :=
    (hint1.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun x _ => by simp only [Real.rpow_one]) measurableSet_Ioi
  -- the scalar factor tends to 1
  have hA : Tendsto (fun t : ℝ => π ^ (-t/2) * Real.Gamma (1 + t/2)) (𝓝 0) (𝓝 1) := by
    have c1 : ContinuousAt (fun t : ℝ => π ^ (-t/2)) 0 :=
      (Real.continuousAt_const_rpow pi_ne_zero).comp (by fun_prop)
    have c2 : ContinuousAt (fun t : ℝ => Real.Gamma (1 + t/2)) 0 := by
      refine ContinuousAt.comp (g := Real.Gamma) ?_ (by fun_prop)
      refine (Real.differentiableAt_Gamma fun m h => ?_).continuousAt
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      norm_num at h
      linarith
    have c3 : ContinuousAt (fun t : ℝ => π ^ (-t/2) * Real.Gamma (1 + t/2)) 0 := c1.mul c2
    have c4 := c3.tendsto
    simp only [neg_zero, zero_div, Real.rpow_zero, add_zero, Real.Gamma_one, mul_one] at c4
    exact c4
  have hlamt : Tendsto (fun t : ℝ => lam ^ t) (𝓝 0) (𝓝 1) := by
    simpa using (Real.continuousAt_const_rpow hlam.ne' (b := 0)).tendsto
  have hΦ : Tendsto (fun t : ℝ => (∑' n : ℕ, b n * ((n:ℝ) ^ (1 + t))⁻¹) *
      (lam ^ t * (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ d)) (𝓝[>] 0) (𝓝 (r * (1 * 1 ^ d))) :=
    hL.mul ((hlamt.mul (hA.pow d)).mono_left nhdsWithin_le_nhds)
  rw [one_pow, mul_one, mul_one] at hΦ
  -- the two tail integrals
  have dom : ∀ e : ℝ → ℝ, (∀ t : ℝ, Measurable (fun u : ℝ => u ^ e t)) →
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ u : ℝ, 1 < u → u ^ e t ≤ u) →
      (∀ u : ℝ, 1 < u → Tendsto (fun t => u ^ e t) (𝓝[>] 0) (𝓝 (u ^ e 0))) →
      Tendsto (fun t => ∫ u in Ioi (1:ℝ), θ u * u ^ e t) (𝓝[>] 0)
        (𝓝 (∫ u in Ioi (1:ℝ), θ u * u ^ e 0)) := by
    intro e em ebd elim
    refine tendsto_integral_filter_of_dominated_convergence (fun u => θ u * u) ?_ ?_ bint ?_
    · exact Eventually.of_forall fun t => (θm.mul (em t)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : (1:ℝ) < u := hu
      have h0 := θnn u (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.rpow_nonneg (by linarith) _))]
      exact mul_le_mul_of_nonneg_left (ebd t ht u hu') h0
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact tendsto_const_nhds.mul (elim u hu)
  have rp : ∀ u : ℝ, 1 < u → ∀ e : ℝ → ℝ, Continuous e →
      Tendsto (fun t => u ^ e t) (𝓝[>] 0) (𝓝 (u ^ e 0)) := fun u hu e he =>
    (((Real.continuousAt_const_rpow (by linarith : u ≠ 0)).comp he.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  have hB1 := dom (fun t => t) (fun t => measurable_id.pow_const t)
    (fun t ht u hu => by
      simpa using Real.rpow_le_rpow_of_exponent_le hu.le ht.2.le)
    (fun u hu => rp u hu _ continuous_id)
  have hB2 := dom (fun t => (-1:ℝ) - t) (fun t => measurable_id.pow_const _)
    (fun t ht u hu => (Real.rpow_le_one_of_one_le_of_nonpos hu.le (by linarith [ht.1])).trans hu.le)
    (fun u hu => rp u hu _ (by fun_prop))
  have bound : ∀ᶠ t in 𝓝[>] (0:ℝ),
      |(∑' n : ℕ, b n * ((n:ℝ) ^ (1 + t))⁻¹) *
        (lam ^ t * (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ d)| ≤
      (∫ u in Ioi (1:ℝ), θ u * u ^ t) + ∫ u in Ioi (1:ℝ), θ u * u ^ ((-1:ℝ) - t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨hi, hv⟩ := mom t ht
    exact fe_bound φ hφm hφ hφ0 b a hba hlam ht hW (hsa t ht) hi hv hfe
  have lim := le_of_tendsto_of_tendsto hΦ.abs (hB1.add hB2) bound
  simp only [Real.rpow_zero, mul_one, sub_zero] at lim
  have i1 : IntegrableOn θ (Ioi 1) := by
    refine Integrable.mono' bint θm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (1:ℝ) < u := hu
    rw [Real.norm_of_nonneg (θnn u (by linarith))]
    exact le_mul_of_one_le_right (θnn u (by linarith)) hu'.le
  have i2 : IntegrableOn (fun u => θ u * u⁻¹) (Ioi 1) := by
    refine Integrable.mono' i1 (θm.mul measurable_inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (1:ℝ) < u := hu
    have h0 := θnn u (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg h0 (inv_nonneg.mpr (by linarith)))]
    exact mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ hu'.le)
  have e2 : ∫ u in Ioi (1:ℝ), θ u * u ^ (-1:ℝ) = ∫ u in Ioi (1:ℝ), θ u * u⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi (fun u _ => by rw [Real.rpow_neg_one])
  have e3 : ∫ x in Ioi (1:ℝ), θ x * (1 + x⁻¹) =
      (∫ u in Ioi (1:ℝ), θ u) + ∫ u in Ioi (1:ℝ), θ u * u⁻¹ := by
    simp_rw [mul_add, mul_one]
    exact integral_add i1 i2
  rw [e2] at lim
  rw [e3]
  exact (le_abs_self r).trans lim

end OMA.HeckeFE2

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1
open NumberField Real Module Set MeasureTheory Filter Topology
open scoped NumberField

/-- The quadratic character of a CM field K over its maximal real subfield F, extended to ideals
of F (its value on a prime P is the number of primes of K above P with relative norm P, minus one:
1, -1 or 0 for P split, inert or ramified), summed over the ideals of norm n. These coefficients
are bounded by the ideal counts of F, and their L-series is the quotient of the Dedekind zeta
functions of K and F. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let b : ℕ → ℝ := (fun n : ℕ => ((∑ᶠ I ∈ {I : Ideal (𝓞 F) | Ideal.absNorm I = n}, ((UniqueFactorizationMonoid.normalizedFactors I).map (fun P => (Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 F) Q = P} : ℤ) - 1)).prod : ℤ) : ℝ))
    (∀ n : ℕ, |b n| ≤ (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ)) ∧
    ∀ s : ℝ, 1 < s → dedekindZeta K s = dedekindZeta F s * LSeries (fun n => (b n : ℂ)) s

/-- Hecke's functional equation for the theta series of that character, built with the kernel of
a product of finrank ℚ F Gaussian factors at the scale of the relative discriminant. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let lam := exp (log (|(discr K : ℝ)| / |(discr F : ℝ)|) / 2)
    let b : ℕ → ℝ := (fun n : ℕ => ((∑ᶠ I ∈ {I : Ideal (𝓞 F) | Ideal.absNorm I = n}, ((UniqueFactorizationMonoid.normalizedFactors I).map (fun P => (Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 F) Q = P} : ℤ) - 1)).prod : ℤ) : ℝ))
    let θ : ℝ → ℝ := fun x => ∑' n : ℕ, b n / lam * (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) (finrank ℚ F - 1) (n * x / lam)
    ∃ W : ℝ, |W| = 1 ∧ ∀ x : ℝ, 0 < x → θ x⁻¹ = W * x * θ x

open OMA.HeckeTheta2 OMA.HeckeFE2 in
theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1.H2 := by
  intro hA hB K _ _ _
  obtain ⟨hba, hζ⟩ := hA K
  obtain ⟨W, hW, hfe⟩ := hB K
  have hd : 0 < finrank ℚ (maximalRealSubfield K) := finrank_pos
  have hL : Tendsto (fun t : ℝ => ∑' n : ℕ, (fun n : ℕ => ((∑ᶠ I ∈ {I : Ideal (𝓞 (maximalRealSubfield K)) | Ideal.absNorm I = n}, ((UniqueFactorizationMonoid.normalizedFactors I).map (fun P => (Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 (maximalRealSubfield K)) Q = P} : ℤ) - 1)).prod : ℤ) : ℝ)) n * ((n:ℝ) ^ (1 + t))⁻¹)
      (𝓝[>] 0) (𝓝 (dedekindZeta_residue K / dedekindZeta_residue (maximalRealSubfield K))) := by
    have shift : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝[>] 1) := by
      have h1 : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
        have h := (continuous_add_left (1:ℝ)).tendsto 0
        rwa [add_zero] at h
      refine tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Ioi] at ht ⊢
      linarith
    have tK := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp shift
    have tF := (tendsto_sub_one_mul_dedekindZeta_nhdsGT (maximalRealSubfield K)).comp shift
    have hF0 : ((dedekindZeta_residue (maximalRealSubfield K) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero _)
    have tq := tK.div tF hF0
    have tre := (Complex.continuous_re.tendsto _).comp tq
    rw [← Complex.ofReal_div, Complex.ofReal_re] at tre
    refine tre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ) < t := ht
    have hsum := Summable.of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) (1 + t))))
      (fun n => mul_le_mul_of_nonneg_right (hba n)
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) (1 + t))))
      (summable_real (maximalRealSubfield K) ht')
    refine Eq.trans ?_ (lseries_re _ ht' hsum)
    simp only [Function.comp_apply, Pi.div_apply]
    congr 1
    have hζF : dedekindZeta (maximalRealSubfield K) ((1 + t : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hz := zeta_re (maximalRealSubfield K) ht'
      rw [show (1 + (t:ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; ring, h0, Complex.zero_re] at hz
      have pos := (summable_real (maximalRealSubfield K) ht').le_tsum 1 (fun j _ => mul_nonneg
        (Nat.cast_nonneg _) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      rw [ideals_one] at pos
      simp only [Nat.cast_one, Real.one_rpow, inv_one, mul_one] at pos
      linarith
    have ht0 : ((1 + t : ℝ) : ℂ) - 1 ≠ 0 := by
      push_cast
      simp only [add_sub_cancel_left, ne_eq, Complex.ofReal_eq_zero]
      exact ht'.ne'
    rw [mul_div_mul_left _ _ ht0, hζ (1 + t) (by linarith)]
    field_simp
    simp only [Set.mem_setOf_eq]
  have mom := fun t (ht : (0:ℝ) < t) => moments (g := fun x => 2 * π * x * exp (-(π * x ^ 2)))
    (κ := fun k => (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k) (fun x => rfl) (fun x => rfl) (fun k x => rfl)
    (finrank ℚ (maximalRealSubfield K) - 1) t ht
  exact final_limit ((@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) (finrank ℚ (maximalRealSubfield K) - 1))
    (kern_meas (g := fun x => 2 * π * x * exp (-(π * x ^ 2))) (κ := fun k => (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k)
      (fun x => rfl) (fun x => rfl) (fun k x => rfl) _)
    (fun x hx => kern_nonneg (g := fun x => 2 * π * x * exp (-(π * x ^ 2)))
      (κ := fun k => (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k) (fun x => rfl) (fun x => rfl) (fun k x => rfl) _ hx)
    (kern_zero (g := fun x => 2 * π * x * exp (-(π * x ^ 2))) (κ := fun k => (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k)
      (fun x => rfl) (fun x => rfl) (fun k x => rfl) _)
    _ _ hba (ideals_one _) (exp_pos _) hW (finrank ℚ (maximalRealSubfield K))
    (fun t ht => summable_real _ ht)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := mom t ht
      rw [Nat.sub_add_cancel hd] at h2
      exact ⟨h1, h2⟩)
    (fun x hx => hfe x hx) hL

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1
