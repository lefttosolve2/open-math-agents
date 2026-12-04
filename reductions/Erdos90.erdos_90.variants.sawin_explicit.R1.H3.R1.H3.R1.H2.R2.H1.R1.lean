import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2
import Mathlib

-- Reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1 of the Hecke kernel hypothesis in Sawin's residue bound.
-- Credit: @edwardlee23
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The Hecke kernel hypothesis as one inequality

The target asks for kernels f, g and a nonnegative majorant h with prescribed Mellin moments.
The moments force h, up to a null set, to be the theta series of the ideal counts of the totally
real field F: h(x) = sum over n of a(n)/lam * k(n x/lam), where a(n) is the number of ideals of
norm n, lam = exp(a/2) is the square root of the relative discriminant, and k is the density of a
product of d independent variables with density 2πx·exp(-πx²) (whose moment of order t is
π^(-t/2) Γ(1+t/2)). This file defines that kernel and theta series and proves:

* the moments of h from the moments of k (H1), by Tonelli and the substitution x ↦ (n/lam) x;
* the existence of f, g, W from the single inequality H2,
  res ζ_K / res ζ_F ≤ ∫ over (1, ∞) of h(x) (1 + 1/x) dx.

Conversely H2 follows from the target, since for any admissible f, g the reflection
f(x) = W/x · g(1/x) gives |mellin f 1| ≤ ∫ over (1, ∞) of (|f| + |g(x)|/x) ≤ ∫ over (1, ∞) of
h (1 + 1/x). So H2 is exactly the content of Louboutin's integral representation
(J. Number Theory 85 (2000), 263–282, https://doi.org/10.1006/jnth.2000.2545, equation (21)):
L(1, χ) = ∫ over (1, ∞) of (θ_χ(x) + W θ_χ̄(x)/x) dx with |θ_χ| ≤ h coefficientwise.

Summability of the ideal counts comes from the ideal-counting asymptotics in Mathlib, as in
its proof of the class number formula.
-/


namespace OMA.HeckeTheta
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

end OMA.HeckeTheta

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1
open NumberField Real Module Set MeasureTheory
open scoped NumberField

/-- Moments of the product-of-Gaussians kernel: the kernel for k+1 factors (the k-fold
multiplicative convolution of the density 2πx·exp(-πx²)) has moment of order t equal to the
(k+1)-th power of π^(-t/2) Γ(1+t/2). -/
def H1 : Prop :=
  ∀ (k : ℕ) (t : ℝ), 0 < t →
    IntegrableOn (fun x => (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k x * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k x * x ^ t =
      (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ (k+1)

/-- Louboutin's bound for the relative residue by the tail integral of the theta series of
the ideal counts of the maximal real subfield F, at the scale of the relative discriminant. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    dedekindZeta_residue K / dedekindZeta_residue (maximalRealSubfield K) ≤
      ∫ x in Ioi (1:ℝ), (∑' n : ℕ,
        (Nat.card {I : Ideal (𝓞 (maximalRealSubfield K)) // Ideal.absNorm I = n} : ℝ) /
          exp (log (|(discr K : ℝ)| / |(discr (maximalRealSubfield K) : ℝ)|) / 2) *
          (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) (finrank ℚ (maximalRealSubfield K) - 1)
            (n * x / exp (log (|(discr K : ℝ)| / |(discr (maximalRealSubfield K) : ℝ)|) / 2))) *
        (1 + x⁻¹)

open OMA.HeckeTheta in
theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2.H1 := by
  intro mom core K _ _ _ F d a
  have hd : 0 < d := finrank_pos
  set lam := exp (a/2) with hlamd
  have hlam : 0 < lam := exp_pos _
  set A : ℕ → ℝ := fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) with hA
  set φ : ℝ → ℝ := (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) (d - 1) with hφ
  have hr : 0 < dedekindZeta_residue K / dedekindZeta_residue F :=
    div_pos (dedekindZeta_residue_pos K) (dedekindZeta_residue_pos F)
  have mom' : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun x : ℝ => (∑' n : ℕ, A n / lam * φ (n * x / lam)) * x^t) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), (∑' n : ℕ, A n / lam * φ (n * x / lam)) * x^t) =
        exp (a*t/2) * (π^(-t/2)*Real.Gamma (1+t/2))^d * (dedekindZeta F (1+(t:ℂ))).re := by
    intro t ht
    obtain ⟨hi, hv⟩ := mom (d - 1) t ht
    have hA' : 0 < π ^ (-t/2) * Real.Gamma (1 + t/2) :=
      mul_pos (Real.rpow_pos_of_pos pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
    obtain ⟨i2, v2⟩ := theta_moment φ A (kernel_zero _) (fun x hx => kernel_nonneg _ hx)
      (fun n => Nat.cast_nonneg _) (ideals_one F) hlam ht (pow_pos hA' _) (summable_real F ht) hi hv
    refine ⟨i2, ?_⟩
    rw [v2, zeta_re F ht, Nat.sub_add_cancel hd, hlamd, ← Real.exp_mul,
      show a / 2 * t = a * t / 2 by ring]
    ring
  have hnn : ∀ x : ℝ, 0 < x → 0 ≤ ∑' n : ℕ, A n / lam * φ (n * x / lam) := fun x hx =>
    tsum_nonneg fun n => mul_nonneg (div_nonneg (Nat.cast_nonneg _) hlam.le)
      (kernel_nonneg _ (by positivity))
  have hint : IntegrableOn (fun x => (∑' n : ℕ, A n / lam * φ (n * x / lam)) * x) (Ioi 0) :=
    (mom' 1 one_pos).1.congr_fun (fun x _ => by simp only [Real.rpow_one]) measurableSet_Ioi
  obtain ⟨f, g, W, hW, hfi, hrefl, hdom, hmel⟩ :=
    construct (fun x => ∑' n : ℕ, A n / lam * φ (n * x / lam)) hr hnn hint (core K)
  exact ⟨f, g, fun x => ∑' n : ℕ, A n / lam * φ (n * x / lam), W, hW, hfi, hrefl, hnn, hdom,
    hmel, mom'⟩

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1
