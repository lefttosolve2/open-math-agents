import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H3 (Finite-Degree Line Deficit, 28 ≤ n ≤ 255)

Following Teng Zhang (arXiv:2611.12830, Section 7, Proposition `prop:finite-line` and Lemma
`lem:ordered-radii`), we reduce the affine-line Cauchy–Crofton inverse-line deficit bound `> 4/5`
for all finite degrees `28 ≤ n ≤ 255` into four self-contained hypotheses, while proving the full
affine target-line normalization, Maclaurin and Newton-identity coefficient induction, three-way
derivative disk bounds, and Euler critical-value confinement directly in this module:

1. **Affine target-line reduction (`affine_line_slice_reduction`)**:
   Reduces any affine target line `(w₀, ψ)` to the real axis `(0, 0)` while preserving monicity,
   degree `n`, centering `coeff (n - 1) = 0`, and critical-value diameter `2`.
2. **Maclaurin and Newton-identity coefficient induction (`coeff_bound_of_moment_bounds`)**:
   Proves Newton's identities directly over `ℂ` via telescoping `Finset.powersetCard` sums and
   combines them with Maclaurin's symmetric-mean inequality to bound `‖G_k.coeff (m - j)‖ ≤ g j`
   and `‖G.coeff (n - j)‖ ≤ (n.choose j / m.choose j) * g j` for all `0 ≤ j ≤ m`.
3. **Three-way derivative disk bound (`deriv_disk_bound_of_three_options`)**:
   Proves `‖G_k.eval z‖ ≤ B` on `‖z‖ ≤ √(s² + H²)` from any of the three elementary bounds
   (triangle inequality on coefficients, AM–GM on `‖z - ξ_i‖`, or centered AM–GM on `‖z - ξ_i‖²`).
4. **Euler critical-value confinement (`critical_value_bound_of_disk`)**:
   Using `G(ζ) - (ζ / n) G'(ζ) = G(ζ)` at any critical point `ζ` inside `‖ζ‖ < r` together with
   the Lipschitz bound on `Q = G - T`, proves `‖G(ζ) - Q(0)‖ ≤ Y₀ < 1`, contradicting critical-value
   diameter `2`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

section PeriodicSliceInvariance

lemma integral_comp_neg_real (f : ℝ → ℝ) :
    (∫ h : ℝ, f (-h)) = ∫ h : ℝ, f h := by
  have mp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have emb := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have h := mp.setIntegral_preimage_emb emb f Set.univ
  simpa [Measure.restrict_univ] using h

lemma Ioo_split_ae_eq {P c : ℝ} (hc0 : 0 < c) (hcP : c < P) :
    (Set.Ioo 0 c ∪ Set.Ioo c P : Set ℝ) =ᵐ[volume] Set.Ioo 0 P := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have hsub : (Set.Ioo 0 c ∪ Set.Ioo c P) \ Set.Ioo 0 P = ∅ := by
      ext x
      constructor
      · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
        · exact hnot ⟨h1, by linarith⟩
        · exact hnot ⟨by linarith, h2⟩
      · rintro ⟨⟩
    simp [hsub]
  · apply measure_mono_null (t := ({c} : Set ℝ))
    · rintro x ⟨⟨hx0, hxP⟩, hnot⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hx0, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hxP⟩)
    · simp

lemma integral_Ioo_periodic_add_unit {P : ℝ} (_hP : 0 < P) (φ : ℝ → ℝ)
    (hper : Function.Periodic φ P) {r : ℝ} (hr0 : 0 ≤ r) (hrP : r < P) :
    (∫ θ in Set.Ioo 0 P, φ (θ + r)) = ∫ θ in Set.Ioo 0 P, φ θ := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp
  · have hPr0 : 0 < P - r := by linarith
    have hPrP : P - r < P := by linarith
    have hae1 := Ioo_split_ae_eq hPr0 hPrP
    have hae2 := Ioo_split_ae_eq hrpos hrP
    have hdisj1 : Disjoint (Set.Ioo 0 (P - r)) (Set.Ioo (P - r) P) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
    have hdisj2 : Disjoint (Set.Ioo 0 r) (Set.Ioo r P) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
    have mp1 := measurePreserving_add_right (volume : Measure ℝ) r
    have emb1 := (MeasurableEquiv.addRight r).measurableEmbedding
    have hpre1 : (fun x : ℝ => x + r) ⁻¹' Set.Ioo r P = Set.Ioo 0 (P - r) := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;>
        exact ⟨by linarith, by linarith⟩
    have hint1 : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 (P - r)) ↔
        IntegrableOn φ (Set.Ioo r P) := by
      rw [← hpre1]; exact mp1.integrableOn_comp_preimage emb1
    have hset1 : (∫ θ in Set.Ioo 0 (P - r), φ (θ + r)) = ∫ y in Set.Ioo r P, φ y := by
      rw [← hpre1]; exact mp1.setIntegral_preimage_emb emb1 φ (Set.Ioo r P)
    have mp2 := measurePreserving_add_right (volume : Measure ℝ) (r - P)
    have emb2 := (MeasurableEquiv.addRight (r - P)).measurableEmbedding
    have hpre2 : (fun x : ℝ => x + (r - P)) ⁻¹' Set.Ioo 0 r = Set.Ioo (P - r) P := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;>
        exact ⟨by linarith, by linarith⟩
    have hfun2 : (fun θ : ℝ => φ (θ + r)) = (fun θ : ℝ => φ (θ + (r - P))) := by
      funext θ
      have hp := hper (θ + (r - P))
      have heq : θ + (r - P) + P = θ + r := by ring
      rw [heq] at hp
      exact hp
    have hint2 : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo (P - r) P) ↔
        IntegrableOn φ (Set.Ioo 0 r) := by
      rw [hfun2, ← hpre2]; exact mp2.integrableOn_comp_preimage emb2
    have hset2 : (∫ θ in Set.Ioo (P - r) P, φ (θ + r)) = ∫ y in Set.Ioo 0 r, φ y := by
      rw [hfun2, ← hpre2]; exact mp2.setIntegral_preimage_emb emb2 φ (Set.Ioo 0 r)
    have hint_iff : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 P) ↔
        IntegrableOn φ (Set.Ioo 0 P) := by
      rw [← integrableOn_congr_set_ae hae1, integrableOn_union, hint1, hint2,
        ← integrableOn_congr_set_ae hae2, integrableOn_union, and_comm]
    by_cases hint : IntegrableOn φ (Set.Ioo 0 P)
    · have hint_shift : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 P) := hint_iff.mpr hint
      have hi12 : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 (P - r)) ∧
          IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo (P - r) P) := by
        rwa [← integrableOn_congr_set_ae hae1, integrableOn_union] at hint_shift
      have hj12 : IntegrableOn φ (Set.Ioo 0 r) ∧ IntegrableOn φ (Set.Ioo r P) := by
        rwa [← integrableOn_congr_set_ae hae2, integrableOn_union] at hint
      rw [← setIntegral_congr_set hae1, setIntegral_union hdisj1 measurableSet_Ioo hi12.1 hi12.2,
        hset1, hset2, add_comm, ← setIntegral_union hdisj2 measurableSet_Ioo hj12.1 hj12.2,
        setIntegral_congr_set hae2]
    · have hnot_shift : ¬ IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 P) :=
        fun h => hint (hint_iff.mp h)
      rw [MeasureTheory.integral_undef hnot_shift, MeasureTheory.integral_undef hint]

lemma integral_Ioo_periodic_add {P : ℝ} (hP : 0 < P) (φ : ℝ → ℝ)
    (hper : Function.Periodic φ P) (α : ℝ) :
    (∫ θ in Set.Ioo 0 P, φ (θ + α)) = ∫ θ in Set.Ioo 0 P, φ θ := by
  let m : ℤ := ⌊α / P⌋
  let r : ℝ := α - (m : ℝ) * P
  have hr0 : 0 ≤ r := by
    have h1 : (m : ℝ) ≤ α / P := Int.floor_le (α / P)
    have h2 : (m : ℝ) * P ≤ α := (le_div_iff₀ hP).mp h1
    dsimp [r]; linarith
  have hrP : r < P := by
    have h1 : α / P < (m : ℝ) + 1 := Int.lt_floor_add_one (α / P)
    have h2 : α < ((m : ℝ) + 1) * P := (div_lt_iff₀ hP).mp h1
    dsimp [r]; linarith
  have hfun : (fun θ : ℝ => φ (θ + α)) = (fun θ : ℝ => φ (θ + r)) := by
    funext θ
    have hm := hper.int_mul m (θ + r)
    have heq : θ + r + (m : ℝ) * P = θ + α := by dsimp [r]; ring
    rw [heq] at hm
    exact hm
  rw [hfun]
  exact integral_Ioo_periodic_add_unit hP φ hper hr0 hrP

lemma ncard_neg_preimage (Q : ℝ → Prop) :
    {x : ℝ | Q (-x)}.ncard = {x : ℝ | Q x}.ncard := by
  have heq : {x : ℝ | Q (-x)} = Neg.neg '' {x : ℝ | Q x} := by
    ext x
    change Q (-x) ↔ x ∈ Neg.neg '' {y : ℝ | Q y}
    rw [Set.mem_image]
    exact ⟨fun h => ⟨-x, h, neg_neg x⟩, fun ⟨y, hy, hyx⟩ => by rwa [← hyx, neg_neg]⟩
  rw [heq, Set.ncard_image_of_injective _ neg_injective]

lemma affine_line_slice_reduction {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X]) (hF : F.Monic)
    (hdF : F.natDegree = n) (hcF : F.coeff (n - 1) = 0)
    (hmax : ∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2)
    (w₀ : ℂ) (ψ : ℝ) :
    ∃ G : ℂ[X], G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      (∃ x y : ℂ, G.derivative.IsRoot x ∧ G.derivative.IsRoot y ∧ ‖G.eval x - G.eval y‖ = 2) ∧
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
          (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) =
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : 0 < n := by omega
  have hnR0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let α : ℝ := ψ / (n : ℝ)
  let u : ℂ := Complex.exp (-(ψ : ℂ) * Complex.I)
  let v : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [show -(ψ : ℂ) * Complex.I = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-ψ)
  have hv_norm : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu_norm
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv_norm
  have hvn : u * v ^ n = 1 := by
    dsimp [u, v, α]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp0 : -(ψ : ℂ) * Complex.I + (n : ℕ) * (((ψ / (n : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
      have hnC0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      push_cast
      field_simp
      ring
    rw [hexp0, Complex.exp_zero]
  let G : ℂ[X] := C u * (F - C w₀).comp (C v * X)
  have hFw_deg : (F - C w₀).natDegree = n := by
    rw [natDegree_sub_C, hdF]
  have hFw_lc : (F - C w₀).leadingCoeff = 1 := by
    have hlt : (C w₀).degree < F.degree :=
      degree_C_le.trans_lt (by rw [degree_eq_natDegree hF.ne_zero, hdF]; exact_mod_cast hn_pos)
    rw [leadingCoeff_sub_of_degree_lt hlt, hF.leadingCoeff]
  have hCvX_deg : (C v * X).natDegree = 1 := natDegree_C_mul_X v hv0
  have hG_deg : G.natDegree = n := by
    dsimp [G]
    rw [natDegree_C_mul hu0, natDegree_comp, hFw_deg, hCvX_deg, mul_one]
  have hG_monic : G.Monic := by
    change G.leadingCoeff = 1
    dsimp [G]
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hCvX_deg]; exact one_ne_zero),
      hFw_lc, hFw_deg, leadingCoeff_C_mul_X, one_mul, hvn]
  have hG_center : G.coeff (n - 1) = 0 := by
    dsimp [G]
    rw [coeff_C_mul, (F - C w₀).comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
    have hsum0 : ∑ i ∈ (F - C w₀).support,
        (C ((F - C w₀).coeff i) * (C v * X) ^ i).coeff (n - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
      split_ifs with hi
      · subst hi
        have hn1 : n - 1 ≠ 0 := by omega
        simp [coeff_sub, coeff_C, hn1, hcF]
      · ring
    rw [hsum0, mul_zero]
  have hG_eval : ∀ z : ℂ, G.eval z = u * (F.eval (v * z) - w₀) := by
    intro z
    simp [G, eval_comp]
  have hG_deriv_root : ∀ z : ℂ, G.derivative.IsRoot z ↔ F.derivative.IsRoot (v * z) := by
    intro z
    have hder : G.derivative = C (u * v) * F.derivative.comp (C v * X) := by
      dsimp [G]
      rw [derivative_C_mul, derivative_comp, derivative_sub, derivative_C, sub_zero,
        derivative_C_mul, derivative_X, mul_one, C_mul, mul_assoc]
    simp only [IsRoot.def, hder, eval_mul, eval_C, eval_comp, eval_X, mul_eq_zero,
      mul_ne_zero hu0 hv0, false_or]
  obtain ⟨x₀, y₀, hx₀, hy₀, hdist₀⟩ := hmax
  have hG_max : ∃ x y : ℂ, G.derivative.IsRoot x ∧ G.derivative.IsRoot y ∧
      ‖G.eval x - G.eval y‖ = 2 := by
    refine ⟨v⁻¹ * x₀, v⁻¹ * y₀, ?_, ?_, ?_⟩
    · rw [hG_deriv_root, mul_inv_cancel_left₀ hv0]; exact hx₀
    · rw [hG_deriv_root, mul_inv_cancel_left₀ hv0]; exact hy₀
    · rw [hG_eval, hG_eval, mul_inv_cancel_left₀ hv0, mul_inv_cancel_left₀ hv0]
      have hsub : u * (F.eval x₀ - w₀) - u * (F.eval y₀ - w₀) = u * (F.eval x₀ - F.eval y₀) := by
        ring
      rw [hsub, norm_mul, hu_norm, one_mul, hdist₀]
  refine ⟨G, hG_monic, hG_deg, hG_center, hG_max, ?_⟩
  let Φ : ℝ → ℝ := fun θ => ∫ h : ℝ, ((n : ℝ) -
    (({x : ℝ | (u * (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))
  have hΦ_per : Function.Periodic Φ Real.pi := by
    intro θ
    dsimp only [Φ]
    have hpt : ∀ h : ℝ,
        {x : ℝ | (u * (F.eval (Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}.ncard =
        {x : ℝ | (u * (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I)) - w₀)).im = 0}.ncard := by
      intro h
      have hexp : ∀ x : ℝ,
          Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * (((-x : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) := by
        intro x
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      simp_rw [hexp]
      exact ncard_neg_preimage (fun x : ℝ =>
        (u * (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I)) - w₀)).im = 0)
    simp_rw [hpt]
    exact integral_comp_neg_real (fun h : ℝ => (n : ℝ) -
      (({x : ℝ | (u * (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))
  have hG_slice : ∀ θ : ℝ,
      (∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) = Φ (θ + α) := by
    intro θ
    dsimp only [Φ]
    congr 1; funext h; congr 1; congr 1; congr 1; ext x
    change (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ↔
      (u * (F.eval (Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0
    rw [hG_eval]
    have hvrot : v * (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) =
        Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) := by
      dsimp [v]
      rw [← mul_assoc]
      congr 1
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hvrot]
  simp_rw [hG_slice]
  rw [integral_Ioo_periodic_add Real.pi_pos Φ hΦ_per α]

end PeriodicSliceInvariance

section MaclaurinAndHighPart

lemma esymm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) :
    0 ≤ ∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i :=
  Finset.sum_nonneg fun _ ht =>
    Finset.prod_nonneg fun i hi => ha i ((Finset.mem_powersetCard.mp ht).1 hi)

lemma esymm_insert_succ {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {i : ι} (hi : i ∉ s) (k : ℕ) :
    (∑ t ∈ (insert i s).powersetCard (k + 1), ∏ l ∈ t, a l) =
      (∑ t ∈ s.powersetCard (k + 1), ∏ l ∈ t, a l) +
        a i * ∑ t ∈ s.powersetCard k, ∏ l ∈ t, a l := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert i)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hnot : i ∉ u := fun h => hi ((Finset.mem_powersetCard.mp hu1).1 h)
    rcases Finset.mem_image.mp hu2 with ⟨t, _, rfl⟩
    exact hnot (Finset.mem_insert_self i t)
  rw [Finset.powersetCard_succ_insert hi, show k.succ = k + 1 from rfl,
    Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hit : i ∉ t := fun h => hi ((Finset.mem_powersetCard.mp ht).1 h)
    exact Finset.prod_insert hit
  · intro t₁ ht₁ t₂ ht₂ heq
    have hit₁ : i ∉ t₁ := fun h => hi ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hit₂ : i ∉ t₂ := fun h => hi ((Finset.mem_powersetCard.mp ht₂).1 h)
    have h1 := congrArg (fun u : Finset ι => u.erase i) heq
    simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h1

lemma esymm_erase_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (k : ℕ) :
    (∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      (((s.card - k : ℕ) : ℝ)) * ∑ t ∈ s.powersetCard k, ∏ l ∈ t, a l := by
  have h1 : ∀ i ∈ s,
      (∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ∑ t ∈ s.powersetCard k, if i ∉ t then ∏ l ∈ t, a l else 0 := by
    intro i _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext t
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
      exact ⟨fun ⟨⟨hts, hit⟩, hc⟩ => ⟨⟨hts, hc⟩, hit⟩,
             fun ⟨⟨hts, hc⟩, hit⟩ => ⟨⟨hts, hit⟩, hc⟩⟩
    · intros; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
  have hfil : s.filter (fun i => i ∉ t) = s \ t := by
    ext i; simp [Finset.mem_sdiff]
  have hsub : (∑ x ∈ s, if x ∉ t then ∏ l ∈ t, a l else 0) =
      ((s \ t).card : ℝ) * ∏ l ∈ t, a l := by
    rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]
  rw [hsub, Finset.card_sdiff, Finset.inter_eq_left.mpr hts, htc]

lemma esymm_weighted_erase_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (k : ℕ) :
    (∑ i ∈ s, a i * ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ((k + 1 : ℕ) : ℝ) * ∑ u ∈ s.powersetCard (k + 1), ∏ l ∈ u, a l := by
  have h1 : ∀ i ∈ s,
      a i * (∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ∑ u ∈ s.powersetCard (k + 1), if i ∈ u then ∏ l ∈ u, a l else 0 := by
    intro i hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => insert i t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
      have hit : i ∉ t := (Finset.subset_erase.mp hts).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset hi (Finset.subset_erase.mp hts).1,
        by rw [Finset.card_insert_of_notMem hit, htc]⟩, Finset.mem_insert_self i t⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hit₁ : i ∉ t₁ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht₁).1).2
      have hit₂ : i ∉ t₂ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht₂).1).2
      have h' := congrArg (fun u : Finset ι => u.erase i) heq
      simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h'
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hu
      obtain ⟨⟨hus, huc⟩, hiu⟩ := hu
      refine ⟨u.erase i, ?_, Finset.insert_erase hiu⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase i hus, by rw [Finset.card_erase_of_mem hiu, huc]; omega⟩
    · intro t ht
      have hit : i ∉ t := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht).1).2
      rw [Finset.prod_insert hit]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨hus, huc⟩ := Finset.mem_powersetCard.mp hu
  have hsub : (∑ i ∈ s, if i ∈ u then ∏ l ∈ u, a l else 0) =
      (u.card : ℝ) * ∏ l ∈ u, a l := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hus,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsub, huc]

lemma esymm_erase_diff {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) :
    (∑ t ∈ (s.erase i).powersetCard (k + 1), ∏ l ∈ t, a l) -
      (∑ t ∈ (s.erase j).powersetCard (k + 1), ∏ l ∈ t, a l) =
      (a j - a i) * ∑ t ∈ ((s.erase i).erase j).powersetCard k, ∏ l ∈ t, a l := by
  have hji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hij' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have h1 := esymm_insert_succ ((s.erase i).erase j) a (Finset.notMem_erase j (s.erase i)) k
  have h2 := esymm_insert_succ ((s.erase j).erase i) a (Finset.notMem_erase i (s.erase j)) k
  rw [Finset.insert_erase hji] at h1
  rw [Finset.insert_erase hij', Finset.erase_right_comm] at h2
  linear_combination h1 - h2

lemma esymm_mean_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) (hk : k ≤ s.card) :
    (∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i) ≤
      (s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ s.card := by omega
    have hkR : (k : ℝ) ≤ s.card := Nat.cast_le.mpr hk'
    have hi := ih hk'
    let e : ι → ℝ := fun i => ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l
    have hp : ∀ i ∈ s, ∀ j ∈ s, (a i - a j) * (e i - e j) ≤ 0 := by
      intro i his j hjs
      by_cases hij : i = j
      · subst hij; simp
      · cases k with
        | zero => simp [e]
        | succ k' =>
          dsimp only [e]
          rw [esymm_erase_diff s a his hjs hij k']
          have hnn := esymm_nonneg ((s.erase i).erase j) a
            (fun l hl => ha l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))) k'
          nlinarith [mul_nonneg (sq_nonneg (a i - a j)) hnn]
    have hcov0 := Finset.sum_nonpos fun i his => Finset.sum_nonpos fun j hjs => hp i his j hjs
    have hcov_id : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) * (e i - e j)) =
        2 * ((s.card : ℝ) * (∑ i ∈ s, a i * e i) - (∑ i ∈ s, a i) * (∑ i ∈ s, e i)) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring_nf
      rw [← Finset.mul_sum]
      ring
    rw [hcov_id] at hcov0
    have hcov : (s.card : ℝ) * (∑ i ∈ s, a i * e i) ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, e i) := by
      linarith
    dsimp only [e] at hcov
    rw [esymm_weighted_erase_sum s a k, esymm_erase_sum s a k] at hcov
    push_cast [Nat.cast_sub hk'] at hcov
    have hchoose : ((k : ℝ) + 1) * (s.card.choose (k + 1) : ℝ) =
        ((s.card : ℝ) - k) * (s.card.choose k : ℝ) := by
      have hc := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq s.card k)
      push_cast [Nat.cast_sub hk'] at hc
      linarith
    have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg (sub_nonneg.mpr hkR) hS)
    have hstep : (s.card : ℝ) * (((k : ℝ) + 1) * ∑ u ∈ s.powersetCard (k + 1), ∏ l ∈ u, a l) ≤
        ((s.card : ℝ) - k) * (∑ i ∈ s, a i) *
          ((s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k) := by
      nlinarith
    have hrhs : ((s.card : ℝ) - k) * (∑ i ∈ s, a i) *
        ((s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k) =
        (s.card : ℝ) * ((k : ℝ) + 1) *
          ((s.card.choose (k + 1) : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ (k + 1)) := by
      rw [pow_succ]
      have h1 : (s.card : ℝ) * ((k : ℝ) + 1) *
          ((s.card.choose (k + 1) : ℝ) * (((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k *
            ((∑ i ∈ s, a i) / (s.card : ℝ)))) =
          (((k : ℝ) + 1) * (s.card.choose (k + 1) : ℝ)) * (∑ i ∈ s, a i) *
            ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k := by
        field_simp
      rw [h1, hchoose]
      ring
    have hpos : 0 < (s.card : ℝ) * ((k : ℝ) + 1) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith

lemma monic_coeff_eq_powersetCard {m : ℕ} (p : ℂ[X]) (hp : p.Monic) (_hdeg : p.natDegree = m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots) (j : ℕ) (hj : j ≤ m) :
    p.coeff (m - j) = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, (-ξ i) := by
  have hfac : p = ∏ i : Fin m, (X - C (ξ i)) := by
    have hs := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    rw [← hξ, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn] at hs
    exact hs
  rw [hfac]
  have hexp : (∏ i ∈ (Finset.univ : Finset (Fin m)), (C (-ξ i) + X)) =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
        C (∏ i ∈ t, (-ξ i)) * X ^ (m - t.card) := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    have hcard : ((Finset.univ : Finset (Fin m)) \ t).card = m - t.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ t),
        Finset.card_univ, Fintype.card_fin]
    rw [← map_prod C, Finset.prod_const, hcard]
  have hrew : (∏ i : Fin m, (X - C (ξ i))) =
      ∏ i ∈ (Finset.univ : Finset (Fin m)), (C (-ξ i) + X) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [map_neg, sub_eq_add_neg, add_comm]
  rw [hrew, hexp, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_powersetCard]
    have htle : t.card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ t
    omega
  · intros; rfl

lemma centered_roots_sum_zero {m : ℕ} (hm : 1 ≤ m) (p : ℂ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = m) (hc : p.coeff (m - 1) = 0)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots) :
    (∑ i : Fin m, ξ i) = 0 := by
  have h1 := monic_coeff_eq_powersetCard p hp hdeg ξ hξ 1 hm
  rw [hc, Finset.powersetCard_one, Finset.sum_map] at h1
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Finset.sum_neg_distrib,
    eq_comm, neg_eq_zero] at h1
  exact h1

lemma monic_coeff_root_mean_bound {m : ℕ} (hm : 0 < m) (p : ℂ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = m) (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots)
    (j : ℕ) (hj : j ≤ m) :
    ‖p.coeff (m - j)‖ ≤ (m.choose j : ℝ) * ((∑ i : Fin m, ‖ξ i‖) / (m : ℝ)) ^ j := by
  rw [monic_coeff_eq_powersetCard p hp hdeg ξ hξ j hj]
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  calc ‖∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, (-ξ i)‖
      ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ‖∏ i ∈ t, (-ξ i)‖ :=
        norm_sum_le _ _
    _ = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, ‖ξ i‖ := by
        apply Finset.sum_congr rfl
        intro t _
        rw [norm_prod]
        exact Finset.prod_congr rfl fun i _ => norm_neg (ξ i)
    _ ≤ (m.choose j : ℝ) * ((∑ i : Fin m, ‖ξ i‖) / (m : ℝ)) ^ j := by
        simpa [Fintype.card_fin] using
          esymm_mean_bound (Finset.univ : Finset (Fin m)) hs (fun i => ‖ξ i‖)
            (fun i _ => norm_nonneg _) j (by simpa [Fintype.card_fin] using hj)

lemma descFactorial_choose_comm (n k j : ℕ) :
    (n - j).descFactorial k * n.choose j = n.descFactorial k * (n - k).choose j := by
  have h1 := Nat.descFactorial_mul_descFactorial (k := j) (m := j + k) (n := n) (by omega)
  have h2 := Nat.descFactorial_mul_descFactorial (k := k) (m := j + k) (n := n) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at h1 h2
  rw [Nat.descFactorial_eq_factorial_mul_choose n j] at h1
  rw [Nat.descFactorial_eq_factorial_mul_choose (n - k) j] at h2
  apply Nat.mul_left_cancel (Nat.factorial_pos j)
  calc j.factorial * ((n - j).descFactorial k * n.choose j)
      = (n - j).descFactorial k * (j.factorial * n.choose j) := by ring
    _ = n.descFactorial (j + k) := h1
    _ = (j.factorial * (n - k).choose j) * n.descFactorial k := h2.symm
    _ = j.factorial * (n.descFactorial k * (n - k).choose j) := by ring

lemma monicIteratedDerivative_props {n k : ℕ} (hk : k < n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) (hcG : G.coeff (n - 1) = 0) :
    let P := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    P.Monic ∧ P.natDegree = n - k ∧ P.coeff (n - k - 1) = 0 ∧
      ∀ j ≤ n - k,
        ((n.choose j : ℂ) / ((n - k).choose j : ℂ)) * P.coeff (n - k - j) = G.coeff (n - j) := by
  intro P
  have hkle : k ≤ n := hk.le
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkle).ne'
  have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hkle, ← hdG, hG.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hdeg : P.natDegree = n - k := by
    dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hdf_ne)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [hdG] using natDegree_iterate_derivative G k
    · rw [htop]; exact hdf_ne
  have hmonic : P.Monic := by
    change P.leadingCoeff = 1
    rw [← coeff_natDegree, hdeg]
    dsimp [P]
    rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf_ne]
  have hcent : P.coeff (n - k - 1) = 0 := by
    dsimp [P]
    rw [coeff_C_mul, coeff_iterate_derivative, show n - k - 1 + k = n - 1 by omega,
      hcG, smul_zero, mul_zero]
  refine ⟨hmonic, hdeg, hcent, ?_⟩
  intro j hj
  have hch_ne : ((n - k).choose j : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hidx : n - k - j + k = n - j := by omega
  have hidC : ((n - j).descFactorial k : ℂ) * (n.choose j : ℂ) =
      (n.descFactorial k : ℂ) * ((n - k).choose j : ℂ) := by
    exact_mod_cast descFactorial_choose_comm n k j
  dsimp [P]
  rw [coeff_C_mul, coeff_iterate_derivative, hidx, nsmul_eq_mul]
  field_simp
  linear_combination G.coeff (n - j) * hidC

lemma exists_root_tuple {m : ℕ} (P : ℂ[X]) (_hP : P.Monic) (hdeg : P.natDegree = m) :
    ∃ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hcard : L.length = m := by
    rw [Multiset.length_toList, (IsAlgClosed.splits P).natDegree_eq_card_roots.symm, hdeg]
  refine ⟨fun i => L.get (i.cast hcard.symm), ?_⟩
  have hofFn : List.ofFn (fun i : Fin m => L.get (i.cast hcard.symm)) = L := by
    apply List.ext_get
    · simp [hcard]
    · intro i h1 h2; simp
  rw [hofFn, Multiset.coe_toList]
lemma esymm_insert_succ_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ)
    {i : ι} (hi : i ∉ s) (k : ℕ) :
    (∑ t ∈ (insert i s).powersetCard (k + 1), ∏ l ∈ t, a l) =
      (∑ t ∈ s.powersetCard (k + 1), ∏ l ∈ t, a l) +
        a i * ∑ t ∈ s.powersetCard k, ∏ l ∈ t, a l := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert i)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hnot : i ∉ u := fun h => hi ((Finset.mem_powersetCard.mp hu1).1 h)
    rcases Finset.mem_image.mp hu2 with ⟨t, _, rfl⟩
    exact hnot (Finset.mem_insert_self i t)
  rw [Finset.powersetCard_succ_insert hi, show k.succ = k + 1 from rfl,
    Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hit : i ∉ t := fun h => hi ((Finset.mem_powersetCard.mp ht).1 h)
    exact Finset.prod_insert hit
  · intro t₁ ht₁ t₂ ht₂ heq
    have hit₁ : i ∉ t₁ := fun h => hi ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hit₂ : i ∉ t₂ := fun h => hi ((Finset.mem_powersetCard.mp ht₂).1 h)
    have h1 := congrArg (fun u : Finset ι => u.erase i) heq
    simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h1

lemma esymm_weighted_erase_sum_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) (k : ℕ) :
    (∑ i ∈ s, a i * ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ((k + 1 : ℕ) : ℂ) * ∑ u ∈ s.powersetCard (k + 1), ∏ l ∈ u, a l := by
  have h1 : ∀ i ∈ s,
      a i * (∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ∑ u ∈ s.powersetCard (k + 1), if i ∈ u then ∏ l ∈ u, a l else 0 := by
    intro i hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => insert i t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
      have hit : i ∉ t := (Finset.subset_erase.mp hts).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset hi (Finset.subset_erase.mp hts).1,
        by rw [Finset.card_insert_of_notMem hit, htc]⟩, Finset.mem_insert_self i t⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hit₁ : i ∉ t₁ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht₁).1).2
      have hit₂ : i ∉ t₂ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht₂).1).2
      have h' := congrArg (fun u : Finset ι => u.erase i) heq
      simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h'
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hu
      obtain ⟨⟨hus, huc⟩, hiu⟩ := hu
      refine ⟨u.erase i, ?_, Finset.insert_erase hiu⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase i hus, by rw [Finset.card_erase_of_mem hiu, huc]; omega⟩
    · intro t ht
      have hit : i ∉ t := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht).1).2
      rw [Finset.prod_insert hit]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨hus, huc⟩ := Finset.mem_powersetCard.mp hu
  have hfil : s.filter (fun i => i ∈ u) = u := by
    ext i
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => hus h
  rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul, huc]

lemma esymm_erase_diff_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ)
    {i : ι} (hi : i ∈ s) (k : ℕ) :
    (∑ t ∈ s.powersetCard (k + 1), ∏ l ∈ t, a l) =
      (∑ t ∈ (s.erase i).powersetCard (k + 1), ∏ l ∈ t, a l) +
        a i * ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l := by
  have h := esymm_insert_succ_C (s.erase i) a (Finset.notMem_erase i s) k
  rwa [Finset.insert_erase hi] at h

lemma esymm_newton_identity {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    ((j : ℂ) * ∑ t ∈ s.powersetCard j, ∏ l ∈ t, b l) =
      ∑ i ∈ Finset.Icc 1 j,
        (-1 : ℂ) ^ (i - 1) * (∑ x ∈ s, b x ^ i) *
          (∑ t ∈ s.powersetCard (j - i), ∏ l ∈ t, b l) := by
  have hswap :
      (∑ i ∈ Finset.Icc 1 j,
        (-1 : ℂ) ^ (i - 1) * (∑ x ∈ s, b x ^ i) *
          (∑ t ∈ s.powersetCard (j - i), ∏ l ∈ t, b l)) =
      ∑ x ∈ s, ∑ i ∈ Finset.Icc 1 j,
        (-1 : ℂ) ^ (i - 1) * b x ^ i *
          (∑ t ∈ s.powersetCard (j - i), ∏ l ∈ t, b l) := by
    have h1 : ∀ i ∈ Finset.Icc 1 j,
        (-1 : ℂ) ^ (i - 1) * (∑ x ∈ s, b x ^ i) *
          (∑ t ∈ s.powersetCard (j - i), ∏ l ∈ t, b l) =
        ∑ x ∈ s, (-1 : ℂ) ^ (i - 1) * b x ^ i *
          (∑ t ∈ s.powersetCard (j - i), ∏ l ∈ t, b l) := by
      intro i _
      have hm : (-1 : ℂ) ^ (i - 1) * (∑ x ∈ s, b x ^ i) =
          ∑ x ∈ s, (-1 : ℂ) ^ (i - 1) * b x ^ i := Finset.mul_sum _ _ _
      rw [hm, Finset.sum_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ x ∈ s,
      (∑ i ∈ Finset.Icc 1 j,
        (-1 : ℂ) ^ (i - 1) * b x ^ i *
          (∑ t ∈ s.powersetCard (j - i), ∏ l ∈ t, b l)) =
      b x * ∑ t ∈ (s.erase x).powersetCard (j - 1), ∏ l ∈ t, b l := by
    intro x hx
    have hIcc : Finset.Icc 1 j = (Finset.range j).image (· + 1) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨a - 1, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    let v : ℕ → ℂ := fun r =>
      if r < j then
        (-1 : ℂ) ^ (r + 1) * b x ^ (r + 1) *
          (∑ t ∈ (s.erase x).powersetCard (j - (r + 1)), ∏ l ∈ t, b l)
      else 0
    have hterm : ∀ r ∈ Finset.range j,
        (-1 : ℂ) ^ (r + 1 - 1) * b x ^ (r + 1) *
          (∑ t ∈ s.powersetCard (j - (r + 1)), ∏ l ∈ t, b l) =
        v (r + 1) - v r := by
      intro r hr
      have hrj : r < j := Finset.mem_range.mp hr
      simp only [Nat.add_sub_cancel]
      by_cases hr1 : r + 1 < j
      · have hv1 : v (r + 1) = (-1 : ℂ) ^ (r + 2) * b x ^ (r + 2) *
            (∑ t ∈ (s.erase x).powersetCard (j - (r + 2)), ∏ l ∈ t, b l) := by
          dsimp [v]; rw [if_pos hr1]
        have hv0 : v r = (-1 : ℂ) ^ (r + 1) * b x ^ (r + 1) *
            (∑ t ∈ (s.erase x).powersetCard (j - (r + 1)), ∏ l ∈ t, b l) := by
          dsimp [v]; rw [if_pos hrj]
        rw [hv1, hv0]
        have hsplit := esymm_erase_diff_C s b hx (j - (r + 2))
        have hidx : j - (r + 2) + 1 = j - (r + 1) := by omega
        rw [hidx] at hsplit
        rw [hsplit]
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ, pow_succ, pow_succ, pow_succ]
        ring
      · have hreq : r + 1 = j := by omega
        have hv1 : v (r + 1) = 0 := by dsimp [v]; rw [if_neg hr1]
        have hv0 : v r = (-1 : ℂ) ^ (r + 1) * b x ^ (r + 1) *
            (∑ t ∈ (s.erase x).powersetCard 0, ∏ l ∈ t, b l) := by
          dsimp [v]; rw [if_pos hrj, hreq, Nat.sub_self]
        rw [hv1, hv0, hreq, Nat.sub_self]
        simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
        rw [← hreq, pow_succ]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub v j]
    have hvj : v j = 0 := by dsimp [v]; rw [if_neg (lt_irrefl j)]
    have hv0 : v 0 = (-1 : ℂ) ^ 1 * b x ^ 1 *
        (∑ t ∈ (s.erase x).powersetCard (j - 1), ∏ l ∈ t, b l) := by
      dsimp [v]; rw [if_pos (by omega)]
    rw [hvj, hv0]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hw := esymm_weighted_erase_sum_C s b (j - 1)
  have hj1 : j - 1 + 1 = j := by omega
  rw [hj1] at hw
  exact hw.symm

lemma monic_coeff_newton_bound {m : ℕ} (hm : 1 ≤ m) (p : ℂ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = m) (hc : p.coeff (m - 1) = 0)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots)
    {j : ℕ} (hj2 : 2 ≤ j) (hjm : j ≤ m) :
    ‖p.coeff (m - j)‖ ≤
      (1 / (j : ℝ)) * ∑ i ∈ Finset.Icc 2 j,
        (∑ l : Fin m, ‖ξ l‖ ^ i) * ‖p.coeff (m - (j - i))‖ := by
  have hsum0 : (∑ l : Fin m, ξ l) = 0 := centered_roots_sum_zero hm p hp hdeg hc ξ hξ
  have hnewt := esymm_newton_identity (Finset.univ : Finset (Fin m)) (fun l => -ξ l) (by omega : 1 ≤ j)
  rw [← monic_coeff_eq_powersetCard p hp hdeg ξ hξ j hjm] at hnewt
  have hIcc_split : Finset.Icc 1 j = insert 1 (Finset.Icc 2 j) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc_split, Finset.sum_insert (by simp)] at hnewt
  have hterm1 : (∑ x : Fin m, (-ξ x) ^ 1) = 0 := by
    simp only [pow_one, Finset.sum_neg_distrib, hsum0, neg_zero]
  rw [hterm1, mul_zero, zero_mul, zero_add] at hnewt
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_eq : (j : ℝ) * ‖p.coeff (m - j)‖ =
      ‖∑ i ∈ Finset.Icc 2 j,
        (-1 : ℂ) ^ (i - 1) * (∑ x : Fin m, (-ξ x) ^ i) *
          (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (j - i), ∏ l ∈ t, (-ξ l))‖ := by
    rw [← hnewt, norm_mul, Complex.norm_natCast]
  have hle : (j : ℝ) * ‖p.coeff (m - j)‖ ≤
      ∑ i ∈ Finset.Icc 2 j, (∑ l : Fin m, ‖ξ l‖ ^ i) * ‖p.coeff (m - (j - i))‖ := by
    rw [hnorm_eq]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    have hi_le : i ≤ j := (Finset.mem_Icc.mp hi).2
    have hcoeff_eq := monic_coeff_eq_powersetCard p hp hdeg ξ hξ (j - i) (by omega)
    rw [← hcoeff_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc ‖∑ x : Fin m, (-ξ x) ^ i‖
        ≤ ∑ x : Fin m, ‖(-ξ x) ^ i‖ := norm_sum_le _ _
      _ = ∑ x : Fin m, ‖ξ x‖ ^ i := by
          apply Finset.sum_congr rfl
          intro x _
          rw [norm_pow, norm_neg]
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ hj_pos).mpr (by linarith)

lemma coeff_bound_of_moment_bounds {m : ℕ} (hm : 1 ≤ m) (p : ℂ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = m) (hc : p.coeff (m - 1) = 0)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots)
    {A S D : ℝ} (hS : (∑ l : Fin m, ‖ξ l‖) ≤ S)
    (hmom : ∀ q : ℕ, 1 ≤ q → (∑ l : Fin m, ‖ξ l‖ ^ q) ≤ A ^ q + (S - A) * D ^ (q - 1))
    (g : ℕ → ℝ) (hg0 : g 0 = 1) (hg1 : g 1 = 0)
    (hg_step : ∀ j, 2 ≤ j → j ≤ m →
      ((m.choose j : ℝ) * (S / (m : ℝ)) ^ j ≤ g j ∨
       (1 / (j : ℝ)) * ∑ i ∈ Finset.Icc 2 j, (A ^ i + (S - A) * D ^ (i - 1)) * g (j - i) ≤ g j)) :
    ∀ j ≤ m, ‖p.coeff (m - j)‖ ≤ g j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjm
    match j with
    | 0 =>
      rw [Nat.sub_zero, ← hdeg, hp.coeff_natDegree, norm_one, hg0]
    | 1 =>
      rw [hc, norm_zero, hg1]
    | j' + 2 =>
      rcases hg_step (j' + 2) (by omega) hjm with hmac | hnewt
      · refine (monic_coeff_root_mean_bound (by omega) p hp hdeg ξ hξ (j' + 2) hjm).trans ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiv : (∑ l : Fin m, ‖ξ l‖) / (m : ℝ) ≤ S / (m : ℝ) :=
          div_le_div_of_nonneg_right hS hm_pos.le
        have hpow : ((∑ l : Fin m, ‖ξ l‖) / (m : ℝ)) ^ (j' + 2) ≤ (S / (m : ℝ)) ^ (j' + 2) :=
          pow_le_pow_left₀ (by positivity) hdiv _
        exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans hmac
      · refine (monic_coeff_newton_bound hm p hp hdeg hc ξ hξ (by omega) hjm).trans ?_
        refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hnewt
        apply Finset.sum_le_sum
        intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hile : i ≤ j' + 2 := (Finset.mem_Icc.mp hi).2
        have hlt : j' + 2 - i < j' + 2 := by omega
        have hih := ih (j' + 2 - i) hlt (by omega)
        have hpi := hmom i (by omega)
        have hpi_nn : 0 ≤ A ^ i + (S - A) * D ^ (i - 1) :=
          (Finset.sum_nonneg fun l _ => pow_nonneg (norm_nonneg _) _).trans hpi
        exact mul_le_mul hpi hih (norm_nonneg _) hpi_nn

end MaclaurinAndHighPart

section DiskGrowthAndCriticalValues

lemma monic_eval_eq_prod_sub {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots) (z : ℂ) :
    p.eval z = ∏ i : Fin m, (z - ξ i) := by
  have hfac : p = ∏ i : Fin m, (X - C (ξ i)) := by
    have hs := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    rw [← hξ, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn] at hs
    exact hs
  rw [hfac, eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [eval_sub, eval_X, eval_C]

lemma prod_le_arith_mean_pow {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i : Fin m, f i) ≤ ((∑ i : Fin m, f i) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) :=
    fun _ _ => by positivity
  have hw_sum : (∑ _i ∈ (Finset.univ : Finset (Fin m)), (1 : ℝ) / (m : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => (1 : ℝ) / (m : ℝ)) f hw_nn hw_sum (fun i _ => hf i)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf i) _) ham m
  have hlhs : (∏ i : Fin m, f i ^ ((1 : ℝ) / (m : ℝ))) ^ m = ∏ i : Fin m, f i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i)]
    have hmul : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  have hrhs : (∑ i : Fin m, (1 : ℝ) / (m : ℝ) * f i) = (∑ i : Fin m, f i) / (m : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  rw [hlhs, hrhs] at hpow
  exact hpow

lemma deriv_disk_bound_of_three_options {m : ℕ} (hm : 1 ≤ m) (p : ℂ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = m) (hc : p.coeff (m - 1) = 0)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots)
    {A S D s H v B : ℝ} (hv0 : 0 ≤ v) (hv2 : s ^ 2 + H ^ 2 ≤ v ^ 2) (hB0 : 0 ≤ B)
    (hS : (∑ i : Fin m, ‖ξ i‖) ≤ S)
    (hp2 : (∑ i : Fin m, ‖ξ i‖ ^ 2) ≤ A ^ 2 + (S - A) * D)
    (g : ℕ → ℝ) (hg : ∀ j ≤ m, ‖p.coeff (m - j)‖ ≤ g j)
    (hopt :
      (∑ i ∈ Finset.range (m + 1), g i * v ^ (m - i) ≤ B) ∨
      ((v + S / (m : ℝ)) ^ m ≤ B) ∨
      ((s ^ 2 + H ^ 2 + (A ^ 2 + (S - A) * D) / (m : ℝ)) ^ m ≤ B ^ 2)) :
    ∀ z : ℂ, ‖z‖ ≤ Real.sqrt (s ^ 2 + H ^ 2) → ‖p.eval z‖ ≤ B := by
  intro z hz
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz2 : ‖z‖ ^ 2 ≤ s ^ 2 + H ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hzv : ‖z‖ ≤ v := by
    nlinarith [norm_nonneg z, hz2, hv2, hv0]
  rcases hopt with hopt1 | hopt2 | hopt3
  · have heval : p.eval z = ∑ i ∈ Finset.range (m + 1), p.coeff (m - i) * z ^ (m - i) := by
      rw [Polynomial.eval_eq_sum_range' (show p.natDegree < m + 1 by omega)]
      have href := Finset.sum_range_reflect (fun j => p.coeff j * z ^ j) (m + 1)
      rw [← href]
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [show m + 1 - 1 - i = m - i by omega]
    rw [heval]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi => ?_).trans hopt1
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hg i him) (pow_le_pow_left₀ (norm_nonneg z) hzv _) (by positivity)
      ((norm_nonneg _).trans (hg i him))
  · rw [monic_eval_eq_prod_sub p hp ξ hξ z, norm_prod]
    refine (prod_le_arith_mean_pow (by omega) (fun i => ‖z - ξ i‖) (fun _ => norm_nonneg _)).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ m).trans hopt2
    have htri : (∑ i : Fin m, ‖z - ξ i‖) ≤ (m : ℝ) * v + S := by
      calc (∑ i : Fin m, ‖z - ξ i‖)
          ≤ ∑ i : Fin m, (‖z‖ + ‖ξ i‖) := Finset.sum_le_sum fun i _ => norm_sub_le z (ξ i)
        _ = (m : ℝ) * ‖z‖ + ∑ i : Fin m, ‖ξ i‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ ≤ (m : ℝ) * v + S := add_le_add (mul_le_mul_of_nonneg_left hzv hm_pos.le) hS
    rw [div_le_iff₀ hm_pos]
    calc (∑ i : Fin m, ‖z - ξ i‖) ≤ (m : ℝ) * v + S := htri
      _ = (v + S / (m : ℝ)) * (m : ℝ) := by field_simp
  · have hsum0 : (∑ i : Fin m, ξ i) = 0 := centered_roots_sum_zero hm p hp hdeg hc ξ hξ
    have hsq_eq : (∑ i : Fin m, ‖z - ξ i‖ ^ 2) = (m : ℝ) * ‖z‖ ^ 2 + ∑ i : Fin m, ‖ξ i‖ ^ 2 := by
      have hterm : ∀ i : Fin m, ‖z - ξ i‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * star (ξ i)).re + ‖ξ i‖ ^ 2 := by
        intro i
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_sub]
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hcross : (∑ i : Fin m, (z * star (ξ i)).re) = 0 := by
        have hre : (∑ i : Fin m, (z * star (ξ i)).re) = (∑ i : Fin m, z * star (ξ i)).re := by
          rw [Complex.re_sum]
        rw [hre, ← Finset.mul_sum, ← star_sum, hsum0, star_zero, mul_zero, Complex.zero_re]
      rw [hcross, mul_zero, sub_zero]
    have hsq_eval : ‖p.eval z‖ ^ 2 ≤
        (s ^ 2 + H ^ 2 + (A ^ 2 + (S - A) * D) / (m : ℝ)) ^ m := by
      rw [monic_eval_eq_prod_sub p hp ξ hξ z, norm_prod, ← Finset.prod_pow]
      refine (prod_le_arith_mean_pow (by omega) (fun i => ‖z - ξ i‖ ^ 2)
        (fun _ => sq_nonneg _)).trans ?_
      apply pow_le_pow_left₀ (by positivity)
      rw [hsq_eq, div_le_iff₀ hm_pos]
      have hmul : (s ^ 2 + H ^ 2 + (A ^ 2 + (S - A) * D) / (m : ℝ)) * (m : ℝ) =
          (m : ℝ) * (s ^ 2 + H ^ 2) + (A ^ 2 + (S - A) * D) := by field_simp
      rw [hmul]
      exact add_le_add (mul_le_mul_of_nonneg_left hz2 hm_pos.le) hp2
    have hleB2 : ‖p.eval z‖ ^ 2 ≤ B ^ 2 := hsq_eval.trans hopt3
    nlinarith [norm_nonneg (p.eval z), hB0]

lemma polynomial_lipschitz_zero_disk (p : ℂ[X]) {R B : ℝ}
    (hbd : ∀ w : ℂ, ‖w‖ ≤ R → ‖p.derivative.eval w‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖p.eval z - p.eval 0‖ ≤ B * ‖z‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => p.eval w) (f' := fun w => p.derivative.eval w) (s := closedBall (0 : ℂ) R)
    (x := (0 : ℂ)) (y := z)
    (fun v _ => (p.hasDerivAt v).hasDerivWithinAt)
    (fun v hv => hbd v (by simpa only [mem_closedBall, dist_zero_right] using hv))
    (convex_closedBall (0 : ℂ) R)
    (mem_closedBall_self hR0)
    (by simpa only [mem_closedBall, dist_zero_right] using hz)
  simpa only [sub_zero] using hh


lemma critical_value_bound_of_disk {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (G : ℂ[X]) (hcG : G.coeff (n - 1) = 0)
    (t : ℕ → ℝ) (ht : ∀ j ≤ n - k, ‖G.coeff (n - j)‖ ≤ t j)
    {r V₀ : ℝ} (hr : 0 < r) (hV₀ : 0 ≤ V₀)
    (hQ_bd : ∀ w : ℂ, ‖w‖ ≤ r →
      ‖(G - ∑ j ∈ Finset.range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval w‖ ≤ V₀)
    {ζ : ℂ} (hζ_root : G.derivative.IsRoot ζ) (hζ_lt : ‖ζ‖ < r) :
    ‖G.eval ζ - (G - ∑ j ∈ Finset.range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).eval 0‖ ≤
      (∑ j ∈ Finset.Icc 2 (n - k), ((j : ℝ) / (n : ℝ)) * t j * r ^ (n - j)) +
      r * (1 + 1 / (n : ℝ)) * V₀ := by
  let m : ℕ := n - k
  let T : ℂ[X] := ∑ j ∈ Finset.range (m + 1), C (G.coeff (n - j)) * X ^ (n - j)
  let Q : ℂ[X] := G - T
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_eq : G.eval ζ - Q.eval 0 =
      (T.eval ζ - (ζ / (n : ℂ)) * T.derivative.eval ζ) +
      (Q.eval ζ - Q.eval 0) -
      (ζ / (n : ℂ)) * Q.derivative.eval ζ := by
    have h0 : G.derivative.eval ζ = 0 := hζ_root
    have hTQ : G = T + Q := by simp [Q]
    have h1 : G.eval ζ = T.eval ζ + Q.eval ζ := by rw [hTQ, eval_add]
    have h2 : T.derivative.eval ζ + Q.derivative.eval ζ = 0 := by
      have := congrArg (fun p : ℂ[X] => p.derivative.eval ζ) hTQ
      rw [derivative_add, eval_add, h0] at this
      exact this.symm
    linear_combination h1 + (ζ / (n : ℂ)) * h2
  have hT_euler : T.eval ζ - (ζ / (n : ℂ)) * T.derivative.eval ζ =
      ∑ j ∈ Finset.Icc 2 m, ((j : ℂ) / (n : ℂ)) * G.coeff (n - j) * ζ ^ (n - j) := by
    have hTd : T.derivative.eval ζ =
        ∑ j ∈ Finset.range (m + 1), G.coeff (n - j) * ((n - j : ℕ) : ℂ) * ζ ^ (n - j - 1) := by
      dsimp [T]
      rw [derivative_sum, eval_finsetSum]
      apply Finset.sum_congr rfl
      intro j _
      rw [derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X]
      ring
    have hTe : T.eval ζ = ∑ j ∈ Finset.range (m + 1), G.coeff (n - j) * ζ ^ (n - j) := by
      dsimp [T]
      rw [eval_finsetSum]
      apply Finset.sum_congr rfl
      intro j _
      simp [eval_mul, eval_C, eval_pow, eval_X]
    rw [hTe, hTd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hrange : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hterm : ∀ j ∈ Finset.range (m + 1),
        G.coeff (n - j) * ζ ^ (n - j) -
          (ζ / (n : ℂ)) * (G.coeff (n - j) * ((n - j : ℕ) : ℂ) * ζ ^ (n - j - 1)) =
        ((j : ℂ) / (n : ℂ)) * G.coeff (n - j) * ζ ^ (n - j) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpos_exp : 1 ≤ n - j := by omega
      have hpow : ζ * ζ ^ (n - j - 1) = ζ ^ (n - j) := by
        rw [← pow_succ', show n - j - 1 + 1 = n - j by omega]
      have hcast : ((n - j : ℕ) : ℂ) = (n : ℂ) - (j : ℂ) := Nat.cast_sub (by omega)
      rw [hcast]
      have hmul : (ζ / (n : ℂ)) * (G.coeff (n - j) * ((n : ℂ) - (j : ℂ)) * ζ ^ (n - j - 1)) =
          G.coeff (n - j) * (((n : ℂ) - (j : ℂ)) / (n : ℂ)) * (ζ * ζ ^ (n - j - 1)) := by
        ring
      rw [hmul, hpow]
      field_simp [hnC_ne]
      ring
    rw [Finset.sum_congr rfl hterm, hrange, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    simp [hcG]
  have hT_bd : ‖T.eval ζ - (ζ / (n : ℂ)) * T.derivative.eval ζ‖ ≤
      ∑ j ∈ Finset.Icc 2 m, ((j : ℝ) / (n : ℝ)) * t j * r ^ (n - j) := by
    rw [hT_euler]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
    have h1 : ‖G.coeff (n - j)‖ ≤ t j := ht j hjm
    have h2 : ‖ζ‖ ^ (n - j) ≤ r ^ (n - j) := pow_le_pow_left₀ (norm_nonneg ζ) hζ_lt.le _
    have h1_nn : 0 ≤ t j := (norm_nonneg _).trans h1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
  have hQ_lip : ‖Q.eval ζ - Q.eval 0‖ ≤ r * V₀ := by
    have h1 := polynomial_lipschitz_zero_disk Q hQ_bd hζ_lt.le
    calc ‖Q.eval ζ - Q.eval 0‖ ≤ V₀ * ‖ζ‖ := h1
      _ ≤ V₀ * r := mul_le_mul_of_nonneg_left hζ_lt.le hV₀
      _ = r * V₀ := mul_comm _ _
  have hQ_der : ‖(ζ / (n : ℂ)) * Q.derivative.eval ζ‖ ≤ (r / (n : ℝ)) * V₀ := by
    rw [norm_mul, norm_div, Complex.norm_natCast]
    exact mul_le_mul (div_le_div_of_nonneg_right hζ_lt.le hn_pos.le) (hQ_bd ζ hζ_lt.le)
      (norm_nonneg _) (by positivity)
  change ‖G.eval ζ - Q.eval 0‖ ≤ _
  rw [hG_eq]
  calc ‖(T.eval ζ - (ζ / (n : ℂ)) * T.derivative.eval ζ) +
        (Q.eval ζ - Q.eval 0) - (ζ / (n : ℂ)) * Q.derivative.eval ζ‖
      ≤ ‖(T.eval ζ - (ζ / (n : ℂ)) * T.derivative.eval ζ) + (Q.eval ζ - Q.eval 0)‖ +
        ‖(ζ / (n : ℂ)) * Q.derivative.eval ζ‖ := norm_sub_le _ _
    _ ≤ ‖T.eval ζ - (ζ / (n : ℂ)) * T.derivative.eval ζ‖ + ‖Q.eval ζ - Q.eval 0‖ +
        ‖(ζ / (n : ℂ)) * Q.derivative.eval ζ‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (∑ j ∈ Finset.Icc 2 m, ((j : ℝ) / (n : ℝ)) * t j * r ^ (n - j)) +
        r * V₀ + (r / (n : ℝ)) * V₀ := by linarith
    _ = (∑ j ∈ Finset.Icc 2 m, ((j : ℝ) / (n : ℝ)) * t j * r ^ (n - j)) +
        r * (1 + 1 / (n : ℝ)) * V₀ := by ring

end DiskGrowthAndCriticalValues

/-- Derivative-sampling root-energy upper bound and ordered-radii moment bounds
(Zhang, `eq:finite-root-radius` and `lem:ordered-radii`) for `28 ≤ n ≤ 255`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 2 ≤ k → k + 5 ≤ n →
  let m := n - k
  ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
  (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
    (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5 →
  ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ) = (C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).roots →
  ∀ A : ℝ, 0 < A →
  let E : ℝ := 2 * Real.pi * (m : ℝ) *
    ((1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) - 2 / Real.pi) +
     (4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan (Real.pi / (2 * (k : ℝ))))) / (2 * (n : ℝ) - 1)) * (95 / 117 : ℝ) ^ n)
  E < 1826 / 1000 → (4 : ℝ) / 5 ≤ A * (1826 / 1000 - E) →
  let S : ℝ := 1000 * A / 433
  let D : ℝ := (S + A) / ((m : ℝ) - 1)
  (∀ j : Fin m, ‖ξ j‖ ≤ A) ∧ (∑ j : Fin m, ‖ξ j‖) ≤ S ∧
  (∀ q : ℕ, 1 ≤ q → (∑ j : Fin m, ‖ξ j‖ ^ q) ≤ A ^ q + (S - A) * D ^ (q - 1))

/-- Real-slice zero counting, iterated `M = 1` interpolation on `[-s, s]`, and `w / sin w`
recovery of `Q'` (Zhang, Section 7, Steps 2–3, `eq:finite-count`–`eq:finite-V`). -/
def H2 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 2 ≤ k → k + 5 ≤ n →
  let m := n - k
  ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
  (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
    (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5 →
  let P := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
  ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots →
  ∀ S r s H γ B : ℝ, 0 ≤ S → 0 < r → 0 < s → 0 < H → 0 < γ → γ < 1 → 0 ≤ B →
  (∑ j : Fin m, ‖ξ j‖) ≤ S →
  ∀ t : ℕ → ℝ, (∀ i ≤ m, 0 ≤ t i) → (∀ i ≤ m, ‖G.coeff (n - i)‖ ≤ t i) →
  (∀ z : ℂ, ‖z‖ ≤ Real.sqrt (s ^ 2 + H ^ 2) → ‖P.eval z‖ ≤ B) →
  0 < (m : ℝ) - (k : ℝ) - 1 - ((m : ℝ) * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) / (Real.pi * (H / s))) + (2 * S + (4 : ℝ) / 5) / (Real.pi * H)) / (1 - γ) →
  ∀ z : ℂ, ‖z‖ ≤ r →
  ‖(G - ∑ j ∈ Finset.range (m + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval z‖ ≤
    ∑ j ∈ Finset.range k, 2 *
      (((n.factorial : ℝ) / ((m.factorial : ℝ) * (j.factorial : ℝ))) *
        ((s ^ min (j + 1) (k - j) * (2 * s) ^ (k - j - min (j + 1) (k - j))) /
          ∏ l ∈ Finset.range k, ((min (2 ^ l * (j + 1)) (k - (2 ^ l * (j + 1) - 1))).factorial : ℝ)) * B +
       ∑ i ∈ Finset.range (m + 1), t i * (((n - i).choose j : ℝ) * H ^ (n - i - j))) *
      ((r + H) ^ j / (γ * H) +
       ∑ l ∈ (Finset.Icc 2 j).filter (fun l => l % 2 = 0),
         (6 / (2 : ℝ) ^ l) * ((j.factorial : ℝ) / ((j - l).factorial : ℝ)) * H ^ (l - 1) * (r + H) ^ (j - l))

/-- Rouché localization of all critical points of `G` inside the disk `‖ζ‖ < r` via comparison
with `B_a(z) = n z^{k - 1} ∏ (z - a ξ_i)` (Zhang, Section 7, Step 4). -/
def H3 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 2 ≤ k → k + 5 ≤ n →
  let m := n - k
  ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
  let P := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
  ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots →
  ∀ A r a V₀ : ℝ, 0 < A → 0 < r → 0 ≤ a → 0 ≤ V₀ →
  let S : ℝ := 1000 * A / 433
  let D : ℝ := (S + A) / ((m : ℝ) - 1)
  a * A / r < 1 → a * D / r < 1 →
  (∀ j : Fin m, ‖ξ j‖ ≤ A) →
  (∀ q : ℕ, 1 ≤ q → (∑ j : Fin m, ‖ξ j‖ ^ q) ≤ A ^ q + (S - A) * D ^ (q - 1)) →
  ∀ g : ℕ → ℝ, (∀ j ≤ m, 0 ≤ g j) → (∀ j ≤ m, ‖P.coeff (m - j)‖ ≤ g j) →
  (∀ z : ℂ, ‖z‖ ≤ r → ‖(G - ∑ j ∈ Finset.range (m + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval z‖ ≤ V₀) →
  let Z : ℝ := (1 - a * A / r) * Real.exp (a * A / r - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r))) -
    ∑ j ∈ Finset.Icc 2 m, (g j / r ^ j) * |((n - 1).choose j : ℝ) / (m.choose j : ℝ) - a ^ j|
  0 < Z → V₀ < (n : ℝ) * r ^ (n - 1) * Z →
  ∀ ζ : ℂ, G.derivative.IsRoot ζ → ‖ζ‖ < r

/-- Scalar parameter certificate for the `228` finite degrees `28 ≤ n ≤ 255`
(Zhang, Section 7, Table `tab:finite-interpolation-parameters` and Step 5). -/
def H4 : Prop :=
  ∀ n : ℕ, 28 ≤ n → n ≤ 255 →
  ∃ (k : ℕ) (A r s H γ a v B : ℝ) (g : ℕ → ℝ),
  let m := n - k
  let p := Real.pi
  let x := H / s
  let E : ℝ := 2 * p * m * ((1 / (k * Real.sin (p / (2 * k))) - 2 / p) + (4 * (2 / p - 1 / (k * Real.tan (p / (2 * k)))) / (2 * n - 1)) * (95 / 117 : ℝ) ^ n)
  let S : ℝ := 1000 * A / 433
  let D : ℝ := (S + A) / ((m : ℝ) - 1)
  let t : ℕ → ℝ := fun i => ((n.choose i : ℝ) / (m.choose i : ℝ)) * g i
  let V₀ : ℝ := ∑ j ∈ Finset.range k, 2 * (((n.factorial : ℝ) / ((m.factorial : ℝ) * j.factorial)) * ((s ^ min (j + 1) (k - j) * (2 * s) ^ (k - j - min (j + 1) (k - j))) / ∏ l ∈ Finset.range k, ((min (2 ^ l * (j + 1)) (k - (2 ^ l * (j + 1) - 1))).factorial : ℝ)) * B + ∑ i ∈ Finset.range (m + 1), t i * (((n - i).choose j : ℝ) * H ^ (n - i - j))) * ((r + H) ^ j / (γ * H) + ∑ l ∈ (Finset.Icc 2 j).filter (fun l => l % 2 = 0), (6 / (2 : ℝ) ^ l) * ((j.factorial : ℝ) / ((j - l).factorial : ℝ)) * H ^ (l - 1) * (r + H) ^ (j - l))
  let Z : ℝ := (1 - a * A / r) * Real.exp (a * A / r - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r))) - ∑ j ∈ Finset.Icc 2 m, (g j / r ^ j) * |((n - 1).choose j : ℝ) / (m.choose j : ℝ) - a ^ j|
  (2 ≤ k ∧ k + 5 ≤ n) ∧ (0 < A ∧ 0 < r ∧ 0 < s ∧ 0 < H ∧ 0 < γ ∧ γ < 1 ∧ 0 ≤ a ∧ 0 ≤ v ∧ s ^ 2 + H ^ 2 ≤ v ^ 2 ∧ 0 ≤ B) ∧
  (E < 1826 / 1000 ∧ (4 : ℝ) / 5 ≤ A * (1826 / 1000 - E)) ∧
  (g 0 = 1 ∧ g 1 = 0 ∧ (∀ j ≤ m, 0 ≤ g j) ∧ ∀ j, 2 ≤ j → j ≤ m → ((m.choose j : ℝ) * (S / m) ^ j ≤ g j ∨ (1 / (j : ℝ)) * ∑ i ∈ Finset.Icc 2 j, (A ^ i + (S - A) * D ^ (i - 1)) * g (j - i) ≤ g j)) ∧
  (0 < (m : ℝ) - k - 1 - (m * ((2 * x * Real.arctan x - Real.log (1 + x ^ 2)) / (p * x)) + (2 * S + 4 / 5) / (p * H)) / (1 - γ)) ∧
  ((∑ i ∈ Finset.range (m + 1), g i * v ^ (m - i) ≤ B) ∨ ((v + S / m) ^ m ≤ B) ∨ ((s ^ 2 + H ^ 2 + (A ^ 2 + (S - A) * D) / m) ^ m ≤ B ^ 2)) ∧
  (a * A / r < 1 ∧ a * D / r < 1 ∧ 0 < Z ∧ V₀ < n * r ^ (n - 1) * Z) ∧
  ((∑ j ∈ Finset.Icc 2 m, ((j : ℝ) / n) * t j * r ^ (n - j)) + r * (1 + 1 / (n : ℝ)) * V₀ < 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn28 hn255 F hF hdF hcF hmax _hbound w₀ ψ
  by_contra hnot
  have hle : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
        (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ)) ≤
      (4 : ℝ) / 5 := le_of_not_gt hnot
  obtain ⟨G, hG, hdG, hcG, hGmax, hGeq⟩ :=
    affine_line_slice_reduction (by omega) F hF hdF hcF hmax w₀ ψ
  have hD : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5 := by
    rwa [← hGeq]
  obtain ⟨x₁, x₂, hx₁, hx₂, hdist⟩ := hGmax
  obtain ⟨k, A, r, s, H, γ, a, v, B, g,
    ⟨hk2, hk5⟩,
    ⟨hA, hr, hs, hH, hγ0, hγ1, ha0, hv0, hv2, hB0⟩,
    ⟨hE_lt, hA_bd⟩,
    ⟨hg0, hg1, hg_nn, hg_step⟩,
    hc_pos, hB_opt,
    ⟨hw1, hw2, hZ_pos, hV_lt⟩,
    hY_lt⟩ := h4 n hn28 hn255
  let P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
  obtain ⟨hP_monic, hP_deg, hP_cent, hP_coeff⟩ :=
    monicIteratedDerivative_props (by omega : k < n) G hG hdG hcG
  obtain ⟨ξ, hξ⟩ := exists_root_tuple P hP_monic hP_deg
  obtain ⟨hξ_max, hξ_sum, hξ_mom⟩ :=
    h1 n k hn28 hn255 hk2 hk5 G hG hdG hcG hD ξ hξ A hA hE_lt hA_bd
  have hP_g : ∀ j ≤ n - k, ‖P.coeff ((n - k) - j)‖ ≤ g j :=
    coeff_bound_of_moment_bounds (by omega) P hP_monic hP_deg hP_cent ξ hξ hξ_sum hξ_mom
      g hg0 hg1 hg_step
  let t : ℕ → ℝ := fun i => ((n.choose i : ℝ) / ((n - k).choose i : ℝ)) * g i
  have ht_nn : ∀ i ≤ n - k, 0 ≤ t i := fun i hi => mul_nonneg (by positivity) (hg_nn i hi)
  have hG_t : ∀ j ≤ n - k, ‖G.coeff (n - j)‖ ≤ t j := by
    intro j hj
    dsimp [t]
    rw [← hP_coeff j hj, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hP_g j hj) (by positivity)
  have hS_nn : 0 ≤ (1000 * A / 433 : ℝ) := by positivity
  have hp2 : (∑ i : Fin (n - k), ‖ξ i‖ ^ 2) ≤
      A ^ 2 + (1000 * A / 433 - A) * ((1000 * A / 433 + A) / (((n - k : ℕ) : ℝ) - 1)) := by
    simpa using hξ_mom 2 (by omega)
  have hP_disk : ∀ z : ℂ, ‖z‖ ≤ Real.sqrt (s ^ 2 + H ^ 2) → ‖P.eval z‖ ≤ B :=
    deriv_disk_bound_of_three_options (by omega) P hP_monic hP_deg hP_cent ξ hξ
      hv0 hv2 hB0 hξ_sum hp2 g hP_g hB_opt
  let V₀ : ℝ :=
    ∑ j ∈ Finset.range k, 2 *
      (((n.factorial : ℝ) / (((n - k).factorial : ℝ) * (j.factorial : ℝ))) *
        ((s ^ min (j + 1) (k - j) * (2 * s) ^ (k - j - min (j + 1) (k - j))) /
          ∏ l ∈ Finset.range k, ((min (2 ^ l * (j + 1)) (k - (2 ^ l * (j + 1) - 1))).factorial : ℝ)) * B +
       ∑ i ∈ Finset.range (n - k + 1), t i * (((n - i).choose j : ℝ) * H ^ (n - i - j))) *
      ((r + H) ^ j / (γ * H) +
       ∑ l ∈ (Finset.Icc 2 j).filter (fun l => l % 2 = 0),
         (6 / (2 : ℝ) ^ l) * ((j.factorial : ℝ) / ((j - l).factorial : ℝ)) * H ^ (l - 1) * (r + H) ^ (j - l))
  have hQ_bd : ∀ z : ℂ, ‖z‖ ≤ r →
      ‖(G - ∑ j ∈ Finset.range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval z‖ ≤ V₀ :=
    h2 n k hn28 hn255 hk2 hk5 G hG hdG hcG hD ξ hξ
      (1000 * A / 433) r s H γ B hS_nn hr hs hH hγ0 hγ1 hB0 hξ_sum t ht_nn hG_t hP_disk hc_pos
  have hV₀_nn : 0 ≤ V₀ := (norm_nonneg _).trans (hQ_bd 0 (by simp [hr.le]))
  have hcrit : ∀ ζ : ℂ, G.derivative.IsRoot ζ → ‖ζ‖ < r :=
    h3 n k hn28 hn255 hk2 hk5 G hG hdG hcG ξ hξ A r a V₀ hA hr ha0 hV₀_nn
      hw1 hw2 hξ_max hξ_mom g hg_nn hP_g hQ_bd hZ_pos hV_lt
  let Q : ℂ[X] := G - ∑ j ∈ Finset.range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)
  have hval : ∀ ζ : ℂ, G.derivative.IsRoot ζ → ‖G.eval ζ - Q.eval 0‖ < 1 := by
    intro ζ hζ
    exact (critical_value_bound_of_disk (by omega) (by omega) G hcG t hG_t hr hV₀_nn
      hQ_bd hζ (hcrit ζ hζ)).trans_lt hY_lt
  have hv₁ := hval x₁ hx₁
  have hv₂ := hval x₂ hx₂
  have htri : ‖G.eval x₁ - G.eval x₂‖ ≤ ‖G.eval x₁ - Q.eval 0‖ + ‖G.eval x₂ - Q.eval 0‖ := by
    calc ‖G.eval x₁ - G.eval x₂‖
        = ‖(G.eval x₁ - Q.eval 0) - (G.eval x₂ - Q.eval 0)‖ := by congr 1; ring
      _ ≤ ‖G.eval x₁ - Q.eval 0‖ + ‖G.eval x₂ - Q.eval 0‖ := norm_sub_le _ _
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
