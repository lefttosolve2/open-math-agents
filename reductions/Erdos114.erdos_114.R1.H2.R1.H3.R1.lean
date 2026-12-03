import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H3 (`28 ≤ n ≤ 255` Line Deficit)

Following Teng Zhang (arXiv:2611.12830, Sections 7–8, Proposition 8.1), we reduce the
finite-degree affine-line Cauchy-Crofton deficit bound `> 4/5` for `28 ≤ n ≤ 255` into four
self-contained hypotheses (`H1` sampling bound, `H2` first-moment and higher-moment root bounds,
`H3` iterated-derivative real-slice zero counting, `H4` Lagrange interpolation, two-height
difference-quotient recovery, Rouché critical-point localization, and Table 3 parameter
verification across the 228 degrees), proving the affine target-line normalization directly in
this module.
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

section MonicDerivativeHelpers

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

end MonicDerivativeHelpers

/-- Sampled iterated-derivative planar root-energy upper bound `(8.1)` from a small real-axis slice deficit. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).roots →
        ∀ R : ℝ, 0 ≤ R → (∀ j : Fin (n - k), ‖ξ j‖ ≤ R) →
          ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
            ((∑ j : Fin (n - k), ‖1 / (z - ξ j)‖) -
              ‖∑ j : Fin (n - k), (1 / (z - ξ j))‖)) < ⊤ ∧
          ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
            ((∑ j : Fin (n - k), ‖1 / (z - ξ j)‖) -
              ‖∑ j : Fin (n - k), (1 / (z - ξ j))‖)).toReal ≤
            (4 : ℝ) / 5 +
              (2 * Real.pi * ((n - k : ℕ) : ℝ) *
                  (1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) - 2 / Real.pi) +
                8 * Real.pi * ((n - k : ℕ) : ℝ) *
                  (2 / Real.pi - Real.cos (Real.pi / (2 * (k : ℝ))) /
                    ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))))) *
                  (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1)) * R

/-- Planar root-triangle energy lower bounds (Zhang Section 7, Lemmas 7.1–7.3): max-root bound and power-sum convexity bound. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ ξ : Fin m → ℂ, (∑ j : Fin m, ξ j) = 0 →
    ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, (1 / (z - ξ j))‖)) < ⊤ →
    (∀ i : Fin m,
      (913 / 500 : ℝ) * ‖ξ i‖ ≤
        ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, (1 / (z - ξ j))‖)).toReal) ∧
    ∀ A : ℝ, 0 < A →
      ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, (1 / (z - ξ j))‖)).toReal ≤
        (913 / 500 : ℝ) * A →
      (∑ i : Fin m, ‖ξ i‖) ≤ 1000 * A / 433 ∧
      ∀ q : ℕ, 1 ≤ q →
        (∑ i : Fin m, ‖ξ i‖ ^ q) ≤
          A ^ q + (1000 * A / 433 - A) * ((1000 * A / 433 + A) / ((m : ℝ) - 1)) ^ (q - 1)

/-- Iterated-derivative zero counting on parallel real slices via circular mean, Fubini, Markov, and Rolle (Zhang Section 8 Step 2). -/
def H3 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).roots →
        ∀ S s h_top γ : ℝ, 0 ≤ S → (∑ i : Fin (n - k), ‖ξ i‖) ≤ S →
          0 < s → 0 < h_top → 0 < γ → γ < 1 →
          ((n - k : ℕ) : ℝ) *
            ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
              (Real.pi * (h_top / s))) +
            (2 * S + 4 / 5) / (Real.pi * h_top) <
            (1 - γ) * (((n - k : ℕ) : ℝ) - (k : ℝ) - 1) →
          ∃ θ : ℝ, ∃ h_set : Set ℝ,
            MeasurableSet h_set ∧ h_set ⊆ Set.Ioo 0 h_top ∧
            ENNReal.ofReal (γ * h_top) ≤ volume h_set ∧
            ∀ h ∈ h_set, ∃ P_h : ℝ[X],
              (∀ x : ℝ, P_h.eval x =
                (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im) ∧
              ∀ j < k,
                1 + j ≤ {x : ℝ | -s ≤ x ∧ x ≤ s ∧
                  (Polynomial.derivative^[j] P_h).eval x = 0}.ncard

/-- Lagrange interpolation, two-height recovery, Rouché critical-point confinement, and critical-value disk bound for `28 ≤ n ≤ 255` (Zhang Section 8 Steps 3–5). -/
def H4 : Prop :=
  ∀ n : ℕ, 28 ≤ n → n ≤ 255 →
    ∃ k : ℕ, ∃ E_c A s h_top γ : ℝ,
      2 ≤ k ∧ k + 5 ≤ n ∧ 0 ≤ E_c ∧ 0 < A ∧ 0 < s ∧ 0 < h_top ∧ 0 < γ ∧ γ < 1 ∧
      2 * Real.pi * ((n - k : ℕ) : ℝ) *
          (1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) - 2 / Real.pi) +
        8 * Real.pi * ((n - k : ℕ) : ℝ) *
          (2 / Real.pi - Real.cos (Real.pi / (2 * (k : ℝ))) /
            ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))))) *
          (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1) ≤ E_c ∧
      (4 : ℝ) / 5 + E_c * A ≤ (913 / 500 : ℝ) * A ∧
      ((n - k : ℕ) : ℝ) *
        ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
          (Real.pi * (h_top / s))) +
        (2 * (1000 * A / 433) + 4 / 5) / (Real.pi * h_top) <
        (1 - γ) * (((n - k : ℕ) : ℝ) - (k : ℝ) - 1) ∧
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (List.ofFn ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).roots →
          (∀ i : Fin (n - k), ‖ξ i‖ ≤ A) →
          (∑ i : Fin (n - k), ‖ξ i‖) ≤ 1000 * A / 433 →
          (∀ q : ℕ, 1 ≤ q →
            (∑ i : Fin (n - k), ‖ξ i‖ ^ q) ≤
              A ^ q + (1000 * A / 433 - A) *
                ((1000 * A / 433 + A) / (((n - k : ℕ) : ℝ) - 1)) ^ (q - 1)) →
          ∀ θ : ℝ, ∀ h_set : Set ℝ,
            MeasurableSet h_set → h_set ⊆ Set.Ioo 0 h_top →
            ENNReal.ofReal (γ * h_top) ≤ volume h_set →
            (∀ h ∈ h_set, ∃ P_h : ℝ[X],
              (∀ x : ℝ, P_h.eval x =
                (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im) ∧
              ∀ j < k,
                1 + j ≤ {x : ℝ | -s ≤ x ∧ x ≤ s ∧
                  (Polynomial.derivative^[j] P_h).eval x = 0}.ncard) →
            ∃ w_c : ℂ, ∀ ζ : ℂ, G.derivative.IsRoot ζ → ‖G.eval ζ - w_c‖ < 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn_lo hn_hi F hF hdF hcF hmax _hle w₀ ψ
  obtain ⟨G, hG, hdG, hcG, ⟨x₁, x₂, hx₁, hx₂, hdist⟩, hslice_eq⟩ :=
    affine_line_slice_reduction (by omega : 2 ≤ n) F hF hdF hcF hmax w₀ ψ
  rw [hslice_eq]
  by_contra! hD
  obtain ⟨k, E_c, A, s, h_top, γ, hk2, hk5, hEc0, hA_pos, hs_pos, htop_pos, hγ_pos, hγ_lt,
      hEc_ge, h_balance, h_h3_cond, h_crit⟩ := h4 n hn_lo hn_hi
  have hk2n : k + 2 ≤ n := by omega
  have hm5 : 5 ≤ n - k := by omega
  obtain ⟨hP_mon, hP_deg, hP_cent, _⟩ :=
    monicIteratedDerivative_props (by omega : k < n) G hG hdG hcG
  obtain ⟨ξ, hξ⟩ := exists_root_tuple _ hP_mon hP_deg
  have hsum_zero : (∑ j : Fin (n - k), ξ j) = 0 :=
    centered_roots_sum_zero (by omega) _ hP_mon hP_deg hP_cent ξ hξ
  have hfin_ne : (Finset.univ : Finset (Fin (n - k))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmaxR⟩ := Finset.exists_max_image Finset.univ (fun j => ‖ξ j‖) hfin_ne
  let R : ℝ := ‖ξ i₀‖
  have hR0 : 0 ≤ R := norm_nonneg _
  have hRbd : ∀ j : Fin (n - k), ‖ξ j‖ ≤ R := fun j => hmaxR j (Finset.mem_univ _)
  obtain ⟨hE_fin, hE_upper⟩ := h1 n k hk2 hk2n G hG hdG hcG hD ξ hξ R hR0 hRbd
  obtain ⟨hE_dist, hE_sum⟩ := h2 (n - k) hm5 ξ hsum_zero hE_fin
  let E : ℝ := ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j : Fin (n - k), ‖1 / (z - ξ j)‖) - ‖∑ j : Fin (n - k), (1 / (z - ξ j))‖)).toReal
  change E ≤ (4 : ℝ) / 5 + _ * R at hE_upper
  have hE_upper' : E ≤ (4 : ℝ) / 5 + E_c * R :=
    hE_upper.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hEc_ge hR0))
  have hRi₀ : (913 / 500 : ℝ) * R ≤ E := by
    simpa [R, E] using hE_dist i₀
  have hR_le_A : R ≤ A := by
    have hmul : (913 / 500 : ℝ) * R ≤ (4 : ℝ) / 5 + E_c * R := hRi₀.trans hE_upper'
    have hcoef_pos : 0 < (913 / 500 : ℝ) - E_c := by
      have : (4 : ℝ) / 5 ≤ ((913 / 500 : ℝ) - E_c) * A := by linarith
      nlinarith
    have hsub : ((913 / 500 : ℝ) - E_c) * R ≤ ((913 / 500 : ℝ) - E_c) * A := by linarith
    exact (mul_le_mul_iff_right₀ hcoef_pos).mp hsub
  have hξ_R : ∀ j : Fin (n - k), ‖ξ j‖ ≤ A := fun j => (hRbd j).trans hR_le_A
  have hE_le_A : E ≤ (913 / 500 : ℝ) * A := by
    have : (4 : ℝ) / 5 + E_c * R ≤ (4 : ℝ) / 5 + E_c * A :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hR_le_A hEc0)
    exact (hE_upper'.trans this).trans h_balance
  obtain ⟨hξ_S, hξ_pow⟩ := hE_sum A hA_pos hE_le_A
  have hS0 : 0 ≤ (1000 * A / 433 : ℝ) := by positivity
  obtain ⟨θ, h_set, hmeas, hsub_Ioo, hvol, hslice_zeros⟩ :=
    h3 n k hk2 hk2n G hG hdG hcG hD ξ hξ (1000 * A / 433) s h_top γ hS0 hξ_S
      hs_pos htop_pos hγ_pos hγ_lt h_h3_cond
  obtain ⟨w_c, hw_c⟩ :=
    h_crit G hG hdG hcG ξ hξ hξ_R hξ_S hξ_pow θ h_set hmeas hsub_Ioo hvol hslice_zeros
  have hv₁ := hw_c x₁ hx₁
  have hv₂ := hw_c x₂ hx₂
  have htri : ‖G.eval x₁ - G.eval x₂‖ ≤ ‖G.eval x₁ - w_c‖ + ‖G.eval x₂ - w_c‖ := by
    calc ‖G.eval x₁ - G.eval x₂‖
        = ‖(G.eval x₁ - w_c) - (G.eval x₂ - w_c)‖ := by congr 1; ring
      _ ≤ ‖G.eval x₁ - w_c‖ + ‖G.eval x₂ - w_c‖ := norm_sub_le _ _
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
