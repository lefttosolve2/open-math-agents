import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Unit-Sphere Scaling, Two-Stream `[0, 4D]` Matryoshka Window Localization, & Dyadic Shift-Octave Decomposition

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

open Finset
open scoped BigOperators

private lemma prove_unit_sphere_dyad (N : ℕ) (W : Finset ℝ) (Λ : ℝ) (_hΛ : 0 ≤ Λ)
    (hUnit : ∀ u : ℝ → ℂ, (∑ t ∈ W, ‖u t‖ ^ (2 : ℕ) = 1) →
      (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤ Λ)
    (v : ℝ → ℂ) :
    (∑ n ∈ Finset.Ioc N (2 * N),
      ‖∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
      Λ * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ) := by
  let S : ℝ := ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ)
  have hSNN : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hS0 : S = 0
  · have hv0 : ∀ t ∈ W, v t = 0 := by
      have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hS0
      intro t ht
      have hsq := hAll0 t ht
      have hn0 : ‖v t‖ = 0 := sq_eq_zero_iff.mp hsq
      exact norm_eq_zero.mp hn0
    have hLHS0 : (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      have hIn : (∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I)) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [hv0 t ht, zero_mul]
      rw [hIn, norm_zero, zero_pow (by norm_num)]
    rw [hLHS0]
    change (0 : ℝ) ≤ Λ * S
    rw [hS0, mul_zero]
  · have hSPos : 0 < S := lt_of_le_of_ne hSNN (Ne.symm hS0)
    let r : ℝ := Real.sqrt S
    have hrPos : 0 < r := Real.sqrt_pos.mpr hSPos
    have hrSq : r ^ (2 : ℕ) = S := Real.sq_sqrt hSPos.le
    let u : ℝ → ℂ := fun t => ((r⁻¹ : ℝ) : ℂ) * v t
    have huNormSq : ∀ t : ℝ, ‖u t‖ ^ (2 : ℕ) = S⁻¹ * ‖v t‖ ^ (2 : ℕ) := by
      intro t
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrPos.le),
        mul_pow, inv_pow, hrSq]
    have huUnit : ∑ t ∈ W, ‖u t‖ ^ (2 : ℕ) = 1 := by
      simp_rw [huNormSq, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hSPos.ne'
    have hBound := hUnit u huUnit
    have hFactor : ∀ n : ℕ,
        ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ) =
          S⁻¹ * ‖∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ) := by
      intro n
      have hSum : (∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)) =
          ((r⁻¹ : ℝ) : ℂ) * ∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
        dsimp [u]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        ring
      rw [hSum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrPos.le),
        mul_pow, inv_pow, hrSq]
    simp_rw [hFactor, ← Finset.mul_sum] at hBound
    have hMul := mul_le_mul_of_nonneg_left hBound hSPos.le
    rw [← mul_assoc, mul_inv_cancel₀ hSPos.ne', one_mul] at hMul
    linarith

private lemma strip_indicator_partition_real (M : ℕ) (S t val : ℝ) (hS : 0 < S) :
    (if 0 ≤ t ∧ t < (M : ℝ) * S then val else 0) =
      ∑ m ∈ Finset.range M, (if (m : ℝ) * S ≤ t ∧ t < ((m + 1 : ℕ) : ℝ) * S then val else 0) := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty, ite_eq_right_iff]
    intro ⟨h0, hlt⟩
    linarith
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hMS_nn : 0 ≤ (M : ℝ) * S := by positivity
    by_cases ht1 : t < (M : ℝ) * S
    · have ht2 : ¬ ((M : ℝ) * S ≤ t ∧ t < ((M + 1 : ℕ) : ℝ) * S) := fun h => by linarith [h.1]
      rw [if_neg ht2, add_zero]
      by_cases ht0 : 0 ≤ t
      · have hlt2 : t < ((M + 1 : ℕ) : ℝ) * S := by push_cast; linarith
        rw [if_pos ⟨ht0, hlt2⟩, if_pos ⟨ht0, ht1⟩]
      · have h1 : ¬ (0 ≤ t ∧ t < ((M + 1 : ℕ) : ℝ) * S) := fun h => ht0 h.1
        have h2 : ¬ (0 ≤ t ∧ t < (M : ℝ) * S) := fun h => ht0 h.1
        rw [if_neg h1, if_neg h2]
    · have htGe : (M : ℝ) * S ≤ t := le_of_not_gt ht1
      have ht0 : 0 ≤ t := le_trans hMS_nn htGe
      have hNotPrev : ¬ (0 ≤ t ∧ t < (M : ℝ) * S) := fun h => ht1 h.2
      rw [if_neg hNotPrev, zero_add]
      by_cases htNext : t < ((M + 1 : ℕ) : ℝ) * S
      · rw [if_pos ⟨ht0, htNext⟩, if_pos ⟨htGe, htNext⟩]
      · have h1 : ¬ (0 ≤ t ∧ t < ((M + 1 : ℕ) : ℝ) * S) := fun h => htNext h.2
        have h2 : ¬ ((M : ℝ) * S ≤ t ∧ t < ((M + 1 : ℕ) : ℝ) * S) := fun h => htNext h.2
        rw [if_neg h1, if_neg h2]

private lemma single_block_shifted_bound (D Λ_oct a : ℝ) (W : Finset ℝ) (K : ℝ → ℂ)
    (hD : 0 < D) (hΛ : 0 ≤ Λ_oct)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hLoc : ∀ (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),
      W'.card ≤ W.card →
      (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ W', 0 ≤ x ∧ x ≤ 4 * D) →
      (∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) ≤ 1) →
      (∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) ≤ 1) →
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤ Λ_oct)
    (v : ℝ → ℂ) :
    let v₁ : ℝ → ℂ := fun t => if a ≤ t ∧ t < a + 2 * D then v t else 0
    let v₂ : ℝ → ℂ := fun t => if a ≤ t ∧ t < a + 4 * D then v t else 0
    (∑ t₁ ∈ W, ∑ t₂ ∈ W,
      (star (v₁ t₁) * v₂ t₂ *
        (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤
      ((∑ t ∈ W, ‖v₁ t‖ ^ (2 : ℕ) + ∑ t ∈ W, ‖v₂ t‖ ^ (2 : ℕ)) / 2) * Λ_oct := by
  intro v₁ v₂
  let Wm : Finset ℝ := W.filter (fun t => a ≤ t ∧ t < a + 4 * D)
  let W' : Finset ℝ := Wm.image (fun t => t - a)
  have hSub : Wm ⊆ W := Finset.filter_subset _ W
  have hInj : ∀ x ∈ Wm, ∀ y ∈ Wm, x - a = y - a → x = y := fun x _ y _ h => by linarith
  have hCard : W'.card ≤ W.card := by
    calc W'.card = Wm.card := Finset.card_image_of_injOn (fun x hx y hy h => hInj x hx y hy h)
      _ ≤ W.card := Finset.card_le_card hSub
  have hSep' : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨tx, htx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨ty, hty, rfl⟩
    have htxy : tx ≠ ty := fun h => hxy (by rw [h])
    have hd := hSep tx (hSub htx) ty (hSub hty) htxy
    simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hd
  have hIn4D : ∀ x ∈ W', 0 ≤ x ∧ x ≤ 4 * D := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨tx, htx, rfl⟩
    have hmem := (Finset.mem_filter.mp htx).2
    exact ⟨by linarith, by linarith⟩
  have hRestrict2 :
      (∑ t₁ ∈ Wm, ∑ t₂ ∈ W,
        (star (v₁ t₁) * v₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) =
      ∑ t₁ ∈ Wm, ∑ t₂ ∈ Wm,
        (star (v₁ t₁) * v₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re := by
    refine Finset.sum_congr rfl (fun t₁ _ => ?_)
    symm
    refine Finset.sum_subset hSub (fun t₂ ht₂W ht₂Not => ?_)
    have hv20 : v₂ t₂ = 0 := by
      dsimp [v₂]
      rw [if_neg]
      intro h2
      exact ht₂Not (Finset.mem_filter.mpr ⟨ht₂W, h2⟩)
    simp [hv20]
  have hOuterRestrict :
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v₁ t₁) * v₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) =
      ∑ t₁ ∈ Wm, ∑ t₂ ∈ W,
        (star (v₁ t₁) * v₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re := by
    symm
    refine Finset.sum_subset hSub (fun t₁ ht₁W ht₁Not => ?_)
    have hv10 : v₁ t₁ = 0 := by
      dsimp [v₁]
      rw [if_neg]
      intro h1
      exact ht₁Not (Finset.mem_filter.mpr ⟨ht₁W, h1.1, by linarith [h1.2]⟩)
    simp [hv10]
  rw [hOuterRestrict, hRestrict2]
  let s₁ : ℝ := ∑ t ∈ Wm, ‖v₁ t‖ ^ (2 : ℕ)
  let s₂ : ℝ := ∑ t ∈ Wm, ‖v₂ t‖ ^ (2 : ℕ)
  have hs1NN : 0 ≤ s₁ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs2NN : 0 ≤ s₂ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs1Le : s₁ ≤ ∑ t ∈ W, ‖v₁ t‖ ^ (2 : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
  have hs2Le : s₂ ≤ ∑ t ∈ W, ‖v₂ t‖ ^ (2 : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
  have hGoalWm :
      (∑ t₁ ∈ Wm, ∑ t₂ ∈ Wm,
        (star (v₁ t₁) * v₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤
        ((s₁ + s₂) / 2) * Λ_oct := by
    by_cases hs10 : s₁ = 0
    · have hv10 : ∀ t ∈ Wm, v₁ t = 0 := by
        have hAll := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs10
        intro t ht
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hAll t ht))
      have hZ : (∑ t₁ ∈ Wm, ∑ t₂ ∈ Wm,
          (star (v₁ t₁) * v₂ t₂ *
            (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) = 0 := by
        apply Finset.sum_eq_zero
        intro t₁ ht₁
        simp [hv10 t₁ ht₁]
      rw [hZ]
      positivity
    · by_cases hs20 : s₂ = 0
      · have hv20 : ∀ t ∈ Wm, v₂ t = 0 := by
          have hAll := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs20
          intro t ht
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hAll t ht))
        have hZ : (∑ t₁ ∈ Wm, ∑ t₂ ∈ Wm,
            (star (v₁ t₁) * v₂ t₂ *
              (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) = 0 := by
          apply Finset.sum_eq_zero
          intro t₁ _
          apply Finset.sum_eq_zero
          intro t₂ ht₂
          simp [hv20 t₂ ht₂]
        rw [hZ]
        positivity
      · have hs1Pos : 0 < s₁ := lt_of_le_of_ne hs1NN (Ne.symm hs10)
        have hs2Pos : 0 < s₂ := lt_of_le_of_ne hs2NN (Ne.symm hs20)
        let r₁ : ℝ := Real.sqrt s₁
        let r₂ : ℝ := Real.sqrt s₂
        have hr1Pos : 0 < r₁ := Real.sqrt_pos.mpr hs1Pos
        have hr2Pos : 0 < r₂ := Real.sqrt_pos.mpr hs2Pos
        let u₁ : ℝ → ℂ := fun x => ((r₁⁻¹ : ℝ) : ℂ) * v₁ (x + a)
        let u₂ : ℝ → ℂ := fun x => ((r₂⁻¹ : ℝ) : ℂ) * v₂ (x + a)
        have hu1Norm : ∑ x ∈ W', ‖u₁ x‖ ^ (2 : ℕ) ≤ 1 := by
          rw [Finset.sum_image (fun x hx y hy h => hInj x hx y hy h)]
          have hEq : (∑ t ∈ Wm, ‖u₁ (t - a)‖ ^ (2 : ℕ)) = s₁⁻¹ * s₁ := by
            dsimp [u₁, s₁]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have hta : t - a + a = t := sub_add_cancel t a
            rw [hta, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr1Pos.le),
              mul_pow, inv_pow, Real.sq_sqrt hs1Pos.le]
          rw [hEq, inv_mul_cancel₀ hs1Pos.ne']
        have hu2Norm : ∑ x ∈ W', ‖u₂ x‖ ^ (2 : ℕ) ≤ 1 := by
          rw [Finset.sum_image (fun x hx y hy h => hInj x hx y hy h)]
          have hEq : (∑ t ∈ Wm, ‖u₂ (t - a)‖ ^ (2 : ℕ)) = s₂⁻¹ * s₂ := by
            dsimp [u₂, s₂]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have hta : t - a + a = t := sub_add_cancel t a
            rw [hta, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr2Pos.le),
              mul_pow, inv_pow, Real.sq_sqrt hs2Pos.le]
          rw [hEq, inv_mul_cancel₀ hs2Pos.ne']
        have hUnitBnd := hLoc W' u₁ u₂ hCard hSep' hIn4D hu1Norm hu2Norm
        rw [Finset.sum_image (fun x hx y hy h => hInj x hx y hy h)] at hUnitBnd
        have hShiftSum :
            (∑ t₁ ∈ Wm, ∑ x₂ ∈ W',
              (star (u₁ (t₁ - a)) * u₂ x₂ *
                (if D < x₂ - (t₁ - a) ∧ x₂ - (t₁ - a) ≤ 2 * D then K (x₂ - (t₁ - a)) else 0)).re) =
            (r₁⁻¹ * r₂⁻¹) * ∑ t₁ ∈ Wm, ∑ t₂ ∈ Wm,
              (star (v₁ t₁) * v₂ t₂ *
                (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t₁ _ => ?_)
          rw [Finset.sum_image (fun x hx y hy h => hInj x hx y hy h), Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t₂ _ => ?_)
          have hdiff : (t₂ - a) - (t₁ - a) = t₂ - t₁ := by ring
          have ht1a : t₁ - a + a = t₁ := sub_add_cancel t₁ a
          have ht2a : t₂ - a + a = t₂ := sub_add_cancel t₂ a
          change (star (((r₁⁻¹ : ℝ) : ℂ) * v₁ (t₁ - a + a)) *
              (((r₂⁻¹ : ℝ) : ℂ) * v₂ (t₂ - a + a)) *
              (if D < (t₂ - a) - (t₁ - a) ∧ (t₂ - a) - (t₁ - a) ≤ 2 * D
               then K ((t₂ - a) - (t₁ - a)) else 0)).re =
            (r₁⁻¹ * r₂⁻¹) *
              (star (v₁ t₁) * v₂ t₂ *
                (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re
          rw [ht1a, ht2a, hdiff, star_mul, congr_fun Complex.star_def ((r₁⁻¹ : ℝ) : ℂ), Complex.conj_ofReal]
          have hFactorC :
              (star (v₁ t₁) * ((r₁⁻¹ : ℝ) : ℂ)) * (((r₂⁻¹ : ℝ) : ℂ) * v₂ t₂) *
                (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0) =
              (((r₁⁻¹ * r₂⁻¹ : ℝ) : ℂ) *
                (star (v₁ t₁) * v₂ t₂ *
                  (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0))) := by
            push_cast
            ring
          rw [hFactorC, Complex.re_ofReal_mul]
        rw [hShiftSum] at hUnitBnd
        have hMul := mul_le_mul_of_nonneg_left hUnitBnd (mul_nonneg hr1Pos.le hr2Pos.le)
        have hCancel : (r₁ * r₂) * (r₁⁻¹ * r₂⁻¹) = 1 := by
          field_simp [hr1Pos.ne', hr2Pos.ne']
        rw [← mul_assoc, hCancel, one_mul] at hMul
        have hAMGM : r₁ * r₂ ≤ (s₁ + s₂) / 2 := by
          have hSq : 0 ≤ (r₁ - r₂) ^ (2 : ℕ) := sq_nonneg _
          have hs1Eq : r₁ ^ (2 : ℕ) = s₁ := Real.sq_sqrt hs1Pos.le
          have hs2Eq : r₂ ^ (2 : ℕ) = s₂ := Real.sq_sqrt hs2Pos.le
          nlinarith
        exact hMul.trans (mul_le_mul_of_nonneg_right hAMGM hΛ)
  have hSumLe : (s₁ + s₂) / 2 ≤ (∑ t ∈ W, ‖v₁ t‖ ^ (2 : ℕ) + ∑ t ∈ W, ‖v₂ t‖ ^ (2 : ℕ)) / 2 := by
    linarith
  exact hGoalWm.trans (mul_le_mul_of_nonneg_right hSumLe hΛ)

private lemma prove_two_stream_window (D T Λ_oct : ℝ) (W : Finset ℝ) (K : ℝ → ℂ)
    (hD : 0 < D) (hDT : D ≤ T) (hΛ : 0 ≤ Λ_oct)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hInT : ∀ x ∈ W, 0 ≤ x ∧ x ≤ T)
    (hLoc : ∀ (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),
      W'.card ≤ W.card →
      (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ W', 0 ≤ x ∧ x ≤ 4 * D) →
      (∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) ≤ 1) →
      (∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) ≤ 1) →
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤ Λ_oct)
    (v : ℝ → ℂ) :
    (∑ t₁ ∈ W, ∑ t₂ ∈ W,
      (star (v t₁) * v t₂ *
        (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤
      2 * Λ_oct * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ) := by
  have h2D : 0 < 2 * D := by positivity
  let M : ℕ := Nat.floor (T / (2 * D)) + 1
  have hTLt : T < (M : ℝ) * (2 * D) := by
    have hfl : T / (2 * D) < (M : ℝ) := by
      dsimp [M]
      push_cast
      exact Nat.lt_floor_add_one (T / (2 * D))
    exact (div_lt_iff₀ h2D).mp hfl
  let a : ℕ → ℝ := fun m => (m : ℝ) * (2 * D)
  let v₁ : ℕ → ℝ → ℂ := fun m t => if a m ≤ t ∧ t < a m + 2 * D then v t else 0
  let v₂ : ℕ → ℝ → ℂ := fun m t => if a m ≤ t ∧ t < a m + 4 * D then v t else 0
  have hDecomp :
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v t₁) * v t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) =
      ∑ m ∈ Finset.range M, ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v₁ m t₁) * v₂ m t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t₁ ht₁ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t₂ _ => ?_)
    have ht1Bnd := hInT t₁ ht₁
    have ht1In : 0 ≤ t₁ ∧ t₁ < (M : ℝ) * (2 * D) := ⟨ht1Bnd.1, lt_of_le_of_lt ht1Bnd.2 hTLt⟩
    let term : ℝ := (star (v t₁) * v t₂ *
      (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re
    have hPart := strip_indicator_partition_real M (2 * D) t₁ term h2D
    rw [if_pos ht1In] at hPart
    change term = _
    rw [hPart]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have haSucc : ((m + 1 : ℕ) : ℝ) * (2 * D) = a m + 2 * D := by
      dsimp [a]
      push_cast
      ring
    rw [haSucc]
    by_cases hm1 : a m ≤ t₁ ∧ t₁ < a m + 2 * D
    · rw [if_pos hm1]
      have hv1Eq : v₁ m t₁ = v t₁ := if_pos hm1
      rw [hv1Eq]
      by_cases hShift : D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D
      · have hm2 : a m ≤ t₂ ∧ t₂ < a m + 4 * D := ⟨by linarith, by linarith⟩
        have hv2Eq : v₂ m t₂ = v t₂ := if_pos hm2
        rw [hv2Eq]
      · dsimp [term]
        rw [if_neg hShift, mul_zero, mul_zero, Complex.zero_re]
    · rw [if_neg hm1]
      have hv1Eq : v₁ m t₁ = 0 := if_neg hm1
      simp [hv1Eq]
  rw [hDecomp]
  have hBlockBnds :
      (∑ m ∈ Finset.range M, ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v₁ m t₁) * v₂ m t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤
      ∑ m ∈ Finset.range M,
        ((∑ t ∈ W, ‖v₁ m t‖ ^ (2 : ℕ) + ∑ t ∈ W, ‖v₂ m t‖ ^ (2 : ℕ)) / 2) * Λ_oct := by
    refine Finset.sum_le_sum (fun m _ => ?_)
    exact single_block_shifted_bound D Λ_oct (a m) W K hD hΛ hSep hLoc v
  have hSumV1 : (∑ m ∈ Finset.range M, ∑ t ∈ W, ‖v₁ m t‖ ^ (2 : ℕ)) = ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have htBnd := hInT t ht
    have htIn : 0 ≤ t ∧ t < (M : ℝ) * (2 * D) := ⟨htBnd.1, lt_of_le_of_lt htBnd.2 hTLt⟩
    have hPart := strip_indicator_partition_real M (2 * D) t (‖v t‖ ^ (2 : ℕ)) h2D
    rw [if_pos htIn] at hPart
    symm
    rw [hPart]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have haSucc : ((m + 1 : ℕ) : ℝ) * (2 * D) = a m + 2 * D := by
      dsimp [a]
      push_cast
      ring
    rw [haSucc]
    dsimp [v₁]
    split_ifs <;> simp
  have hSumV2 : (∑ m ∈ Finset.range M, ∑ t ∈ W, ‖v₂ m t‖ ^ (2 : ℕ)) ≤
      2 * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ) := by
    rw [Finset.sum_comm]
    have hPoint : ∀ t ∈ W,
        (∑ m ∈ Finset.range M, ‖v₂ m t‖ ^ (2 : ℕ)) ≤ 2 * ‖v t‖ ^ (2 : ℕ) := by
      intro t ht
      have htBnd := hInT t ht
      have hSplit : ∀ m : ℕ,
          ‖v₂ m t‖ ^ (2 : ℕ) =
            (if (m : ℝ) * (2 * D) ≤ t ∧ t < ((m + 1 : ℕ) : ℝ) * (2 * D) then ‖v t‖ ^ (2 : ℕ) else 0) +
            (if ((m + 1 : ℕ) : ℝ) * (2 * D) ≤ t ∧ t < ((m + 2 : ℕ) : ℝ) * (2 * D) then ‖v t‖ ^ (2 : ℕ) else 0) := by
        intro m
        have ha1 : ((m + 1 : ℕ) : ℝ) * (2 * D) = a m + 2 * D := by dsimp [a]; push_cast; ring
        have ha2 : ((m + 2 : ℕ) : ℝ) * (2 * D) = a m + 4 * D := by dsimp [a]; push_cast; ring
        rw [ha1, ha2]
        dsimp [v₂, a]
        by_cases hA : (m : ℝ) * (2 * D) ≤ t ∧ t < (m : ℝ) * (2 * D) + 2 * D
        · have hNotB : ¬ ((m : ℝ) * (2 * D) + 2 * D ≤ t ∧ t < (m : ℝ) * (2 * D) + 4 * D) :=
            fun h => by linarith [h.1, hA.2]
          have hFull : (m : ℝ) * (2 * D) ≤ t ∧ t < (m : ℝ) * (2 * D) + 4 * D :=
            ⟨hA.1, by linarith [hA.2]⟩
          rw [if_pos hFull, if_pos hA, if_neg hNotB, add_zero]
        · by_cases hB : (m : ℝ) * (2 * D) + 2 * D ≤ t ∧ t < (m : ℝ) * (2 * D) + 4 * D
          · have hFull : (m : ℝ) * (2 * D) ≤ t ∧ t < (m : ℝ) * (2 * D) + 4 * D :=
              ⟨by linarith [hB.1], hB.2⟩
            rw [if_pos hFull, if_neg hA, if_pos hB, zero_add]
          · have hNotFull : ¬ ((m : ℝ) * (2 * D) ≤ t ∧ t < (m : ℝ) * (2 * D) + 4 * D) := by
              intro hFull
              by_cases hMid : t < (m : ℝ) * (2 * D) + 2 * D
              · exact hA ⟨hFull.1, hMid⟩
              · exact hB ⟨le_of_not_gt hMid, hFull.2⟩
            rw [if_neg hNotFull, if_neg hA, if_neg hB, norm_zero, zero_pow (by norm_num), add_zero]
      simp_rw [hSplit, Finset.sum_add_distrib]
      have htIn1 : 0 ≤ t ∧ t < (M : ℝ) * (2 * D) := ⟨htBnd.1, lt_of_le_of_lt htBnd.2 hTLt⟩
      have hPart1 := strip_indicator_partition_real M (2 * D) t (‖v t‖ ^ (2 : ℕ)) h2D
      rw [if_pos htIn1] at hPart1
      have htIn2 : 0 ≤ t ∧ t < ((M + 1 : ℕ) : ℝ) * (2 * D) := by
        refine ⟨htBnd.1, lt_trans htIn1.2 ?_⟩
        push_cast
        linarith
      have hPart2 := strip_indicator_partition_real (M + 1) (2 * D) t (‖v t‖ ^ (2 : ℕ)) h2D
      rw [if_pos htIn2] at hPart2
      have hShiftLe :
          (∑ m ∈ Finset.range M,
            (if ((m + 1 : ℕ) : ℝ) * (2 * D) ≤ t ∧ t < ((m + 2 : ℕ) : ℝ) * (2 * D)
             then ‖v t‖ ^ (2 : ℕ) else 0)) ≤
          ∑ k ∈ Finset.range (M + 1),
            (if (k : ℝ) * (2 * D) ≤ t ∧ t < ((k + 1 : ℕ) : ℝ) * (2 * D)
             then ‖v t‖ ^ (2 : ℕ) else 0) := by
        conv_rhs => rw [Finset.sum_range_succ']
        have h0NN : 0 ≤ (if ((0 : ℕ) : ℝ) * (2 * D) ≤ t ∧ t < ((0 + 1 : ℕ) : ℝ) * (2 * D)
            then ‖v t‖ ^ (2 : ℕ) else 0) := by
          split_ifs <;> positivity
        have hSame :
            (∑ m ∈ Finset.range M,
              (if ((m + 1 : ℕ) : ℝ) * (2 * D) ≤ t ∧ t < ((m + 2 : ℕ) : ℝ) * (2 * D)
               then ‖v t‖ ^ (2 : ℕ) else 0)) =
            ∑ m ∈ Finset.range M,
              (if ((m + 1 : ℕ) : ℝ) * (2 * D) ≤ t ∧ t < (((m + 1) + 1 : ℕ) : ℝ) * (2 * D)
               then ‖v t‖ ^ (2 : ℕ) else 0) := rfl
        rw [hSame]
        linarith
      linarith
    calc (∑ t ∈ W, ∑ m ∈ Finset.range M, ‖v₂ m t‖ ^ (2 : ℕ))
        ≤ ∑ t ∈ W, 2 * ‖v t‖ ^ (2 : ℕ) := Finset.sum_le_sum hPoint
      _ = 2 * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ) := by rw [← Finset.mul_sum]
  have hTotalCoeff :
      (∑ m ∈ Finset.range M,
        ((∑ t ∈ W, ‖v₁ m t‖ ^ (2 : ℕ) + ∑ t ∈ W, ‖v₂ m t‖ ^ (2 : ℕ)) / 2) * Λ_oct) ≤
      2 * Λ_oct * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ) := by
    have hFactor :
        (∑ m ∈ Finset.range M,
          ((∑ t ∈ W, ‖v₁ m t‖ ^ (2 : ℕ) + ∑ t ∈ W, ‖v₂ m t‖ ^ (2 : ℕ)) / 2) * Λ_oct) =
        (((∑ m ∈ Finset.range M, ∑ t ∈ W, ‖v₁ m t‖ ^ (2 : ℕ)) +
          (∑ m ∈ Finset.range M, ∑ t ∈ W, ‖v₂ m t‖ ^ (2 : ℕ))) / 2) * Λ_oct := by
      rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [hFactor]
    have hS_nn : 0 ≤ ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  exact hBlockBnds.trans hTotalCoeff

private lemma dyadic_octave_partition_real (J : ℕ) (L x val : ℝ) (hL : 0 < L) :
    (if L < x ∧ x ≤ L * (2 : ℝ) ^ J then val else 0) =
      ∑ j ∈ Finset.range J,
        (if L * (2 : ℝ) ^ j < x ∧ x ≤ L * (2 : ℝ) ^ (j + 1) then val else 0) := by
  induction J with
  | zero =>
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, ite_eq_right_iff]
    intro ⟨h1, h2⟩
    linarith
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hPowGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
    have hLGe : L ≤ L * (2 : ℝ) ^ J := le_mul_of_one_le_right hL.le hPowGe1
    by_cases hx1 : x ≤ L * (2 : ℝ) ^ J
    · have hNotNext : ¬ (L * (2 : ℝ) ^ J < x ∧ x ≤ L * (2 : ℝ) ^ (J + 1)) :=
        fun h => by linarith [h.1]
      rw [if_neg hNotNext, add_zero]
      by_cases hxL : L < x
      · have hxNext : x ≤ L * (2 : ℝ) ^ (J + 1) := by
          have h2 : L * (2 : ℝ) ^ (J + 1) = 2 * (L * (2 : ℝ) ^ J) := by ring
          linarith [show 0 < L * (2 : ℝ) ^ J by positivity]
        rw [if_pos ⟨hxL, hxNext⟩, if_pos ⟨hxL, hx1⟩]
      · have h1 : ¬ (L < x ∧ x ≤ L * (2 : ℝ) ^ (J + 1)) := fun h => hxL h.1
        have h2 : ¬ (L < x ∧ x ≤ L * (2 : ℝ) ^ J) := fun h => hxL h.1
        rw [if_neg h1, if_neg h2]
    · have hxGt : L * (2 : ℝ) ^ J < x := lt_of_not_ge hx1
      have hxL : L < x := lt_of_le_of_lt hLGe hxGt
      have hNotPrev : ¬ (L < x ∧ x ≤ L * (2 : ℝ) ^ J) := fun h => hx1 h.2
      rw [if_neg hNotPrev, zero_add]
      by_cases hxNext : x ≤ L * (2 : ℝ) ^ (J + 1)
      · rw [if_pos ⟨hxL, hxNext⟩, if_pos ⟨hxGt, hxNext⟩]
      · have h1 : ¬ (L < x ∧ x ≤ L * (2 : ℝ) ^ (J + 1)) := fun h => hxNext h.2
        have h2 : ¬ (L * (2 : ℝ) ^ J < x ∧ x ≤ L * (2 : ℝ) ^ (J + 1)) := fun h => hxNext h.2
        rw [if_neg h1, if_neg h2]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexpHalfSq : Real.exp (1 / 2) * Real.exp (1 / 2) < 2 * 2 := by
    rw [← Real.exp_add]
    norm_num
    exact hexp1
  have hexpHalfLt2 : Real.exp (1 / 2) < 2 := by
    nlinarith [Real.exp_pos (1 / 2)]
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hexpHalfLt2
  rw [Real.log_exp] at hlog
  exact hlog.le

private lemma prove_dyadic_octave_sum (L T δ M_bound : ℝ) (W : Finset ℝ) (v : ℝ → ℂ) (K : ℝ → ℂ)
    (hL1 : 1 ≤ L) (hLT : L < T) (hδ : 0 < δ) (hM : 0 ≤ M_bound)
    (hInT : ∀ x ∈ W, 0 ≤ x ∧ x ≤ T)
    (hPerOct : ∀ D : ℝ, L ≤ D → D ≤ T →
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v t₁) * v t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤ M_bound) :
    (∑ t₁ ∈ W, ∑ t₂ ∈ W,
      (star (v t₁) * v t₂ * (if L < t₂ - t₁ then K (t₂ - t₁) else 0)).re) ≤
      (2 / δ + 1) * T ^ δ * M_bound := by
  have hLPos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hT1 : 1 ≤ T := le_trans hL1 hLT.le
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hDivGe1 : 1 ≤ T / L := (one_le_div hLPos).mpr hLT.le
  let K_nat : ℕ := Nat.floor (T / L)
  have hK1 : 1 ≤ K_nat := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hDivGe1)
  have hKNe0 : K_nat ≠ 0 := by omega
  let m_log : ℕ := Nat.log 2 K_nat
  let J : ℕ := m_log + 1
  have hPowGtK : K_nat < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) K_nat
  have hTLtTop : T < L * (2 : ℝ) ^ J := by
    have hfl : T / L < (K_nat : ℝ) + 1 := Nat.lt_floor_add_one (T / L)
    have hle : (K_nat : ℝ) + 1 ≤ ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast hPowGtK
    rw [Nat.cast_pow, Nat.cast_ofNat] at hle
    linarith [(div_lt_iff₀ hLPos).mp (lt_of_lt_of_le hfl hle)]
  have hPowLeK : 2 ^ m_log ≤ K_nat := Nat.pow_log_le_self 2 hKNe0
  have hDecomp :
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v t₁) * v t₂ * (if L < t₂ - t₁ then K (t₂ - t₁) else 0)).re) =
      ∑ j ∈ Finset.range J, ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v t₁) * v t₂ *
          (if (L * (2 : ℝ) ^ j) < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * (L * (2 : ℝ) ^ j)
           then K (t₂ - t₁) else 0)).re := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t₁ ht₁ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t₂ ht₂ => ?_)
    have h1 := hInT t₁ ht₁
    have h2 := hInT t₂ ht₂
    have hDiffLeTop : t₂ - t₁ ≤ L * (2 : ℝ) ^ J := by linarith
    let term : ℝ := (star (v t₁) * v t₂ * K (t₂ - t₁)).re
    have hLHS : (star (v t₁) * v t₂ * (if L < t₂ - t₁ then K (t₂ - t₁) else 0)).re =
        if L < t₂ - t₁ ∧ t₂ - t₁ ≤ L * (2 : ℝ) ^ J then term else 0 := by
      by_cases hGt : L < t₂ - t₁
      · rw [if_pos hGt, if_pos ⟨hGt, hDiffLeTop⟩]
      · have hNot : ¬ (L < t₂ - t₁ ∧ t₂ - t₁ ≤ L * (2 : ℝ) ^ J) := fun h => hGt h.1
        rw [if_neg hGt, if_neg hNot, mul_zero, Complex.zero_re]
    rw [hLHS, dyadic_octave_partition_real J L (t₂ - t₁) term hLPos]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hNext : L * (2 : ℝ) ^ (j + 1) = 2 * (L * (2 : ℝ) ^ j) := by ring
    rw [hNext]
    split_ifs <;> simp [term]
  rw [hDecomp]
  have hEachOct : ∀ j ∈ Finset.range J,
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v t₁) * v t₂ *
          (if (L * (2 : ℝ) ^ j) < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * (L * (2 : ℝ) ^ j)
           then K (t₂ - t₁) else 0)).re) ≤ M_bound := by
    intro j hj
    have hjLe : j ≤ m_log := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hPowLe : 2 ^ j ≤ K_nat := le_trans (Nat.pow_le_pow_right (by norm_num) hjLe) hPowLeK
    have hPowLeR : (2 : ℝ) ^ j ≤ (K_nat : ℝ) := by exact_mod_cast hPowLe
    have hDGeL : L ≤ L * (2 : ℝ) ^ j := le_mul_of_one_le_right hLPos.le (one_le_pow₀ (by norm_num))
    have hDLeT : L * (2 : ℝ) ^ j ≤ T := by
      calc L * (2 : ℝ) ^ j ≤ L * (K_nat : ℝ) := mul_le_mul_of_nonneg_left hPowLeR hLPos.le
        _ ≤ L * (T / L) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hLPos.le
        _ = T := mul_div_cancel₀ T hLPos.ne'
    exact hPerOct (L * (2 : ℝ) ^ j) hDGeL hDLeT
  have hSumLe :
      (∑ j ∈ Finset.range J, ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v t₁) * v t₂ *
          (if (L * (2 : ℝ) ^ j) < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * (L * (2 : ℝ) ^ j)
           then K (t₂ - t₁) else 0)).re) ≤ (J : ℝ) * M_bound := by
    calc _ ≤ ∑ _j ∈ Finset.range J, M_bound := Finset.sum_le_sum hEachOct
      _ = (J : ℝ) * M_bound := by simp
  have hPowMLeT : (2 : ℝ) ^ m_log ≤ T := by
    have hPowLeR : (2 : ℝ) ^ m_log ≤ (K_nat : ℝ) := by exact_mod_cast hPowLeK
    have hKLeDiv : (K_nat : ℝ) ≤ T / L := Nat.floor_le (by positivity)
    have hDivLeT : T / L ≤ T := div_le_self hTPos.le hL1
    exact le_trans hPowLeR (le_trans hKLeDiv hDivLeT)
  have hLogLe : (m_log : ℝ) * Real.log 2 ≤ Real.log T := by
    have hlog := Real.log_le_log (by positivity) hPowMLeT
    rwa [Real.log_pow] at hlog
  have hmLeLog : (m_log : ℝ) ≤ 2 * Real.log T := by
    have hHalf := half_le_log_two
    nlinarith [show (0 : ℝ) ≤ (m_log : ℝ) by positivity]
  have hLogLeRpow : δ * Real.log T ≤ T ^ δ := by
    rw [Real.rpow_def_of_pos hTPos]
    linarith [Real.add_one_le_exp (Real.log T * δ)]
  have hmLeRpow : (m_log : ℝ) ≤ (2 / δ) * T ^ δ := by
    have hMul := mul_le_mul_of_nonneg_left hLogLeRpow (by positivity : 0 ≤ 2 / δ)
    have hCancel : (2 / δ) * (δ * Real.log T) = 2 * Real.log T := by field_simp [hδ.ne']
    rw [hCancel] at hMul
    exact le_trans hmLeLog hMul
  have hOneLeRpow : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ.le
  have hJLe : (J : ℝ) ≤ (2 / δ + 1) * T ^ δ := by
    have hJEq : (J : ℝ) = (m_log : ℝ) + 1 := by dsimp [J]; push_cast; ring
    rw [hJEq]
    linarith
  exact hSumLe.trans (mul_le_mul_of_nonneg_right hJLe hM)

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  ⟨prove_unit_sphere_dyad, prove_two_stream_window, prove_dyadic_octave_sum⟩
