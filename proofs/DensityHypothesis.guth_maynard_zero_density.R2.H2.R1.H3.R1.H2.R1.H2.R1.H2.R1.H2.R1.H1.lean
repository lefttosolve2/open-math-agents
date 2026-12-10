import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of the `1`-Separated Inverse-Square Schur Bound

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
1. Elementary telescoping bound `∑_{k ∈ Icc 1 M} 1 / k² ≤ 2` for every `M : ℕ`.
2. Floor-bin injection on `1`-separated subsets of `ℝ`: for every `t₁ ∈ W`, at most one element
   `t₂ ∈ W` with `t₁ < t₂` falls into each unit bin `[t₁ + k, t₁ + k + 1)` (`k = ⌊t₂ - t₁⌋₊ ≥ 1`),
   yielding `∑_{t₂ ∈ W, t₁ < t₂} 1 / (t₂ - t₁)² ≤ 2`, and by reflection `t ↦ -t` the two-sided
   row sum bound `∑_{t₂ ∈ W.erase t₁} 1 / (t₂ - t₁)² ≤ 4`.
3. Symmetric AM–GM Schur test (`2 ‖h t₁‖ ‖h t₂‖ ≤ ‖h t₁‖² + ‖h t₂‖²`) combining row and column
   sums to obtain `≤ 4 B ∑_{t₁ ∈ W} ‖h t₁‖²`.
-/

open Complex Finset
open scoped BigOperators

private lemma sum_inv_sq_Icc_le_two :
    ∀ M : ℕ, (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ)) ≤
      if M = 0 then 0 else 2 - 1 / (M : ℝ)
  | 0 => by simp
  | 1 => by norm_num
  | m + 2 => by
    have ih := sum_inv_sq_Icc_le_two (m + 1)
    have hm1Ne : m + 1 ≠ 0 := by omega
    simp only [hm1Ne, ↓reduceIte] at ih
    have hm2Ne : m + 2 ≠ 0 := by omega
    simp only [hm2Ne, ↓reduceIte]
    have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNotMem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
    rw [hIcc, Finset.sum_insert hNotMem]
    have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hStep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (pow_pos h2 2) (mul_pos h1 h2)]
      push_cast; nlinarith
    linarith

private lemma one_sep_right_inv_sq_sum_le_two (W : Finset ℝ)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) (t₁ : ℝ) (ht₁ : t₁ ∈ W) :
    (∑ t₂ ∈ W.filter (fun t₂ => t₁ < t₂), (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ)) ≤ 2 := by
  let W_pos := W.filter (fun t₂ => t₁ < t₂)
  let bin : ℝ → ℕ := fun t₂ => ⌊t₂ - t₁⌋₊
  have hTermLe : ∀ t₂ ∈ W_pos,
      (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) ≤ (1 : ℝ) / (bin t₂ : ℝ) ^ (2 : ℕ) := by
    intro t₂ ht₂
    simp only [W_pos, Finset.mem_filter] at ht₂
    have hne : t₂ ≠ t₁ := ne_of_gt ht₂.2
    have hDist1 : 1 ≤ t₂ - t₁ := by
      have hd := hSep t₂ ht₂.1 t₁ ht₁ hne
      rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂.2)] at hd
    have hBin1 : 1 ≤ bin t₂ := Nat.le_floor (by norm_num; linarith)
    have hBinPos : (0 : ℝ) < (bin t₂ : ℝ) := by exact_mod_cast hBin1
    have hFloorLe : (bin t₂ : ℝ) ≤ t₂ - t₁ := Nat.floor_le (by linarith)
    exact one_div_le_one_div_of_le (pow_pos hBinPos 2)
      (pow_le_pow_left₀ hBinPos.le hFloorLe 2)
  have hInj : Set.InjOn bin (W_pos : Set ℝ) := by
    intro x hx y hy hEqBin
    by_contra hxy
    simp only [Finset.mem_coe, W_pos, Finset.mem_filter] at hx hy
    have hd : 1 ≤ |x - y| := by simpa [Real.dist_eq] using hSep x hx.1 y hy.1 hxy
    have hxLo : (bin x : ℝ) ≤ x - t₁ := Nat.floor_le (by linarith [hx.2])
    have hxHi : x - t₁ < (bin x : ℝ) + 1 := Nat.lt_floor_add_one (x - t₁)
    have hyLo : (bin y : ℝ) ≤ y - t₁ := Nat.floor_le (by linarith [hy.2])
    have hyHi : y - t₁ < (bin y : ℝ) + 1 := Nat.lt_floor_add_one (y - t₁)
    rw [hEqBin] at hxLo hxHi
    have hLt1 : |x - y| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith
  let Img := W_pos.image bin
  let M := Img.sup id
  have hSub : Img ⊆ Finset.Icc 1 M := by
    intro k hk
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hk
    simp only [W_pos, Finset.mem_filter] at ht₂
    have hDist1 : 1 ≤ t₂ - t₁ := by
      have hd := hSep t₂ ht₂.1 t₁ ht₁ (ne_of_gt ht₂.2)
      rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂.2)] at hd
    exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by norm_num; linarith), Finset.le_sup (f := id) hk⟩
  calc
    ∑ t₂ ∈ W_pos, (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ)
      ≤ ∑ t₂ ∈ W_pos, (1 : ℝ) / (bin t₂ : ℝ) ^ (2 : ℕ) := Finset.sum_le_sum hTermLe
    _ = ∑ k ∈ Img, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) :=
        (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (2 : ℕ)) hInj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
    _ ≤ 2 := by
        have hM := sum_inv_sq_Icc_le_two M
        split_ifs at hM with h0
        · linarith
        · have hPos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith

private lemma one_sep_two_sided_inv_sq_sum_le_four (W : Finset ℝ)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) (t₁ : ℝ) (ht₁ : t₁ ∈ W) :
    (∑ t₂ ∈ W.filter (fun t₂ => t₁ ≠ t₂), (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ)) ≤ 4 := by
  have hPart :
      W.filter (fun t₂ => t₁ ≠ t₂) =
        W.filter (fun t₂ => t₁ < t₂) ∪ W.filter (fun t₂ => t₂ < t₁) := by
    ext t₂; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hw, hne⟩ => (lt_or_gt_of_ne hne).imp (fun h => ⟨hw, h⟩) (fun h => ⟨hw, h⟩),
      fun h => h.elim (fun ⟨hw, hlt⟩ => ⟨hw, hlt.ne⟩) (fun ⟨hw, hgt⟩ => ⟨hw, hgt.ne'⟩)⟩
  have hDisj : Disjoint (W.filter (fun t₂ => t₁ < t₂)) (W.filter (fun t₂ => t₂ < t₁)) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hPart, Finset.sum_union hDisj]
  have hRight := one_sep_right_inv_sq_sum_le_two W hSep t₁ ht₁
  -- Reflect `W` via `x ↦ -x` for the left half
  let W_neg_img : Finset ℝ := W.map ⟨fun x : ℝ => -x, neg_injective⟩
  have hSepNeg : ∀ x ∈ W_neg_img, ∀ y ∈ W_neg_img, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
    have hne₀ : x₀ ≠ y₀ := fun h => hxy (by rw [h])
    simpa [Real.dist_eq, abs_sub_comm] using hSep x₀ hx₀ y₀ hy₀ hne₀
  have ht₁Neg : -t₁ ∈ W_neg_img := Finset.mem_map.mpr ⟨t₁, ht₁, rfl⟩
  have hLeftRefl := one_sep_right_inv_sq_sum_le_two W_neg_img hSepNeg (-t₁) ht₁Neg
  have hEqLeft :
      (∑ t₂ ∈ W.filter (fun t₂ => t₂ < t₁), (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ)) =
        ∑ u ∈ W_neg_img.filter (fun u => -t₁ < u), (1 : ℝ) / (u - -t₁) ^ (2 : ℕ) := by
    refine Finset.sum_nbij' (fun t₂ => -t₂) (fun u => -u) ?_ ?_ ?_ ?_ ?_
    · intro t₂ ht₂
      simp only [Finset.mem_filter] at ht₂ ⊢
      exact ⟨Finset.mem_map.mpr ⟨t₂, ht₂.1, rfl⟩, neg_lt_neg ht₂.2⟩
    · intro u hu
      simp only [W_neg_img, Finset.mem_filter, Finset.mem_map] at hu
      rcases hu with ⟨⟨x₀, hx₀, rfl⟩, hlt⟩
      exact Finset.mem_filter.mpr ⟨by simpa using hx₀, by linarith⟩
    · intro _ _; simp
    · intro _ _; simp
    · intro t₂ _; ring
  linarith [hRight, hLeftRefl, hEqLeft]

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro W h K B L hB hSep hKBound
  have hPointwise : ∀ t₁ ∈ W, ∀ t₂ ∈ W,
      (star (h t₁) * h t₂ * (if t₁ ≠ t₂ ∧ |t₂ - t₁| ≤ L then K t₁ t₂ else 0)).re ≤
        (1 / 2 : ℝ) * B * (‖h t₁‖ ^ 2 + ‖h t₂‖ ^ 2) *
          (if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0) := by
    intro t₁ ht₁ t₂ ht₂
    by_cases hCond : t₁ ≠ t₂ ∧ |t₂ - t₁| ≤ L
    · rcases hCond with ⟨hne, hle⟩
      rw [if_pos ⟨hne, hle⟩, if_pos hne]
      have hReLe : (star (h t₁) * h t₂ * K t₁ t₂).re ≤
          ‖h t₁‖ * ‖h t₂‖ * (B / (t₂ - t₁) ^ (2 : ℕ)) := by
        calc
          (star (h t₁) * h t₂ * K t₁ t₂).re
            ≤ ‖star (h t₁) * h t₂ * K t₁ t₂‖ := Complex.re_le_norm _
          _ = ‖h t₁‖ * ‖h t₂‖ * ‖K t₁ t₂‖ := by rw [norm_mul, norm_mul, norm_star]
          _ ≤ ‖h t₁‖ * ‖h t₂‖ * (B / (t₂ - t₁) ^ (2 : ℕ)) :=
              mul_le_mul_of_nonneg_left (hKBound t₁ ht₁ t₂ ht₂ hne hle) (by positivity)
      have hAMGM : 2 * ‖h t₁‖ * ‖h t₂‖ ≤ ‖h t₁‖ ^ 2 + ‖h t₂‖ ^ 2 := by
        have hsq : 0 ≤ (‖h t₁‖ - ‖h t₂‖) ^ 2 := sq_nonneg _
        nlinarith
      have hInvNN : 0 ≤ B * ((1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ)) := by positivity
      have hComb : ‖h t₁‖ * ‖h t₂‖ * (B / (t₂ - t₁) ^ (2 : ℕ)) ≤
          (1 / 2 : ℝ) * B * (‖h t₁‖ ^ 2 + ‖h t₂‖ ^ 2) *
            ((1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ)) := by
        have h1 := mul_le_mul_of_nonneg_right hAMGM hInvNN
        have hDivEq : B / (t₂ - t₁) ^ (2 : ℕ) = B * ((1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ)) :=
          div_eq_mul_one_div B _
        rw [hDivEq]
        linarith
      exact hReLe.trans hComb
    · rw [if_neg hCond, mul_zero, Complex.zero_re]
      by_cases hne : t₁ ≠ t₂
      · rw [if_pos hne]; positivity
      · rw [if_neg hne]; positivity
  have hRowBound : ∀ t₁ ∈ W,
      (∑ t₂ ∈ W, (if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0)) ≤ 4 := by
    intro t₁ ht₁
    rw [← Finset.sum_filter]
    exact one_sep_two_sided_inv_sq_sum_le_four W hSep t₁ ht₁
  have hColBound : ∀ t₂ ∈ W,
      (∑ t₁ ∈ W, (if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0)) ≤ 4 := by
    intro t₂ ht₂
    have hEq :
        (∑ t₁ ∈ W, (if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0)) =
          ∑ t₁ ∈ W, (if t₂ ≠ t₁ then (1 : ℝ) / (t₁ - t₂) ^ (2 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro t₁ _
      by_cases hne : t₁ = t₂
      · subst hne; simp
      · have hne' : t₂ ≠ t₁ := Ne.symm hne
        simp only [hne, hne', Ne, not_false_eq_true, ↓reduceIte]
        ring
    rw [hEq, ← Finset.sum_filter]
    exact one_sep_two_sided_inv_sq_sum_le_four W hSep t₂ ht₂
  calc
    (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (h t₁) * h t₂ * (if t₁ ≠ t₂ ∧ |t₂ - t₁| ≤ L then K t₁ t₂ else 0)).re)
      ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          (1 / 2 : ℝ) * B * (‖h t₁‖ ^ 2 + ‖h t₂‖ ^ 2) *
            (if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0) :=
        Finset.sum_le_sum fun t₁ ht₁ => Finset.sum_le_sum fun t₂ ht₂ => hPointwise t₁ ht₁ t₂ ht₂
    _ = (1 / 2 : ℝ) * B *
          (∑ t₁ ∈ W, ‖h t₁‖ ^ 2 *
              (∑ t₂ ∈ W, if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0) +
            ∑ t₂ ∈ W, ‖h t₂‖ ^ 2 *
              (∑ t₁ ∈ W, if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0)) := by
        trans
          (∑ t₁ ∈ W, ∑ t₂ ∈ W,
              (1 / 2 : ℝ) * B * ‖h t₁‖ ^ 2 *
                (if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0)) +
            (∑ t₁ ∈ W, ∑ t₂ ∈ W,
              (1 / 2 : ℝ) * B * ‖h t₂‖ ^ 2 *
                (if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0))
        · rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro t₁ _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro t₂ _; ring
        · rw [Finset.sum_comm (s := W) (t := W) (f := fun t₁ t₂ =>
            (1 / 2 : ℝ) * B * ‖h t₂‖ ^ 2 *
              (if t₁ ≠ t₂ then (1 : ℝ) / (t₂ - t₁) ^ (2 : ℕ) else 0))]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl; intro t₁ _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t₂ _; ring
          · apply Finset.sum_congr rfl; intro t₂ _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t₁ _; ring
    _ ≤ (1 / 2 : ℝ) * B *
          ((∑ t₁ ∈ W, ‖h t₁‖ ^ 2 * 4) + (∑ t₂ ∈ W, ‖h t₂‖ ^ 2 * 4)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact Finset.sum_le_sum fun t₁ ht₁ =>
            mul_le_mul_of_nonneg_left (hRowBound t₁ ht₁) (sq_nonneg _)
        · exact Finset.sum_le_sum fun t₂ ht₂ =>
            mul_le_mul_of_nonneg_left (hColBound t₂ ht₂) (sq_nonneg _)
    _ = 4 * B * ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]
        ring
