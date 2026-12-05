import OMAStatements.S_mo_481047
import Mathlib

/-!
Disproof of MathOverflow 481047 (`OMA.S_mo_481047.main`).

Adapted from the constructive counterexample in Answer 1 by `ssss nnnn`:
https://mathoverflow.net/questions/481047

For support points `x i = (2 * i + 1) / 4 > 0` (`i ∈ ℕ`), we first prove by induction
on `m` that there exist finite-support probability weights matching the first `m + 1`
moment-split equations. Taking a subsequential limit via compactness of `ℕ → [0, 1]` and
passing to the limit using the `(k + 1)`-th moment tail bound yields a discrete
probability distribution on `ℕ` (with `U i = x i > 0`) satisfying all finite moments
and the moment ratio `1 / 2` for every `k : ℕ`.
-/

namespace OMA.P_mo_481047

open MeasureTheory Finset Filter
open scoped ENNReal Topology

noncomputable def x (i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / 4

lemma x_pos (i : ℕ) : 0 < x i := by
  unfold x
  positivity

lemma x_strictMono : StrictMono x := by
  intro i j hij
  unfold x
  have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

lemma x_lt_thresh (k i : ℕ) (hi : i ≤ k) : x i < ((k : ℝ) + 1) / 2 := by
  unfold x
  have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi
  linarith

lemma thresh_le_x (k i : ℕ) (hi : k + 1 ≤ i) : ((k : ℝ) + 1) / 2 ≤ x i := by
  unfold x
  have : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi
  linarith

lemma finite_weights :
    ∀ m : ℕ, ∀ y : ℕ → ℝ, 0 < y 0 → StrictMono y →
      ∃ w : ℕ → ℝ,
        (∀ i, 0 ≤ w i) ∧
        (∀ i, m + 2 ≤ i → w i = 0) ∧
        (∑ i ∈ range (m + 2), w i = 1) ∧
        (∀ k ≤ m, ∑ i ∈ range (k + 1), w i * y i ^ k =
          ∑ i ∈ Ico (k + 1) (m + 2), w i * y i ^ k) := by
  intro m
  induction m with
  | zero =>
    intro y _ _
    refine ⟨fun i => if i ≤ 1 then 1 / 2 else 0, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> norm_num
    · intro i hi
      have hnot : ¬ i ≤ 1 := by omega
      simp [hnot]
    · norm_num [Finset.sum_range_succ]
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [Finset.range_one, Nat.Ico_succ_singleton]
  | succ m ih =>
    intro y hy0 hy
    obtain ⟨p, hp_nonneg, hp_supp, hp_sum, hp_mom⟩ := ih y hy0 hy
    let y' : ℕ → ℝ := fun i => if i ≤ m then y i else y (i + 1)
    have hy'0 : 0 < y' 0 := by simp [y', hy0]
    have hy'_mono : StrictMono y' := by
      intro i j hij
      dsimp [y']
      split_ifs with hi hj hj
      · exact hy hij
      · exact hy (by omega)
      · omega
      · exact hy (by omega)
    obtain ⟨q₀, hq0_nonneg, hq0_supp, hq0_sum, hq0_mom⟩ := ih y' hy'0 hy'_mono
    let q : ℕ → ℝ := fun i => if i ≤ m then q₀ i else if i = m + 2 then q₀ (m + 1) else 0
    have hq_nonneg : ∀ i, 0 ≤ q i := by
      intro i
      dsimp [q]
      split_ifs
      · exact hq0_nonneg i
      · exact hq0_nonneg (m + 1)
      · norm_num
    have hq_supp : ∀ i, m + 3 ≤ i → q i = 0 := by
      intro i hi
      dsimp [q]
      have h1 : ¬ i ≤ m := by omega
      have h2 : i ≠ m + 2 := by omega
      simp [h1, h2]
    have hq_sum : ∑ i ∈ range (m + 3), q i = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hq_m1 : q (m + 1) = 0 := by simp [q]
      have hq_m2 : q (m + 2) = q₀ (m + 1) := by simp [q]
      have hq_lt : ∑ i ∈ range (m + 1), q i = ∑ i ∈ range (m + 1), q₀ i := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [q, him]
      rw [hq_m1, hq_m2, hq_lt, add_zero]
      simpa [Finset.sum_range_succ] using hq0_sum
    have hq_mom : ∀ k ≤ m, ∑ i ∈ range (k + 1), q i * y i ^ k =
        ∑ i ∈ Ico (k + 1) (m + 3), q i * y i ^ k := by
      intro k hk
      have hlhs : ∑ i ∈ range (k + 1), q i * y i ^ k =
          ∑ i ∈ range (k + 1), q₀ i * y' i ^ k := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have him : i ≤ m := by
          have := Finset.mem_range.mp hi
          omega
        simp [q, y', him]
      have hrhs : ∑ i ∈ Ico (k + 1) (m + 3), q i * y i ^ k =
          ∑ i ∈ Ico (k + 1) (m + 2), q₀ i * y' i ^ k := by
        rw [Finset.sum_Ico_succ_top (by omega : k + 1 ≤ m + 2)]
        rw [Finset.sum_Ico_succ_top (by omega : k + 1 ≤ m + 1)]
        have hq_m1 : q (m + 1) = 0 := by simp [q]
        have hq_m2 : q (m + 2) = q₀ (m + 1) := by simp [q]
        have hy'_m1 : y' (m + 1) = y (m + 2) := by simp [y']
        rw [hq_m1, zero_mul, add_zero, hq_m2, ← hy'_m1]
        rw [Finset.sum_Ico_succ_top (by omega : k + 1 ≤ m + 1)]
        congr 1
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have him : i ≤ m := by
          have := Finset.mem_Ico.mp hi
          omega
        simp [q, y', him]
      rw [hlhs, hrhs]
      exact hq0_mom k hk
    have hp_m2 : p (m + 2) = 0 := hp_supp (m + 2) le_rfl
    have hp_sum' : ∑ i ∈ range (m + 3), p i = 1 := by
      rw [Finset.sum_range_succ, hp_m2, add_zero]
      exact hp_sum
    have hp_mom' : ∀ k ≤ m, ∑ i ∈ range (k + 1), p i * y i ^ k =
        ∑ i ∈ Ico (k + 1) (m + 3), p i * y i ^ k := by
      intro k hk
      rw [Finset.sum_Ico_succ_top (by omega : k + 1 ≤ m + 2), hp_m2, zero_mul, add_zero]
      exact hp_mom k hk
    let D : (ℕ → ℝ) → ℝ := fun w =>
      (∑ i ∈ range (m + 2), w i * y i ^ (m + 1)) -
        (∑ i ∈ Ico (m + 2) (m + 3), w i * y i ^ (m + 1))
    have hDp : 0 ≤ D p := by
      dsimp [D]
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hp_m2, zero_mul, sub_zero]
      refine Finset.sum_nonneg (fun i _ => ?_)
      refine mul_nonneg (hp_nonneg i) (pow_nonneg ?_ _)
      exact le_of_lt (lt_of_lt_of_le hy0 (hy.monotone (Nat.zero_le i)))
    have hDq : D q ≤ 0 := by
      dsimp [D]
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      rw [Finset.sum_range_succ]
      have hq_m1 : q (m + 1) = 0 := by simp [q]
      have hq_m2 : q (m + 2) = q₀ (m + 1) := by simp [q]
      rw [hq_m1, zero_mul, add_zero, hq_m2]
      have hlt : ∑ i ∈ range (m + 1), q i * y i ^ (m + 1) =
          ∑ i ∈ range (m + 1), q₀ i * y i ^ (m + 1) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [q, him]
      rw [hlt]
      have hbound : ∑ i ∈ range (m + 1), q₀ i * y i ^ (m + 1) ≤
          (∑ i ∈ range (m + 1), q₀ i * y i ^ m) * y (m + 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i hi => ?_)
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hy_le : y i ≤ y (m + 2) := hy.monotone (by omega)
        have hy_pow_nonneg : 0 ≤ y i ^ m :=
          pow_nonneg (le_of_lt (lt_of_lt_of_le hy0 (hy.monotone (Nat.zero_le i)))) _
        calc q₀ i * y i ^ (m + 1)
            = q₀ i * y i ^ m * y i := by ring
          _ ≤ q₀ i * y i ^ m * y (m + 2) := by
              exact mul_le_mul_of_nonneg_left hy_le (mul_nonneg (hq0_nonneg i) hy_pow_nonneg)
      have heq_m : ∑ i ∈ range (m + 1), q₀ i * y i ^ m = q₀ (m + 1) * y (m + 2) ^ m := by
        have h1 := hq0_mom m le_rfl
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
        have hy'_m1 : y' (m + 1) = y (m + 2) := by simp [y']
        rw [hy'_m1] at h1
        rw [← h1]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [y', him]
      have hmul : (∑ i ∈ range (m + 1), q₀ i * y i ^ m) * y (m + 2) =
          q₀ (m + 1) * y (m + 2) ^ (m + 1) := by
        rw [heq_m]
        ring
      linarith
    let t : ℝ := if D p - D q = 0 then 0 else (-D q) / (D p - D q)
    have ht0 : 0 ≤ t := by
      dsimp [t]
      split_ifs with h0
      · norm_num
      · exact div_nonneg (neg_nonneg.mpr hDq) (sub_nonneg.mpr (le_trans hDq hDp))
    have ht1 : t ≤ 1 := by
      dsimp [t]
      split_ifs with h0
      · norm_num
      · have hpos : 0 < D p - D q := lt_of_le_of_ne (sub_nonneg.mpr (le_trans hDq hDp)) (Ne.symm h0)
        rw [div_le_one hpos]
        linarith
    let r : ℕ → ℝ := fun i => t * p i + (1 - t) * q i
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ht0 (hp_nonneg i)) (mul_nonneg (sub_nonneg.mpr ht1) (hq_nonneg i))
    · intro i hi
      have hpi : p i = 0 := hp_supp i (by omega)
      have hqi : q i = 0 := hq_supp i hi
      simp [r, hpi, hqi]
    · calc ∑ i ∈ range (m + 3), r i
          = t * ∑ i ∈ range (m + 3), p i + (1 - t) * ∑ i ∈ range (m + 3), q i := by
            simp only [r, Finset.sum_add_distrib, Finset.mul_sum]
        _ = t * 1 + (1 - t) * 1 := by rw [hp_sum', hq_sum]
        _ = 1 := by ring
    · intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
        calc ∑ i ∈ range (k + 1), r i * y i ^ k
            = t * ∑ i ∈ range (k + 1), p i * y i ^ k +
                (1 - t) * ∑ i ∈ range (k + 1), q i * y i ^ k := by
              simp only [r, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = t * ∑ i ∈ Ico (k + 1) (m + 3), p i * y i ^ k +
                (1 - t) * ∑ i ∈ Ico (k + 1) (m + 3), q i * y i ^ k := by
              rw [hp_mom' k hkm, hq_mom k hkm]
          _ = ∑ i ∈ Ico (k + 1) (m + 3), r i * y i ^ k := by
              simp only [r, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      · have hDr : D r = 0 := by
          have hlin : D r = t * D p + (1 - t) * D q := by
            simp only [D, r, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
          rw [hlin]
          dsimp [t]
          split_ifs with h0
          · have hDq0 : D q = 0 := by linarith
            simp [hDq0]
          · field_simp [h0]
            ring
        dsimp [D] at hDr
        linarith

lemma exists_seq_weights :
    ∃ w : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ w m i) ∧
      (∀ m i, m + 2 ≤ i → w m i = 0) ∧
      (∀ m, ∑ i ∈ range (m + 2), w m i = 1) ∧
      (∀ m k, k ≤ m → ∑ i ∈ range (k + 1), w m i * x i ^ k =
        ∑ i ∈ Ico (k + 1) (m + 2), w m i * x i ^ k) := by
  have h := fun m => finite_weights m x (x_pos 0) x_strictMono
  choose w hw1 hw2 hw3 hw4 using h
  exact ⟨w, hw1, hw2, hw3, hw4⟩

lemma exists_limit_weights :
    ∃ p : ℕ → ℝ,
      (∀ i, 0 ≤ p i) ∧
      p 0 = 1 / 2 ∧
      (∀ k : ℕ, Summable (fun i => p i * x i ^ k)) ∧
      (∀ k : ℕ, ∑' i, p i * x i ^ k = 2 * ∑ i ∈ range (k + 1), p i * x i ^ k) := by
  obtain ⟨w, hw_nonneg, hw_supp, hw_sum, hw_mom⟩ := exists_seq_weights
  have hw_le_one : ∀ m i, w m i ≤ 1 := by
    intro m i
    by_cases hi : i < m + 2
    · calc w m i ≤ ∑ j ∈ range (m + 2), w m j :=
            Finset.single_le_sum (fun j _ => hw_nonneg m j) (Finset.mem_range.mpr hi)
        _ = 1 := hw_sum m
    · rw [hw_supp m i (by omega)]
      norm_num
  have hw_zero : ∀ m, w m 0 = 1 / 2 := by
    intro m
    have hm0 := hw_mom m 0 (Nat.zero_le m)
    simp only [zero_add, pow_zero, mul_one, Finset.range_one, Finset.sum_singleton] at hm0
    have hsplit : ∑ i ∈ range (m + 2), w m i = w m 0 + ∑ i ∈ Ico 1 (m + 2), w m i := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive (w m) (by omega) (by omega : 1 ≤ m + 2)]
      simp [Nat.Ico_succ_singleton]
    linarith [hw_sum m]
  let W : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) := fun m i => ⟨w m i, hw_nonneg m i, hw_le_one m i⟩
  obtain ⟨P, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := W) (fun _ => Set.mem_univ _)
  let p : ℕ → ℝ := fun i => (P i).1
  have hp_lim : ∀ i, Tendsto (fun j => w (φ j) i) atTop (nhds (p i)) := fun i =>
    (continuous_subtype_val.continuousAt.tendsto).comp ((tendsto_pi_nhds.mp hφ_lim) i)
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => (P i).2.1
  have hp_zero : p 0 = 1 / 2 := by
    have hconst : Tendsto (fun j => w (φ j) 0) atTop (nhds (1 / 2)) := by
      simp only [hw_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hp_lim 0) hconst
  have hp_tail : ∀ k M : ℕ, k + 2 ≤ M →
      0 ≤ (∑ i ∈ range (k + 1), p i * x i ^ k) - ∑ i ∈ Ico (k + 1) M, p i * x i ^ k ∧
      (∑ i ∈ range (k + 1), p i * x i ^ k) - ∑ i ∈ Ico (k + 1) M, p i * x i ^ k ≤
        x (k + 1) ^ (k + 1) / x M := by
    intro k M hMk
    have hseq : ∀ j, max M (k + 1) ≤ j →
        0 ≤ (∑ i ∈ range (k + 1), w (φ j) i * x i ^ k) -
          ∑ i ∈ Ico (k + 1) M, w (φ j) i * x i ^ k ∧
        (∑ i ∈ range (k + 1), w (φ j) i * x i ^ k) -
          ∑ i ∈ Ico (k + 1) M, w (φ j) i * x i ^ k ≤
          x (k + 1) ^ (k + 1) / x M := by
      intro j hj
      have hφj : max M (k + 1) ≤ φ j := le_trans hj (hφ_mono.id_le j)
      let m := φ j
      have hm_k : k ≤ m := by omega
      have hm_k1 : k + 1 ≤ m := by omega
      have hm_M : M ≤ m := by omega
      have hsplit : ∑ i ∈ Ico (k + 1) (m + 2), w m i * x i ^ k =
          (∑ i ∈ Ico (k + 1) M, w m i * x i ^ k) +
            ∑ i ∈ Ico M (m + 2), w m i * x i ^ k :=
        (Finset.sum_Ico_consecutive (fun i => w m i * x i ^ k) (by omega) (by omega)).symm
      have hdiff : (∑ i ∈ range (k + 1), w m i * x i ^ k) -
          ∑ i ∈ Ico (k + 1) M, w m i * x i ^ k =
          ∑ i ∈ Ico M (m + 2), w m i * x i ^ k := by
        linarith [hw_mom m k hm_k]
      constructor
      · rw [hdiff]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw_nonneg m i) (pow_nonneg (le_of_lt (x_pos i)) k))
      · rw [hdiff]
        have hmul : x M * ∑ i ∈ Ico M (m + 2), w m i * x i ^ k ≤ x (k + 1) ^ (k + 1) := by
          calc x M * ∑ i ∈ Ico M (m + 2), w m i * x i ^ k
              = ∑ i ∈ Ico M (m + 2), w m i * (x M * x i ^ k) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => by ring)
            _ ≤ ∑ i ∈ Ico M (m + 2), w m i * x i ^ (k + 1) := by
                refine Finset.sum_le_sum (fun i hi => ?_)
                have hMi : M ≤ i := (Finset.mem_Ico.mp hi).1
                have hxM_le : x M ≤ x i := x_strictMono.monotone hMi
                have hpow : 0 ≤ x i ^ k := pow_nonneg (le_of_lt (x_pos i)) k
                calc w m i * (x M * x i ^ k)
                    ≤ w m i * (x i * x i ^ k) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxM_le hpow) (hw_nonneg m i)
                  _ = w m i * x i ^ (k + 1) := by ring
            _ ≤ ∑ i ∈ Ico (k + 2) (m + 2), w m i * x i ^ (k + 1) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ?_)
                · exact Finset.Ico_subset_Ico_left hMk
                · exact mul_nonneg (hw_nonneg m i) (pow_nonneg (le_of_lt (x_pos i)) (k + 1))
            _ = ∑ i ∈ range (k + 2), w m i * x i ^ (k + 1) := (hw_mom m (k + 1) hm_k1).symm
            _ ≤ ∑ i ∈ range (k + 2), w m i * x (k + 1) ^ (k + 1) := by
                refine Finset.sum_le_sum (fun i hi => ?_)
                have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hpow_le : x i ^ (k + 1) ≤ x (k + 1) ^ (k + 1) :=
                  pow_le_pow_left₀ (le_of_lt (x_pos i)) (x_strictMono.monotone hik) (k + 1)
                exact mul_le_mul_of_nonneg_left hpow_le (hw_nonneg m i)
            _ = (∑ i ∈ range (k + 2), w m i) * x (k + 1) ^ (k + 1) := by rw [← Finset.sum_mul]
            _ ≤ 1 * x (k + 1) ^ (k + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt (x_pos (k + 1))) (k + 1))
                calc ∑ i ∈ range (k + 2), w m i
                    ≤ ∑ i ∈ range (m + 2), w m i :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                        (fun i _ _ => hw_nonneg m i)
                  _ = 1 := hw_sum m
            _ = x (k + 1) ^ (k + 1) := one_mul _
        exact (le_div_iff₀' (x_pos M)).mpr hmul
    have hlim_diff : Tendsto
        (fun j => (∑ i ∈ range (k + 1), w (φ j) i * x i ^ k) -
          ∑ i ∈ Ico (k + 1) M, w (φ j) i * x i ^ k)
        atTop
        (nhds ((∑ i ∈ range (k + 1), p i * x i ^ k) -
          ∑ i ∈ Ico (k + 1) M, p i * x i ^ k)) := by
      refine Tendsto.sub ?_ ?_
      · exact tendsto_finsetSum _ (fun i _ => (hp_lim i).mul_const _)
      · exact tendsto_finsetSum _ (fun i _ => (hp_lim i).mul_const _)
    refine ⟨?_, ?_⟩
    · exact ge_of_tendsto hlim_diff (eventually_atTop.mpr ⟨max M (k + 1), fun j hj => (hseq j hj).1⟩)
    · exact le_of_tendsto hlim_diff (eventually_atTop.mpr ⟨max M (k + 1), fun j hj => (hseq j hj).2⟩)
  have hp_summ : ∀ k : ℕ, Summable (fun i => p i * x i ^ k) := by
    intro k
    refine summable_of_sum_range_le (c := 2 * ∑ i ∈ range (k + 1), p i * x i ^ k) ?_ ?_
    · intro i
      exact mul_nonneg (hp_nonneg i) (pow_nonneg (le_of_lt (x_pos i)) k)
    · intro N
      let M := max N (k + 2)
      have hMN : N ≤ M := le_max_left _ _
      have hMk : k + 2 ≤ M := le_max_right _ _
      have h1 : ∑ i ∈ range N, p i * x i ^ k ≤ ∑ i ∈ range M, p i * x i ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
          (fun i _ _ => mul_nonneg (hp_nonneg i) (pow_nonneg (le_of_lt (x_pos i)) k))
      have h2 : ∑ i ∈ range M, p i * x i ^ k =
          (∑ i ∈ range (k + 1), p i * x i ^ k) + ∑ i ∈ Ico (k + 1) M, p i * x i ^ k := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact (Finset.sum_Ico_consecutive (fun i => p i * x i ^ k) (Nat.zero_le _) (by omega)).symm
      have h3 := (hp_tail k M hMk).1
      linarith
  have hp_tsum : ∀ k : ℕ, ∑' i, p i * x i ^ k = 2 * ∑ i ∈ range (k + 1), p i * x i ^ k := by
    intro k
    let S := ∑ i ∈ range (k + 1), p i * x i ^ k
    have hrem : Tendsto (fun M : ℕ => x (k + 1) ^ (k + 1) / x M) atTop (nhds 0) := by
      have hC : Tendsto (fun M : ℕ => (2 * x (k + 1) ^ (k + 1)) / (M : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
      · exact Eventually.of_forall (fun M => div_nonneg (pow_nonneg (le_of_lt (x_pos _)) _) (le_of_lt (x_pos M)))
      · refine eventually_atTop.mpr ⟨1, fun M hM => ?_⟩
        have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
        have hxM : (M : ℝ) / 2 ≤ x M := by
          unfold x
          linarith
        have hc_nonneg : 0 ≤ x (k + 1) ^ (k + 1) := pow_nonneg (le_of_lt (x_pos _)) _
        calc x (k + 1) ^ (k + 1) / x M
            ≤ x (k + 1) ^ (k + 1) / ((M : ℝ) / 2) :=
              div_le_div_of_nonneg_left hc_nonneg (by positivity) hxM
          _ = (2 * x (k + 1) ^ (k + 1)) / (M : ℝ) := by ring
    have hlim_sum : Tendsto (fun M : ℕ => ∑ i ∈ range M, p i * x i ^ k) atTop (nhds (2 * S)) := by
      have hlo : Tendsto (fun M : ℕ => 2 * S - x (k + 1) ^ (k + 1) / x M) atTop (nhds (2 * S)) := by
        simpa using tendsto_const_nhds.sub hrem
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · refine eventually_atTop.mpr ⟨k + 2, fun M hM => ?_⟩
        have hsplit : ∑ i ∈ range M, p i * x i ^ k =
            S + ∑ i ∈ Ico (k + 1) M, p i * x i ^ k := by
          dsimp [S]
          simp only [← Nat.Ico_zero_eq_range]
          exact (Finset.sum_Ico_consecutive (fun i => p i * x i ^ k) (Nat.zero_le _) (by omega)).symm
        have hb := (hp_tail k M hM).2
        linarith
      · refine eventually_atTop.mpr ⟨k + 2, fun M hM => ?_⟩
        have hsplit : ∑ i ∈ range M, p i * x i ^ k =
            S + ∑ i ∈ Ico (k + 1) M, p i * x i ^ k := by
          dsimp [S]
          simp only [← Nat.Ico_zero_eq_range]
          exact (Finset.sum_Ico_consecutive (fun i => p i * x i ^ k) (Nat.zero_le _) (by omega)).symm
        have ha := (hp_tail k M hM).1
        linarith
    exact tendsto_nhds_unique (hp_summ k).hasSum.tendsto_sum_nat hlim_sum
  exact ⟨p, hp_nonneg, hp_zero, hp_summ, hp_tsum⟩

end OMA.P_mo_481047

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481047.main) := by
  intro h
  obtain ⟨p, hp_nonneg, hp_zero, hp_summ, hp_tsum⟩ := OMA.P_mo_481047.exists_limit_weights
  let μ : MeasureTheory.Measure ℕ :=
    MeasureTheory.Measure.sum (fun i => ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac i)
  have hp_summ0 : Summable p := by simpa using hp_summ 0
  have hp_sum1 : ∑' i, p i = 1 := by
    have h0 := hp_tsum 0
    simp only [zero_add, pow_zero, mul_one, Finset.range_one, Finset.sum_singleton] at h0
    linarith [hp_zero]
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    constructor
    simp only [μ, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ,
      MeasureTheory.Measure.smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp_nonneg hp_summ0, hp_sum1, ENNReal.ofReal_one]
  have hx_meas : Measurable OMA.P_mo_481047.x := measurable_from_top
  have hx_nonneg : ∀ ω, 0 ≤ OMA.P_mo_481047.x ω := fun ω => le_of_lt (OMA.P_mo_481047.x_pos ω)
  have hx_int : ∀ k : ℕ, MeasureTheory.Integrable (fun ω => OMA.P_mo_481047.x ω ^ k) μ := by
    intro k
    refine MeasureTheory.integrable_sum_measure ?_ ?_
    · intro i
      exact (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · refine (hp_summ k).congr (fun i => ?_)
      rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
        ENNReal.toReal_ofReal (hp_nonneg i), smul_eq_mul]
      congr 1
      exact (Real.norm_of_nonneg (pow_nonneg (hx_nonneg i) k)).symm
  have hx_eq : ∀ k : ℕ,
      (∫ ω, OMA.P_mo_481047.x ω ^ k *
          (if ((k : ℝ) + 1) / 2 ≤ OMA.P_mo_481047.x ω then 1 else 0) ∂μ) /
        (∫ ω, OMA.P_mo_481047.x ω ^ k ∂μ) = 1 / 2 := by
    intro k
    let S := ∑ i ∈ Finset.range (k + 1), p i * OMA.P_mo_481047.x i ^ k
    have hden : ∫ ω, OMA.P_mo_481047.x ω ^ k ∂μ = 2 * S := by
      rw [MeasureTheory.integral_sum_measure (hx_int k)]
      have hterm : (fun i => ∫ ω, OMA.P_mo_481047.x ω ^ k ∂(ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac i)) =
          fun i => p i * OMA.P_mo_481047.x i ^ k := by
        ext i
        rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
          ENNReal.toReal_ofReal (hp_nonneg i), smul_eq_mul]
      rw [hterm]
      exact hp_tsum k
    let g : ℕ → ℝ := fun ω =>
      OMA.P_mo_481047.x ω ^ k * (if ((k : ℝ) + 1) / 2 ≤ OMA.P_mo_481047.x ω then 1 else 0)
    have hg_int : MeasureTheory.Integrable g μ := by
      refine (hx_int k).mono' measurable_from_top.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall (fun i => ?_)
      dsimp [g]
      have hpow : 0 ≤ OMA.P_mo_481047.x i ^ k := pow_nonneg (hx_nonneg i) k
      split_ifs
      · rw [mul_one, abs_of_nonneg hpow]
      · simp [hpow]
    have hnum : ∫ ω, g ω ∂μ = S := by
      rw [MeasureTheory.integral_sum_measure hg_int]
      have hterm : (fun i => ∫ ω, g ω ∂(ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac i)) =
          fun i => if i ≤ k then 0 else p i * OMA.P_mo_481047.x i ^ k := by
        ext i
        rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
          ENNReal.toReal_ofReal (hp_nonneg i), smul_eq_mul]
        dsimp [g]
        by_cases hik : i ≤ k
        · have hlt : ¬ ((k : ℝ) + 1) / 2 ≤ OMA.P_mo_481047.x i :=
            not_le.mpr (OMA.P_mo_481047.x_lt_thresh k i hik)
          simp [hik, hlt]
        · have hge : ((k : ℝ) + 1) / 2 ≤ OMA.P_mo_481047.x i :=
            OMA.P_mo_481047.thresh_le_x k i (by omega)
          simp [hik, hge]
      rw [hterm]
      have hleft_summ : Summable (fun i => if i ≤ k then p i * OMA.P_mo_481047.x i ^ k else 0) := by
        refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) (fun i hi => ?_)
        have hnot : ¬ i ≤ k := fun hik => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
        simp [hnot]
      have hright_summ : Summable (fun i => if i ≤ k then 0 else p i * OMA.P_mo_481047.x i ^ k) := by
        refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hp_summ k)
        · split_ifs
          · norm_num
          · exact mul_nonneg (hp_nonneg i) (pow_nonneg (hx_nonneg i) k)
        · split_ifs
          · exact mul_nonneg (hp_nonneg i) (pow_nonneg (hx_nonneg i) k)
          · exact le_rfl
      have hadd : (fun i => p i * OMA.P_mo_481047.x i ^ k) =
          fun i => (if i ≤ k then p i * OMA.P_mo_481047.x i ^ k else 0) +
            (if i ≤ k then 0 else p i * OMA.P_mo_481047.x i ^ k) := by
        ext i
        split_ifs <;> ring
      have htsum_eq := congrArg tsum hadd
      rw [Summable.tsum_add hleft_summ hright_summ, hp_tsum k] at htsum_eq
      have hleft_eq : ∑' i, (if i ≤ k then p i * OMA.P_mo_481047.x i ^ k else 0) = S := by
        rw [tsum_eq_sum (s := Finset.range (k + 1))]
        · refine Finset.sum_congr rfl (fun i hi => ?_)
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp [hik]
        · intro i hi
          have hnot : ¬ i ≤ k := fun hik => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
          simp [hnot]
      rw [hleft_eq] at htsum_eq
      linarith
    have hS_pos : 0 < S := by
      have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
      have hle : p 0 * OMA.P_mo_481047.x 0 ^ k ≤ S :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hp_nonneg i) (pow_nonneg (hx_nonneg i) k)) h0_mem
      have h0_pos : 0 < p 0 * OMA.P_mo_481047.x 0 ^ k := by
        rw [hp_zero]
        exact mul_pos (by norm_num) (pow_pos (OMA.P_mo_481047.x_pos 0) k)
      exact lt_of_lt_of_le h0_pos hle
    rw [hnum, hden]
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    field_simp [hS_ne]
  exact h ⟨ℕ, inferInstance, μ, hprob, OMA.P_mo_481047.x, hx_meas, hx_nonneg, hx_int, hx_eq⟩
