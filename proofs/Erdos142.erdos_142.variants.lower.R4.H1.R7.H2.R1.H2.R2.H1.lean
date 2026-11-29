import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R2.H1

Dyadic interpolation of `r k (2 ^ j) ≤ C * 2 ^ j / j ^ (1 + ε)` to all `N`.
-/

namespace OMA.Proof_Erdos142_dyadic_pow

open Erdos142 Filter Real

private lemma r_mono (k : ℕ) {N M : ℕ} (hNM : N ≤ M) : r k N ≤ r k M := by
  rcases k with _ | _ | k'
  · rw [Erdos142.r, Set.IsAPOfLengthFree.maxCard_zero, Set.IsAPOfLengthFree.maxCard_zero]
    exact hNM
  · rw [Erdos142.r, Set.IsAPOfLengthFree.maxCard_one, Set.IsAPOfLengthFree.maxCard_one]
    exact hNM
  · unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    apply csSup_le_csSup
    · refine ⟨M, ?_⟩
      rintro _ ⟨S, hS, _, rfl⟩
      exact (Finset.card_le_card hS).trans (by simp)
    · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      intro s hs hlen
      have hs0 : s = ∅ := Set.subset_empty_iff.mp (by simpa using hs)
      have hcard := hlen.card
      have hzero : ENat.card (s : Set ℕ) = 0 := by
        rw [hs0, ENat.card_eq_zero_iff_empty]
        exact Set.isEmpty_coe_sort.mpr rfl
      rw [hzero] at hcard
      have hk0 : (0 : ℕ) = k' + 1 + 1 := Nat.cast_injective (R := ℕ∞) (by simpa using hcard)
      omega
    · rintro m ⟨S, hS, hfree, rfl⟩
      exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hNM), hfree, rfl⟩

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2.H1 := by
  intro k C ε hC hε hdy
  refine ⟨2 * C, by positivity, ?_⟩
  rw [Filter.eventually_atTop] at hdy ⊢
  obtain ⟨J₀, hJ₀⟩ := hdy
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  refine ⟨max (2 ^ J₀) 4, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hNJ : 2 ^ J₀ ≤ N := le_trans (le_max_left _ _) hN
  set j : ℕ := Nat.log 2 N + 1
  have hN_lt_2j : N < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2j_le_2N : 2 ^ j ≤ 2 * N := by
    have hlog : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have : 2 ^ j = 2 * 2 ^ Nat.log 2 N := by simp only [j, pow_succ, mul_comm]
    omega
  have hj_ge_J₀ : J₀ ≤ j := by
    have h1 : J₀ ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hNJ
    omega
  have hr_mono_le : (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := by
    exact_mod_cast r_mono k (le_of_lt hN_lt_2j)
  have hr_dy : (r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := hJ₀ j hj_ge_J₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_lt_j : Real.log (N : ℝ) < (j : ℝ) := by
    have hlt_real : (N : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast hN_lt_2j
    have h1 : Real.log (N : ℝ) < Real.log ((2 : ℝ) ^ j) := Real.log_lt_log hN_pos hlt_real
    rw [Real.log_pow] at h1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    nlinarith
  have hpow_le : Real.log (N : ℝ) ^ (1 + ε) ≤ (j : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow hlogN_pos.le hlogN_lt_j.le (by linarith)
  have hpow_pos : 0 < Real.log (N : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hlogN_pos _
  have hjpow_pos : 0 < (j : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by positivity) _
  have h2j_real : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast h2j_le_2N
  have hnum : C * (2 : ℝ) ^ j ≤ (2 * C) * (N : ℝ) := by nlinarith
  calc
    (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := hr_mono_le
    _ ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := hr_dy
    _ ≤ ((2 * C) * (N : ℝ)) / (j : ℝ) ^ (1 + ε) := div_le_div_of_nonneg_right hnum hjpow_pos.le
    _ ≤ ((2 * C) * (N : ℝ)) / Real.log (N : ℝ) ^ (1 + ε) :=
        div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_le

end OMA.Proof_Erdos142_dyadic_pow

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2.H1 :=
  OMA.Proof_Erdos142_dyadic_pow.main_proof
