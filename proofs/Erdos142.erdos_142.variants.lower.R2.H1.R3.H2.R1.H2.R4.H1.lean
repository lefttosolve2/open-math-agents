import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4.H1

Dyadic interpolation for `Erdos142.r k N`.
-/

namespace OMA.Proof_Erdos142_dyadic

open Erdos142 Filter Real

private lemma r_mono (k : ℕ) {N M : ℕ} (hNM : N ≤ M) : r k N ≤ r k M := by
  rcases k with _ | _ | k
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
      have h0 : (0 : ℕ) = k + 1 + 1 := Nat.cast_injective (R := ℕ∞) (by simpa using hcard)
      omega
    · rintro m ⟨S, hS, hfree, rfl⟩
      exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hNM), hfree, rfl⟩

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4.H1 := by
  intro k A c hA hc hdy
  refine ⟨c / 2, half_pos hc, ?_⟩
  rw [Filter.eventually_atTop] at hdy ⊢
  obtain ⟨J₀, hJ₀⟩ := hdy
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hT_tend : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow_tend : Tendsto (fun N : ℕ => (c / 2) * Real.log (Real.log (N : ℝ)) ^ A) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => x ^ A) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    exact (h1.comp hT_tend).const_mul_atTop (half_pos hc)
  have hev1 : ∀ᶠ N : ℕ in atTop, Real.log 2 ≤ (c / 2) * Real.log (Real.log (N : ℝ)) ^ A :=
    hpow_tend.eventually_ge_atTop (Real.log 2)
  have hev2 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    hT_tend.eventually_ge_atTop 1
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨N₁, hN₁⟩ := hev1
  obtain ⟨N₂, hN₂⟩ := hev2
  refine ⟨max (max (max N₁ N₂) (2 ^ J₀)) 16, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hNJ : 2 ^ J₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  set j : ℕ := Nat.log 2 N + 1
  have hN_lt_2j : N < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2j_le_2N : 2 ^ j ≤ 2 * N := by
    have hlog : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have : 2 ^ j = 2 * 2 ^ Nat.log 2 N := by
      simp only [j, pow_succ, mul_comm]
    omega
  have hj_ge_J₀ : J₀ ≤ j := by
    have h1 : J₀ ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hNJ
    omega
  have hr_mono_le : (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := by
    exact_mod_cast r_mono k (le_of_lt hN_lt_2j)
  have hr_dy : (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) :=
    hJ₀ j hj_ge_J₀
  have h2j_real : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast h2j_le_2N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < N)
  have hlogN_lt_j : Real.log (N : ℝ) < (j : ℝ) := by
    have hlt_real : (N : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast hN_lt_2j
    have h1 : Real.log (N : ℝ) < Real.log ((2 : ℝ) ^ j) := Real.log_lt_log hN_pos hlt_real
    rw [Real.log_pow] at h1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    nlinarith
  have hloglog_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (j : ℝ) :=
    Real.log_le_log hlogN_pos (le_of_lt hlogN_lt_j)
  have hloglog_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by linarith [hN₂ N hN2]
  have hpow_le : Real.log (Real.log (N : ℝ)) ^ A ≤ Real.log (j : ℝ) ^ A :=
    Real.rpow_le_rpow hloglog_nn hloglog_le (by linarith)
  have hexp_le : 2 * Real.exp (-c * Real.log (j : ℝ) ^ A) ≤
      Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := by
    have h2eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    conv_lhs => rw [h2eq]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hge := hN₁ N hN1
    nlinarith
  calc
    (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := hr_mono_le
    _ ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) := hr_dy
    _ ≤ (2 * (N : ℝ)) * Real.exp (-c * Real.log (j : ℝ) ^ A) :=
      mul_le_mul_of_nonneg_right h2j_real (Real.exp_pos _).le
    _ = (N : ℝ) * (2 * Real.exp (-c * Real.log (j : ℝ) ^ A)) := by ring
    _ ≤ (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) :=
      mul_le_mul_of_nonneg_left hexp_le hN_pos.le

end OMA.Proof_Erdos142_dyadic

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4.H1 :=
  OMA.Proof_Erdos142_dyadic.main_proof
