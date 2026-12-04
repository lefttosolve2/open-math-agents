import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3
import Mathlib

namespace E142EventualAll

open Filter

theorem empty_free (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  have ht' : t = ∅ := by simpa using ht
  subst ht'
  by_contra hk
  exact Set.not_isAPOfLength_empty (zero_lt_one.trans (not_le.mp hk)) hap

theorem r_le_N (k N : ℕ) : Erdos142.r k N ≤ N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩
  · rintro n ⟨S, hS, -, rfl⟩
    exact (Finset.card_le_card hS).trans_eq (by simp)

end E142EventualAll

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro k C c ε hC hc hε hev
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  let K : ℕ := max N0 2
  refine ⟨C + Real.exp (c * Real.log (K : ℝ) ^ ε), by positivity, ?_⟩
  intro N hN2
  by_cases hbig : N0 ≤ N
  · have hb := hN0 N hbig
    have hden : 0 ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by positivity
    have hCle : C ≤ C + Real.exp (c * Real.log (K : ℝ) ^ ε) := by nlinarith [Real.exp_pos (c * Real.log (K : ℝ) ^ ε)]
    have hmul := mul_le_mul_of_nonneg_right hCle hden
    exact hb.trans (by simpa [mul_assoc] using hmul)
  · have hlt : N < N0 := by omega
    have hNK : N < K := by omega
    have hNposR : 0 < (N : ℝ) := by positivity
    have hlogpos : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from by omega))
    have hlogle : Real.log (N : ℝ) ≤ Real.log (K : ℝ) := by
      apply Real.log_le_log hNposR
      exact_mod_cast hNK.le
    have hpow : Real.log (N : ℝ) ^ ε ≤ Real.log (K : ℝ) ^ ε :=
      Real.rpow_le_rpow hlogpos hlogle hε.le
    have hexp : Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ C + Real.exp (c * Real.log (K : ℝ) ^ ε) := by
      have h1 : Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ Real.exp (c * Real.log (K : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hpow hc.le
      exact h1.trans (le_add_of_nonneg_left hC.le)
    have hrN : (Erdos142.r k N : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast E142EventualAll.r_le_N k N
    have hkey : (Erdos142.r k N : ℝ) * Real.exp (c * Real.log (N : ℝ) ^ ε) ≤
        (N : ℝ) * (C + Real.exp (c * Real.log (K : ℝ) ^ ε)) :=
      mul_le_mul hrN hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
    have hpos : 0 < Real.exp (-c * Real.log (N : ℝ) ^ ε) := Real.exp_pos _
    calc (Erdos142.r k N : ℝ)
        = (Erdos142.r k N : ℝ) * (Real.exp (c * Real.log (N : ℝ) ^ ε) *
            Real.exp (-c * Real.log (N : ℝ) ^ ε)) := by
          have hcancel : Real.exp (c * Real.log (N : ℝ) ^ ε) *
              Real.exp (-c * Real.log (N : ℝ) ^ ε) = 1 := by
            rw [← Real.exp_add]
            simp
          rw [hcancel]
          ring
      _ = ((Erdos142.r k N : ℝ) * Real.exp (c * Real.log (N : ℝ) ^ ε)) *
            Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring
      _ ≤ ((N : ℝ) * (C + Real.exp (c * Real.log (K : ℝ) ^ ε))) *
            Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right hkey hpos.le
      _ = (C + Real.exp (c * Real.log (K : ℝ) ^ ε)) * (N : ℝ) *
            Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring
