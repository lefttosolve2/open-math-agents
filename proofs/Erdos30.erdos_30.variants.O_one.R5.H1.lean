import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R5

-- Proof of Erdos30.erdos_30.variants.O_one.R5.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos30.erdos_30.variants.O_one.R5.H1`

Proves `Monotone Erdos30.h` (every Sidon subset of `[1, M]` is a Sidon subset of `[1, N]` for
`M ≤ N`) and derives the `± (C + 2)` interpolation bound at every `N ≥ M0 ^ 2` by sandwiching
`N` between `m^2` and `(m + 1)^2` where `m = Nat.sqrt N`.
-/

namespace OMA.P_Erdos30_erdos_30_variants_O_one_R5_H1

open Finset

lemma h_monotone : Monotone Erdos30.h := by
  intro M N hMN
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_mono
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1.trans (Finset.Icc_subset_Icc_right hMN), hS.2⟩

lemma interp_bound (C M0 : ℕ)
    (hsq : ∀ m ≥ M0, Erdos30.h (m ^ 2) ≤ m + C ∧ m ≤ Erdos30.h (m ^ 2) + C)
    (N : ℕ) (hN : M0 ^ 2 ≤ N) :
    |(Erdos30.h N : ℝ) - Real.sqrt (N : ℝ)| ≤ ((C + 2 : ℕ) : ℝ) := by
  set m := Nat.sqrt N
  have hm_ge : M0 ≤ m := by
    have h1 : M0 * M0 ≤ N := by simpa [sq] using hN
    exact Nat.le_sqrt.mpr h1
  have hm_sq_le : m ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have hN_lt : N < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
  have hlo_h : Erdos30.h (m ^ 2) ≤ Erdos30.h N := h_monotone hm_sq_le
  have hhi_h : Erdos30.h N ≤ Erdos30.h ((m + 1) ^ 2) := h_monotone hN_lt.le
  have hlo_m : m ≤ Erdos30.h (m ^ 2) + C := (hsq m hm_ge).2
  have hhi_m : Erdos30.h ((m + 1) ^ 2) ≤ (m + 1) + C := (hsq (m + 1) (by omega)).1
  have hlo_R : (m : ℝ) - (C : ℝ) ≤ (Erdos30.h N : ℝ) := by
    have : m ≤ Erdos30.h N + C := by omega
    have hcast : (m : ℝ) ≤ (Erdos30.h N : ℝ) + (C : ℝ) := by exact_mod_cast this
    linarith
  have hhi_R : (Erdos30.h N : ℝ) ≤ (m : ℝ) + 1 + (C : ℝ) := by
    have : Erdos30.h N ≤ m + 1 + C := by omega
    have hcast : (Erdos30.h N : ℝ) ≤ (m : ℝ) + 1 + (C : ℝ) := by exact_mod_cast this
    linarith
  have hsqrt_lo : (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
    calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg m)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm_sq_le)
  have hsqrt_hi : Real.sqrt (N : ℝ) ≤ (m : ℝ) + 1 := by
    calc Real.sqrt (N : ℝ)
        ≤ Real.sqrt (((m : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by exact_mod_cast hN_lt.le)
      _ = (m : ℝ) + 1 := Real.sqrt_sq (by positivity)
  rw [abs_le]
  push_cast
  constructor <;> linarith

end OMA.P_Erdos30_erdos_30_variants_O_one_R5_H1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R5.H1 :=
  ⟨OMA.P_Erdos30_erdos_30_variants_O_one_R5_H1.h_monotone,
   OMA.P_Erdos30_erdos_30_variants_O_one_R5_H1.interp_bound⟩
