import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R1.H2

Credit: @DPS0340
-/

namespace W55P_Erdos142_variantslowerR1H2R3H1R2H1R1H1R2H2R1H2

open Filter Real

private lemma r_empty_free (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  by_cases hk0 : k = 0
  · subst hk0; exact Set.isAPOfLengthFree_zero _
  · intro t ht hap
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    exact absurd hap (Set.not_isAPOfLength_empty (by exact_mod_cast Nat.pos_of_ne_zero hk0))

private lemma r_mono (k : ℕ) {a b : ℕ} (hab : a ≤ b) : Erdos142.r k a ≤ Erdos142.r k b := by
  let M : ℕ → Set ℕ := fun L =>
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hMne : (M a).Nonempty := ⟨0, ∅, Finset.empty_subset _, r_empty_free k, rfl⟩
  have hMbdd : ∀ L, BddAbove (M L) := fun L =>
    ⟨L, by rintro c ⟨S, hS, _, rfl⟩; exact (Finset.card_le_card hS).trans (by simp)⟩
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := Nat.sSup_mem hMne (hMbdd a)
  change sSup (M a) ≤ sSup (M b)
  rw [← hAcard]
  exact le_csSup (hMbdd b) ⟨A, hAsub.trans (Finset.Icc_subset_Icc_right hab), hAfree, rfl⟩

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1.H2 := by
  intro k c ε hc hε hev
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hev
  refine Filter.eventually_atTop.mpr ⟨2 ^ (J + 1), fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (pow_pos (by norm_num) _) hN
  let j := Nat.log 2 N
  have hj_ge : J + 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) hN
  have hpow_le : 2 ^ j ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hN_lt : N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h1 : (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ (j + 1)) : ℝ) :=
    Nat.cast_le.mpr (r_mono k hN_lt.le)
  have h2 := hJ (j + 1) (by omega)
  have hpow_r : (2 : ℝ) ^ (j + 1) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast hpow_le
    rw [pow_succ]; linarith
  have hlog_le : Real.log (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    have hlogN : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1)) := by
      apply Real.log_le_log (Nat.cast_pos.mpr hNpos)
      exact_mod_cast hN_lt.le
    rw [Real.log_pow] at hlogN
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hnn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrpow : Real.log (N : ℝ) ^ ε ≤ ((j + 1 : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow hlog_nn hlog_le hε.le
  have hexp : Real.exp (-c * ((j + 1 : ℕ) : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ (j + 1)) : ℝ) := h1
    _ ≤ (2 : ℝ) ^ (j + 1) * Real.exp (-c * ((j + 1 : ℕ) : ℝ) ^ ε) := h2
    _ ≤ (2 * (N : ℝ)) * Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
        mul_le_mul hpow_r hexp (Real.exp_pos _).le (by positivity)
    _ = 2 * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring

end W55P_Erdos142_variantslowerR1H2R3H1R2H1R1H1R2H2R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1.H2 :=
  W55P_Erdos142_variantslowerR1H2R3H1R2H1R1H1R2H2R1H2.sol
