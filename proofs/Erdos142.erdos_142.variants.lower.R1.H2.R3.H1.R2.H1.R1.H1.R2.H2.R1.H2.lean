import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# From dyadic scales to all N

Step H2 of reduction R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R1 of Erdős 142 (reduction by @SSmurf): if
r_k(2^j) ≤ 2^j exp(-c j^ε) for all large j (c, ε > 0), then r_k(N) ≤ 2N exp(-c (log N)^ε) for all
large N. Elementary.

Proof. let j be the least exponent with N ≤ 2^j, so 2^j < 2N and log N ≤ j. Then r_k(N) ≤ r_k(2^j)
(r_k is monotone in N: an extremal subset of [1, N] is a progression-free subset of [1, 2^j];
lemmas attained, le_r, mono), and exp(-c j^ε) ≤ exp(-c (log N)^ε).
-/

namespace OMAMono

open Erdos142

/-- A progression-free subset of [1, N] has at most r_k(N) elements. -/
theorem le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hf, rfl⟩

/-- r_k(N) is attained by a progression-free subset of [1, N]. -/
theorem attained (k N : ℕ) : ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 N ∧
    (E : Set ℕ).IsAPOfLengthFree k ∧ E.card = r k N := by
  have hne : {n : ℕ | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n}.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    subst he
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · exact (Set.not_isAPOfLength_empty
        (by exact_mod_cast Nat.pos_of_ne_zero hk0) hAP).elim
  have hb : BddAbove {n : ℕ | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n} := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    have h1 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, he⟩


/-- r_k is monotone in N. -/
theorem mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : r k N ≤ r k M := by
  obtain ⟨E, hE, hf, hc⟩ := attained k N
  rw [← hc]
  exact le_r k M E (hE.trans (Finset.Icc_subset_Icc_right h)) hf

end OMAMono

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1.H2 := by
  intro k c ε hc hε hdy
  obtain ⟨j0, hj0⟩ := Filter.eventually_atTop.mp hdy
  filter_upwards [Filter.eventually_ge_atTop (2 ^ j0), Filter.eventually_ge_atTop 2] with N hN hN2
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.clog 2 N := ⟨_, rfl⟩
  have h1 : N ≤ 2 ^ j := by
    rw [hjdef]
    exact Nat.le_pow_clog (by norm_num) N
  have h2 : 2 ^ j < 2 * N := by
    have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < N)
    rw [← hjdef, Nat.pred_eq_sub_one] at h
    have hj1 : 1 ≤ j := by
      rw [hjdef]
      exact Nat.clog_pos (by norm_num) hN2
    have e : 2 ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have hj : j0 ≤ j := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hN.trans h1)
  have h3 := hj0 j hj
  have hmono : (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) := by
    exact_mod_cast OMAMono.mono k h1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : Real.log (N : ℝ) ≤ j := by
    have h : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ j) :=
      Real.log_le_log hNpos (by exact_mod_cast h1)
    rw [Real.log_pow] at h
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hpow : Real.log (N : ℝ) ^ ε ≤ (j : ℝ) ^ ε := Real.rpow_le_rpow hlog0 hlog hε.le
  have hexp : Real.exp (-c * (j : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2' : (2 : ℝ) ^ j ≤ 2 * N := by exact_mod_cast h2.le
  calc (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) := hmono
    _ ≤ (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε) := h3
    _ ≤ 2 * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
        mul_le_mul h2' hexp (Real.exp_pos _).le (by positivity)
