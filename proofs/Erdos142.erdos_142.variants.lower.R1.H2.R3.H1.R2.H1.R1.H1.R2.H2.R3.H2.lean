import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3

/-!
# Transfer of a dyadic stretched-exponential bound to all large `N`

If `r k (2 ^ j)` is eventually bounded by `2 ^ j * exp (-c * j ^ ε)`, then `r k N` is
eventually bounded by `2 * N * exp (-c * log N ^ ε)`: take `j = log₂ N`, use monotonicity of
`r k` (a subset of `[1, N]` is a subset of `[1, 2 ^ (j + 1)]`) and the fact that
`log N < j + 1` because `log 2 < 1`.
-/

open Filter Real

namespace OMA

private lemma card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

private lemma maxCard_monotone (k : ℕ) : Monotone (Set.IsAPOfLengthFree.maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≠ 1 by norm_num)
  norm_num at h
  exact h

private lemma transfer (k : ℕ) (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hdy : ∀ᶠ j : ℕ in atTop, (Erdos142.r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * exp (-c * (j : ℝ) ^ ε)) :
    ∀ᶠ N : ℕ in atTop, (Erdos142.r k N : ℝ) ≤ 2 * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
  rw [Filter.eventually_atTop] at hdy ⊢
  obtain ⟨J0, hJ0⟩ := hdy
  refine ⟨2 ^ (J0 + 1), ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by
    have : 0 < 2 ^ (J0 + 1) := pow_pos (by norm_num) _
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set j := Nat.log 2 N with hjdef
  have hjpow : 2 ^ j ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hNlt : N < 2 ^ (j + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hjJ0 : J0 ≤ j := by
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (x := J0 + 1) (y := N) hN
    omega
  have hdyb := hJ0 (j + 1) (by omega)
  have hcast : (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hlog_pow : Real.log (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ) = (j + 1 : ℝ) * Real.log 2 := by
    rw [hcast, Real.log_pow]
    push_cast
    ring
  have hNltR : (N : ℝ) < (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hNlt
  have hlogNlt : Real.log (N : ℝ) < (j + 1 : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log hNpos hNltR
    rwa [hlog_pow] at h
  have hposj : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  have hmul2 : (j + 1 : ℝ) * Real.log 2 < (j + 1 : ℝ) := by
    have := mul_lt_mul_of_pos_left log_two_lt_one hposj
    simpa using this
  have hlogNlt2 : Real.log (N : ℝ) < (j + 1 : ℝ) := lt_trans hlogNlt hmul2
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogle : Real.log (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    have hcastj : ((j + 1 : ℕ) : ℝ) = (j + 1 : ℝ) := by push_cast; ring
    rw [hcastj]
    exact le_of_lt hlogNlt2
  have hrpow : Real.log (N : ℝ) ^ ε ≤ ((j + 1 : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow hlog_nonneg hlogle hε.le
  have hexp : exp (-c * ((j + 1 : ℕ) : ℝ) ^ ε) ≤ exp (-c * Real.log (N : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul : c * Real.log (N : ℝ) ^ ε ≤ c * ((j + 1 : ℕ) : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left hrpow hc.le
    linarith
  have hmono : Erdos142.r k N ≤ Erdos142.r k (2 ^ (j + 1)) :=
    maxCard_monotone k (le_of_lt hNlt)
  have hpowj : (2 : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast hjpow
  have h2N : (2 : ℝ) ^ (j + 1) ≤ 2 * (N : ℝ) := by
    rw [pow_succ]
    nlinarith [hpowj]
  calc (Erdos142.r k N : ℝ)
      ≤ (Erdos142.r k (2 ^ (j + 1)) : ℝ) := by exact_mod_cast hmono
    _ ≤ (2 : ℝ) ^ (j + 1) * exp (-c * ((j + 1 : ℕ) : ℝ) ^ ε) := hdyb
    _ ≤ 2 * (N : ℝ) * exp (-c * ((j + 1 : ℕ) : ℝ) ^ ε) := by
        exact mul_le_mul_of_nonneg_right h2N (Real.exp_pos _).le
    _ ≤ 2 * (N : ℝ) * exp (-c * Real.log (N : ℝ) ^ ε) := by
        exact mul_le_mul_of_nonneg_left hexp (by positivity)

end OMA

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H2 := by
  intro k c ε hc hε hdy
  exact OMA.transfer k c ε hc hε hdy
