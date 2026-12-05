import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1

/-!
Bridge: a natural-number bound `M * (Nat.log 2 n + 1) ≤ g` for every `M` implies the real
bound `C * Real.log n ≤ g` for every `C`. Take `M = ⌈max C 0⌉₊` and use
`0 ≤ Real.log n ≤ Nat.log 2 n + 1`, which holds since `n < 2 ^ (Nat.log 2 n + 1)`
and `Real.log 2 < 1`.
-/

namespace Erdos853BridgeH1

lemma log_le_natLog (n : ℕ) : Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h1.le)
  rw [Real.log_pow] at h2
  have h3 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h4 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  push_cast at h2 h4
  nlinarith

end Erdos853BridgeH1

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H1 := by
  intro h C
  obtain ⟨N, hN⟩ := h ⌈max C 0⌉₊
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  dsimp only
  intro hp he hf hs
  have hb := hN n hn
  dsimp only at hb
  have hb' := hb hp he hf hs
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hl := Erdos853BridgeH1.log_le_natLog n
  have hM : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
  have hMnn : (0 : ℝ) ≤ (⌈max C 0⌉₊ : ℝ) := by positivity
  have hcast : ((⌈max C 0⌉₊ * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ (primeGap (n + 1) : ℝ) := by
    exact_mod_cast hb'
  push_cast at hcast
  calc C * Real.log n ≤ max C 0 * Real.log n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0
    _ ≤ (⌈max C 0⌉₊ : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hM hlog0
    _ ≤ (⌈max C 0⌉₊ : ℝ) * ((Nat.log 2 n : ℝ) + 1) := mul_le_mul_of_nonneg_left hl hMnn
    _ ≤ _ := hcast
