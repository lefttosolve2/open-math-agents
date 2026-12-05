import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1

/-!
Bridge from the pure-`ℕ` amplification statement to the real one.  Given `C > 0`, set
`M = ⌊C⌋₊`.  Since `Nat.log 3 n ≤ Real.log n` (as `log 3 > 1`) and `M ≤ C`, every `n` in the
level-`C` real set satisfies the `ℕ` hypothesis at level `M`; the `ℕ` conclusion at level `M + 2`
transfers back because `C + 1 ≤ M + 2` and `Real.log n ≤ Nat.log 2 n + 1` (as `log 2 < 1`).
-/

namespace Erdos933BridgeH1

lemma natLog3_le (n : ℕ) : (Nat.log 3 n : ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hp : ((3 ^ Nat.log 3 n : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 3 (Nat.pos_iff_ne_zero.mp hn)
  have hl : Real.log ((3 ^ Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n :=
    Real.log_le_log (by positivity) hp
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
  have h0 : (0 : ℝ) ≤ Nat.log 3 n := by positivity
  nlinarith

lemma log_le_natLog2 (n : ℕ) : Real.log n ≤ (Nat.log 2 n : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (n : ℝ) < ((2 ^ (Nat.log 2 n).succ : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hl : Real.log n < Real.log ((2 ^ (Nat.log 2 n).succ : ℕ) : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hn) hp
  rw [Nat.cast_pow, Real.log_pow] at hl
  push_cast at hl
  have h0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
  nlinarith

end Erdos933BridgeH1

open Erdos933BridgeH1 in
theorem OMA.solution : OMA.R_Erdos933_erdos_933_R1_H2_R1.H1 := by
  intro hnat C hC hinf
  set M := ⌊C⌋₊ with hM
  have hMle : (M : ℝ) ≤ C := Nat.floor_le hC.le
  have hClt : C < (M : ℝ) + 1 := Nat.lt_floor_add_one C
  have hpre : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      M * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n := by
    intro N
    obtain ⟨n, hns, hNn⟩ := hinf.exists_gt N
    refine ⟨n, hNn.le, ?_⟩
    have hs : C * (n : ℝ) * Real.log (n : ℝ) <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := hns
    have hlog := natLog3_le n
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hL0 : (0 : ℝ) ≤ Nat.log 3 n := by positivity
    have hle : (M : ℝ) * n * (Nat.log 3 n) ≤ C * n * Real.log n := by
      have a : (M : ℝ) * n * (Nat.log 3 n) ≤ C * n * (Nat.log 3 n) := by
        apply mul_le_mul_of_nonneg_right _ hL0
        exact mul_le_mul_of_nonneg_right hMle hn0
      have b : C * n * (Nat.log 3 n) ≤ C * n * Real.log n :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      linarith
    have : ((M * n * Nat.log 3 n : ℕ) : ℝ) <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by
      push_cast at hs ⊢
      linarith
    exact_mod_cast this
  have hcon := hnat M hpre
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, han, hn⟩ := hcon (a + 1)
  refine ⟨n, ?_, by omega⟩
  show (C + 1) * (n : ℝ) * Real.log (n : ℝ) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)
  have hr : (((M + 2) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by exact_mod_cast hn
  have hlog := log_le_natLog2 n
  have hlog0 := Real.log_natCast_nonneg n
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hle : (C + 1) * (n : ℝ) * Real.log n ≤ ((M : ℝ) + 2) * n * ((Nat.log 2 n : ℝ) + 1) := by
    have a : (C + 1) * (n : ℝ) * Real.log n ≤ ((M : ℝ) + 2) * n * Real.log n := by
      apply mul_le_mul_of_nonneg_right _ hlog0
      exact mul_le_mul_of_nonneg_right (by linarith) hn0
    have b : ((M : ℝ) + 2) * n * Real.log n ≤ ((M : ℝ) + 2) * n * ((Nat.log 2 n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  push_cast at hr ⊢
  linarith
