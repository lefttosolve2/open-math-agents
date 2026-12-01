import OMAReductions.R_Erdos1095_erdos_1095_variants_log_equivalent_R2
import Mathlib

open Real Filter Asymptotics
open scoped Asymptotics Topology

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2.H1 := by
  rintro ⟨C, K, hb⟩
  have h2lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h2gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hup : ∀ m : ℕ, 1 ≤ m → Real.log m ≤ (Nat.log 2 m : ℝ) + 1 := by
    intro m hm
    have hpow : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : Real.log (m : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 m + 1)) :=
      Real.log_lt_log (by linarith) (by exact_mod_cast hpow)
    rw [Real.log_pow] at h1
    push_cast at h1
    have hL0 : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by positivity
    nlinarith
  have hlow : ∀ m : ℕ, 1 ≤ m → (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
    intro m hm
    have hp : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hpR : (2 : ℝ) ^ (Nat.log 2 m) ≤ m := by exact_mod_cast hp
    have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 m)) ≤ Real.log m := Real.log_le_log (by positivity) hpR
    rw [Real.log_pow] at h1
    have hL0 : (0 : ℝ) ≤ Nat.log 2 m := by positivity
    nlinarith
  -- common facts for k ≥ max K 2
  have key : ∀ k : ℕ, max K 2 ≤ k →
      1 ≤ Erdos1095.g k ∧ 0 < Real.log (k : ℝ) ∧ 0 ≤ Real.log (Erdos1095.g k : ℝ) ∧
      Real.log (Erdos1095.g k) * Real.log k ≤ C * k ∧
      (k : ℝ) ≤ 4 * C * (Real.log (Erdos1095.g k) * Real.log k) := by
    intro k hk
    have hk2 : 2 ≤ k := le_of_max_le_right hk
    obtain ⟨h1, h2⟩ := hb k (le_of_max_le_left hk)
    have hg : 1 ≤ Erdos1095.g k := by
      by_contra hg
      have hg0 : Erdos1095.g k = 0 := by omega
      rw [hg0, Nat.log_zero_right] at h2
      omega
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hgR : (1 : ℝ) ≤ Erdos1095.g k := by exact_mod_cast hg
    have hlg : 0 ≤ Real.log (Erdos1095.g k : ℝ) := Real.log_nonneg hgR
    refine ⟨hg, hlk, hlg, ?_, ?_⟩
    · have hR : ((Nat.log 2 (Erdos1095.g k) : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) ≤ C * k := by
        exact_mod_cast h1
      have a1 := hup _ hg
      have a2 := hup k (by omega)
      calc Real.log (Erdos1095.g k) * Real.log k
          ≤ ((Nat.log 2 (Erdos1095.g k) : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) :=
            mul_le_mul a1 a2 hlk.le (by positivity)
        _ ≤ C * k := hR
    · have hR : (k : ℝ) ≤ C * (Nat.log 2 (Erdos1095.g k) : ℝ) * (Nat.log 2 k : ℝ) := by
        exact_mod_cast h2
      have a1 := hlow _ hg
      have a2 := hlow k (by omega)
      have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have hm : (Nat.log 2 (Erdos1095.g k) : ℝ) * (Nat.log 2 k : ℝ) ≤
          (2 * Real.log (Erdos1095.g k)) * (2 * Real.log k) :=
        mul_le_mul a1 a2 (by positivity) (by positivity)
      calc (k : ℝ) ≤ C * ((Nat.log 2 (Erdos1095.g k) : ℝ) * (Nat.log 2 k : ℝ)) := by
            rw [← mul_assoc]; exact hR
        _ ≤ C * ((2 * Real.log (Erdos1095.g k)) * (2 * Real.log k)) :=
            mul_le_mul_of_nonneg_left hm hC0
        _ = 4 * C * (Real.log (Erdos1095.g k) * Real.log k) := by ring
  refine ⟨Asymptotics.IsBigO.of_bound (C : ℝ) ?_, Asymptotics.IsBigO.of_bound (4 * C : ℝ) ?_⟩
  · rw [Filter.eventually_atTop]
    refine ⟨max K 2, fun k hk => ?_⟩
    obtain ⟨-, hlk, hlg, hu, -⟩ := key k hk
    rw [Real.norm_of_nonneg hlg, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg k) hlk.le),
      mul_div_assoc', le_div_iff₀ hlk]
    exact hu
  · rw [Filter.eventually_atTop]
    refine ⟨max K 2, fun k hk => ?_⟩
    obtain ⟨-, hlk, hlg, -, hl⟩ := key k hk
    rw [Real.norm_of_nonneg hlg, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg k) hlk.le),
      div_le_iff₀ hlk]
    linarith
