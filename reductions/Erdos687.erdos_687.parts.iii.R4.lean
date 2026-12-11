import FormalConjectures.ErdosProblems.«687»

-- Reduction Erdos687.erdos_687.parts.iii.R4 of Erdos Problem 687 (part iii)
-- Credit: @meat-daemon-404
-- Dyadic reduction: reduces Y(x) = O(x^(1+eps)) to dyadic doubling control (H1) and power-of-two scale bounds (H2).

namespace OMA.R_Erdos687_erdos_687_parts_iii_R4

open Filter Erdos687
open scoped Asymptotics

-- H1: Dyadic upper envelope control for Y(x) via the next power of two.
def H1 : Prop :=
  ∃ K > (0 : ℝ), ∀ x : ℕ, 1 ≤ x → (Y x : ℝ) ≤ K * (Y (2 ^ (Nat.log 2 x + 1)) : ℝ)

-- H2: Upper bound Y(2^k) = O((2^k)^(1+eps)) along powers of two.
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (Y (2 ^ k) : ℝ) ≤ C * ((2 ^ k : ℕ) : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → type_of% @Erdos687.erdos_687.parts.iii := by
  intro h1 h2 ε hε
  obtain ⟨K, hKpos, hK⟩ := h1
  obtain ⟨C, hCpos, hC⟩ := h2 ε hε
  rw [Filter.eventually_atTop] at hC
  obtain ⟨k0, hk0⟩ := hC
  refine Asymptotics.IsBigO.of_bound (K * C * (2 : ℝ) ^ (1 + ε)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (2 ^ k0), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxk0 : 2 ^ k0 ≤ x := le_trans (le_max_right _ _) hx
  have hk_ge : k0 ≤ Nat.log 2 x + 1 := by
    have hlog : k0 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hxk0
    omega
  have hstep1 : (Y x : ℝ) ≤ K * (Y (2 ^ (Nat.log 2 x + 1)) : ℝ) := hK x hx1
  have hstep2 : (Y (2 ^ (Nat.log 2 x + 1)) : ℝ) ≤
      C * ((2 ^ (Nat.log 2 x + 1) : ℕ) : ℝ) ^ (1 + ε) := hk0 _ hk_ge
  have hpow_le : (2 ^ (Nat.log 2 x + 1) : ℕ) ≤ 2 * x := by
    have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    rw [pow_succ']
    omega
  have hpow_le_r : ((2 ^ (Nat.log 2 x + 1) : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
    exact_mod_cast hpow_le
  have h1e_pos : (0 : ℝ) ≤ 1 + ε := by linarith
  have hpow_rpow : ((2 ^ (Nat.log 2 x + 1) : ℕ) : ℝ) ^ (1 + ε) ≤
      (2 : ℝ) ^ (1 + ε) * (x : ℝ) ^ (1 + ε) := by
    calc ((2 ^ (Nat.log 2 x + 1) : ℕ) : ℝ) ^ (1 + ε)
        ≤ (2 * (x : ℝ)) ^ (1 + ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hpow_le_r h1e_pos
      _ = (2 : ℝ) ^ (1 + ε) * (x : ℝ) ^ (1 + ε) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have hYnonneg : (0 : ℝ) ≤ (Y x : ℝ) := Nat.cast_nonneg _
  have hxpow_nonneg : (0 : ℝ) ≤ (x : ℝ) ^ (1 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg hYnonneg, Real.norm_eq_abs, abs_of_nonneg hxpow_nonneg]
  calc (Y x : ℝ)
      ≤ K * (Y (2 ^ (Nat.log 2 x + 1)) : ℝ) := hstep1
    _ ≤ K * (C * ((2 ^ (Nat.log 2 x + 1) : ℕ) : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left hstep2 hKpos.le
    _ ≤ K * (C * ((2 : ℝ) ^ (1 + ε) * (x : ℝ) ^ (1 + ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_rpow hCpos.le) hKpos.le
    _ = K * C * (2 : ℝ) ^ (1 + ε) * (x : ℝ) ^ (1 + ε) := by ring

end OMA.R_Erdos687_erdos_687_parts_iii_R4
