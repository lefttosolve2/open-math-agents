import OMAReductions.R_Erdos325_erdos_325_R2
import Mathlib

namespace E325MainBridge

open Filter

theorem b1109 (f : ℕ → ℕ)
    (h : ∀ k : ℕ, 0 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → f N ^ k ≤ C ^ k * N)
    (ε : ℝ) (hε : 0 < ε) :
    Asymptotics.IsBigO atTop (fun N : ℕ => (f N : ℝ)) (fun N : ℕ => (N : ℝ) ^ ε) := by
  obtain ⟨k0, hk0⟩ := exists_nat_ge (1 / ε)
  have hk : 0 < k0 + 1 := Nat.succ_pos _
  obtain ⟨C, N₀, hC⟩ := h (k0 + 1) hk
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hnat : ((f N : ℝ)) ^ (k0 + 1) ≤ (C : ℝ) ^ (k0 + 1) * N := by exact_mod_cast hC N hN0
  have hroot : (((N : ℝ) ^ (((k0 + 1 : ℕ) : ℝ)⁻¹)) ^ (k0 + 1)) = N :=
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have h1 : (f N : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (((k0 + 1 : ℕ) : ℝ)⁻¹) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show k0 + 1 ≠ 0 by omega),
      mul_pow, hroot]
    exact hnat
  have hexp : (((k0 + 1 : ℕ) : ℝ)⁻¹) ≤ ε := by
    have hj1 : (1 : ℝ) / ε ≤ ((k0 + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [inv_le_comm₀ (by positivity) hε]
    simpa using hj1
  have h2 : (N : ℝ) ^ (((k0 + 1 : ℕ) : ℝ)⁻¹) ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem b325 (g : ℕ → ℕ) (k : ℕ) (hk : 0 < k)
    (h : ∃ C N : ℕ, ∀ x : ℕ, N ≤ x → x ^ 3 ≤ C ^ k * g x ^ k) :
    (fun x : ℕ => (x : ℝ) ^ (3 / k : ℝ)) =O[atTop] (fun x : ℕ => (g x : ℝ)) := by
  obtain ⟨C, N, hC⟩ := h
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop N] with x hx
  have hnat : ((x : ℝ)) ^ 3 ≤ (C : ℝ) ^ k * (g x : ℝ) ^ k := by exact_mod_cast hC x hx
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hroot : (((x : ℝ) ^ (3 / k : ℝ)) ^ k) = (x : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hkr]
    exact_mod_cast Real.rpow_natCast (x : ℝ) 3
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg (by positivity)]
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity) hk.ne',
    mul_pow, hroot]
  exact hnat

theorem b604 (g : ℕ → ℕ)
    (h : ∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → n ^ 2 ≤ C ^ 2 * g n ^ 2 * Nat.log 2 n) :
    (fun (n : ℕ) => n / (n : ℝ).log.sqrt) =O[atTop] (fun n => (g n : ℝ)) := by
  obtain ⟨C, N₀, hC⟩ := h
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnat : ((n : ℝ)) ^ 2 ≤ (C : ℝ) ^ 2 * (g n : ℝ) ^ 2 * (Nat.log 2 n : ℝ) := by
    exact_mod_cast hC n hn0
  have hnr : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
  have hlogpos : 0 < Real.log n := Real.log_pos hnr
  have hpow : ((2 : ℝ)) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := by positivity
  have hL2 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by nlinarith
  have hsq : ((n : ℝ)) ^ 2 ≤ (2 * (C : ℝ) * (g n : ℝ) * Real.sqrt (Real.log n)) ^ 2 := by
    have hcg : (0 : ℝ) ≤ (C : ℝ) ^ 2 * (g n : ℝ) ^ 2 := by positivity
    have hs : Real.sqrt (Real.log n) ^ 2 = Real.log n := Real.sq_sqrt hlogpos.le
    calc ((n : ℝ)) ^ 2 ≤ (C : ℝ) ^ 2 * (g n : ℝ) ^ 2 * (Nat.log 2 n : ℝ) := hnat
      _ ≤ (C : ℝ) ^ 2 * (g n : ℝ) ^ 2 * (2 * Real.log n) := mul_le_mul_of_nonneg_left hL2 hcg
      _ ≤ (2 * (C : ℝ) * (g n : ℝ) * Real.sqrt (Real.log n)) ^ 2 := by
          rw [mul_pow, hs]; nlinarith [mul_nonneg hcg hlogpos.le]
  have hle : (n : ℝ) ≤ 2 * (C : ℝ) * (g n : ℝ) * Real.sqrt (Real.log n) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq
  have hspos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlogpos
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_le_iff₀ hspos]
  exact hle

end E325MainBridge

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R2.H1 :=
  fun h k hk => E325MainBridge.b325 (Erdos325.cardIsSumThreePowerBelow k) k (by omega) (h k hk)
