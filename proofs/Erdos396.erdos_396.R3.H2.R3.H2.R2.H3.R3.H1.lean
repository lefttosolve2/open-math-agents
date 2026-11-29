import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorization.Basic

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H1 := by
  intro n p j hp hj hlt
  have hq : 0 < p ^ j := Nat.pow_pos (Nat.Prime.pos hp)
  set q := p ^ j
  have hsum : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
    calc
      2 * n = 2 * (q * (n / q) + n % q) := by rw [Nat.div_add_mod n q]
      _ = 2 * (q * (n / q)) + 2 * (n % q) := Nat.mul_add _ _ _
      _ = 2 * q * (n / q) + 2 * (n % q) := by rw [Nat.mul_assoc]
      _ = q * 2 * (n / q) + 2 * (n % q) := by rw [Nat.mul_comm 2 q]
      _ = q * (2 * (n / q)) + 2 * (n % q) := by rw [Nat.mul_assoc]
  have hdiv : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [hsum]
    exact Nat.mul_add_div hq (2 * (n / q)) (2 * (n % q))
  have hposr : 0 < (2 * (n % q)) / q := by
    rw [hdiv] at hlt
    omega
  have hr : 1 ≤ (2 * (n % q)) / q := Nat.succ_le_of_lt hposr
  have hle : q ≤ 2 * (n % q) := by
    have hmul : q ≤ q * ((2 * (n % q)) / q) := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left q hr
    exact le_trans hmul (Nat.mul_div_le (2 * (n % q)) q)

  have hp1 : 1 < p := by
    have := Nat.Prime.two_le hp
    omega
  have hn : 2 * n ≠ 0 := by
    intro h0
    have : n = 0 := by omega
    simp [this] at hle
    omega
  have hmod : n % p ^ j ≤ n := by
    have h := Nat.le_add_right (n % p ^ j) (p ^ j * (n / p ^ j))
    rwa [Nat.mod_add_div] at h
  have hpow : p ^ j ≤ 2 * n := le_trans hle (Nat.mul_le_mul_left 2 hmod)
  have hpow' : p ^ j ≤ n + n := by simpa [Nat.two_mul] using hpow
  have hjlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp1 hpow'
  let : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p (n + n) < Nat.log p (n + n) + 1 := Nat.lt_succ_self _
  have hv := padicValNat_choose' (n := n) (k := n) (b := Nat.log p (n + n) + 1) hlog
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩
    rw [← Nat.two_mul]
    exact hle
  have hpos : 0 < padicValNat p (Nat.centralBinom n) := by
    rw [Nat.centralBinom, Nat.two_mul, hv]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  rw [← Nat.factorization_def (Nat.centralBinom n) hp] at hpos
  exact Nat.dvd_of_factorization_pos (Nat.ne_of_gt hpos)

