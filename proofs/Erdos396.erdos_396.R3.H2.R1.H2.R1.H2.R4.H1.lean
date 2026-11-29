import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H1: the Kummer carry count of n at a prime p
-- equals the Legendre floor-difference sum. Writing n = p ^ j * q + r with r = n % p ^ j < p ^ j,
-- the j-th summand is (2 * r) / p ^ j, which is 1 exactly when p ^ j <= 2 * r and 0 otherwise,
-- because 2 * r < 2 * p ^ j. Summing the pointwise identity over 1 <= j <= 2 * n gives the claim.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  have key : ∀ k : ℕ, 0 < k →
      (2 * n) / k - 2 * (n / k) = if k ≤ 2 * (n % k) then 1 else 0 := by
    intro k hk
    obtain ⟨q, r, hr, hn⟩ : ∃ q r : ℕ, r < k ∧ n = k * q + r :=
      ⟨n / k, n % k, Nat.mod_lt _ hk, (Nat.div_add_mod n k).symm⟩
    subst hn
    have hmod : (k * q + r) % k = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hA : (k * q + r) / k = q := by
      rw [add_comm (k * q) r, Nat.add_mul_div_left r q hk, Nat.div_eq_of_lt hr, Nat.zero_add]
    have hB : (2 * (k * q + r)) / k = (2 * r) / k + 2 * q := by
      rw [show 2 * (k * q + r) = 2 * r + k * (2 * q) from by ring]
      rw [Nat.add_mul_div_left (2 * r) (2 * q) hk]
    rw [hmod, hB, hA]
    split_ifs with hle
    · have h1 : (2 * r) / k = 1 := by
        simpa using Nat.div_eq_of_lt_le (k := 1) (n := k) (m := 2 * r) (by omega) (by omega)
      rw [h1]
      omega
    · have h0 : (2 * r) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0]
      omega
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact (key (p ^ j) (pow_pos hp.pos j)).symm
