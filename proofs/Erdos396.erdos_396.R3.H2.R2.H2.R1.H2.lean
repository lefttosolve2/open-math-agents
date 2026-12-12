import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2`

Each Legendre term `(2 * n) / p ^ j - 2 * (n / p ^ j)` equals `0` when `2 * (n % p ^ j) < p ^ j`
and at most `1` when `p ^ j ≤ 2 * (n % p ^ j)`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1.H2 := by
  intro p n hp
  have hterm : ∀ j : ℕ, (2 * n) / p ^ j - 2 * (n / p ^ j) ≤
      if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    intro j
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    have hmod_lt : n % p ^ j < p ^ j := Nat.mod_lt n hpos
    have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
      have := Nat.div_add_mod n (p ^ j)
      linarith
    rw [h2n, Nat.mul_add_div hpos]
    split_ifs with hcarry
    · have hle : (2 * (n % p ^ j)) / p ^ j ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hpos]
        omega
      omega
    · have hlt : 2 * (n % p ^ j) < p ^ j := by omega
      rw [Nat.div_eq_of_lt hlt]
      omega
  calc ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))
      ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
        rw [Finset.card_filter]
