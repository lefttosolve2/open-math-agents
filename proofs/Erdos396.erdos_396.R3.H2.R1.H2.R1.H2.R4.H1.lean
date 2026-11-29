import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4
-- Credit: @whiteblueman

/-!
Write n = q * p ^ j + r with q = n / p ^ j and r = n % p ^ j < p ^ j. Then
2 * n = 2 * r + 2 * q * p ^ j, so (2 * n) / p ^ j = 2 * r / p ^ j + 2 * q, where
2 * r / p ^ j = 1 if p ^ j ≤ 2 * r (as r < p ^ j gives 2 * r < 2 * p ^ j) and
2 * r / p ^ j = 0 otherwise. Hence every summand (2 * n) / p ^ j - 2 * (n / p ^ j)
is exactly the indicator of the carry condition p ^ j ≤ 2 * (n % p ^ j); this
holds for every j ≥ 1 with no range restriction, since in the window
n < p ^ j ≤ 2 * n one has n % p ^ j = n and the floor difference is 1, while for
p ^ j > 2 * n both sides vanish. Summing the indicators over Ico 1 (2 * n + 1)
counts the filtered set.
-/

theorem OMA.step396_floor_diff' (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hpj : 0 < p ^ j := pow_pos hp j
  have hqm := Nat.div_add_mod n (p ^ j)
  have hq : n = n / p ^ j * p ^ j + n % p ^ j := by
    linear_combination -hqm
  have hrlt : n % p ^ j < p ^ j := Nat.mod_lt _ hpj
  have hnum : 2 * n = 2 * (n % p ^ j) + 2 * (n / p ^ j) * p ^ j := by
    linear_combination 2 * hq
  have hstep : 2 * n / p ^ j = 2 * (n % p ^ j) / p ^ j + 2 * (n / p ^ j) := by
    rw [hnum, Nat.add_mul_div_right _ _ hpj]
  by_cases h : p ^ j ≤ 2 * (n % p ^ j)
  · have h1 : 2 * (n % p ^ j) / p ^ j = 1 := by
      have hge : 1 ≤ 2 * (n % p ^ j) / p ^ j := (Nat.one_le_div_iff hpj).2 h
      have hlt : 2 * (n % p ^ j) / p ^ j < 2 := Nat.div_lt_of_lt_mul (by linarith)
      omega
    rw [if_pos h, hstep, h1]
    omega
  · have h0 : 2 * (n % p ^ j) / p ^ j = 0 := Nat.div_eq_of_lt (by linarith)
    rw [if_neg h, hstep, h0]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  have hind : ∀ j ∈ Finset.Ico 1 (2 * n + 1),
      (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 :=
    fun j _ => OMA.step396_floor_diff' p n j hp.pos
  rw [Finset.sum_congr rfl hind,
    ← Finset.sum_filter (p := fun j => p ^ j ≤ 2 * (n % p ^ j)) (f := fun _ : ℕ => (1 : ℕ)),
    Finset.card_eq_sum_ones]
