import OMAStatements.S_oeis_a391072
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a391072.main := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sub_atTop_nat 1)
  filter_upwards [eventually_ge_atTop 3] with n hn
  unfold OMA.S_oeis_a391072.candidates
  rw [if_neg (by omega), if_neg (by omega)]
  have hprod : 0 < ∏ i ∈ Finset.Ico 2 n, (OMA.S_oeis_a391072.p i - 2) := by
    apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_Ico] at hi
    have h0 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (i - 1) := hmono (by omega)
    rw [Nat.nth_prime_zero_eq_two] at h0
    unfold OMA.S_oeis_a391072.p
    omega
  have hp : n - 1 ≤ OMA.S_oeis_a391072.p n := hmono.id_le (n - 1)
  calc n - 1 ≤ OMA.S_oeis_a391072.p n := hp
    _ ≤ OMA.S_oeis_a391072.p n * ∏ i ∈ Finset.Ico 2 n, (OMA.S_oeis_a391072.p i - 2) := Nat.le_mul_of_pos_right _ hprod
