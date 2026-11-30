import OMAStatements.S_oeis_a391072

open OMA.S_oeis_a391072 in
theorem OMA.solution : type_of% @OMA.S_oeis_a391072.main := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hp : Filter.Tendsto (fun n : ℕ => Nat.nth Nat.Prime (n - 1)) Filter.atTop Filter.atTop :=
    hmono.tendsto_atTop.comp (Filter.tendsto_sub_atTop_nat 1)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hp
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  unfold a
  rw [if_neg (by omega), if_neg (by omega)]
  have h2 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hprod : 0 < ∏ i ∈ Finset.Icc 2 (n - 1), (Nat.nth Nat.Prime (i - 1) - 2) := by
    apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_Icc] at hi
    have : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (i - 1) := hmono (by omega)
    omega
  calc Nat.nth Nat.Prime (n - 1) = Nat.nth Nat.Prime (n - 1) * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hprod
