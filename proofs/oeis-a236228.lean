import OMAStatements.S_oeis_a236228

open OMA.S_oeis_a236228

theorem OMA.solution : type_of% @OMA.S_oeis_a236228.main := by
  have hp : Nat.Prime 65537 := by norm_num
  have hcount : Nat.count Nat.Prime 2 < Nat.count Nat.Prime 65537 :=
    Nat.count_strict_mono Nat.prime_two (by decide)
  let n := Nat.count Nat.Prime 65537 + 1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hpn : prime n = 65537 := by
    unfold prime n
    rw [Nat.add_sub_cancel, Nat.nth_count hp]
  refine ⟨n, hn, 30, le_rfl, 1, 32769, ?_⟩
  change 2 ^ 30 + prime n ^ 1 = 32769 ^ 2
  rw [hpn]
  norm_num