import OMAStatements.S_mo_23867

 theorem OMA.solution : type_of% @OMA.S_mo_23867.main := by
  intro N k hN hk
  calc
    k ^ N.primeFactors.card = ∏ p ∈ N.primeFactors, k := by simp
    _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hk p hp)
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)