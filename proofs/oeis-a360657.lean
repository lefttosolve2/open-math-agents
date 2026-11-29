import OMAStatements.S_oeis_a360657

open OMA.S_oeis_a360657

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360657.main) := by
  intro h
  exact (by decide +kernel :
    (∑ k ∈ Finset.range (0+1), (Nat.stirlingSecond (0+1) (k+1) : ℤ) * T 1 k) ≠
      (Nat.stirlingSecond (0+1+1) (1+1) : ℤ)) (h 0 1)
