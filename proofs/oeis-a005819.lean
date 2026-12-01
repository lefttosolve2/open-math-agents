import OMAStatements.S_oeis_a005819

/-!
For `n ≥ 2` the term is the sum minus one, and the sum is at least its term `i = 1`, which is
`n φ(1) = n ≥ 1`; so adding one back gives the sum.
-/

open OMA.S_oeis_a005819

theorem OMA.solution : type_of% @OMA.S_oeis_a005819.main := by
  intro n hn
  have h1 : (n - 1 + 1) * Nat.totient 1 ≤ ∑ i ∈ Finset.Icc 1 n, (n - i + 1) * Nat.totient i :=
    Finset.single_le_sum (f := fun i => (n - i + 1) * Nat.totient i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [Nat.totient_one, Nat.mul_one] at h1
  unfold a
  rw [if_neg (by omega)]
  omega
