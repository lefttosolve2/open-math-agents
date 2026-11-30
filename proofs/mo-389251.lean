import OMAStatements.S_mo_389251

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a
  dsimp only
  intro k _
  let q := Complex.exp (Complex.I / 2)
  change (∑ j ∈ Finset.range n, a j * Complex.exp (Complex.I * (k : ℂ)) ^ j) =
    (∑ j ∈ Finset.range n, (a j / q ^ (j ^ 2)) * q ^ ((k + j) ^ 2)) / q ^ (k ^ 2)
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hbase : Complex.exp (Complex.I * (k : ℂ)) = q ^ (2 * k) := by
    rw [show 2 * k = k * 2 by omega, pow_mul]
    dsimp [q]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [hbase, ← pow_mul, show (k + j) ^ 2 = j ^ 2 + k ^ 2 + (2 * k) * j by ring,
    pow_add, pow_add]
  field_simp
