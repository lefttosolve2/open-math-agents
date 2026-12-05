import OMAStatements.S_mo_389251

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a
  dsimp only
  intro k hk
  let q := Complex.exp (Complex.I / 2)
  change _ = (∑ j ∈ Finset.range n, (a j / q ^ (j^2))*q^((k+j)^2))/q^(k^2)
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have he : q^(2*k) = Complex.exp (Complex.I*(k:ℂ)) := by
    rw [show q = Complex.exp (Complex.I/2) from rfl, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hx : (k+j)^2 = k^2+j^2+(2*k)*j := by ring
  rw [hx, pow_add, pow_add, pow_mul, he]
  field_simp
  <;> ring
