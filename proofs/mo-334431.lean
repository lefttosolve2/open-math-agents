import OMAStatements.S_mo_334431

-- Problem: Computing coefficients of polynomials from roots
-- Credit: @thomasharvey94
open OMA.S_mo_334431 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_334431.main := by
  constructor
  · intro R _ a d n
    rw [two_mul]
    unfold consecutive
    rw [Finset.prod_range_add, Polynomial.prod_comp]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [Polynomial.sub_comp, Nat.cast_add, add_mul, map_add, map_mul]
    <;> ring
  · intro R _ p c n hn hinv k hk
    have hdeg : (hasseDeriv k p).natDegree < n - k + 1 := by
      have h₁ := natDegree_hasseDeriv_le p k
      omega
    rw [← taylor_apply, taylor_coeff, eval_eq_sum_range' hdeg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hasseDeriv_coeff]
    have hl' := Finset.mem_range.mp hl
    have hne := hinv l (by omega)
    apply (eq_div_iff hne).mpr
    have hfac : (((l + k).choose k : ℕ) : R) * (l.factorial : R) * (k.factorial : R) =
        ((l+k).factorial : R) := by
      simpa only [Nat.cast_mul] using congrArg (fun q : ℕ => (q : R)) (Nat.add_choose_mul_factorial_mul_factorial l k)
    rw [Nat.add_comm k l, ← hfac]
    ring
