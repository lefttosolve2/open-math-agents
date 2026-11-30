import OMAStatements.S_arxiv_2306_07911

open Nat OMA.S_arxiv_2306_07911

private lemma tree_count (n : ℕ) :
    (n + 1)! * catalan n = (2 * n - 1)‼ * 2 ^ n := by
  cases n with
  | zero => simp [catalan_zero, Nat.doubleFactorial]
  | succ n =>
    let a := n + 1
    change (a + 1)! * catalan a = (2 * a - 1)‼ * 2 ^ a
    have hidx : 2 * a - 1 + 1 = 2 * a := by dsimp [a]; omega
    have hchoose := Nat.choose_mul_factorial_mul_factorial (n := 2 * a) (k := a) (by omega)
    rw [show 2 * a - a = a by omega] at hchoose
    have hfact := Nat.factorial_eq_mul_doubleFactorial (2 * a - 1)
    rw [hidx, Nat.doubleFactorial_two_mul] at hfact
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos a)
    rw [Nat.factorial_succ a, mul_right_comm (a + 1) a !, succ_mul_catalan_eq_centralBinom]
    change ((2 * a).choose a) * a ! * a ! = _
    rw [hchoose, hfact]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  by_cases hk : k = 0
  · subst k
    cases m with
    | zero => omega
    | succ m =>
      simpa [attachmentCount, catalan_zero, show 2 * (m + 1) - 3 = 2 * m - 1 by omega]
        using tree_count m
  have hbase : (2 * k)! * catalan (2 * k - 1) = (4 * k - 3)‼ * 2 ^ (2 * k - 1) := by
    simpa only [show 2 * k - 1 + 1 = 2 * k by omega,
      show 2 * (2 * k - 1) - 1 = 4 * k - 3 by omega] using tree_count (2 * k - 1)
  have hpos : 0 < (2 * k)! * catalan (2 * k - 1) := by
    rw [hbase]
    exact Nat.mul_pos (Nat.doubleFactorial_pos _) (pow_pos (by decide) _)
  have hprod (m : ℕ) :
      (∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) *
        ((2 * k)! * catalan (2 * k - 1)) =
      (4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1) := by
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih,
        show 4 * k + 2 * (m + 1) - 3 = (4 * k + 2 * m - 3) + 2 by omega,
        Nat.doubleFactorial_add_two,
        show 2 * k + (m + 1) - 1 = (2 * k + m - 1) + 1 by omega,
        pow_succ, show 4 * k + 2 * m - 3 + 2 = 4 * k - 1 + 2 * m by omega]
      ring
  rw [attachmentCount, if_neg hk, ← hprod m, Nat.mul_div_cancel _ hpos]
