import OMAReductions.R_oeis_a282410_R1

-- Step oeis-a282410.R1.H1: hypothesis H1 of reduction oeis-a282410.R1

/-! RESEARCH ATTEMPT (local). Finite check. Rewrite C(2p-1, p-1) as (2p-1)!/((p-1)! p!) (Nat.choose_eq_factorial_div_factorial), then the kernel (decide +kernel, five ranges of 200) checks that the residue mod n^5 is not 1 for every 1 <= n <= 1000, primes or not. -/

/-- The factorial form of the check holds for every `1 ≤ n ≤ 1000` (not only primes),
evaluated by the kernel in five ranges. -/
theorem OMA.a282410_chk1 : ∀ n < 201, 1 ≤ n →
    (2 * n - 1).factorial / ((n - 1).factorial * n.factorial) % n ^ 5 ≠ 1 := by
  decide +kernel

theorem OMA.a282410_chk2 : ∀ n < 401, 201 ≤ n →
    (2 * n - 1).factorial / ((n - 1).factorial * n.factorial) % n ^ 5 ≠ 1 := by
  decide +kernel

theorem OMA.a282410_chk3 : ∀ n < 601, 401 ≤ n →
    (2 * n - 1).factorial / ((n - 1).factorial * n.factorial) % n ^ 5 ≠ 1 := by
  decide +kernel

theorem OMA.a282410_chk4 : ∀ n < 801, 601 ≤ n →
    (2 * n - 1).factorial / ((n - 1).factorial * n.factorial) % n ^ 5 ≠ 1 := by
  decide +kernel

theorem OMA.a282410_chk5 : ∀ n < 1001, 801 ≤ n →
    (2 * n - 1).factorial / ((n - 1).factorial * n.factorial) % n ^ 5 ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a282410_R1.H1 := by
  intro p hp hle
  have h1 : 1 ≤ p := hp.one_lt.le
  have hc : Nat.choose (2 * p - 1) (p - 1) =
      (2 * p - 1).factorial / ((p - 1).factorial * (2 * p - 1 - (p - 1)).factorial) :=
    Nat.choose_eq_factorial_div_factorial (by omega)
  have hs : 2 * p - 1 - (p - 1) = p := by omega
  rw [hc, hs]
  by_cases a1 : p < 201
  · exact OMA.a282410_chk1 p a1 h1
  by_cases a2 : p < 401
  · exact OMA.a282410_chk2 p a2 (by omega)
  by_cases a3 : p < 601
  · exact OMA.a282410_chk3 p a3 (by omega)
  by_cases a4 : p < 801
  · exact OMA.a282410_chk4 p a4 (by omega)
  exact OMA.a282410_chk5 p (by omega) (by omega)
