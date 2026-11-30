import OMAStatements.S_oeis_a188145

/-!
Counterexample: n = 4748929206 = 2 * 3 * 7 * 37 * 1669 * 1831 solves n'' + n = n'.
Here n' = 4769647901 = 347 * 709 * 19387 (not prime) and n'' = 20718695,
so n is a solution of n'' - n' + n = 0 whose derivative is not prime.
-/

open OMA.S_oeis_a188145

lemma a188145_deriv_n : arithDeriv 4748929206 = 4769647901 := by
  unfold arithDeriv
  have hl : Nat.primeFactorsList 4748929206 = [2, 3, 7, 37, 1669, 1831] := by
    simp only [Nat.primeFactorsList_ofNat]
  have hpf : Nat.primeFactors 4748929206 = {2, 3, 7, 37, 1669, 1831} := by
    rw [← Nat.toFinset_factors, hl]
    decide
  rw [hpf]
  simp only [← Nat.primeFactorsList_count_eq, hl]
  decide

lemma a188145_deriv_m : arithDeriv 4769647901 = 20718695 := by
  unfold arithDeriv
  have hl : Nat.primeFactorsList 4769647901 = [347, 709, 19387] := by
    simp only [Nat.primeFactorsList_ofNat]
  have hpf : Nat.primeFactors 4769647901 = {347, 709, 19387} := by
    rw [← Nat.toFinset_factors, hl]
    decide
  rw [hpf]
  simp only [← Nat.primeFactorsList_count_eq, hl]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188145.main) := by
  intro h
  have h1 := (h 4748929206 (by norm_num)).mp (by rw [a188145_deriv_n, a188145_deriv_m])
  rw [a188145_deriv_n] at h1
  exact (by norm_num : ¬ Nat.Prime 4769647901) h1.2
