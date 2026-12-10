import OMAStatements.S_oeis_a325819

open scoped BigOperators

namespace OMA.S_oeis_a325819

private def geom (p terms : ℕ) : ℕ :=
  ∑ j ∈ Finset.range terms, p ^ j

private theorem geom_succ (p terms : ℕ) :
    geom p (terms + 1) = geom p terms + p ^ terms := by
  exact Finset.sum_range_succ _ _

private theorem geom_mod_one {p modulus : ℕ} (hp : p % modulus = 1) (terms : ℕ) :
    geom p terms % modulus = terms % modulus := by
  induction terms with
  | zero => simp [geom]
  | succ count ih =>
    rw [geom_succ, Nat.add_mod, ih, Nat.pow_mod p, hp, one_pow, ← Nat.add_mod]

private theorem geom_pairs {p : ℕ} (hp : 4 ∣ p + 1) (pairs : ℕ) :
    4 ∣ geom p (2 * pairs) := by
  induction pairs with
  | zero => simp [geom]
  | succ pairs ih =>
    have heq : geom p (2 * (pairs + 1)) =
        geom p (2 * pairs) + p ^ (2 * pairs) * (p + 1) := by
      rw [show 2 * (pairs + 1) = (2 * pairs + 1) + 1 by omega]
      rw [geom_succ, geom_succ, pow_succ p (2 * pairs)]
      ring
    rw [heq]
    exact dvd_add ih (dvd_mul_of_dvd_right hp _)

private theorem geom_bound {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    geom p (a + 1) < 2 * p ^ a := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [geom_succ, pow_succ]
    have h := Nat.mul_le_mul_left (p ^ a) hp
    omega

private theorem sigma_perfect {n : ℕ} (hn : Nat.Perfect n) :
    ArithmeticFunction.sigma 1 n = 2 * n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn

private theorem euler_form {n : ℕ} (hood : Odd n) (hn : Nat.Perfect n) : inA228058 n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnodd : n % 2 = 1 := by obtain ⟨a, h⟩ := hood; omega
  have hn4 : ¬ 4 ∣ 2 * n := by
    intro h
    have hm := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  let geomFactor := fun p => geom p (n.factorization p + 1)
  have hprod : (∏ p ∈ n.primeFactors, geomFactor p) = 2 * n := by
    simpa [geomFactor, geom] using
      (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) hn0).symm.trans (sigma_perfect hn)
  have primeOdd {q : ℕ} (hq : q ∈ n.primeFactors) : q % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hnd := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hd (Nat.dvd_of_mem_primeFactors hq))
    omega
  obtain ⟨p, hp, hpEven⟩ :=
    ((Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff geomFactor).mp
      (show 2 ∣ ∏ q ∈ n.primeFactors, geomFactor q by rw [hprod]; exact dvd_mul_right _ _)
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hpNoFour : ¬ 4 ∣ geomFactor p := by
    intro h
    apply hn4
    rw [← hprod]
    exact dvd_trans h (Finset.dvd_prod_of_mem geomFactor hp)
  have hSigmaSplit : geomFactor p * (∏ q ∈ n.primeFactors.erase p, geomFactor q) = 2 * n := by
    rw [Finset.mul_prod_erase _ _ hp, hprod]
  have othersEven {q : ℕ} (hq : q ∈ n.primeFactors.erase p) :
      n.factorization q % 2 = 0 := by
    by_contra he
    have hterm : 2 ∣ geomFactor q := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      change geom q (n.factorization q + 1) % 2 = 0
      rw [geom_mod_one (primeOdd (Finset.mem_of_mem_erase hq))]
      omega
    have hrest := dvd_trans hterm (Finset.dvd_prod_of_mem geomFactor hq)
    have hfour := mul_dvd_mul hpEven hrest
    rw [hSigmaSplit] at hfour
    exact hn4 hfour
  have hpNumberEven : (n.factorization p + 1) % 2 = 0 := by
    rw [← geom_mod_one (primeOdd hp)]
    exact Nat.dvd_iff_mod_eq_zero.mp hpEven
  have hpModFour : p % 4 = 1 := by
    by_contra h
    have hthree : p % 4 = 3 := by
      have := primeOdd hp
      omega
    have hd : 4 ∣ p + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    apply hpNoFour
    change 4 ∣ geom p (n.factorization p + 1)
    rw [show n.factorization p + 1 = 2 * ((n.factorization p + 1) / 2) by omega]
    exact geom_pairs hd _
  have hExpModFour : n.factorization p % 4 = 1 := by
    have hEven := Nat.dvd_iff_mod_eq_zero.mp hpEven
    have hNotFour := fun h => hpNoFour (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hcongr : geomFactor p % 4 = (n.factorization p + 1) % 4 :=
      geom_mod_one hpModFour _
    omega
  have hSquare : IsSquare (∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q) := by
    apply Finset.isSquare_prod
    intro q hq
    refine ⟨q ^ (n.factorization q / 2), ?_⟩
    rw [← pow_add, show n.factorization q / 2 + n.factorization q / 2 =
      n.factorization q by have := othersEven hq; omega]
  obtain ⟨r, hr⟩ := hSquare
  have hSplit : n = p ^ n.factorization p * r ^ 2 := by
    rw [pow_two, ← hr]
    exact (Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hp |>.trans
      (Nat.prod_primeFactors_pow_factorization hn0).symm).symm
  have hr1 : 1 < r := by
    by_contra! h
    have hr0 : r ≠ 0 := fun hz => hn0 (by simpa [hz] using hSplit)
    have hnEq : n = p ^ n.factorization p := by
      have h1 : r = 1 := by omega
      simpa [h1] using hSplit
    have hs : ArithmeticFunction.sigma 1 (p ^ n.factorization p) =
        2 * p ^ n.factorization p := congrArg (ArithmeticFunction.sigma 1) hnEq |>.symm.trans
          ((sigma_perfect hn).trans (congrArg (2 * ·) hnEq))
    have hlt := geom_bound hpPrime.two_le (n.factorization p)
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hpPrime] at hs
    exact (ne_of_lt hlt) hs
  have hCoprime : p.Coprime r := by
    apply hpPrime.coprime_iff_not_dvd.mpr
    intro h
    have hd : p ∣ ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
      rw [hr]
      exact dvd_mul_of_dvd_left h r
    obtain ⟨q, hq, hdiv⟩ := ((Nat.prime_iff.mp hpPrime).dvd_finsetProd_iff
      (fun q => q ^ n.factorization q)).mp hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hpPrime
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))).mp
        (hpPrime.dvd_of_dvd_pow hdiv)
    exact (Finset.mem_erase.mp hq).1 hqp.symm
  refine ⟨hood, p, n.factorization p / 4, r, hpPrime, hpModFour, hr1, hCoprime, ?_⟩
  rw [show 4 * (n.factorization p / 4) + 1 = n.factorization p by omega, ← hSplit]

private theorem a324213_perfect {n : ℕ} (hn : Nat.Perfect n) : a324213 n = 2 := by
  have hnpos := hn.2
  unfold a324213
  rw [sigma_perfect hn]
  push_cast
  simp only [sub_self, Int.gcd_zero_right]
  have hset :
      ((Finset.range (2 * n + 1)).filter fun (i : ℕ) => ((n : ℤ) - (i : ℤ)).natAbs = 1) =
        {n - 1, n + 1} := by
    ext i
    have habs : ((n : ℤ) - (i : ℤ)).natAbs = 1 ↔
        (n : ℤ) - (i : ℤ) = 1 ∨ (n : ℤ) - (i : ℤ) = -1 := by
      simpa using (Int.natAbs_eq_natAbs_iff (a := (n : ℤ) - (i : ℤ)) (b := 1))
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, habs]
    omega
  rw [hset, Finset.card_pair (show n - 1 ≠ n + 1 by omega)]

end OMA.S_oeis_a325819

open OMA.S_oeis_a325819 in
theorem OMA.solution : type_of% @OMA.S_oeis_a325819.main := by
  rintro h ⟨n, hOdd, hPerfect⟩
  have hlt := h n (euler_form hOdd hPerfect)
  rw [a324213_perfect hPerfect] at hlt
  exact (lt_irrefl 2) hlt
