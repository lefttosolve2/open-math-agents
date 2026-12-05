import OMAStatements.S_mo_141003

theorem OMA.solution : type_of% @OMA.S_mo_141003.main := by
  intro d hd
  let f : ArithmeticFunction ℚ := ⟨fun r => ((r : ℚ) ^ 2)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {m n} _ => ?_⟩
    simp [f, mul_pow, mul_comm]
  set R := ∏ p ∈ d.primeFactors, p with hR
  have hRsq : Squarefree R := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (Nat.prime_of_mem_primeFactors hp).prime.squarefree
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  have hRpf : R.primeFactors = d.primeFactors := Nat.primeFactors_prod_primeFactors d
  have key := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree f hf hRsq
  have hd0 : d ≠ 0 := hd.ne'
  have hR0 : R ≠ 0 := hRsq.ne_zero
  have hdvd : ∀ r : ℕ, Squarefree r → (r ∣ d ↔ r ∣ R) := by
    intro r hr
    rw [← Nat.prod_primeFactors_of_squarefree hr, Nat.prod_primeFactors_dvd_iff hd0,
      Nat.prod_primeFactors_dvd_iff hR0, hRpf]
  have hfilter : d.divisors.filter Squarefree = R.divisors.filter Squarefree := by
    ext r
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨(hdvd r h2).mp h1, hR0⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨(hdvd r h2).mpr h1, hd0⟩, h2⟩
  have hsum : ∀ n : ℕ, ∑ r ∈ n.divisors, (ArithmeticFunction.moebius r : ℚ) / (r : ℚ) ^ 2 =
      ∑ r ∈ n.divisors.filter Squarefree, (ArithmeticFunction.moebius r : ℚ) / (r : ℚ) ^ 2 := by
    intro n
    symm
    apply Finset.sum_filter_of_ne
    intro r _ hr
    rw [← ArithmeticFunction.moebius_ne_zero_iff_squarefree]
    intro h
    apply hr
    simp [h]
  rw [hsum d, hfilter, ← hsum R, ← hRpf]
  have hprod : ∏ p ∈ R.primeFactors, (1 - 1 / (p : ℚ) ^ 2) =
      ∏ p ∈ R.primeFactors, (1 - f p) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [f]
  rw [hprod, key]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [f, div_eq_mul_inv]
