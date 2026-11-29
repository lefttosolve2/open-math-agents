import OMAStatements.S_oeis_a318510

/-!
Stern's diatomic series s(n) is even exactly when 3 divides n (strong induction). The next prime after
2 is 3 and s(3) = 2; the next prime after an odd prime is a prime greater than 3, so s of it is odd.
Hence the 2-adic valuation of the completely multiplicative a(n) is the exponent of 2 in n.
-/

namespace OMA.S_oeis_a318510

theorem stern_step (n : ℕ) : stern (n + 2) =
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1) := by
  rw [stern]

theorem stern_parity (n : ℕ) : stern n % 2 = 0 ↔ n % 3 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [stern]
    | 1 => simp [stern]
    | k + 2 =>
      rw [stern_step]
      have h1 := ih ((k + 2) / 2) (by omega)
      split_ifs with h
      · omega
      · have h2 := ih ((k + 2) / 2 + 1) (by omega)
        obtain ⟨j, hj⟩ : ∃ j, k + 2 = 2 * j + 1 := ⟨(k + 2) / 2, by omega⟩
        have hdiv : (k + 2) / 2 = j := by omega
        rw [hdiv] at h1 h2 ⊢
        rw [hj]
        rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with c | c | c
        · have a1 := h1.2 c
          have a2 : ¬ stern (j + 1) % 2 = 0 := fun x => by have := h2.1 x; omega
          constructor <;> intro hh <;> omega
        · have a1 : ¬ stern j % 2 = 0 := fun x => by have := h1.1 x; omega
          have a2 : ¬ stern (j + 1) % 2 = 0 := fun x => by have := h2.1 x; omega
          constructor <;> intro hh <;> omega
        · have a1 : ¬ stern j % 2 = 0 := fun x => by have := h1.1 x; omega
          have a2 := h2.2 (by omega)
          constructor <;> intro hh <;> omega

theorem stern_two : stern 2 = 1 := by
  have h := stern_step 0
  norm_num at h
  rw [h, stern.eq_2]

theorem stern_three : stern 3 = 2 := by
  have h := stern_step 1
  norm_num at h
  rw [h, stern.eq_2, stern_two]

theorem nextPrime_spec (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

theorem nextPrime_two : nextPrime 2 = 3 := by
  unfold nextPrime
  rw [Nat.find_eq_iff]
  refine ⟨⟨le_rfl, Nat.prime_three⟩, ?_⟩
  intro m hm h
  omega

theorem stern_next_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ¬ 2 ∣ stern (nextPrime p) := by
  obtain ⟨hle, hq⟩ := nextPrime_spec p
  have hp3 : 2 ≤ p := hp.two_le
  have h3 : ¬ 3 ∣ nextPrime p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  have := stern_parity (nextPrime p)
  omega

theorem stern_next_ne_zero (p : ℕ) (hp : p.Prime) : stern (nextPrime p) ≠ 0 := by
  by_cases hp2 : p = 2
  · rw [hp2, nextPrime_two, stern_three]
    norm_num
  · intro h0
    exact stern_next_odd p hp hp2 (by rw [h0]; exact dvd_zero 2)

end OMA.S_oeis_a318510

open OMA.S_oeis_a318510 in
theorem OMA.solution : type_of% @OMA.S_oeis_a318510.main := by
  intro n hn
  have h2 : Nat.Prime 2 := Nat.prime_two
  rw [← Nat.factorization_def _ h2, ← Nat.factorization_def _ h2]
  unfold a
  have hne : ∀ p ∈ n.primeFactors, stern (nextPrime p) ^ n.factorization p ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ (stern_next_ne_zero p (Nat.prime_of_mem_primeFactors hp))
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 2]
  · rw [nextPrime_two, stern_three, Nat.Prime.factorization_self h2, mul_one]
  · intro p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_eq_zero_of_not_dvd (stern_next_odd p hpp hp2), mul_zero]
  · intro h
    have : ¬ 2 ∣ n := fun hd => h (Nat.mem_primeFactors.mpr ⟨h2, hd, by omega⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd this, zero_mul]
