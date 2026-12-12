import OMAStatements.S_oeis_a261653

/-!
# Parity and the shifted Goldbach condition in A261653

Write the displacement as `p - 1 + e` with `e = 0` or `e = 2`. At an odd
midpoint an odd prime witness must give two primes. At an even midpoint an
odd prime witness must give two practical numbers. The remaining witness is
`p = 2`. A small-divisor obstruction eliminates it, for one of the two shifts,
at every odd midpoint at least seven. Consequently the original conjecture
implies binary Goldbach for every integer congruent to two modulo four above two.
-/

namespace OMA.R_oeis_a261653_R2

open OMA.S_oeis_a261653

/-- At odd midpoints the practical option uses the single small prime 2. -/
def H1 : Prop := ∀ n e : ℕ, (e = 0 ∨ e = 2) → 2 + 2*e < n → n % 2 = 1 →
  (Practical (n-(1+e)) ∧ Practical (n+(1+e))) ∨
  ∃ p : ℕ, p.Prime ∧ p < n ∧ p % 2 = 1 ∧ (n-(p-1+e)).Prime ∧ (n+(p-1+e)).Prime

/-- At even midpoints the prime-pair option uses the single small prime 2. -/
def H2 : Prop := ∀ n e : ℕ, (e = 0 ∨ e = 2) → 2 + 2*e < n → n % 2 = 0 →
  ((n-(1+e)).Prime ∧ (n+(1+e)).Prime) ∨
  ∃ p : ℕ, p.Prime ∧ p < n ∧ p % 2 = 1 ∧ Practical (n-(p-1+e)) ∧ Practical (n+(p-1+e))

private theorem p_finite (n : ℕ) : {p | P n p}.Finite :=
  (Set.finite_lt_nat n).subset (fun _ hp => hp.2.1)

private theorem self_le_divisor_sum {m : ℕ} (hm : 0 < m) : m ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩)

private theorem member_le_total {s : Finset ℕ} {d : ℕ} (hd : d ∈ s) : d ≤ ∑ i ∈ s, i :=
  Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd

/-- Below an odd integer's smallest nonunit divisor, one cannot represent two. -/
theorem not_practical_odd {m : ℕ} (hm : 2 ≤ m) (hodd : m % 2 = 1) : ¬ Practical m := by
  intro h
  obtain ⟨s, hs, hsum⟩ := h.2 2 (hm.trans (self_le_divisor_sum h.1))
  have incl : s ⊆ {1} := by
    intro d hd
    have pos := Nat.pos_of_mem_divisors (hs hd)
    have le := member_le_total hd
    have ne : d ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors (hs hd))
      omega
    simp only [Finset.mem_singleton]
    omega
  have bound : ∑ d ∈ s, d ≤ ∑ d ∈ ({1} : Finset ℕ), d := Finset.sum_le_sum_of_subset incl
  simp at bound
  omega

/-- Without three or four as a divisor, the divisors at most four sum to at most three. -/
theorem not_practical_four {m : ℕ} (hm : 4 ≤ m) (h3 : m % 3 ≠ 0) (h4 : m % 4 ≠ 0) :
    ¬ Practical m := by
  intro h
  obtain ⟨s, hs, hsum⟩ := h.2 4 (hm.trans (self_le_divisor_sum h.1))
  have incl : s ⊆ {1, 2} := by
    intro d hd
    have pos := Nat.pos_of_mem_divisors (hs hd)
    have le := member_le_total hd
    have dz := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors (hs hd))
    have hne3 : d ≠ 3 := by rintro rfl; omega
    have hne4 : d ≠ 4 := by rintro rfl; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have bound : ∑ d ∈ s, d ≤ ∑ d ∈ ({1, 2} : Finset ℕ), d := Finset.sum_le_sum_of_subset incl
  norm_num at bound
  omega

private theorem original_witness (h : type_of% @OMA.S_oeis_a261653.main)
    (n e : ℕ) (he : e = 0 ∨ e = 2) (hn : 2+2*e < n) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (((n-(p-1+e)).Prime ∧ (n+(p-1+e)).Prime) ∨
      (Practical (n-(p-1+e)) ∧ Practical (n+(p-1+e)))) := by
  rcases he with rfl | rfl
  · simpa using h.2 n (by omega)
  · obtain ⟨p, hp, hlt, hh⟩ := (Set.ncard_pos (p_finite n)).mp (h.1 n (by omega))
    have htwo := hp.two_le
    exact ⟨p, hp, hlt, by rwa [show n-(p-1+2) = n-p-1 by omega, show n+(p-1+2) = n+p+1 by omega]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261653.main := by
  intro odds evens
  have witness (n e : ℕ) (he : e = 0 ∨ e = 2) (hn : 2+2*e < n) :
      ∃ p : ℕ, p.Prime ∧ p < n ∧ (((n-(p-1+e)).Prime ∧ (n+(p-1+e)).Prime) ∨
        (Practical (n-(p-1+e)) ∧ Practical (n+(p-1+e)))) := by
    by_cases odd : n % 2 = 1
    · rcases odds n e he hn odd with small | ⟨p, hprime, hlt, _, pair⟩
      · exact ⟨2, Nat.prime_two, by omega, Or.inr small⟩
      · exact ⟨p, hprime, hlt, Or.inl pair⟩
    · rcases evens n e he hn (by omega) with small | ⟨p, hprime, hlt, _, pair⟩
      · exact ⟨2, Nat.prime_two, by omega, Or.inl small⟩
      · exact ⟨p, hprime, hlt, Or.inr pair⟩
  constructor
  · intro n hn
    obtain ⟨p, hp, hlt, pair⟩ := witness n 2 (Or.inr rfl) (by omega)
    apply (Set.ncard_pos (p_finite n)).mpr
    have htwo := hp.two_le
    exact ⟨p, hp, hlt, by rwa [show n-p-1 = n-(p-1+2) by omega, show n+p+1 = n+(p-1+2) by omega]⟩
  · intro n hn
    simpa using witness n 0 (Or.inl rfl) (by omega)

private theorem large_prime_odd {m : ℕ} (hm : 2 < m) (prime : m.Prime) : m % 2 = 1 := by
  obtain ⟨u, hu⟩ := prime.odd_of_ne_two (by omega)
  omega

/-- The specialized witness requirements are also necessary. -/
theorem conditions_necessary (h : type_of% @OMA.S_oeis_a261653.main) : H1 ∧ H2 := by
  constructor
  · intro n e he hn odd
    obtain ⟨p, hp, hlt, pair⟩ := original_witness h n e he hn
    by_cases two : p = 2
    · subst p
      rcases pair with primes | practical
      · have := large_prime_odd (by omega) primes.2
        rcases he with hz|hz <;> omega
      · exact Or.inl practical
    · have po := large_prime_odd (by have := hp.two_le; omega) hp
      rcases pair with primes | practical
      · exact Or.inr ⟨p, hp, hlt, po, primes⟩
      · exact False.elim (not_practical_odd (by omega) (by rcases he with hz|hz <;> omega) practical.2)
  · intro n e he hn even
    obtain ⟨p, hp, hlt, pair⟩ := original_witness h n e he hn
    by_cases two : p = 2
    · subst p
      rcases pair with primes | practical
      · exact Or.inl primes
      · exact False.elim (not_practical_odd (by omega) (by rcases he with hz|hz <;> omega) practical.2)
    · have po := large_prime_odd (by have := hp.two_le; omega) hp
      rcases pair with primes | practical
      · have := large_prime_odd (by omega) primes.2
        rcases he with hz|hz <;> omega
      · exact Or.inr ⟨p, hp, hlt, po, practical⟩

/-- On one of the two shifts, the small prime cannot give a practical pair. -/
private theorem exclude_two (n e : ℕ) (h7 : 7 ≤ n) (odd : n % 2 = 1)
    (pick : (e = 0 ∧ n % 3 = 0) ∨ (e = 2 ∧ n % 3 ≠ 0)) :
    ¬ (Practical (n-(1+e)) ∧ Practical (n+(1+e))) := by
  intro h
  rcases pick with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> by_cases one : n % 4 = 1
  · exact not_practical_four (by omega) (by omega) (by omega) h.2
  · exact not_practical_four (by omega) (by omega) (by omega) h.1
  · exact not_practical_four (by omega) (by omega) (by omega) h.1
  · exact not_practical_four (by omega) (by omega) (by omega) h.2

/-- The conjunction implies binary Goldbach for all odd midpoints at least three. -/
theorem goldbach_at_odd_midpoints (h : type_of% @OMA.S_oeis_a261653.main)
    (n : ℕ) (h3 : 3 ≤ n) (odd : n % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q+r = 2*n := by
  by_cases small : n < 7
  · obtain rfl | rfl : n = 3 ∨ n = 5 := by omega
    · exact ⟨3, 3, by decide, by decide, rfl⟩
    · exact ⟨5, 5, by decide, by decide, rfl⟩
  let e : ℕ := if n % 3 = 0 then 0 else 2
  have pick : (e = 0 ∧ n % 3 = 0) ∨ (e = 2 ∧ n % 3 ≠ 0) := by
    by_cases hz : n % 3 = 0 <;> simp [e, hz]
  have he : e = 0 ∨ e = 2 := pick.imp And.left And.left
  obtain ⟨p, hp, hlt, pair⟩ := original_witness h n e he (by rcases he with hz|hz <;> omega)
  have htwo := hp.two_le
  rcases pair with pair | practical
  · exact ⟨_, _, pair.1, pair.2, by rcases he with hz|hz <;> omega⟩
  · by_cases p2 : p = 2
    · subst p
      exact False.elim (exclude_two n e (by omega) odd pick practical)
    · obtain ⟨u, hu⟩ := hp.odd_of_ne_two p2
      apply False.elim
      apply not_practical_odd (m := n+(p-1+e)) (by omega) _ practical.2
      rcases he with hz|hz <;> omega

end OMA.R_oeis_a261653_R2
