import OMAReductions.R_oeis_a394258_R1

/-! The four doubled fibres: for `q` in `{31, 89, 479, 4603}` the fibre of `q` is
`{32, 36}`, `{90, 96}`, `{480, 486}` and `{4608, 4620}` respectively.

Let `q'` be the next prime after `q` (37, 97, 487, 4621).

* Window. If `m > 2` and `prevPrime m = q`, then the set of primes below `m` is nonempty
  (it contains `2`) and bounded, so its supremum `q` belongs to it and `q < m`. Also `q' < m`
  is impossible, since `q'` would be a prime below `m` exceeding the supremum `q`. So every
  member of the fibre lies in `(q, q']`.
* Non-members. In that window every number other than the two listed ones fails to be
  prime-complete: for an odd `m > 1` its least prime factor divides `m` while `2` does not,
  and for each remaining even `m` we exhibit a prime factor `p` of `m` and a prime `r ≤ p`
  with `r ∤ m`.
* Members. Each listed number `a` divides a power of `B!`, where `B` is its largest prime
  factor, so every prime factor of `a` is at most `B` (`Nat.Prime.dvd_factorial`); and every
  prime up to `B` divides `a`. Hence `a` is prime-complete. Since all numbers strictly between
  `q` and `q'` are composite, `q` is the greatest prime below `a`, so `prevPrime a = q`.

Thus each fibre is a two-element set, and `Set.ncard_pair` gives cardinality `2`. -/

open OMA.S_oeis_a394258

namespace A394258Doubles

theorem bdd (m : ℕ) : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun _ hp => hp.2.le⟩

/-- A number above `2` whose previous prime is `q` lies above `q`, and lies at or below any
prime exceeding `q`. -/
theorem window (m q r : ℕ) (hm : 2 < m) (hq : prevPrime m = q) (hr : r.Prime) (hqr : q < r) :
    q < m ∧ m ≤ r := by
  have hq' : sSup {p : ℕ | p.Prime ∧ p < m} = q := hq
  have hne : ({p : ℕ | p.Prime ∧ p < m}).Nonempty := ⟨2, Nat.prime_two, hm⟩
  constructor
  · have h := Nat.sSup_mem hne (bdd m)
    rw [hq'] at h
    exact h.2
  · by_contra h
    push Not at h
    have h' := le_csSup (bdd m) (show r ∈ {p : ℕ | p.Prime ∧ p < m} from ⟨hr, h⟩)
    rw [hq'] at h'
    omega

/-- If `q` is a prime below `m` and nothing strictly between them is prime, then
`prevPrime m = q`. -/
theorem prevPrime_eq (m q : ℕ) (hq : q.Prime) (hqm : q < m)
    (hgap : ∀ p, q < p → p < m → ¬ p.Prime) : prevPrime m = q := by
  show sSup {p : ℕ | p.Prime ∧ p < m} = q
  apply IsGreatest.csSup_eq
  refine ⟨⟨hq, hqm⟩, fun p hp => ?_⟩
  by_contra h
  push Not at h
  exact hgap p h hp.2 hp.1

/-- A criterion for prime-completeness: every prime factor of `a` is at most `B` (forced by
`a ∣ (B!)^k`), and every prime up to `B` divides `a`. -/
theorem primeComplete_of (a B k : ℕ) (ha : 1 < a) (hdvd : a ∣ (Nat.factorial B) ^ k)
    (hall : ∀ r, r ≤ B → r.Prime → r ∣ a) : PrimeComplete a := by
  refine ⟨ha, fun p r hp hr hrp hpa => hall r ?_ hr⟩
  have h1 : p ∣ (Nat.factorial B) ^ k := dvd_trans hpa hdvd
  have h2 : p ≤ B := (Nat.Prime.dvd_factorial hp).mp (hp.dvd_of_dvd_pow h1)
  omega

/-- A witness against prime-completeness: a prime factor `p` and a prime `r ≤ p` with
`r ∤ m`. -/
theorem not_pc (m p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hrp : r ≤ p) (hpm : p ∣ m)
    (hrm : ¬ r ∣ m) : ¬ PrimeComplete m := fun h => hrm (h.2 p r hp hr hrp hpm)

/-- Odd numbers other than `1` are not prime-complete. -/
theorem odd_not_pc (m : ℕ) (hm : m ≠ 1) (hodd : ¬ 2 ∣ m) : ¬ PrimeComplete m :=
  not_pc m (Nat.minFac m) 2 (Nat.minFac_prime hm) Nat.prime_two (Nat.minFac_prime hm).two_le
    (Nat.minFac_dvd m) hodd

/-- Assembling a fibre from the window analysis and its two members. -/
theorem fiber_eq (q q' a b : ℕ) (hq : q.Prime) (hq' : q'.Prime) (hqq' : q < q')
    (hgap : ∀ p, q < p → p < q' → ¬ p.Prime)
    (hqa : q < a) (haq' : a < q') (hqb : q < b) (hbq' : b < q')
    (ha : PrimeComplete a) (hb : PrimeComplete b)
    (hwin : ∀ m, q < m → m ≤ q' → PrimeComplete m → m = a ∨ m = b) :
    fiber q = {a, b} := by
  have h2q := hq.two_le
  ext m
  simp only [fiber, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm2, hpc, hprev⟩
    obtain ⟨h1, h2⟩ := window m q q' hm2 hprev hq' hqq'
    exact hwin m h1 h2 hpc
  · rintro (h | h)
    · subst h
      exact ⟨by omega, ha, prevPrime_eq _ q hq hqa (fun p h1 h2 => hgap p h1 (by omega))⟩
    · subst h
      exact ⟨by omega, hb, prevPrime_eq _ q hq hqb (fun p h1 h2 => hgap p h1 (by omega))⟩

/-! ### The fibre of 31 -/

theorem gap31 : ∀ p, 31 < p → p < 37 → ¬ p.Prime := by
  intro p h1 h2
  interval_cases p <;> norm_num

theorem pc32 : PrimeComplete 32 :=
  primeComplete_of 32 2 5 (by norm_num) (by norm_num) (by
    intro r hr hrp
    interval_cases r <;> revert hrp <;> norm_num)

theorem pc36 : PrimeComplete 36 :=
  primeComplete_of 36 3 2 (by norm_num) (by norm_num) (by
    intro r hr hrp
    interval_cases r <;> revert hrp <;> norm_num)

theorem win31 (m : ℕ) (h1 : 31 < m) (h2 : m ≤ 37) (hpc : PrimeComplete m) :
    m = 32 ∨ m = 36 := by
  interval_cases m
  · exact Or.inl rfl
  · exact absurd hpc (odd_not_pc 33 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 34 17 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  · exact absurd hpc (odd_not_pc 35 (by norm_num) (by norm_num))
  · exact Or.inr rfl
  · exact absurd hpc (odd_not_pc 37 (by norm_num) (by norm_num))

theorem fiber31 : fiber 31 = {32, 36} :=
  fiber_eq 31 37 32 36 (by norm_num) (by norm_num) (by norm_num) gap31 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) pc32 pc36 win31

/-! ### The fibre of 89 -/

theorem gap89 : ∀ p, 89 < p → p < 97 → ¬ p.Prime := by
  intro p h1 h2
  interval_cases p <;> norm_num

theorem pc90 : PrimeComplete 90 :=
  primeComplete_of 90 5 2 (by norm_num) (by norm_num) (by
    intro r hr hrp
    interval_cases r <;> revert hrp <;> norm_num)

theorem pc96 : PrimeComplete 96 :=
  primeComplete_of 96 3 5 (by norm_num) (by norm_num) (by
    intro r hr hrp
    interval_cases r <;> revert hrp <;> norm_num)

theorem win89 (m : ℕ) (h1 : 89 < m) (h2 : m ≤ 97) (hpc : PrimeComplete m) :
    m = 90 ∨ m = 96 := by
  interval_cases m
  · exact Or.inl rfl
  · exact absurd hpc (odd_not_pc 91 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 92 23 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  · exact absurd hpc (odd_not_pc 93 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 94 47 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  · exact absurd hpc (odd_not_pc 95 (by norm_num) (by norm_num))
  · exact Or.inr rfl
  · exact absurd hpc (odd_not_pc 97 (by norm_num) (by norm_num))

theorem fiber89 : fiber 89 = {90, 96} :=
  fiber_eq 89 97 90 96 (by norm_num) (by norm_num) (by norm_num) gap89 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) pc90 pc96 win89

/-! ### The fibre of 479 -/

theorem gap479 : ∀ p, 479 < p → p < 487 → ¬ p.Prime := by
  intro p h1 h2
  interval_cases p <;> norm_num

theorem pc480 : PrimeComplete 480 :=
  primeComplete_of 480 5 5 (by norm_num) (by norm_num) (by
    intro r hr hrp
    interval_cases r <;> revert hrp <;> norm_num)

theorem pc486 : PrimeComplete 486 :=
  primeComplete_of 486 3 5 (by norm_num) (by norm_num) (by
    intro r hr hrp
    interval_cases r <;> revert hrp <;> norm_num)

theorem win479 (m : ℕ) (h1 : 479 < m) (h2 : m ≤ 487) (hpc : PrimeComplete m) :
    m = 480 ∨ m = 486 := by
  interval_cases m
  · exact Or.inl rfl
  · exact absurd hpc (odd_not_pc 481 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 482 241 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  · exact absurd hpc (odd_not_pc 483 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 484 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  · exact absurd hpc (odd_not_pc 485 (by norm_num) (by norm_num))
  · exact Or.inr rfl
  · exact absurd hpc (odd_not_pc 487 (by norm_num) (by norm_num))

theorem fiber479 : fiber 479 = {480, 486} :=
  fiber_eq 479 487 480 486 (by norm_num) (by norm_num) (by norm_num) gap479 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) pc480 pc486 win479

/-! ### The fibre of 4603 -/

theorem gap4603 : ∀ p, 4603 < p → p < 4621 → ¬ p.Prime := by
  intro p h1 h2
  interval_cases p <;> norm_num

theorem pc4608 : PrimeComplete 4608 :=
  primeComplete_of 4608 3 9 (by norm_num) (by norm_num) (by
    intro r hr hrp
    interval_cases r <;> revert hrp <;> norm_num)

theorem pc4620 : PrimeComplete 4620 :=
  primeComplete_of 4620 11 1 (by norm_num) (by norm_num) (by
    intro r hr hrp
    interval_cases r <;> revert hrp <;> norm_num)

/-- The lower half of the window above 4603. -/
theorem win4603a (m : ℕ) (h1 : 4603 < m) (h2 : m ≤ 4612) (hpc : PrimeComplete m) :
    m = 4608 := by
  interval_cases m
  · exact absurd hpc (not_pc 4604 1151 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
  · exact absurd hpc (odd_not_pc 4605 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 4606 7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  · exact absurd hpc (odd_not_pc 4607 (by norm_num) (by norm_num))
  · rfl
  · exact absurd hpc (odd_not_pc 4609 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 4610 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  · exact absurd hpc (odd_not_pc 4611 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 4612 1153 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

/-- The upper half of the window above 4603. -/
theorem win4603b (m : ℕ) (h1 : 4612 < m) (h2 : m ≤ 4621) (hpc : PrimeComplete m) :
    m = 4620 := by
  interval_cases m
  · exact absurd hpc (odd_not_pc 4613 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 4614 769 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
  · exact absurd hpc (odd_not_pc 4615 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 4616 577 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
  · exact absurd hpc (odd_not_pc 4617 (by norm_num) (by norm_num))
  · exact absurd hpc (not_pc 4618 2309 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
  · exact absurd hpc (odd_not_pc 4619 (by norm_num) (by norm_num))
  · rfl
  · exact absurd hpc (odd_not_pc 4621 (by norm_num) (by norm_num))

theorem win4603 (m : ℕ) (h1 : 4603 < m) (h2 : m ≤ 4621) (hpc : PrimeComplete m) :
    m = 4608 ∨ m = 4620 := by
  rcases Nat.lt_or_ge 4612 m with h | h
  · exact Or.inr (win4603b m h h2 hpc)
  · exact Or.inl (win4603a m h1 h hpc)

theorem fiber4603 : fiber 4603 = {4608, 4620} :=
  fiber_eq 4603 4621 4608 4620 (by norm_num) (by norm_num) (by norm_num) gap4603 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) pc4608 pc4620 win4603

end A394258Doubles

theorem OMA.solution : OMA.R_oeis_a394258_R1.H2 := by
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl
  · rw [A394258Doubles.fiber31]
    exact Set.ncard_pair (by norm_num)
  · rw [A394258Doubles.fiber89]
    exact Set.ncard_pair (by norm_num)
  · rw [A394258Doubles.fiber479]
    exact Set.ncard_pair (by norm_num)
  · rw [A394258Doubles.fiber4603]
    exact Set.ncard_pair (by norm_num)
