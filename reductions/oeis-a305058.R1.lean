import OMAStatements.S_oeis_a305058

-- Reduction oeis-a305058.R1 of A305058: Totients t such that the number of divisors of t equals the number of solutions of phi(x) = t.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a305058_R1

open OMA.S_oeis_a305058 (IsTerm)

private def fiber (t : ℕ) : Set ℕ := {m | 0 < m ∧ m.totient = t}

private def oddFiber (t : ℕ) : Set ℕ := {m | 0 < m ∧ m.totient = t ∧ Odd m}

private def evenFiber (t : ℕ) : Set ℕ := {m | 0 < m ∧ m.totient = t ∧ Even m}

private theorem fiber_finite (t : ℕ) : (fiber t).Finite := by
  let S := (Finset.range (t + 2)).filter Nat.Prime
  apply (Set.finite_Iic (t * ∏ p ∈ S, p)).subset
  intro m hm
  rcases hm with ⟨hm, ht⟩
  have hsub : m.primeFactors ⊆ S := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime hprime, ht] at hd
    have hle := Nat.le_of_dvd (ht ▸ Nat.totient_pos.mpr hm) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  have hprod := Finset.prod_le_prod_of_subset_of_one_le' hsub
    (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have hp' : 0 < ∏ p ∈ m.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  change m ≤ t * ∏ p ∈ S, p
  calc
    m = m * 1 := (mul_one m).symm
    _ ≤ m * ∏ p ∈ m.primeFactors, (p - 1) := Nat.mul_le_mul_left m hp'
    _ = t * ∏ p ∈ m.primeFactors, p := by rw [← Nat.totient_mul_prod_primeFactors, ht]
    _ ≤ t * ∏ p ∈ S, p := Nat.mul_le_mul_left t hprod

private theorem odd_finite (t : ℕ) : (oddFiber t).Finite :=
  (fiber_finite t).subset fun _ h => ⟨h.1, h.2.1⟩

private theorem even_finite (t : ℕ) : (evenFiber t).Finite :=
  (fiber_finite t).subset fun _ h => ⟨h.1, h.2.1⟩

private theorem fiber_count (t : ℕ) :
    (fiber t).ncard = (oddFiber t).ncard + (evenFiber t).ncard := by
  have heq : fiber t = oddFiber t ∪ evenFiber t := by
    ext m
    constructor
    · rintro ⟨hm, ht⟩
      rcases Nat.even_or_odd m with h | h
      · exact Or.inr ⟨hm, ht, h⟩
      · exact Or.inl ⟨hm, ht, h⟩
    · rintro (⟨hm, ht, _⟩ | ⟨hm, ht, _⟩) <;> exact ⟨hm, ht⟩
  rw [heq, Set.ncard_union_eq _ (odd_finite t) (even_finite t)]
  exact Set.disjoint_left.mpr fun _ ho he => (Nat.not_even_iff_odd.mpr ho.2.2) he.2.2

private theorem totient_double_odd {m : ℕ} (hm : Odd m) : (2 * m).totient = m.totient := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]

private theorem totient_double_even {m : ℕ} (hm : Even m) : (2 * m).totient = 2 * m.totient :=
  Nat.totient_mul_of_prime_of_dvd Nat.prime_two hm.two_dvd

private theorem even_double (t : ℕ) :
    evenFiber (2 * t) = (fun m : ℕ => 2 * m) '' (oddFiber (2 * t) ∪ evenFiber t) := by
  ext n
  constructor
  · rintro ⟨hn, ht, k, hk⟩
    have hnk : n = 2 * k := by omega
    rw [hnk] at ht
    refine ⟨k, ?_, hnk.symm⟩
    rcases Nat.even_or_odd k with he | ho
    · rw [totient_double_even he] at ht
      exact Or.inr ⟨by omega, by omega, he⟩
    · rw [totient_double_odd ho] at ht
      exact Or.inl ⟨by omega, ht, ho⟩
  · rintro ⟨k, (⟨hk, ht, ho⟩ | ⟨hk, ht, he⟩), rfl⟩
    · change 0 < 2 * k ∧ (2 * k).totient = 2 * t ∧ Even (2 * k)
      exact ⟨by omega, (totient_double_odd ho).trans ht, ⟨k, by omega⟩⟩
    · change 0 < 2 * k ∧ (2 * k).totient = 2 * t ∧ Even (2 * k)
      exact ⟨by omega, (totient_double_even he).trans (congrArg (2 * ·) ht), ⟨k, by omega⟩⟩

/-- Doubling the output removes the old odd fiber from the count and contributes twice
the new odd fiber. Even inputs carry over by doubling. -/
theorem totient_count_double (t : ℕ) :
    (Set.ncard {m : ℕ | 0 < m ∧ m.totient = 2 * t}) +
        (Set.ncard {m : ℕ | 0 < m ∧ m.totient = t ∧ Odd m}) =
      (Set.ncard {m : ℕ | 0 < m ∧ m.totient = t}) +
        2 * (Set.ncard {m : ℕ | 0 < m ∧ m.totient = 2 * t ∧ Odd m}) := by
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := by
    intro x y h
    change 2 * x = 2 * y at h
    omega
  have hd : Disjoint (oddFiber (2 * t)) (evenFiber t) :=
    Set.disjoint_left.mpr fun _ ho he => (Nat.not_even_iff_odd.mpr ho.2.2) he.2.2
  have he := calc
    (evenFiber (2 * t)).ncard = (oddFiber (2 * t) ∪ evenFiber t).ncard := by
      rw [even_double, Set.ncard_image_of_injective _ hinj]
    _ = (oddFiber (2 * t)).ncard + (evenFiber t).ncard :=
      Set.ncard_union_eq hd (odd_finite _) (even_finite _)
  change (fiber (2 * t)).ncard + (oddFiber t).ncard =
    (fiber t).ncard + 2 * (oddFiber (2 * t)).ncard
  rw [fiber_count (2 * t), fiber_count t, he]
  omega

private theorem divisors_double (t : ℕ) (ht : 0 < t) :
    (2 * t).divisors.card = t.divisors.card + (t / 2 ^ t.factorization 2).divisors.card := by
  let d := t / 2 ^ t.factorization 2
  let e := t.factorization 2
  have hdecomp : 2 ^ e * d = t := Nat.ordProj_mul_ordCompl_eq_self t 2
  have hcop : Nat.Coprime 2 d := Nat.coprime_ordCompl Nat.prime_two ht.ne'
  have hcount (k : ℕ) : ((2 ^ k : ℕ) * d).divisors.card = (k + 1) * d.divisors.card := by
    rw [(hcop.pow_left k).card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two]
    simp
  conv_lhs => rw [← hdecomp, ← mul_assoc, ← pow_succ']
  conv_rhs =>
    arg 1
    rw [← hdecomp]
  change ((2 ^ (e + 1) : ℕ) * d).divisors.card = (2 ^ e * d).divisors.card + d.divisors.card
  rw [hcount, hcount, Nat.add_mul]
  omega

/-- A term doubles to another term precisely when the change in the number of odd
preimages matches the divisor-count contribution of the odd part. -/
theorem double_iff {t : ℕ} (ht : IsTerm t) : IsTerm (2 * t) ↔
    2 * (Set.ncard {m : ℕ | 0 < m ∧ m.totient = 2 * t ∧ Odd m}) =
      (Set.ncard {m : ℕ | 0 < m ∧ m.totient = t ∧ Odd m}) +
        (t / 2 ^ t.factorization 2).divisors.card := by
  obtain ⟨hpos, hcount⟩ := ht
  have hf := totient_count_double t
  have hd := divisors_double t hpos
  change (0 < 2 * t ∧ (2 * t).divisors.card = (fiber (2 * t)).ncard) ↔
    2 * (oddFiber (2 * t)).ncard = (oddFiber t).ncard + (t / 2 ^ t.factorization 2).divisors.card
  change t.divisors.card = (fiber t).ncard at hcount
  change (fiber (2 * t)).ncard + (oddFiber t).ncard =
    (fiber t).ncard + 2 * (oddFiber (2 * t)).ncard at hf
  omega

/-- Find a later multiple for those terms where doubling produces too few inverse images. -/
def H1 : Prop := ∀ t : ℕ, IsTerm t →
  2 * (Set.ncard {m : ℕ | 0 < m ∧ m.totient = 2 * t ∧ Odd m}) <
    (Set.ncard {m : ℕ | 0 < m ∧ m.totient = t ∧ Odd m}) +
      (t / 2 ^ t.factorization 2).divisors.card →
  ∃ k : ℕ, 3 ≤ k ∧ IsTerm (k * t)

/-- Find a later multiple for those terms where doubling produces too many inverse images. -/
def H2 : Prop := ∀ t : ℕ, IsTerm t →
  (Set.ncard {m : ℕ | 0 < m ∧ m.totient = t ∧ Odd m}) +
      (t / 2 ^ t.factorization 2).divisors.card <
    2 * (Set.ncard {m : ℕ | 0 < m ∧ m.totient = 2 * t ∧ Odd m}) →
  ∃ k : ℕ, 3 ≤ k ∧ IsTerm (k * t)

/-- The conjecture is equivalent to finding later multiples in the two strict cases.
The balanced case has the explicit witness `2 * t`. -/
theorem divisibility_iff :
    (∀ t : ℕ, IsTerm t → ∃ u : ℕ, t < u ∧ t ∣ u ∧ IsTerm u) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have get_multiple (t : ℕ) (ht : IsTerm t) (hno : ¬ IsTerm (2 * t)) :
        ∃ k : ℕ, 3 ≤ k ∧ IsTerm (k * t) := by
      obtain ⟨u, htu, ⟨k, rfl⟩, hterm⟩ := h t ht
      rw [mul_comm t k] at hterm
      refine ⟨k, ?_, hterm⟩
      by_contra! hk
      interval_cases k
      · simp at htu
      · simp at htu
      · exact hno hterm
    exact ⟨fun t ht hlt => get_multiple t ht (fun h2 => (ne_of_lt hlt) ((double_iff ht).1 h2)),
      fun t ht hgt => get_multiple t ht (fun h2 => (ne_of_gt hgt) ((double_iff ht).1 h2))⟩
  · rintro ⟨hl, hg⟩ t ht
    have hpos : 0 < t := ht.1
    rcases lt_trichotomy (2 * (oddFiber (2 * t)).ncard)
        ((oddFiber t).ncard + (t / 2 ^ t.factorization 2).divisors.card) with hlt | heq | hgt
    · obtain ⟨k, hk, hterm⟩ := hl t ht hlt
      exact ⟨k * t, by nlinarith, Nat.dvd_mul_left _ _, hterm⟩
    · exact ⟨2 * t, by omega, Nat.dvd_mul_left _ _, (double_iff ht).2 heq⟩
    · obtain ⟨k, hk, hterm⟩ := hg t ht hgt
      exact ⟨k * t, by nlinarith, Nat.dvd_mul_left _ _, hterm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305058.main := by
  intro h1 h2
  exact divisibility_iff.mpr ⟨h1, h2⟩

end OMA.R_oeis_a305058_R1
