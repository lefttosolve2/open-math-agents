import OMAStatements.S_oeis_a276307

-- Credit: @para1lel

/-! The coprime divisor-count calculation is from @jwiedeman's Desk note #1045633.
We classify the factorization of the shifted value and prove that the seventh-power case
contributes just one term. -/

namespace OMA.R_oeis_a276307_R1

open ArithmeticFunction OMA.S_oeis_a276307

private theorem tau_pow {p e : ℕ} (hp : p.Prime) : (p ^ e).divisors.card = e + 1 := by
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]

private theorem tau_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa using tau_pow (e := 1) hp

private theorem tau_one {n : ℕ} (hn : 0 < n) (h : n.divisors.card = 1) : n = 1 := by
  by_contra hne
  have hc : 1 < n.divisors.card := Finset.one_lt_card.2
    ⟨n, Nat.mem_divisors.2 ⟨dvd_refl _, hn.ne'⟩,
      1, Nat.mem_divisors.2 ⟨one_dvd _, hn.ne'⟩, hne⟩
  omega

private theorem strip_prime {n : ℕ} (hn : 0 < n) (hn1 : n ≠ 1) :
    ∃ q e m : ℕ, q.Prime ∧ 0 < e ∧ 0 < m ∧ ¬ q ∣ m ∧ n = q ^ e * m ∧
      n.divisors.card = (e + 1) * m.divisors.card := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn1
  obtain ⟨e, m, hqm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' q hq.ne_one
  have he : 0 < e := by
    by_contra! he
    have : e = 0 := by omega
    subst e
    simp at h
    exact hqm (h ▸ hqd)
  have hm : 0 < m := by
    by_contra! hm
    have : m = 0 := by omega
    simp [this] at h
    omega
  have hc := (hq.coprime_iff_not_dvd.2 hqm).pow_left e
  refine ⟨q, e, m, hq, he, hm, hqm, h, ?_⟩
  rw [h, hc.card_divisors_mul, tau_pow hq]

private theorem strip_two_power {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hcard : n.divisors.card = 2 ^ t) :
    ∃ q e m j : ℕ, q.Prime ∧ 0 < m ∧ ¬ q ∣ m ∧ 1 ≤ j ∧ j ≤ t ∧
      e + 1 = 2 ^ j ∧ n = q ^ e * m ∧ m.divisors.card = 2 ^ (t - j) := by
  have hh : n ≠ 1 := by
    rintro rfl
    have hp : 2 ≤ 2 ^ t := by
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    simp [Nat.divisors_one] at hcard
    omega
  obtain ⟨q, e, m, hq, he, hm, hqm, h, hc⟩ := strip_prime hn hh
  have hd : e + 1 ∣ 2 ^ t := ⟨_, hcard.symm.trans hc⟩
  obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have hj0 : 1 ≤ j := by
    by_contra! h0
    have : j = 0 := by omega
    rw [this, pow_zero] at heq
    omega
  refine ⟨q, e, m, j, hq, hm, hqm, hj0, hj, heq, h, ?_⟩
  have hmul : 2 ^ j * m.divisors.card = 2 ^ j * 2 ^ (t - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj, ← hcard, hc, heq]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) hmul

private theorem prime_of_tau_two {n : ℕ} (hn : 0 < n) (hc : n.divisors.card = 2) : n.Prime := by
  obtain ⟨q, e, m, j, hq, hm, _, hj, hj', he, h, hmc⟩ := strip_two_power hn (t := 1) (by decide) hc
  have hj1 : j = 1 := by omega
  subst j
  have he1 : e = 1 := by omega
  have hm1 := tau_one hm hmc
  simpa [h, he1, hm1] using hq

private theorem tau_four {n : ℕ} (hn : 0 < n) (hc : n.divisors.card = 4) :
    (∃ q : ℕ, q.Prime ∧ n = q ^ 3) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q * r := by
  obtain ⟨q, e, m, j, hq, hm, hqm, hj, hj', he, h, hmc⟩ := strip_two_power hn (t := 2) (by decide) hc
  interval_cases j
  · right
    have he1 : e = 1 := by omega
    have hmp := prime_of_tau_two hm hmc
    refine ⟨q, m, hq, hmp, ?_, by simpa [he1] using h⟩
    exact fun heq => hqm (heq ▸ dvd_refl q)
  · left
    have he3 : e = 3 := by omega
    have hm1 := tau_one hm hmc
    exact ⟨q, hq, by simpa [he3, hm1] using h⟩

private theorem tau_eight {n : ℕ} (hn : 0 < n) (hc : n.divisors.card = 8) :
    (∃ q : ℕ, q.Prime ∧ n = q ^ 7) ∨
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q ^ 3 * r) ∨
    ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ n = q * r * s := by
  obtain ⟨q, e, m, j, hq, hm, hqm, hj, hj', he, h, hmc⟩ := strip_two_power hn (t := 3) (by decide) hc
  interval_cases j
  · have he1 : e = 1 := by omega
    rcases tau_four hm hmc with ⟨r, hr, hmr⟩ | ⟨r, s, hr, hs, hrs, hmrs⟩
    · right; left
      have hrq : r ≠ q := by
        intro heq
        subst r
        exact hqm (hmr ▸ ⟨q ^ 2, by rw [pow_succ']⟩)
      exact ⟨r, q, hr, hq, hrq, by simpa [he1, hmr, mul_comm] using h⟩
    · right; right
      have hqr : q ≠ r := by
        intro heq
        subst r
        exact hqm (hmrs ▸ dvd_mul_right q s)
      have hqs : q ≠ s := by
        intro heq
        subst s
        exact hqm (hmrs ▸ dvd_mul_left q r)
      exact ⟨q, r, s, hq, hr, hs, hqr, hqs, hrs, by simpa [he1, hmrs, mul_assoc] using h⟩
  · right; left
    have he3 : e = 3 := by omega
    have hmp := prime_of_tau_two hm hmc
    refine ⟨q, m, hq, hmp, ?_, by simpa [he3] using h⟩
    exact fun heq => hqm (heq ▸ dvd_refl q)
  · left
    have he7 : e = 7 := by omega
    have hm1 := tau_one hm hmc
    exact ⟨q, hq, by simpa [he7, hm1] using h⟩

private theorem seventh_exception {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : 2 * p + 1 = q ^ 7) : p = 1093 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    norm_num at he
    omega
  obtain ⟨a, ha⟩ := Nat.odd_iff.2 (hq.eq_two_or_odd.resolve_left hq2)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let b := q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1
  have hb : 1 < b := by dsimp [b]; omega
  have hqb : q * b + 1 = q ^ 7 + b := by
    dsimp [b]
    ring
  have hprod : q * b = 2 * (a * b) + b := by rw [ha]; ring
  have hfac : p = a * b := by omega
  have had : a ∣ p := ⟨b, hfac⟩
  rcases (Nat.dvd_prime hp).1 had with ha1 | hap
  · have hq' : q = 3 := by omega
    rw [hq'] at he
    norm_num at he
    omega
  · have ha0 : 0 < a := by omega
    have hlt : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb ha0
    omega

private theorem shifted_count (p : ℕ) (hp : p.Prime) :
    (p * (2 * p + 1)).divisors.card = 2 * (2 * p + 1).divisors.card := by
  have hc := (Nat.coprime_add_mul_right_right p 1 2).2 (Nat.coprime_one_right p)
  rw [add_comm] at hc
  rw [hc.card_divisors_mul, tau_prime hp]

private theorem tau_cube_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    (q ^ 3 * r).divisors.card = 8 := by
  rw [((Nat.coprime_primes hq hr).2 hqr).pow_left 3 |>.card_divisors_mul, tau_pow hq, tau_prime hr]

private theorem tau_three_primes {q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) : (q * r * s).divisors.card = 8 := by
  have hc := ((Nat.coprime_primes hq hs).2 hqs).mul_left ((Nat.coprime_primes hr hs).2 hrs)
  rw [hc.card_divisors_mul, ((Nat.coprime_primes hq hr).2 hqr).card_divisors_mul,
    tau_prime hq, tau_prime hr, tau_prime hs]

/-- The shifted value is a product of three distinct primes. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ ∃ q r s : ℕ,
  q.Prime ∧ r.Prime ∧ s.Prime ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ 2 * p + 1 = q * r * s}.Infinite

/-- The shifted value is a prime cube times a different prime. -/
def H2 : Prop := {p : ℕ | p.Prime ∧ ∃ q r : ℕ,
  q.Prime ∧ r.Prime ∧ q ≠ r ∧ 2 * p + 1 = q ^ 3 * r}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276307.main := by
  intro h _
  apply h.mono
  rintro p ⟨hp, q, r, s, hq, hr, hs, hqr, hqs, hrs, he⟩
  refine ⟨hp, ?_⟩
  rw [shifted_count p hp, he, tau_three_primes hq hr hs hqr hqs hrs]

/-- The exact classification, including the unique seventh-power term. -/
theorem mem_iff (p : ℕ) : p ∈ S ↔ p = 1093 ∨
    (p.Prime ∧ ∃ q r s : ℕ,
      q.Prime ∧ r.Prime ∧ s.Prime ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ 2 * p + 1 = q * r * s) ∨
    (p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 2 * p + 1 = q ^ 3 * r) := by
  constructor
  · rintro ⟨hp, hc⟩
    rw [shifted_count p hp] at hc
    have h : (2 * p + 1).divisors.card = 8 := by omega
    rcases tau_eight (by omega) h with ⟨q, hq, he⟩ | h | h
    · exact Or.inl (seventh_exception hp hq he)
    · exact Or.inr (Or.inr ⟨hp, h⟩)
    · exact Or.inr (Or.inl ⟨hp, h⟩)
  · rintro (rfl | ⟨hp, q, r, s, hq, hr, hs, hqr, hqs, hrs, he⟩ | ⟨hp, q, r, hq, hr, hqr, he⟩)
    · have hp : Nat.Prime 1093 := by norm_num
      refine ⟨hp, ?_⟩
      rw [shifted_count 1093 hp]
      rw [show 2 * (1093 : ℕ) + 1 = 3 ^ 7 by norm_num]
      rw [tau_pow Nat.prime_three]
    · refine ⟨hp, ?_⟩
      rw [shifted_count p hp, he, tau_three_primes hq hr hs hqr hqs hrs]
    · refine ⟨hp, ?_⟩
      rw [shifted_count p hp, he, tau_cube_prime hq hr hqr]

/-- The original infinitude assertion is equivalent to infinitude of either family. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a276307.main) ↔ H1 ∨ H2 := by
  constructor
  · intro h
    apply Set.infinite_union.1
    apply (h.sdiff (Set.finite_singleton 1093)).mono
    rintro p ⟨hp, hp'⟩
    rcases (mem_iff p).1 hp with rfl | h | h
    · exact (hp' (Set.mem_singleton _)).elim
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact h.mono fun p hp => (mem_iff p).2 (Or.inr (Or.inl hp))
    · exact h.mono fun p hp => (mem_iff p).2 (Or.inr (Or.inr hp))

end OMA.R_oeis_a276307_R1
