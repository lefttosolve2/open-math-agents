import OMAStatements.S_oeis_a168487

namespace OMA.R_oeis_a168487_R1

open OMA.S_oeis_a168487 (S)

/-- Any composite integer surviving its cube-root sieve has two prime factors.
For an integer congruent to 3 modulo 4 those factors lie in opposite odd classes. -/
private theorem split_survivor {m : ℕ} (hm : 1 < m) (hm4 : m % 4 = 3)
    (hs : ∀ p : ℕ, p.Prime → p ^ 3 ≤ m → ¬ p ∣ m) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 1 ∧ q % 4 = 3 ∧ m = p * q := by
  by_cases hmp : m.Prime
  · exact Or.inl hmp
  right
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd _
  have hm_eq : m = p * q := (Nat.mul_div_cancel' hpd).symm
  have hp_lt : p < m := by
    apply lt_of_le_of_ne (Nat.minFac_le (by omega))
    intro he
    exact hmp (he ▸ hp)
  have hq_gt : 1 < q := by
    by_contra! hn
    have hmq : m ≤ p := by
      rw [hm_eq]
      simpa using Nat.mul_le_mul_left p hn
    omega
  have hqd : q ∣ m := hm_eq ▸ dvd_mul_left q p
  have hq : q.Prime := by
    by_contra hqnp
    let r := q.minFac
    let s := q / r
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ q := Nat.minFac_dvd _
    have hprs : p ≤ r := Nat.minFac_le_of_dvd hr.two_le (hrd.trans hqd)
    have hrs : r ≤ s := Nat.minFac_le_div (by omega) hqnp
    have hq_eq : q = r * s := (Nat.mul_div_cancel' hrd).symm
    apply hs p hp ?_ hpd
    rw [hm_eq, hq_eq, show p ^ 3 = p * (p * p) by ring]
    exact Nat.mul_le_mul_left p (Nat.mul_le_mul hprs (hprs.trans hrs))
  have hodd : ¬ 2 ∣ m := by omega
  have hp2 : p ≠ 2 := fun e => hodd (e ▸ hpd)
  have hq2 : q ≠ 2 := fun e => hodd (e ▸ hqd)
  have hpo := hp.eq_two_or_odd.resolve_left hp2
  have hqo := hq.eq_two_or_odd.resolve_left hq2
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hprod := hm4
  rw [hm_eq, Nat.mul_mod p q 4] at hprod
  rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4
  · rw [hp4, hq4] at hprod
    omega
  · exact ⟨p, q, hp, hq, hp4, hq4, hm_eq⟩
  · exact ⟨q, p, hq, hp, hq4, hp4, hm_eq.trans (Nat.mul_comm p q)⟩
  · rw [hp4, hq4] at hprod
    omega

/-- At a cube-root sieve survivor, only prime divisors congruent to 1 modulo 4
need to be tested. A prime value itself is congruent to 3 modulo 4. -/
theorem prime_iff_no_one_mod_four_factor (n : ℕ)
    (hs : ∀ p : ℕ, p.Prime → p ^ 3 ≤ 100 * n ^ 3 + 27 → ¬ p ∣ 100 * n ^ 3 + 27) :
    (100 * n ^ 3 + 27).Prime ↔
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ p ∣ 100 * n ^ 3 + 27 := by
  have hm4 : (100 * n ^ 3 + 27) % 4 = 3 := by omega
  constructor
  · intro h p hp hp4 hd
    rcases (Nat.dvd_prime h).mp hd with h1 | he
    · have := hp.two_le
      omega
    · omega
  · intro h
    rcases split_survivor (by omega) hm4 hs with hprime | ⟨p, q, hp, _, hp4, _, he⟩
    · exact hprime
    · exact (h p hp hp4 (he ▸ dvd_mul_right p q)).elim

/-- Seven never divides a value of the cubic, as seen by checking the seven residues. -/
theorem seven_never_divides (n : ℕ) : ¬ 7 ∣ 100 * n ^ 3 + 27 := by
  intro h
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hzero
  have hcert : ∀ x : ZMod 7, 100 * x ^ 3 + 27 ≠ 0 := by decide
  exact hcert n hzero

/-- For every fixed finite set of primes the sieve leaves arbitrarily large indices. -/
theorem fixed_finite_sieve (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (B : ℕ) :
    ∃ n > B, ∀ p ∈ T, ¬ p ∣ 100 * n ^ 3 + 27 := by
  let U := T.filter (· ≠ 3)
  let D : ℕ := ∏ p ∈ U, p
  have hD : 0 < D := Finset.prod_pos fun p hp => (hT p (Finset.mem_filter.mp hp).1).pos
  have hD3 : ¬ 3 ∣ D := by
    intro hd
    obtain ⟨p, hpU, hdp⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp hd
    have hp := hT p (Finset.mem_filter.mp hpU).1
    rcases (Nat.dvd_prime hp).mp hdp with h | h
    · omega
    · exact (Finset.mem_filter.mp hpU).2 h.symm
  let n := D * (3 * B + 1)
  have hn : B < n := by
    have h := Nat.mul_le_mul_right (3 * B + 1) (show 1 ≤ D by omega)
    simp only [one_mul] at h
    omega
  refine ⟨n, hn, fun p hp hd => ?_⟩
  have hprime := hT p hp
  by_cases he : p = 3
  · subst p
    have hn3 : ¬ 3 ∣ n := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with h | h
      · exact hD3 h
      · omega
    have h : 3 ∣ 100 * n ^ 3 := (Nat.dvd_add_iff_left (by decide : 3 ∣ 27)).mpr hd
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 3 ∣ 100) h
    · exact hn3 (Nat.prime_three.dvd_of_dvd_pow h)
  · have hpD : p ∣ D := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp, he⟩)
    have hpn : p ∣ n := dvd_mul_of_dvd_left hpD _
    have hp27 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_pow hpn (by decide : 3 ≠ 0)) 100)).mpr hd
    have hp3 : p ∣ 3 := hprime.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by exact hp27)
    rcases (Nat.dvd_prime Nat.prime_three).mp hp3 with h | h
    · have := hprime.two_le
      omega
    · exact he h

private theorem prime_survives {n : ℕ} (h : (100 * n ^ 3 + 27).Prime) :
    ∀ p : ℕ, p.Prime → p ^ 3 ≤ 100 * n ^ 3 + 27 → ¬ p ∣ 100 * n ^ 3 + 27 := by
  intro p hp hs hd
  rcases (Nat.dvd_prime h).mp hd with he | he
  · have := hp.two_le
    omega
  · rw [← he] at hs
    have hp2 := hp.two_le
    have hl : p < p ^ 3 := by nlinarith [Nat.mul_le_mul_left p hp2, Nat.mul_le_mul_left (p * p) hp2]
    omega

/-- The cube-root sieve has arbitrarily large survivors. -/
def H1 : Prop := ∀ B : ℕ, ∃ n > B,
  ∀ p : ℕ, p.Prime → p ^ 3 ≤ 100 * n ^ 3 + 27 → ¬ p ∣ 100 * n ^ 3 + 27

/-- After cofinally many cutoffs, the least cube-root sieve survivor has no
prime divisor congruent to 1 modulo 4. -/
def H2 : Prop := ∀ B : ℕ, ∃ C ≥ B, ∀ n > C,
  (∀ p : ℕ, p.Prime → p ^ 3 ≤ 100 * n ^ 3 + 27 → ¬ p ∣ 100 * n ^ 3 + 27) →
  (∀ j > C, (∀ p : ℕ, p.Prime → p ^ 3 ≤ 100 * j ^ 3 + 27 → ¬ p ∣ 100 * j ^ 3 + 27) → n ≤ j) →
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ p ∣ 100 * n ^ 3 + 27

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a168487.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hBC, hafter⟩ := h₂ B
  let n := Nat.find (h₁ C)
  have hn := Nat.find_spec (h₁ C)
  change C < n ∧ _ at hn
  have hlift := hafter n hn.1 hn.2 (fun j hj hs => Nat.find_min' (h₁ C) ⟨hj, hs⟩)
  have hprime := (prime_iff_no_one_mod_four_factor n hn.2).mpr hlift
  have hlarge : n ≤ 100 * n ^ 3 + 27 := by
    have hn1 : 1 ≤ n := by omega
    have hpow : n ^ 1 ≤ n ^ 3 := pow_le_pow_right' hn1 (by decide)
    simp only [pow_one] at hpow
    omega
  exact ⟨100 * n ^ 3 + 27, ⟨hprime, n, rfl⟩, (hBC.trans_lt hn.1).trans_le hlarge⟩

/-- The cofinal sieve obligations are also necessary for infinitude. -/
theorem target_iff_sieve : (type_of% @OMA.S_oeis_a168487.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  have hterms (B : ℕ) : ∃ n > B, (100 * n ^ 3 + 27).Prime := by
    obtain ⟨p, ⟨hp, n, rfl⟩, hb⟩ := h.exists_gt (100 * B ^ 3 + 27)
    refine ⟨n, ?_, hp⟩
    by_contra! hn
    have hl : n ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  constructor
  · intro B
    obtain ⟨n, hn, hp⟩ := hterms B
    exact ⟨n, hn, prime_survives hp⟩
  · intro B
    obtain ⟨n, hn, hp⟩ := hterms B
    refine ⟨n - 1, by omega, ?_⟩
    intro j hj _ hmin
    have hjn := hmin n (by omega) (prime_survives hp)
    have hj_eq : j = n := by omega
    subst j
    exact (prime_iff_no_one_mod_four_factor n (prime_survives hp)).mp hp

end OMA.R_oeis_a168487_R1
