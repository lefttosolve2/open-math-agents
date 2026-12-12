import OMAStatements.S_oeis_a341665

-- Reduction of the eight-divisor conjecture for p^5 - 1.
-- The factorization into three distinct primes is described in OEIS A341665.

namespace OMA.R_oeis_a341665_R1

open OMA.S_oeis_a341665 (S)

private theorem factor_split (p : ℕ) (hp : 0 < p) :
    p ^ 5 - 1 = (p - 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, p = a + 1 := ⟨p - 1, by omega⟩
  apply Nat.sub_eq_of_eq_add
  simp only [Nat.add_sub_cancel]
  ring

private theorem common_dvd_five {a d : ℕ} (ha : d ∣ a)
    (hp : d ∣ (a + 1) ^ 4 + (a + 1) ^ 3 + (a + 1) ^ 2 + (a + 1) + 1) : d ∣ 5 := by
  have he : (a + 1) ^ 4 + (a + 1) ^ 3 + (a + 1) ^ 2 + (a + 1) + 1 =
      5 + a * (a ^ 3 + 5 * a ^ 2 + 10 * a + 10) := by ring
  rw [he] at hp
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ha _)).mpr hp

private theorem coprime_split {a t : ℕ}
    (ht : t ∣ (a + 1) ^ 4 + (a + 1) ^ 3 + (a + 1) ^ 2 + (a + 1) + 1)
    (h5 : ¬5 ∣ a ∨ ¬5 ∣ t) : a.Coprime t := by
  have hda := Nat.gcd_dvd_left a t
  have hdt := Nat.gcd_dvd_right a t
  rcases (Nat.dvd_prime Nat.prime_five).mp (common_dvd_five hda (hdt.trans ht)) with h | h
  · exact h
  · rw [h] at hda hdt
    exact h5.elim (fun hn => (hn hda).elim) (fun hn => (hn hdt).elim)

private theorem two_le_card_of_one_lt {n : ℕ} (hn : 1 < n) : 2 ≤ n.divisors.card := by
  have hone : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hpos := Finset.card_pos.mpr ⟨1, hone⟩
  have hne : n.divisors.card ≠ 1 := fun h => (Nat.ne_of_gt hn) ((Nat.divisors_card_eq_one_iff n).mp h)
  omega

private theorem card_two_iff_prime {n : ℕ} (hn : 1 < n) : n.divisors.card = 2 ↔ n.Prime := by
  constructor
  · intro hc
    have hs : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd | hd
      · subst d; exact Nat.one_mem_divisors.mpr (by omega)
      · subst d; exact Nat.mem_divisors_self n (by omega)
    have he := Finset.eq_of_subset_of_card_le hs (by rw [hc]; simp [show 1 ≠ n by omega])
    apply Nat.prime_def.mpr
    refine ⟨by omega, fun d hd => ?_⟩
    have hd' : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd, by omega⟩
    simpa [← he] using hd'
  · intro hp
    rw [hp.divisors]
    simp [show 1 ≠ n by omega]

private theorem noncoprime_count_large (a : ℕ) (ha : 0 < a) (h2 : 2 ∣ a) (h5 : 5 ∣ a) :
    12 ≤ (a * ((a + 1) ^ 4 + (a + 1) ^ 3 + (a + 1) ^ 2 + (a + 1) + 1)).divisors.card := by
  obtain ⟨k, hk⟩ := h5
  let t := 1 + 5 * (2 * k + 10 * k ^ 2 + 25 * k ^ 3 + 25 * k ^ 4)
  have ht : (a + 1) ^ 4 + (a + 1) ^ 3 + (a + 1) ^ 2 + (a + 1) + 1 = 5 * t := by
    rw [hk]
    dsimp [t]
    ring
  have hkpos : 0 < k := by omega
  have htpos : 1 < t := by dsimp [t]; omega
  have ht5 : ¬5 ∣ t := by dsimp [t]; omega
  have hc : (a * 5).Coprime t := (coprime_split ⟨5, by rw [ht, mul_comm]⟩ (Or.inr ht5)).mul_left
    (Nat.prime_five.coprime_iff_not_dvd.mpr ht5)
  have h10 : 2 * 5 ∣ a := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h2 ⟨k, hk⟩
  obtain ⟨j, hj⟩ := h10
  have h50 : 50 ∣ a * 5 := ⟨j, by rw [hj]; ring⟩
  have h50card : (50 : ℕ).divisors.card = 6 := by decide
  have hlow := Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega : a * 5 ≠ 0) h50)
  rw [h50card] at hlow
  have htcard := two_le_card_of_one_lt htpos
  rw [ht, ← mul_assoc, hc.card_divisors_mul]
  exact Nat.mul_le_mul hlow htcard

private theorem four_divisors_even_iff {a : ℕ} (ha : 5 < a) (he : 2 ∣ a) (h8 : a ≠ 8) :
    a.divisors.card = 4 ↔ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ a = 2 * r := by
  have heq : a = 2 * (a / 2) := (Nat.mul_div_cancel' he).symm
  have hhalf : 1 < a / 2 := by omega
  constructor
  · intro hc
    have h4 : ¬4 ∣ a := by
      intro h4
      have hab : 8 < a := by omega
      have hs : ({1, 2, 4, a / 2, a} : Finset ℕ) ⊆ a.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with hd | hd | hd | hd | hd
        · subst d; exact Nat.one_mem_divisors.mpr (by omega)
        · subst d; exact Nat.mem_divisors.mpr ⟨he, by omega⟩
        · subst d; exact Nat.mem_divisors.mpr ⟨h4, by omega⟩
        · subst d; exact Nat.mem_divisors.mpr ⟨⟨2, by omega⟩, by omega⟩
        · subst d; exact Nat.mem_divisors_self a (by omega)
      have hcard : ({1, 2, 4, a / 2, a} : Finset ℕ).card = 5 := by
        simp [show 1 ≠ a / 2 by omega, show 2 ≠ a / 2 by omega,
          show 4 ≠ a / 2 by omega, show 1 ≠ a by omega, show 2 ≠ a by omega,
          show 4 ≠ a by omega, show a / 2 ≠ a by omega]
      have hbad := Finset.card_le_card hs
      omega
    have hcop : Nat.Coprime 2 (a / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hmul := hcop.card_divisors_mul
    rw [← heq, hc, (show (2 : ℕ).divisors.card = 2 by decide)] at hmul
    exact ⟨a / 2, (card_two_iff_prime hhalf).mp (by omega), by omega, heq⟩
  · rintro ⟨r, hr, hr2, rfl⟩
    have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd
      rcases (Nat.dvd_prime hr).mp hd with he | he <;> omega)
    rw [hcop.card_divisors_mul, (card_two_iff_prime (by omega : 1 < r)).mpr hr]
    decide

/-- Past the small cases, eight divisors amount to a Sophie Germain prime pair
and a prime fifth cyclotomic value. -/
theorem eight_divisors_iff {p : ℕ} (hp : p.Prime) (hpbig : 11 < p) :
    (p ^ 5 - 1).divisors.card = 8 ↔
      (∃ r : ℕ, r.Prime ∧ 5 < r ∧ p = 2 * r + 1) ∧
      (p ^ 4 + p ^ 3 + p ^ 2 + p + 1).Prime := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, p = a + 1 := ⟨p - 1, by omega⟩
  let c := (a + 1) ^ 4 + (a + 1) ^ 3 + (a + 1) ^ 2 + (a + 1) + 1
  rw [factor_split _ (by omega), Nat.add_sub_cancel]
  change (a * c).divisors.card = 8 ↔
    (∃ r : ℕ, r.Prime ∧ 5 < r ∧ a + 1 = 2 * r + 1) ∧ c.Prime
  have ha := hp.eq_two_or_odd.resolve_left (by omega)
  have he : 2 ∣ a := by omega
  have hc : 1 < c := by dsimp [c]; omega
  have ha8 : a ≠ 8 := by omega
  have hn : ¬a.Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp he with he | he <;> omega
  have hcard : 3 ≤ a.divisors.card := by
    have hl := two_le_card_of_one_lt (by omega : 1 < a)
    have hn2 : a.divisors.card ≠ 2 := fun h => hn ((card_two_iff_prime (by omega)).mp h)
    omega
  constructor
  · intro h
    have h5 : ¬5 ∣ a := by
      intro hd
      have hlarge := noncoprime_count_large a (by omega) he hd
      change 12 ≤ (a * c).divisors.card at hlarge
      omega
    have hcop : a.Coprime c := coprime_split dvd_rfl (Or.inl h5)
    rw [hcop.card_divisors_mul] at h
    have hcl := two_le_card_of_one_lt hc
    have hct : c.divisors.card = 2 := by nlinarith
    rw [hct] at h
    obtain ⟨r, hr, hr2, hra⟩ := (four_divisors_even_iff (by omega) he ha8).mp (by omega)
    exact ⟨⟨r, hr, by omega, by omega⟩, (card_two_iff_prime hc).mp hct⟩
  · rintro ⟨⟨r, hr, hr5, hra⟩, hpc⟩
    have h5 : ¬5 ∣ a := by
      intro hd
      have hd' : 5 ∣ 2 * r := by rwa [← show a = 2 * r by omega]
      rcases Nat.prime_five.dvd_mul.mp hd' with h2 | hr'
      · exact (show ¬5 ∣ 2 by decide) h2
      · rcases (Nat.dvd_prime hr).mp hr' with he | he <;> omega
    have hcop : a.Coprime c := coprime_split dvd_rfl (Or.inl h5)
    rw [hcop.card_divisors_mul, (card_two_iff_prime hc).mpr hpc,
      (four_divisors_even_iff (by omega) he ha8).mpr ⟨r, hr, by omega, by omega⟩]

/-- The remaining Sophie Germain pairs lie in one progression modulo six. -/
theorem large_term_iff {p : ℕ} (hp : 11 < p) : p ∈ S ↔
    ∃ n : ℕ, 0 < n ∧ p = 12 * n + 11 ∧ (6 * n + 5).Prime ∧ (12 * n + 11).Prime ∧
      (p ^ 4 + p ^ 3 + p ^ 2 + p + 1).Prime := by
  constructor
  · rintro ⟨hp', ht⟩
    obtain ⟨⟨r, hr, hr5, he⟩, hc⟩ := (eight_divisors_iff hp' hp).mp ht
    have hr2 := hr.eq_two_or_odd.resolve_left (by omega)
    have hr3 : r % 3 ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
    have hp3 : p % 3 ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hp').mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
    have hrmod : r % 3 = 2 := by
      by_contra hn
      have hr1 : r % 3 = 1 := by omega
      apply hp3
      rw [he, Nat.add_mod, Nat.mul_mod, hr1]
    have hform : r = 6 * (r / 6) + 5 := by omega
    refine ⟨r / 6, by omega, by omega, hform ▸ hr, ?_, hc⟩
    have hpform : p = 12 * (r / 6) + 11 := by omega
    exact hpform ▸ hp'
  · rintro ⟨n, _, he, hr, hp', hc⟩
    rw [← he] at hp'
    exact ⟨hp', (eight_divisors_iff hp' hp).mpr ⟨⟨6 * n + 5, hr, by omega, by omega⟩, hc⟩⟩

/-- There are unboundedly many Sophie Germain pairs in the necessary progression. -/
def H1 : Prop := ∀ B : ℕ, ∃ n > B, (6 * n + 5).Prime ∧ (12 * n + 11).Prime

/-- For cofinally many cutoffs, the first surviving pair has prime fifth cyclotomic value. -/
def H2 : Prop := ∀ B : ℕ, ∃ C ≥ B, ∀ n > C, (6 * n + 5).Prime → (12 * n + 11).Prime →
  (∀ j > C, (6 * j + 5).Prime → (12 * j + 11).Prime → n ≤ j) →
  let p := 12 * n + 11
  (p ^ 4 + p ^ 3 + p ^ 2 + p + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341665.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hBC, hlift⟩ := h₂ B
  let n := Nat.find (h₁ C)
  obtain ⟨hCn, hr, hp⟩ := Nat.find_spec (h₁ C)
  change C < n at hCn
  have hc := hlift n hCn hr hp (fun j hj hjr hjp => Nat.find_min' (h₁ C) ⟨hj, hjr, hjp⟩)
  have hbig : 11 < 12 * n + 11 := by omega
  exact ⟨12 * n + 11, (large_term_iff hbig).mpr ⟨n, by omega, rfl, hr, hp, hc⟩, by omega⟩

/-- The Sophie Germain and cyclotomic obligations jointly characterize infinitude. -/
theorem target_iff_pair_lift : (type_of% @OMA.S_oeis_a341665.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  intro h
  have hterms (B : ℕ) : ∃ n > B, (6 * n + 5).Prime ∧ (12 * n + 11).Prime ∧
      let p := 12 * n + 11
      (p ^ 4 + p ^ 3 + p ^ 2 + p + 1).Prime := by
    obtain ⟨p, hp, hb⟩ := h.exists_gt (12 * B + 11)
    obtain ⟨n, _, rfl, hr, hp', hc⟩ := (large_term_iff (by omega)).mp hp
    exact ⟨n, by omega, hr, hp', hc⟩
  constructor
  · intro B
    obtain ⟨n, hn, hr, hp, _⟩ := hterms B
    exact ⟨n, hn, hr, hp⟩
  · intro B
    obtain ⟨n, hn, hr, hp, hc⟩ := hterms B
    refine ⟨n - 1, by omega, ?_⟩
    intro j hj _ _ hmin
    have hjn := hmin n (by omega) hr hp
    have he : j = n := by omega
    subst j
    exact hc

end OMA.R_oeis_a341665_R1
