import OMAStatements.S_oeis_a069586

-- Reduction oeis-a069586.R1 of the listed missing prime-power differences.
-- Credit: @para1lel

namespace OMA.R_oeis_a069586_R1

open OMA.S_oeis_a069586

private theorem gap_bounds {n : ℕ} (hn : n ∈ zeros) : 0 < n ∧ n ≤ 85 := by
  have h : ∀ k ∈ zeros, 0 < k ∧ k ≤ 85 := by decide
  exact h n hn

private theorem odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Odd p :=
  Nat.odd_iff.2 (hp.eq_two_or_odd.resolve_left hp2)

private theorem odd_square_mod_eight {a : ℕ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have hlt : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have hm := Nat.odd_iff.1 ha
  have hres : (a % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    exact hm
  interval_cases h : a % 8 <;> simp_all

private theorem square_of_even_exponent_mod_eight {p a : ℕ} (hp : Odd p) (ha : Even a) :
    p ^ a % 8 = 1 := by
  rcases ha with ⟨b, hb⟩
  rw [show a = b * 2 by omega, pow_mul]
  exact odd_square_mod_eight hp.pow

private theorem same_base_excluded {n p a b : ℕ} (hn : n ∈ zeros) (hp : p.Prime)
    (ha : 2 ≤ a) (he : p ^ a + n = p ^ b) : False := by
  obtain ⟨hn0, hn85⟩ := gap_bounds hn
  have hab : a < b := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right hp.pos h
    omega
  have hdouble : p ^ a * 2 ≤ p ^ b := calc
    p ^ a * 2 ≤ p ^ a * p := Nat.mul_le_mul_left _ hp.two_le
    _ = p ^ (a + 1) := (pow_succ p a).symm
    _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos (by omega)
  have hsmall : p ^ a ≤ 85 := by omega
  have hbig : p ^ b ≤ 170 := by omega
  have hp9 : p ≤ 9 := by
    by_contra! h
    have h₁ : 10 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h 2
    have h₂ : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    omega
  have hb7 : b ≤ 7 := by
    by_contra! h
    have h₁ : 2 ^ 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
    have h₂ : 2 ^ b ≤ p ^ b := Nat.pow_le_pow_left hp.two_le b
    omega
  have hc : ∀ p ∈ Finset.Icc 2 9, ∀ a ∈ Finset.Icc 2 6, ∀ b ∈ Finset.Icc 3 7,
      p ^ b - p ^ a ∉ zeros := by decide
  exact hc p (Finset.mem_Icc.mpr ⟨hp.two_le, hp9⟩)
    a (Finset.mem_Icc.mpr ⟨ha, by omega⟩) b (Finset.mem_Icc.mpr ⟨by omega, hb7⟩)
    (by rwa [← he, Nat.add_sub_cancel_left])

private theorem odd_small_two_excluded {n p a b : ℕ} (hn : n ∈ zeros) (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : 2 ≤ a) (hb : 2 ≤ b) (ha7 : a ≤ 7)
    (he : 2 ^ a + n = p ^ b ∨ p ^ b + n = 2 ^ a) : False := by
  obtain ⟨_, hn85⟩ := gap_bounds hn
  have htwo : 2 ^ a ≤ 128 := Nat.pow_le_pow_right (by decide) ha7
  have hpow : p ^ b ≤ 213 := by rcases he with h | h <;> omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp14 : p ≤ 14 := by
    by_contra! h
    have h₁ : 15 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h 2
    have h₂ : p ^ 2 ≤ p ^ b := Nat.pow_le_pow_right hp.pos hb
    omega
  have hb4 : b ≤ 4 := by
    by_contra! h
    have h₁ : 3 ^ 5 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) h
    have h₂ : 3 ^ b ≤ p ^ b := Nat.pow_le_pow_left hp3 b
    omega
  have hc : ∀ p ∈ Finset.Icc 3 14, Nat.Prime p →
      ∀ a ∈ Finset.Icc 2 7, ∀ b ∈ Finset.Icc 2 4,
        p ^ b - 2 ^ a ∉ zeros ∧ 2 ^ a - p ^ b ∉ zeros := by decide
  obtain ⟨h₁, h₂⟩ := hc p (Finset.mem_Icc.mpr ⟨hp3, hp14⟩) hp
    a (Finset.mem_Icc.mpr ⟨ha, ha7⟩) b (Finset.mem_Icc.mpr ⟨hb, hb4⟩)
  rcases he with he | he
  · exact h₁ (by rwa [← he, Nat.add_sub_cancel_left])
  · exact h₂ (by rwa [← he, Nat.add_sub_cancel_left])

private theorem two_pow_mod_eight {a : ℕ} (ha : 8 ≤ a) : 2 ^ a % 8 = 0 := by
  have h : 8 ∣ 2 ^ a := by
    rw [show a = 3 + (a - 3) by omega, pow_add]
    exact dvd_mul_right 8 _
  exact Nat.mod_eq_zero_of_dvd h

private theorem odd_residues {n p a b : ℕ} (hp : Odd p) (ha : 8 ≤ a)
    (he : 2 ^ a + n = p ^ b ∨ p ^ b + n = 2 ^ a) (hb : Even b) :
    (2 ^ a + n = p ^ b ∧ n % 8 = 1) ∨ (p ^ b + n = 2 ^ a ∧ n % 8 = 7) := by
  have htwo := two_pow_mod_eight ha
  have hodd := square_of_even_exponent_mod_eight hp hb
  rcases he with h | h
  · left
    refine ⟨h, ?_⟩
    have hm := congrArg (· % 8) h
    rw [← Nat.mod_add_mod, htwo, zero_add, hodd] at hm
    exact hm
  · right
    refine ⟨h, ?_⟩
    have hm := congrArg (· % 8) h
    rw [← Nat.mod_add_mod, hodd, htwo] at hm
    omega

private theorem not_two_prime_divisors_of_power {p r s a : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hs : s.Prime) (hne : r ≠ s) (hrd : r ∣ p ^ a) (hsd : s ∣ p ^ a) : False := by
  have h₁ := ((Nat.dvd_prime hp).1 (hr.dvd_of_dvd_pow hrd)).resolve_left hr.ne_one
  have h₂ := ((Nat.dvd_prime hp).1 (hs.dvd_of_dvd_pow hsd)).resolve_left hs.ne_one
  exact hne (h₁.trans h₂.symm)

private theorem square_gap_ge_sum {n u v : ℕ} (hn : 0 < n) (he : u ^ 2 + n = v ^ 2) : u + v ≤ n := by
  have huv : u + 1 ≤ v := by
    by_contra! h
    have := Nat.pow_le_pow_left (show v ≤ u by omega) 2
    omega
  have hs := Nat.mul_le_mul_left (u + v) huv
  nlinarith only [hs, he]

private theorem odd_square_excluded {n p a b : ℕ} (hn : n ∈ zeros) (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : 8 ≤ a) (hb : 2 ≤ b) (hae : Even a) (hbe : Even b)
    (he : 2 ^ a + n = p ^ b ∨ p ^ b + n = 2 ^ a) : False := by
  obtain ⟨hn0, hn85⟩ := gap_bounds hn
  rcases hae with ⟨i, hi⟩
  rcases hbe with ⟨j, hj⟩
  rw [show a = i * 2 by omega, show b = j * 2 by omega, pow_mul, pow_mul] at he
  have hsum : 2 ^ i + p ^ j ≤ n := by
    rcases he with h | h
    · exact square_gap_ge_sum hn0 h
    · simpa only [Nat.add_comm] using square_gap_ge_sum hn0 h
  have hi4 : 4 ≤ i := by omega
  have hi6 : i ≤ 6 := by
    by_contra! h
    have hlarge : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
    omega
  have hi16 : 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi4
  have hj3 : 3 ≤ p ^ j := calc
    3 ≤ p := by have := hp.two_le; omega
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
  have hjmod := Nat.odd_iff.1 ((odd_of_prime_ne_two hp hp2).pow (n := j))
  have hs : ∀ i ∈ Finset.Icc 4 6, ∀ v ∈ Finset.Icc 3 69, v % 2 = 1 →
      (((2 ^ i) ^ 2 - v ^ 2) ∈ zeros ∨ (v ^ 2 - (2 ^ i) ^ 2) ∈ zeros) → v = 15 := by decide
  have hj15 := hs i (Finset.mem_Icc.mpr ⟨hi4, hi6⟩) _
    (Finset.mem_Icc.mpr ⟨hj3, by omega⟩) hjmod (by
      rcases he with h | h
      · exact Or.inr (by rwa [← h, Nat.add_sub_cancel_left])
      · exact Or.inl (by rwa [← h, Nat.add_sub_cancel_left]))
  exact not_two_prime_divisors_of_power hp (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
    (by decide) (by rw [hj15]; decide) (by rw [hj15]; decide)

private theorem even_square_excluded {n p q a b : ℕ} (hn : n ∈ zeros) (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (ha : 2 ≤ a)
    (he : p ^ a + n = q ^ b) (hae : Even a) (hbe : Even b) : False := by
  have hpodd := odd_of_prime_ne_two hp hp2
  have hqodd := odd_of_prime_ne_two hq hq2
  have hm := congrArg (· % 8) he
  rw [← Nat.mod_add_mod, square_of_even_exponent_mod_eight hpodd hae,
    square_of_even_exponent_mod_eight hqodd hbe] at hm
  have hnmod : n % 8 = 0 := by omega
  have hc : ∀ n ∈ zeros, n % 8 = 0 → n = 80 := by decide
  have hn80 := hc n hn hnmod
  subst n
  rcases hae with ⟨i, hi⟩
  rcases hbe with ⟨j, hj⟩
  rw [show a = i * 2 by omega, show b = j * 2 by omega, pow_mul, pow_mul] at he
  have hu : 3 ≤ p ^ i := calc
    3 ≤ p := by have := hp.two_le; omega
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos (by omega)
  have huv : p ^ i < q ^ j := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have huodd := Nat.odd_iff.1 (hpodd.pow (n := i))
  have hvodd := Nat.odd_iff.1 (hqodd.pow (n := j))
  have huv2 : p ^ i + 2 ≤ q ^ j := by omega
  have hsquare := Nat.pow_le_pow_left huv2 2
  have hu19 : p ^ i ≤ 19 := by nlinarith only [hsquare, he]
  have hv21 : q ^ j ≤ 21 := by
    by_contra! h
    have h₁ : 22 ^ 2 ≤ (q ^ j) ^ 2 := Nat.pow_le_pow_left h 2
    have h₂ : (p ^ i) ^ 2 ≤ 19 ^ 2 := Nat.pow_le_pow_left hu19 2
    omega
  have hs : ∀ u ∈ Finset.Icc 3 19, ∀ v ∈ Finset.Icc 3 21,
      u % 2 = 1 → v % 2 = 1 → u ^ 2 + 80 = v ^ 2 → v = 21 := by decide
  have hv := hs _ (Finset.mem_Icc.mpr ⟨hu, hu19⟩)
    _ (Finset.mem_Icc.mpr ⟨by omega, hv21⟩) huodd hvodd he
  exact not_two_prime_divisors_of_power hq (by decide : Nat.Prime 3) (by decide : Nat.Prime 7)
    (by decide) (by rw [hv]; decide) (by rw [hv]; decide)

/-- An odd gap requires a large power of two, and even exponents impose residue restrictions. -/
def H1 : Prop := ∀ n ∈ zeros, Odd n → ∀ p a b : ℕ, p.Prime → 2 < p → 8 ≤ a → 2 ≤ b →
    ¬ ((2 ^ a + n = p ^ b ∧ (Odd b ∨ (Odd a ∧ n % 8 = 1))) ∨
        (p ^ b + n = 2 ^ a ∧ (Odd b ∨ (Odd a ∧ n % 8 = 7))))

/-- An even gap requires distinct odd prime bases and at least one odd exponent. -/
def H2 : Prop := ∀ n ∈ zeros, Even n → ∀ p q a b : ℕ,
    p.Prime → q.Prime → 2 < p → 2 < q → p ≠ q → 2 ≤ a → 2 ≤ b → Odd a ∨ Odd b →
    p ^ a + n ≠ q ^ b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069586.main := by
  intro hodd heven n hn
  have odd_gap_excluded (hnodd : Odd n) {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (ha : 2 ≤ a) (hb : 2 ≤ b) (he : 2 ^ a + n = p ^ b ∨ p ^ b + n = 2 ^ a) : False := by
    have ha8 : 8 ≤ a := by
      by_contra! hsmall
      exact odd_small_two_excluded hn hp hp2 ha hb (by omega) he
    apply hodd n hn hnodd p a b hp (lt_of_le_of_ne hp.two_le hp2.symm) ha8 hb
    rcases Nat.even_or_odd b with hbe | hbo
    · have hao : Odd a := Nat.not_even_iff_odd.1 fun hae =>
        odd_square_excluded hn hp hp2 ha8 hb hae hbe he
      rcases odd_residues (odd_of_prime_ne_two hp hp2) ha8 he hbe with hleft | hright
      · exact Or.inl ⟨hleft.1, Or.inr ⟨hao, hleft.2⟩⟩
      · exact Or.inr ⟨hright.1, Or.inr ⟨hao, hright.2⟩⟩
    · exact he.imp (fun h => ⟨h, Or.inl hbo⟩) (fun h => ⟨h, Or.inl hbo⟩)
  rintro ⟨x, y, ⟨p, a, hp, ha, rfl⟩, ⟨q, b, hq, hb, rfl⟩, he⟩
  have hne : p ≠ q := by
    rintro rfl
    exact same_base_excluded hn hp ha he
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hpEven : Even (p ^ a) ↔ p = 2 := by
    rw [Nat.even_pow, hp.even_iff]
    exact and_iff_left ha0
  have hqEven : Even (q ^ b) ↔ q = 2 := by
    rw [Nat.even_pow, hq.even_iff]
    exact and_iff_left hb0
  have hparity : (p = 2 ↔ Even n) ↔ q = 2 := by
    rw [← hpEven, ← hqEven, ← Nat.even_add, he]
  rcases Nat.even_or_odd n with hneven | hnodd
  · have hpp : p ≠ 2 := by
      intro h
      have : q = 2 := hparity.1 (by simp [h, hneven])
      exact hne (h.trans this.symm)
    have hqq : q ≠ 2 := by
      intro h
      have : p = 2 := (hparity.2 h).2 hneven
      exact hne (this.trans h.symm)
    have hab : Odd a ∨ Odd b := by
      rcases Nat.even_or_odd a with hae | hao
      · rcases Nat.even_or_odd b with hbe | hbo
        · exact (even_square_excluded hn hp hq hpp hqq ha he hae hbe).elim
        · exact Or.inr hbo
      · exact Or.inl hao
    exact heven n hn hneven p q a b hp hq (lt_of_le_of_ne hp.two_le hpp.symm)
      (lt_of_le_of_ne hq.two_le hqq.symm) hne ha hb hab he
  · by_cases hpp : p = 2
    · subst p
      exact odd_gap_excluded hnodd hq hne.symm ha hb (Or.inl he)
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.2 hnodd
      have hqq : q = 2 := hparity.1 (iff_of_false hpp hnot)
      subst q
      exact odd_gap_excluded hnodd hp hpp hb ha (Or.inr he)

/-- The original conjecture also implies both restricted exclusions. -/
theorem of_original : (type_of% @OMA.S_oeis_a069586.main) → H1 ∧ H2 := by
  intro h
  constructor
  · intro n hn _ p a b hp _ ha hb hc
    have htwo : IsPPP (2 ^ a) := ⟨2, a, by decide, by omega, rfl⟩
    have hpow : IsPPP (p ^ b) := ⟨p, b, hp, hb, rfl⟩
    rcases hc with ⟨he, _⟩ | ⟨he, _⟩
    · exact h n hn ⟨_, _, htwo, hpow, he⟩
    · exact h n hn ⟨_, _, hpow, htwo, he⟩
  · intro n hn _ p q a b hp hq _ _ _ ha hb _ he
    exact h n hn ⟨_, _, ⟨p, a, hp, ha, rfl⟩, ⟨q, b, hq, hb, rfl⟩, he⟩

end OMA.R_oeis_a069586_R1
