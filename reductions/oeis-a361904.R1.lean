import OMAStatements.S_oeis_a361904

-- Credit: @para1lel

/-! The two families observed in OEIS are exhaustive beyond 1 and 3. For every divisor e > 1
of the odd part, primality of (2e)² + 1 and 5 ∤ e force e ≡ ±2 (mod 5).
This rules out a product of two factors prime to five, even with repetition.
A factor of 25 is ruled out by the even divisor 50. -/

namespace OMA.R_oeis_a361904_R1

private def Terms : Set ℕ := {k | Odd k ∧ ∀ d : ℕ, d ∣ k ^ 2 + 1 → Even d → (d ^ 2 + 1).Prime}

private def Tests (m : ℕ) : Prop := ∀ e : ℕ, e ∣ m → ((2 * e) ^ 2 + 1).Prime

private theorem tests_iff {k m : ℕ} (heq : k ^ 2 + 1 = 2 * m) :
    (∀ d : ℕ, d ∣ k ^ 2 + 1 → Even d → (d ^ 2 + 1).Prime) ↔ Tests m := by
  rw [heq]
  constructor
  · intro h e hed
    exact h (2 * e) (Nat.mul_dvd_mul_left 2 hed) (even_iff_two_dvd.2 (dvd_mul_right 2 e))
  · intro h d hd he
    obtain ⟨e, rfl⟩ := even_iff_two_dvd.1 he
    exact h e (Nat.dvd_of_mul_dvd_mul_left (by decide) hd)

private theorem half_eq_of_odd {k : ℕ} (hk : Odd k) : 2 * ((k ^ 2 + 1) / 2) = k ^ 2 + 1 :=
  Nat.mul_div_cancel' (even_iff_two_dvd.1 (hk.pow.add_odd odd_one))

private theorem factor_residue {e : ℕ} (he : 1 < e) (h5 : ¬ 5 ∣ e)
    (hp : ((2 * e) ^ 2 + 1).Prime) : e % 5 = 2 ∨ e % 5 = 3 := by
  have hlarge : 5 < (2 * e) ^ 2 + 1 := by
    have hlt : 4 ≤ 2 * e := by omega
    have := Nat.pow_le_pow_left hlt 2
    omega
  have hnd : ¬ 5 ∣ (2 * e) ^ 2 + 1 := fun hd =>
    ((Nat.dvd_prime hp).1 hd).elim (by decide) hlarge.ne
  have hmod := (((Nat.ModEq.refl 2).mul (Nat.mod_modEq e 5)).pow 2).add (Nat.ModEq.refl 1)
  rw [← hmod.dvd_iff (dvd_refl 5)] at hnd
  have he0 := mt Nat.dvd_iff_mod_eq_zero.2 h5
  have hlt := Nat.mod_lt e (by decide : 0 < 5)
  interval_cases h : e % 5 <;> simp_all

private theorem prime_or_one {m : ℕ} (h5 : ¬ 5 ∣ m) (ht : Tests m) : m = 1 ∨ m.Prime := by
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  right
  obtain ⟨p, hp, u, he⟩ := Nat.exists_prime_and_dvd hm1
  by_cases hu1 : u = 1
  · simpa [he, hu1] using hp
  exfalso
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hu1
  have hpd : p ∣ m := ⟨u, he⟩
  have hpqd : p * q ∣ m := he ▸ Nat.mul_dvd_mul_left p hqu
  have hqd : q ∣ m := (dvd_mul_left q p).trans hpqd
  have hp5 : ¬ 5 ∣ p := fun hd => h5 (hd.trans hpd)
  have hq5 : ¬ 5 ∣ q := fun hd => h5 (hd.trans hqd)
  have hpq5 : ¬ 5 ∣ p * q := fun hd => h5 (hd.trans hpqd)
  have hpq1 : 1 < p * q := by nlinarith [hp.two_le, hq.two_le, Nat.mul_le_mul hp.two_le hq.two_le]
  have hmod := (Nat.mod_modEq p 5).mul (Nat.mod_modEq q 5)
  change (p % 5 * (q % 5)) % 5 = (p * q) % 5 at hmod
  have hbad := factor_residue hpq1 hpq5 (ht _ hpqd)
  rw [← hmod] at hbad
  rcases factor_residue hp.two_le hp5 (ht _ hpd) with hp' | hp' <;>
    rcases factor_residue hq.two_le hq5 (ht _ hqd) with hq' | hq' <;>
    norm_num [hp', hq'] at hbad

private theorem not_twentyfive_dvd {m : ℕ} (ht : Tests m) : ¬ 25 ∣ m := by
  intro hd
  exact (by norm_num : ¬ Nat.Prime ((2 * 25) ^ 2 + 1)) (ht _ hd)

private theorem prime_or_small_factor {m : ℕ} (ht : Tests m) :
    m = 1 ∨ m = 5 ∨ ∃ p : ℕ, p.Prime ∧ ¬ 5 ∣ p ∧ (m = p ∨ m = 5 * p) := by
  by_cases h5 : 5 ∣ m
  · obtain ⟨n, hn⟩ := h5
    have hnd : ¬ 5 ∣ n := fun hd => not_twentyfive_dvd ht (hn ▸ Nat.mul_dvd_mul_left 5 hd)
    have hnt : Tests n := fun e he => ht e (he.trans ⟨5, by rw [hn, mul_comm]⟩)
    rcases prime_or_one hnd hnt with h | h
    · exact Or.inr (Or.inl (by simpa [h] using hn))
    · exact Or.inr (Or.inr ⟨n, h, hnd, Or.inr hn⟩)
  · rcases prime_or_one h5 ht with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨m, h, h5, Or.inl rfl⟩)

private theorem five_residue_of_prime_half {k p : ℕ} (he : k ^ 2 + 1 = 2 * p)
    (hp : p.Prime) (hp5 : ¬ 5 ∣ p) (hp' : ((2 * p) ^ 2 + 1).Prime) : 5 ∣ k := by
  have hmod := ((Nat.mod_modEq k 5).pow 2).add (Nat.ModEq.refl 1)
  have hpm := (Nat.ModEq.refl 2).mul (Nat.mod_modEq p 5)
  change ((k % 5) ^ 2 + 1) % 5 = (k ^ 2 + 1) % 5 at hmod
  change (2 * (p % 5)) % 5 = (2 * p) % 5 at hpm
  rw [he, ← hpm] at hmod
  have hkl := Nat.mod_lt k (by decide : 0 < 5)
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases factor_residue hp.two_le hp5 hp' with hp | hp <;>
    interval_cases h : k % 5 <;> norm_num [hp, h] at hmod
  decide

private theorem five_residue_of_ten_mul {k p : ℕ} (he : k ^ 2 + 1 = 10 * p) :
    k % 5 = 2 ∨ k % 5 = 3 := by
  have hmod := ((Nat.mod_modEq k 5).pow 2).add (Nat.ModEq.refl 1)
  have hd : 5 ∣ k ^ 2 + 1 := he ▸ (dvd_mul_of_dvd_left (by decide : 5 ∣ 10) p)
  have hd' := (hmod.dvd_iff (dvd_refl 5)).2 hd
  have hlt := Nat.mod_lt k (by decide : 0 < 5)
  interval_cases h : k % 5 <;> norm_num [h] at hd' <;> decide

private theorem tests_prime {p : ℕ} (hp : p.Prime) (ht : ((2 * p) ^ 2 + 1).Prime) : Tests p := by
  intro e he
  rcases (Nat.dvd_prime hp).1 he with rfl | rfl
  · norm_num
  · exact ht

private theorem tests_five_mul {p : ℕ} (hp : p.Prime)
    (ht : ((2 * p) ^ 2 + 1).Prime) (ht' : ((10 * p) ^ 2 + 1).Prime) : Tests (5 * p) := by
  intro e he
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 he
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).1 hb with rfl | rfl
  · norm_num
  · simpa using ht
  · norm_num
  · simpa [← mul_assoc] using ht'

/-- The only terms outside the two prime-cofactor families are the two initial exceptions. -/
theorem classification (k : ℕ) : k ∈ Terms ↔ k = 1 ∨ k = 3 ∨
    (Odd k ∧ 5 ∣ k ∧ ∃ p : ℕ, p.Prime ∧ k ^ 2 + 1 = 2 * p ∧ ((2 * p) ^ 2 + 1).Prime) ∨
    (Odd k ∧ (k % 5 = 2 ∨ k % 5 = 3) ∧
      ∃ p : ℕ, p.Prime ∧ k ^ 2 + 1 = 10 * p ∧ ((2 * p) ^ 2 + 1).Prime ∧ ((10 * p) ^ 2 + 1).Prime) := by
  constructor
  · rintro ⟨hko, hk⟩
    let m := (k ^ 2 + 1) / 2
    have he : k ^ 2 + 1 = 2 * m := (half_eq_of_odd hko).symm
    have ht := (tests_iff he).1 hk
    rcases prime_or_small_factor ht with hm | hm | ⟨p, hp, hp5, hm | hm⟩
    · left
      have h : k ^ 2 = (1 : ℕ) ^ 2 := by omega
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) h
    · right; left
      have h : k ^ 2 = (3 : ℕ) ^ 2 := by omega
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) h
    · right; right; left
      have he' : k ^ 2 + 1 = 2 * p := hm ▸ he
      have hp' := ht p (hm ▸ dvd_refl m)
      exact ⟨hko, five_residue_of_prime_half he' hp hp5 hp', p, hp, he', hp'⟩
    · right; right; right
      have he' : k ^ 2 + 1 = 10 * p := by rw [he, hm, ← mul_assoc]; rfl
      have hp' := ht p (hm ▸ dvd_mul_left p 5)
      have hp'' : ((10 * p) ^ 2 + 1).Prime := by
        have h : ((2 * (5 * p)) ^ 2 + 1).Prime := ht _ (hm ▸ dvd_refl m)
        simpa [← mul_assoc] using h
      exact ⟨hko, five_residue_of_ten_mul he', p, hp, he', hp', hp''⟩
  · rintro (rfl | rfl | ⟨ho, _, p, hp, he, ht⟩ | ⟨ho, _, p, hp, he, ht, ht'⟩)
    · constructor
      · decide
      · apply (tests_iff (m := 1) (by decide)).2
        intro e he
        rw [Nat.dvd_one.1 he]
        norm_num
    · constructor
      · decide
      · apply (tests_iff (m := 5) (by decide)).2
        exact tests_prime (by decide) (by norm_num)
    · exact ⟨ho, (tests_iff he).2 (tests_prime hp ht)⟩
    · have he' : k ^ 2 + 1 = 2 * (5 * p) := by simpa [← mul_assoc] using he
      exact ⟨ho, (tests_iff he').2 (tests_five_mul hp ht ht')⟩

/-- Infinitely many terms in the family divisible by five. -/
def H1 : Prop := {k : ℕ | Odd k ∧ 5 ∣ k ∧ ∃ p : ℕ,
  p.Prime ∧ k ^ 2 + 1 = 2 * p ∧ ((2 * p) ^ 2 + 1).Prime}.Infinite

/-- Infinitely many terms in the family with an even divisor ten. -/
def H2 : Prop := {k : ℕ | Odd k ∧ (k % 5 = 2 ∨ k % 5 = 3) ∧ ∃ p : ℕ,
  p.Prime ∧ k ^ 2 + 1 = 10 * p ∧ ((2 * p) ^ 2 + 1).Prime ∧ ((10 * p) ^ 2 + 1).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361904.main := by
  intro h₁ _
  exact h₁.mono fun k hk => (classification k).2 (Or.inr (Or.inr (Or.inl hk)))

/-- Either branch suffices, and at least one must be infinite. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a361904.main) ↔ H1 ∨ H2 := by
  constructor
  · intro h
    have he : ({1, 3} : Set ℕ).Finite := (Set.finite_singleton 3).insert 1
    apply Set.infinite_union.1
    apply (h.sdiff he).mono
    rintro k ⟨hk, hke⟩
    rcases (classification k).1 hk with rfl | rfl | h | h
    · exact (hke (by simp)).elim
    · exact (hke (by simp)).elim
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact h.mono fun k hk => (classification k).2 (Or.inr (Or.inr (Or.inl hk)))
    · exact h.mono fun k hk => (classification k).2 (Or.inr (Or.inr (Or.inr hk)))

end OMA.R_oeis_a361904_R1
