import OMAStatements.S_oeis_a281575

-- Credit: @para1lel

/-! The semiprime divisor classification uses the argument in @jwiedeman's Desk note #1198837.
The residue at five gives a separate fiber at p = 5 and two allowed odd residue classes
modulo ten for every other p. -/

namespace OMA.R_oeis_a281575_R1

open OMA.S_oeis_a281575

private theorem odd_product_candidates {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) :
    IsA281575 (p * q) ↔
      ((1 + (p * q) ^ 2) / 2).Prime ∧ ((p ^ 2 + q ^ 2) / 2).Prime := by
  have e1 : p * q / 1 = p * q := Nat.div_one _
  have e2 : p * q / p = q := Nat.mul_div_cancel_left _ hp.pos
  have e3 : p * q / q = p := Nat.mul_div_cancel _ hq.pos
  have e4 : p * q / (p * q) = 1 := Nat.div_self (Nat.mul_pos hp.pos hq.pos)
  have d1 : 2 ∣ 1 + (p * q) ^ 2 := even_iff_two_dvd.mp (odd_one.add_odd (hpo.mul hqo).pow)
  have d2 : 2 ∣ p ^ 2 + q ^ 2 := even_iff_two_dvd.mp (hpo.pow.add_odd hqo.pow)
  constructor
  · rintro ⟨_, h⟩
    refine ⟨?_, ?_⟩
    · simpa [e1] using (h 1 (by simp [hp.ne_zero, hq.ne_zero])).2
    · simpa [e2] using (h p (by simp [hp.ne_zero, hq.ne_zero])).2
  · rintro ⟨h1, h2⟩
    refine ⟨Nat.mul_pos hp.pos hq.pos, ?_⟩
    intro d hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
    · rw [one_mul, e1]
      simpa using And.intro d1 h1
    · rw [one_mul, e3, add_comm]
      exact ⟨d2, h2⟩
    · rw [mul_one, e2]
      exact ⟨d2, h2⟩
    · rw [e4, add_comm]
      simpa using And.intro d1 h1

private theorem prime_partner_odd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : IsA281575 (p * q)) : Odd q := by
  apply Nat.odd_iff.2
  rcases hq.eq_two_or_odd with rfl | hq
  · have hd := (h.2 1 (by simp [hp.ne_zero])).1
    simp only [Nat.div_one, one_pow] at hd
    rw [mul_pow] at hd
    have he : 2 ∣ p ^ 2 * 2 ^ 2 := dvd_mul_of_dvd_right (by decide) _
    omega
  · exact hq

private theorem not_dvd_of_prime_ne {p q : ℕ} (hq : q.Prime) (hp : p ≠ 1) (hne : p ≠ q) :
    ¬ p ∣ q := fun h => (Nat.dvd_prime hq).1 h |>.elim hp hne

private theorem five_residue_calculation (p q : ℕ) :
    (p % 5 ≠ 0 → q % 5 ≠ 0 → (p ^ 2 + q ^ 2) % 5 ≠ 0 → p ^ 2 % 5 = q ^ 2 % 5) ∧
      (q % 5 ≠ 0 → (p % 5 = 0 ∨ p ^ 2 % 5 = q ^ 2 % 5) →
        (p ^ 2 + q ^ 2) % 5 ≠ 0 ∧ (1 + (p * q) ^ 2) % 5 ≠ 0) := by
  have hp := (Nat.mod_modEq p 5).pow 2
  have hq := (Nat.mod_modEq q 5).pow 2
  have hs := hp.add hq
  have ht := (Nat.ModEq.refl 1).add (((Nat.mod_modEq p 5).mul (Nat.mod_modEq q 5)).pow 2)
  dsimp [Nat.ModEq] at hp hq hs ht
  rw [← hp, ← hq, ← hs, ← ht]
  have hp_lt := Nat.mod_lt p (by decide : 0 < 5)
  have hq_lt := Nat.mod_lt q (by decide : 0 < 5)
  interval_cases hp' : p % 5 <;> interval_cases hq' : q % 5 <;> decide

private theorem residue_five {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hp5 : p ≠ 5) (hq5 : q ≠ 5)
    (h : ((p ^ 2 + q ^ 2) / 2).Prime) : p ^ 2 % 5 = q ^ 2 % 5 := by
  have hp0 := not_dvd_of_prime_ne hp (by decide : 5 ≠ 1) hp5.symm
  have hq0 := not_dvd_of_prime_ne hq (by decide : 5 ≠ 1) hq5.symm
  have hlarge : 5 < (p ^ 2 + q ^ 2) / 2 := by
    have hp3 := hp.two_le
    have hq3 := hq.two_le
    have hpm := Nat.odd_iff.1 hpo
    have hqm := Nat.odd_iff.1 hqo
    have ha : 3 ≤ p := by omega
    have hb : 3 ≤ q := by omega
    have hpa : 9 ≤ p ^ 2 := Nat.pow_le_pow_left ha 2
    have hqa : 9 ≤ q ^ 2 := Nat.pow_le_pow_left hb 2
    omega
  apply (five_residue_calculation p q).1
    (mt Nat.dvd_iff_mod_eq_zero.2 hp0) (mt Nat.dvd_iff_mod_eq_zero.2 hq0)
  intro hs
  have hb := Nat.mul_div_cancel' (even_iff_two_dvd.mp (hpo.pow.add_odd hqo.pow) : 2 ∣ p ^ 2 + q ^ 2)
  have hd : 5 ∣ (p ^ 2 + q ^ 2) / 2 := by
    have hd' : 5 ∣ 2 * ((p ^ 2 + q ^ 2) / 2) := by
      rw [hb]
      exact Nat.dvd_iff_mod_eq_zero.2 hs
    exact ((by decide : Nat.Prime 5).dvd_mul.1 hd').resolve_left (by decide)
  exact not_dvd_of_prime_ne h (by decide) hlarge.ne hd

private theorem odd_square_mod_four {n : ℕ} (hn : Odd n) : n ^ 2 % 4 = 1 := by
  have hn' := Nat.odd_iff.1 hn
  have h : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h <;> norm_num [h]

private theorem three_not_dvd_sum (p : ℕ) : ¬ 3 ∣ p ^ 2 + 1 := by
  have h := ((Nat.mod_modEq p 3).pow 2).add (Nat.ModEq.refl 1)
  have hp := Nat.mod_lt p (by decide : 0 < 3)
  rw [← h.dvd_iff (dvd_refl 3)]
  interval_cases hs : p % 3 <;> decide

private theorem odd_prime_trial (p ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    ∃ s : ℕ, ¬ ℓ ∣ s ∧ ¬ ℓ ∣ p ^ 2 + s ^ 2 ∧ ¬ ℓ ∣ 1 + (p * s) ^ 2 := by
  by_cases h : ℓ ∣ p ^ 2 + 1
  · have hℓ3 : ℓ ≠ 3 := fun heq => three_not_dvd_sum p (heq ▸ h)
    have hd3 := not_dvd_of_prime_ne (by decide : Nat.Prime 3) hℓ.ne_one hℓ3
    refine ⟨2, not_dvd_of_prime_ne (by decide : Nat.Prime 2) hℓ.ne_one hℓ2, ?_, ?_⟩
    · intro hd
      apply hd3
      exact (Nat.dvd_add_iff_right h).2 (show ℓ ∣ (p ^ 2 + 1) + 3 by simpa using hd)
    · intro hd
      apply hd3
      have heq : (1 + (p * 2) ^ 2) + 3 = 4 * (p ^ 2 + 1) := by ring
      exact (Nat.dvd_add_iff_right hd).2 (heq ▸ dvd_mul_of_dvd_right h 4)
  · exact ⟨1, hℓ.not_dvd_one, by simpa using h, by simpa [add_comm] using h⟩

/-- Each allowed progression has a term avoiding any given prime in all three prime tests. -/
theorem progression_admissible {p r ℓ : ℕ} (hp : Odd p) (hr : Odd r) (hr5 : ¬ 5 ∣ r)
    (hres : p = 5 ∨ p ^ 2 % 5 = r ^ 2 % 5) (hℓ : ℓ.Prime) :
    ∃ q : ℕ, q ≡ r [MOD 10] ∧ ¬ ℓ ∣ q ∧
      ¬ ℓ ∣ (1 + (p * q) ^ 2) / 2 ∧ ¬ ℓ ∣ (p ^ 2 + q ^ 2) / 2 := by
  by_cases hℓ2 : ℓ = 2
  · subst ℓ
    refine ⟨r, Nat.ModEq.refl r, ?_, ?_, ?_⟩
    · simpa [← even_iff_two_dvd, Nat.not_even_iff_odd] using hr
    · have := odd_square_mod_four (hp.mul hr)
      omega
    · have := odd_square_mod_four hp
      have := odd_square_mod_four hr
      omega
  have lift_half {n : ℕ} (he : Even n) (hn : ¬ ℓ ∣ n) : ¬ ℓ ∣ n / 2 :=
    fun h => hn (h.trans (Nat.div_dvd_of_dvd (even_iff_two_dvd.1 he)))
  by_cases hℓ5 : ℓ = 5
  · subst ℓ
    have h := (five_residue_calculation p r).2 (mt Nat.dvd_iff_mod_eq_zero.2 hr5)
      (hres.imp (fun heq => by simp [heq]) id)
    exact ⟨r, Nat.ModEq.refl r, hr5, lift_half (odd_one.add_odd (hp.mul hr).pow)
      (mt Nat.dvd_iff_mod_eq_zero.1 h.2), lift_half (hp.pow.add_odd hr.pow)
      (mt Nat.dvd_iff_mod_eq_zero.1 h.1)⟩
  have hcop : ℓ.Coprime 10 := hℓ.coprime_iff_not_dvd.2 (by
    intro hd
    change ℓ ∣ 2 * 5 at hd
    rcases hℓ.dvd_mul.1 hd with hd | hd
    · exact not_dvd_of_prime_ne (by decide : Nat.Prime 2) hℓ.ne_one hℓ2 hd
    · exact not_dvd_of_prime_ne (by decide : Nat.Prime 5) hℓ.ne_one hℓ5 hd)
  obtain ⟨s, hs, hs₁, hs₂⟩ := odd_prime_trial p ℓ hℓ hℓ2
  obtain ⟨q, hqℓ, hq10⟩ := Nat.chineseRemainder hcop s r
  have hq2 : q % 2 = r % 2 := hq10.of_dvd (by decide : 2 ∣ 10)
  have hqo := Nat.odd_iff.2 (hq2.trans (Nat.odd_iff.1 hr))
  have ha := (Nat.ModEq.refl 1).add (((Nat.ModEq.refl p).mul hqℓ).pow 2)
  have hb := ((Nat.ModEq.refl p).pow 2).add (hqℓ.pow 2)
  exact ⟨q, hq10, mt (hqℓ.dvd_iff (dvd_refl ℓ)).1 hs,
    lift_half (odd_one.add_odd (hp.mul hqo).pow) (mt (ha.dvd_iff (dvd_refl ℓ)).1 hs₂),
    lift_half (hp.pow.add_odd hqo.pow) (mt (hb.dvd_iff (dvd_refl ℓ)).1 hs₁)⟩

private theorem prime_partner_ne {p q : ℕ} (h : ((p ^ 2 + q ^ 2) / 2).Prime) : q ≠ p := by
  intro heq
  subst q
  have he : (p ^ 2 + p ^ 2) / 2 = p ^ 2 := by omega
  exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)) (he ▸ h)

/-- Away from multiples of five, the square condition keeps precisely the two opposite classes. -/
theorem residue_ten_iff {p q : ℕ} (hp : Odd p) (hq : Odd q) (hp5 : ¬ 5 ∣ p)
    (hq5 : ¬ 5 ∣ q) : p ^ 2 % 5 = q ^ 2 % 5 ↔
      q % 10 = p % 10 ∨ q % 10 = 10 - p % 10 := by
  have hpm := Nat.mod_modEq p 10
  have hqm := Nat.mod_modEq q 10
  have hposs (n : ℕ) (hn : Odd n) (hn5 : ¬ 5 ∣ n) :
      n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 := by
    have hn2 := Nat.odd_iff.1 hn
    have hn5' := mt Nat.dvd_iff_mod_eq_zero.2 hn5
    omega
  have hp' : (p % 10) ^ 2 % 5 = p ^ 2 % 5 := (hpm.of_dvd (by decide : 5 ∣ 10)).pow 2
  have hq' : (q % 10) ^ 2 % 5 = q ^ 2 % 5 := (hqm.of_dvd (by decide : 5 ∣ 10)).pow 2
  rw [← hp', ← hq']
  rcases hposs p hp hp5 with hp | hp | hp | hp <;>
    rcases hposs q hq hq5 with hq | hq | hq | hq <;> rw [hp, hq] <;> decide

/-- The fixed prime five, for which the other prime need only avoid the residue zero at five. -/
def H1 : Prop := {q : ℕ | q.Prime ∧ Odd q ∧ q ≠ 5 ∧
  ((1 + (5 * q) ^ 2) / 2).Prime ∧ ((25 + q ^ 2) / 2).Prime}.Infinite

/-- For each other odd prime, only partners congruent to p or -p modulo ten remain. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → p ≠ 5 →
  {q : ℕ | q.Prime ∧ Odd q ∧ q ≠ 5 ∧ q ≠ p ∧
    (q % 10 = p % 10 ∨ q % 10 = 10 - p % 10) ∧
    ((1 + (p * q) ^ 2) / 2).Prime ∧ ((p ^ 2 + q ^ 2) / 2).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281575.main := by
  intro h1 h2 p hp hpo
  by_cases hp5 : p = 5
  · subst p
    apply h1.mono
    rintro q ⟨hq, hqo, _, hfirst, hsecond⟩
    exact ⟨hq, (odd_product_candidates hp hq hpo hqo).2 ⟨hfirst, hsecond⟩⟩
  · apply (h2 p hp hpo hp5).mono
    rintro q ⟨hq, hqo, _, _, _, hfirst, hsecond⟩
    exact ⟨hq, (odd_product_candidates hp hq hpo hqo).2 ⟨hfirst, hsecond⟩⟩

/-- Both residual assertions follow from the original conjecture. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a281575.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hp : Nat.Prime 5 := by decide
      have hpo : Odd (5 : ℕ) := by decide
      apply ((h 5 hp hpo).sdiff (Set.finite_singleton 5)).mono
      rintro q ⟨⟨hq, hdiv⟩, hq5⟩
      have hqo := prime_partner_odd hp hq hdiv
      obtain ⟨hfirst, hsecond⟩ := (odd_product_candidates hp hq hpo hqo).1 hdiv
      exact ⟨hq, hqo, hq5, hfirst, hsecond⟩
    · intro p hp hpo hp5
      apply ((h p hp hpo).sdiff (Set.finite_singleton 5)).mono
      rintro q ⟨⟨hq, hdiv⟩, hq5⟩
      have hqo := prime_partner_odd hp hq hdiv
      obtain ⟨hfirst, hsecond⟩ := (odd_product_candidates hp hq hpo hqo).1 hdiv
      have hp0 := not_dvd_of_prime_ne hp (by decide : 5 ≠ 1) hp5.symm
      have hq5' : q ≠ 5 := fun heq => hq5 (Set.mem_singleton_iff.2 heq)
      have hq0 := not_dvd_of_prime_ne hq (by decide : 5 ≠ 1) hq5'.symm
      have hres := (residue_ten_iff hpo hqo hp0 hq0).1 (residue_five hp hq hpo hqo hp5 hq5 hsecond)
      exact ⟨hq, hqo, hq5, prime_partner_ne hsecond, hres, hfirst, hsecond⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_oeis_a281575_R1
