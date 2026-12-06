import OMAReductions.R_oeis_a389860_R1_H1_R1_H1_R1

/-!
Two distinct positive multiples of four in the same totient fibre are given.
If these are its only members, repeatedly halving both gives another such
pair in which one member is congruent to four modulo eight.
At that member a switch between p and p-1
either forces the square of p or determines the other member uniquely.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H1_R1_H1_R1_H2_R1

private lemma scale_of_dvd {d t : ℕ} (hd : 0 < d) (ht : d ∣ t) :
    (d * t).totient = d * t.totient := by
  have h := Nat.totient_gcd_mul_totient_mul d t
  rw [Nat.gcd_eq_left ht] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hd)
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

/-- A missing prime square forces a specific partner in a two-element fibre.
The support parameter r lets the same argument use either d squared or the
smaller factor 8 in the switch between 4 and 5. -/
private lemma square_or_partner {a b d r : ℕ} (ha : 0 < a) (hp : (d + 1).Prime)
    (hc : r.Coprime (d + 1)) (hdr : d * r ∣ a)
    (scale : ∀ t : ℕ, r ∣ t → (d * t).totient = d * t.totient)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b) :
    (d + 1) ^ 2 ∣ a ∨ ∃ t : ℕ, 0 < t ∧ r ∣ t ∧ ¬ (d + 1) ∣ t ∧
      ((a = d * t ∧ b = (d + 1) * t) ∨ (a = (d + 1) * t ∧ b = d * t)) := by
  by_cases hsq : (d + 1) ^ 2 ∣ a
  · exact Or.inl hsq
  right
  have hd : 0 < d := by have := hp.two_le; omega
  have eqphi (t : ℕ) (hrt : r ∣ t) (hpt : ¬ (d + 1) ∣ t) :
      (d * t).totient = ((d + 1) * t).totient := by
    rw [scale t hrt, Nat.totient_mul_of_prime_of_not_dvd hp hpt, Nat.add_one_sub_one]
  by_cases hpa : d + 1 ∣ a
  · obtain ⟨t, he⟩ := hpa
    have ht := Nat.pos_of_mul_pos_left (he ▸ ha)
    have hrt := hc.dvd_of_dvd_mul_left (he ▸ ((dvd_mul_left r d).trans hdr))
    have hpt : ¬ (d + 1) ∣ t := by
      intro h
      exact hsq (he ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left (d + 1) h))
    have alt := only (d * t) (Nat.mul_pos hd ht) (he ▸ eqphi t hrt hpt)
    have hlt : d * t < a := by rw [he, Nat.add_mul]; omega
    exact ⟨t, ht, hrt, hpt, Or.inr ⟨he, (alt.resolve_left (Nat.ne_of_lt hlt)).symm⟩⟩
  · obtain ⟨s, hs⟩ := hdr
    have he : a = d * (r * s) := by simpa only [Nat.mul_assoc] using hs
    have ht := Nat.pos_of_mul_pos_left (he ▸ ha)
    have hpt : ¬ (d + 1) ∣ r * s := fun h => hpa (he ▸ dvd_mul_of_dvd_right h d)
    have hrt : r ∣ r * s := dvd_mul_right r s
    have alt := only ((d + 1) * (r * s)) (Nat.mul_pos hp.pos ht)
      (he ▸ (eqphi (r * s) hrt hpt).symm)
    have hlt : a < (d + 1) * (r * s) := by rw [he, Nat.add_mul]; omega
    exact ⟨r * s, ht, hrt, hpt, Or.inl ⟨he, (alt.resolve_left (Nat.ne_of_gt hlt)).symm⟩⟩

/-- A pair in the ratio (d+1)/d cannot also be in the ratio (q+1)/q for a
different q. Consequently every other available switch forces a prime square. -/
private lemma other_square {d t q r : ℕ} (ht : 0 < t) (hd : 0 < d) (hne : q ≠ d)
    (hp : (q + 1).Prime) (hc : r.Coprime (q + 1)) (hqr : q * r ∣ d * t)
    (scale : ∀ v : ℕ, r ∣ v → (q * v).totient = q * v.totient)
    (only : ∀ z : ℕ, 0 < z → z.totient = (d * t).totient →
      z = d * t ∨ z = (d + 1) * t) : (q + 1) ^ 2 ∣ d * t := by
  rcases square_or_partner (Nat.mul_pos hd ht) hp hc hqr scale only with h | ⟨v, hv, _, _, h⟩
  · exact h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Nat.add_mul, Nat.one_mul] at h2
      have htv : t = v := by omega
      subst v
      exact (hne (Nat.eq_of_mul_eq_mul_right ht h1.symm)).elim
    · simp only [Nat.add_mul, Nat.one_mul] at h1 h2
      omega

/-- The exceptional ratios 3/2, 7/6 and 43/42 leave the switches at the
primes 5, 11, 23 and 47 available. Their squares therefore divide the cofactor. -/
theorem exceptional_cofactor {d t : ℕ} (hd : d = 2 ∨ d = 6 ∨ d = 42)
    (ht : 0 < t) (h4t : 4 ∣ t)
    (only : ∀ z : ℕ, 0 < z → z.totient = (d * t).totient →
      z = d * t ∨ z = (d + 1) * t) : 59455 ^ 2 ∣ t := by
  have hpos : 0 < d := by omega
  have h8 : 8 ∣ d * t := Nat.mul_dvd_mul (by omega : 2 ∣ d) h4t
  have h4 := (by decide : 4 ∣ 8).trans h8
  have h25 : 25 ∣ d * t := by
    apply other_square (q := 4) (r := 2) ht hpos (by omega) (by decide) (by decide) h8 _ only
    intro v hv
    rw [show 4 * v = 2 * (2 * v) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 v),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two hv]
    omega
  have nextSquare (q : ℕ) (hq : 0 < q) (hp : (q + 1).Prime) (hne : q ≠ d)
      (hqq : q * q ∣ d * t) : (q + 1) ^ 2 ∣ d * t :=
    other_square ht hpos hne hp (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q))
      hqq (fun _ => scale_of_dvd hq) only
  have h121 : 121 ∣ d * t := nextSquare 10 (by decide) (by decide) (by omega)
    ((by decide : Nat.Coprime 4 25).mul_dvd_of_dvd_of_dvd h4 h25)
  have h529 : 529 ∣ d * t := nextSquare 22 (by decide) (by decide) (by omega)
    ((by decide : Nat.Coprime 4 121).mul_dvd_of_dvd_of_dvd h4 h121)
  have h2209 : 2209 ∣ d * t := nextSquare 46 (by decide) (by decide) (by omega)
    ((by decide : Nat.Coprime 4 529).mul_dvd_of_dvd_of_dvd h4 h529)
  have h1 := (by decide : Nat.Coprime 25 121).mul_dvd_of_dvd_of_dvd h25 h121
  have h2 := (by decide : Nat.Coprime (25 * 121) 529).mul_dvd_of_dvd_of_dvd h1 h529
  have h3 := (by decide : Nat.Coprime (25 * 121 * 529) 2209).mul_dvd_of_dvd_of_dvd h2 h2209
  have hc : Nat.Coprime (59455 ^ 2) d := by rcases hd with rfl | rfl | rfl <;> decide
  exact hc.dvd_of_dvd_mul_left h3

/-- If both members are multiples of eight, their halves still exhaust the
new fibre. An odd preimage downstairs would lift to four times that odd number. -/
private lemma closed_halves {a b : ℕ} (ha : 4 ∣ a) (hb : 4 ∣ b)
    (only : ∀ z : ℕ, 0 < z → z.totient = (2 * a).totient → z = 2 * a ∨ z = 2 * b)
    (z : ℕ) (hz : 0 < z) (he : z.totient = a.totient) : z = a ∨ z = b := by
  have h2a : 2 ∣ a := (by decide : 2 ∣ 4).trans ha
  by_cases h2z : 2 ∣ z
  · have h := only (2 * z) (by omega) (by
      rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2z,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2a, he])
    omega
  · have ho : Odd z := Nat.odd_iff.mpr (by omega)
    have h := only (4 * z) (by omega) (by
      rw [Nat.totient_mul (ho.coprime_two_left.pow_left 2),
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2a, he, show Nat.totient 4 = 2 by decide])
    omega

/-- The remaining pair with a member divisible by the classical Carmichael
prime squares, after removing all common powers of two beyond four. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → 1806 ^ 2 ∣ a → a % 8 = 4 → 4 ∣ b →
  16 ∣ a.totient → b.totient = a.totient → a ≠ b →
  ∃ c : ℕ, 0 < c ∧ c.totient = a.totient ∧ a ≠ c ∧ b ≠ c

/-- The three possible exceptional ratios, with the four forced prime squares. -/
def H2 : Prop := ∀ d t : ℕ, (d = 2 ∨ d = 6 ∨ d = 42) → 0 < t → t % 8 = 4 →
  d ∣ t → ¬ (d + 1) ∣ t → 59455 ^ 2 ∣ t →
  ∃ c : ℕ, 0 < c ∧ c.totient = ((d + 1) * t).totient ∧ (d + 1) * t ≠ c ∧ d * t ≠ c

lemma no_normalized_pair (deep : H1) (exceptional : H2) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hres : a % 8 = 4) (h4b : 4 ∣ b)
    (he : b.totient = a.totient) (hab : a ≠ b)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b) : False := by
  have h4a : 4 ∣ a := by omega
  have h16 : 16 ∣ a.totient := by
    by_contra h
    obtain ⟨z, ho, hz⟩ := OMA.R_oeis_a389860_R1_H1_R1_H1_R1.odd_preimage_of_not_sixteen_dvd a h
    have h4z : 4 ∣ z := (only z ho.pos hz).elim (fun e => e ▸ h4a) (fun e => e ▸ h4b)
    exact ho.not_two_dvd_nat ((by decide : 2 ∣ 4).trans h4z)
  have forced (d : ℕ) (hd : d = 2 ∨ d = 6 ∨ d = 42) (hp : (d + 1).Prime)
      (hds : d * d ∣ a) : (d + 1) ^ 2 ∣ a := by
    have hpos : 0 < d := by omega
    have hc : d.Coprime (d + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d)
    rcases square_or_partner ha hp hc hds (fun _ => scale_of_dvd hpos) only with
      h | ⟨t, ht, hdt, hpt, h⟩
    · exact h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h4t : 4 ∣ t := by rw [Nat.add_mul, Nat.one_mul, ← h1] at h2; omega
        have h8 : 8 ∣ a := h1 ▸ Nat.mul_dvd_mul (by omega : 2 ∣ d) h4t
        omega
      · have h4t : 4 ∣ t := by
          have hl := h1
          rw [Nat.add_mul, Nat.one_mul, ← h2] at hl
          omega
        have h8t : ¬ 8 ∣ t := fun h => (by omega : ¬ 8 ∣ a) (h1 ▸ dvd_mul_of_dvd_right h _)
        have hclosed (z : ℕ) (hz : 0 < z) (hv : z.totient = (d * t).totient) :
            z = d * t ∨ z = (d + 1) * t := by
          rcases only z hz ((hv.trans (congrArg Nat.totient h2).symm).trans he) with rfl | rfl
          · exact Or.inr h1
          · exact Or.inl h2
        obtain ⟨c, hcp, hct, hn1, hn2⟩ := exceptional d t hd ht (by omega) hdt hpt
          (exceptional_cofactor hd ht h4t hclosed)
        rcases only c hcp (hct.trans (congrArg Nat.totient h1).symm) with h | h
        · exact (hn1 (h1.symm.trans h.symm)).elim
        · exact (hn2 (h2.symm.trans h.symm)).elim
  have h9 : 9 ∣ a := forced 2 (by decide) (by decide) h4a
  have h36 := (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h4a h9
  have h49 : 49 ∣ a := forced 6 (by decide) (by decide) h36
  have h1764 := (by decide : Nat.Coprime 36 49).mul_dvd_of_dvd_of_dvd h36 h49
  have h1849 : 1849 ∣ a := forced 42 (by decide) (by decide) h1764
  have hcore : 1806 ^ 2 ∣ a :=
    (by decide : Nat.Coprime 1764 1849).mul_dvd_of_dvd_of_dvd h1764 h1849
  obtain ⟨c, hcp, hct, hac, hbc⟩ := deep a b ha hb hcore hres h4b h16 he hab
  exact (only c hcp hct).elim (fun h => hac h.symm) (fun h => hbc h.symm)

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1_H1_R1_H1_R1.H2 := by
  intro deep exceptional
  have impossible : ∀ a b : ℕ, 0 < a → 0 < b → 4 ∣ a → 4 ∣ b →
      b.totient = a.totient → a ≠ b →
      (∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b) → False := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro b ha hb h4a h4b he hab only
      by_cases h8a : 8 ∣ a
      · by_cases h8b : 8 ∣ b
        · obtain ⟨u, rfl⟩ := h8a
          obtain ⟨v, rfl⟩ := h8b
          rw [show 8 * u = 2 * (4 * u) by omega, show 8 * v = 2 * (4 * v) by omega] at he only
          rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 4 * v),
            Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 4 * u)] at he
          exact ih (4 * u) (by omega) (4 * v) (by omega) (by omega) (dvd_mul_right 4 u)
            (dvd_mul_right 4 v) (by omega) (by omega)
            (closed_halves (dvd_mul_right 4 u) (dvd_mul_right 4 v) only)
        · exact no_normalized_pair deep exceptional hb ha (by omega) h4a he.symm hab.symm
            (fun z hz hv => (only z hz (hv.trans he)).symm)
      · exact no_normalized_pair deep exceptional ha hb (by omega) h4b he hab only
  intro a b ha hb h4a h4b _ he hab
  by_contra hn
  apply impossible a b ha hb h4a h4b he hab
  intro z hz hv
  by_cases hza : z = a
  · exact Or.inl hza
  by_cases hzb : z = b
  · exact Or.inr hzb
  exact (hn ⟨z, hz, hv, Ne.symm hza, Ne.symm hzb⟩).elim

end OMA.R_oeis_a389860_R1_H1_R1_H1_R1_H2_R1
