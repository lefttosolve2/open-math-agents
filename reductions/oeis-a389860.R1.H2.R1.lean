import OMAReductions.R_oeis_a389860_R1

/-!
When a three-element totient fibre has integral mean and all its members are
multiples of four, all three must also be multiples of nine. The switch
between 2t and 3t proves this by comparing their contributions modulo three.
Odd-factor substitutions give four necessary divisors when a multiple of nine
has no replacement coprime to three.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H2_R1

private lemma replace_odd_factor {a b t : ℕ} (ht : 0 < t) (hb : 0 < b)
    (ha4 : Nat.Coprime 4 a) (hb3 : ¬ 3 ∣ b) (ht3 : ¬ 3 ∣ t)
    (he : (b * t).totient = (a * t).totient) :
    ∃ z : ℕ, 0 < z ∧ ¬ 3 ∣ z ∧ z.totient = (a * t).totient ∧ (4 ∣ a * t → 4 ∣ z) :=
  ⟨b * t, Nat.mul_pos hb ht, Nat.prime_three.not_dvd_mul hb3 ht3, he,
    fun h => dvd_mul_of_dvd_right (ha4.dvd_of_dvd_mul_left h) b⟩

/-- A multiple of nine can be replaced by a preimage coprime to three,
preserving divisibility by four, unless it contains one of four divisors. -/
theorem nine_alternatives {a : ℕ} (ha : 0 < a) (h9 : 9 ∣ a) :
    (∃ z : ℕ, 0 < z ∧ ¬ 3 ∣ z ∧ z.totient = a.totient ∧ (4 ∣ a → 4 ∣ z)) ∨
      81 ∣ a ∨ 27 * 19 ∣ a ∨ 63 * 37 ∣ a ∨ 9 * 49 * 43 ∣ a := by
  by_cases h81 : 81 ∣ a
  · exact Or.inr (Or.inl h81)
  by_cases h27 : 27 ∣ a
  · obtain ⟨t, rfl⟩ := h27
    by_cases h19 : 19 ∣ t
    · exact Or.inr (Or.inr (Or.inl (Nat.mul_dvd_mul_left 27 h19)))
    have h3 : ¬ 3 ∣ t := by omega
    left
    apply replace_odd_factor (b := 19) (by omega) (by decide) (by decide) (by decide) h3
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 19) h19,
      Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 3),
      show Nat.totient 27 = 18 by decide]
  obtain ⟨t, rfl⟩ := h9
  have h3 : ¬ 3 ∣ t := by omega
  by_cases h7 : 7 ∣ t
  · obtain ⟨u, rfl⟩ := h7
    have hu3 : ¬ 3 ∣ u := fun h => h3 (dvd_mul_of_dvd_right h 7)
    have h9u := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2
    by_cases hu7 : 7 ∣ u
    · by_cases hu43 : 43 ∣ u
      · right; right; right; right
        have h := (by decide : Nat.Coprime 7 43).mul_dvd_of_dvd_of_dvd hu7 hu43
        simpa only [show 9 * 49 * 43 = 9 * (7 * (7 * 43)) by decide, Nat.mul_assoc] using
          (Nat.mul_dvd_mul_left 9 (Nat.mul_dvd_mul_left 7 h))
      left
      rw [show 9 * (7 * u) = 63 * u by omega]
      apply replace_odd_factor (b := 43) (by omega) (by decide) (by decide) (by decide) hu3
      rw [show 63 * u = 9 * (7 * u) by omega, Nat.totient_mul h9u,
        Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 7) hu7,
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) hu43,
        show Nat.totient 9 = 6 by decide]
      omega
    · by_cases hu37 : 37 ∣ u
      · right; right; right; left
        simpa only [show 63 = 9 * 7 by decide, Nat.mul_assoc] using Nat.mul_dvd_mul_left 63 hu37
      left
      rw [show 9 * (7 * u) = 63 * u by omega]
      apply replace_odd_factor (b := 37) (by omega) (by decide) (by decide) (by decide) hu3
      rw [show 63 * u = 9 * (7 * u) by omega, Nat.totient_mul h9u,
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) hu7,
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 37) hu37,
        show Nat.totient 9 = 6 by decide]
      omega
  · left
    apply replace_odd_factor (b := 7) (by omega) (by decide) (by decide) (by decide) h3
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7,
      Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2),
      show Nat.totient 9 = 6 by decide]

private lemma blocker_totient {a : ℕ}
    (h : 81 ∣ a ∨ 27 * 19 ∣ a ∨ 63 * 37 ∣ a ∨ 9 * 49 * 43 ∣ a) : 27 ∣ a.totient := by
  rcases h with h | h | h | h
  · exact (by decide : 27 ∣ Nat.totient 81).trans (Nat.totient_dvd_of_dvd h)
  · apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd h)
    rw [Nat.totient_mul (by decide : Nat.Coprime 27 19)]
    decide
  · apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd h)
    rw [Nat.totient_mul (by decide : Nat.Coprime 63 37)]
    decide
  · apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd ((by decide : 63 * 43 ∣ 9 * 49 * 43).trans h))
    rw [Nat.totient_mul (by decide : Nat.Coprime 63 43)]
    decide

/-- Every totient value not divisible by 27 has a preimage coprime to 3. -/
theorem preimage_avoiding_three (a : ℕ) (hk : ¬ 27 ∣ a.totient) :
    ∃ z : ℕ, 0 < z ∧ ¬ 3 ∣ z ∧ z.totient = a.totient := by
  have ha : 0 < a := by
    by_contra! h
    obtain rfl : a = 0 := by omega
    exact hk (by simp)
  by_cases h9 : 9 ∣ a
  · rcases nine_alternatives ha h9 with ⟨z, hz, h3, he, _⟩ | h
    · exact ⟨z, hz, h3, he⟩
    · exact (hk (blocker_totient h)).elim
  by_cases h3 : 3 ∣ a
  · obtain ⟨t, rfl⟩ := h3
    have ht : ¬ 3 ∣ t := by omega
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three ht]
    by_cases h2 : 2 ∣ t
    · exact ⟨2 * t, by omega, Nat.prime_three.not_dvd_mul (by decide) ht,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2⟩
    · have ho : Odd t := Nat.odd_iff.mpr (by omega)
      refine ⟨4 * t, by omega, Nat.prime_three.not_dvd_mul (by decide) ht, ?_⟩
      rw [Nat.totient_mul (ho.coprime_two_left.pow_left 2), show Nat.totient 4 = 2 by decide]
  · exact ⟨a, ha, h3, rfl⟩

private lemma paired {s : Finset ℕ} {k z : ℕ}
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (h4 : 4 ∣ z) (hz : z ∈ s) (h9 : ¬ 9 ∣ z) :
    ∃ t : ℕ, 0 < t ∧ ¬ 3 ∣ t ∧ 2 * t ∈ s ∧ 3 * t ∈ s ∧ (z = 2 * t ∨ z = 3 * t) := by
  obtain ⟨hp, he⟩ := (hs z).mp hz
  have eqphi (t : ℕ) (ht : 2 ∣ t) (ht3 : ¬ 3 ∣ t) : (2*t).totient = (3*t).totient := by
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two ht,
      Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three ht3]
  by_cases h3 : 3 ∣ z
  · obtain ⟨t, rfl⟩ := h3
    have ht3 : ¬ 3 ∣ t := by omega
    exact ⟨t, by omega, ht3, (hs _).mpr ⟨by omega, (eqphi t (by omega) ht3).trans he⟩,
      hz, Or.inr rfl⟩
  · obtain ⟨t, rfl⟩ := (by omega : 2 ∣ z)
    have ht3 : ¬ 3 ∣ t := by omega
    exact ⟨t, by omega, ht3, hz, (hs _).mpr ⟨by omega, (eqphi t (by omega) ht3).symm.trans he⟩,
      Or.inl rfl⟩

/-- Away from multiples of 27, a two-element integral-mean fibre has the
specific ratio 3/2. Both elements are multiples of four. -/
theorem integral_pair_shape {k : ℕ} (hk : ¬ 27 ∣ k) (s : Finset ℕ)
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) (hc : s.card = 2)
    (hm : 2 ∣ ∑ v ∈ s, v) :
    ∃ t : ℕ, 0 < t ∧ 4 ∣ t ∧ ¬ 3 ∣ t ∧ s = {2*t, 3*t} := by
  obtain ⟨_, hf | ⟨x, y, hx, _, shape, _, _, hset⟩⟩ :=
    OMA.R_oeis_a389860_R1.integral_mean_cases (n := 2) (by decide) s hs hc hm
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have he := ((hs a).mp ha).2
    obtain ⟨z, hz, hz3, hza⟩ := preimage_avoiding_three a (he ▸ hk)
    have hmem := (hs z).mpr ⟨hz, hza.trans he⟩
    obtain ⟨t, ht, ht3, h2, h3, _⟩ := paired hs (hf z hmem) hmem (by omega)
    have htf := hf (3*t) h3
    refine ⟨t, ht, by omega, ht3, ?_⟩
    have hne : 2*t ≠ 3*t := by omega
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, h2, h3]
    · simp [hc, hne]
  · have hxo := Nat.odd_iff.mp hx
    have hxy : x ≠ y := by omega
    have h2y : 2*x ≠ y := by omega
    have hx2 : x ≠ 2*x := by omega
    simp [hset, hx2, hxy, h2y] at hc

/-- The totient divisor contributed by the four prime squares forced by the
ratio 3/2, together with the factor eight in its smaller member. -/
theorem ratio_pair_value {t : ℕ} (h4 : 4 ∣ t) (hq : 59455 ^ 2 ∣ t) :
    9626953600 ∣ (2*t).totient := by
  have hd := Nat.mul_dvd_mul_left 2
    ((by decide : Nat.Coprime 4 (59455 ^ 2)).mul_dvd_of_dvd_of_dvd h4 hq)
  apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd hd)
  rw [show 2 * (4 * 59455 ^ 2) = 8 * (5^2 * (11^2 * (23^2 * 47^2))) by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 (5^2 * (11^2 * (23^2 * 47^2)))),
    Nat.totient_mul (by decide : Nat.Coprime (5^2) (11^2 * (23^2 * 47^2))),
    Nat.totient_mul (by decide : Nat.Coprime (11^2) (23^2 * 47^2)),
    Nat.totient_mul (by decide : Nat.Coprime (23^2) (47^2)),
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 5) 1,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 11) 1,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 23) 1,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 47) 1,
    show Nat.totient 8 = 4 by decide]
  decide

/-- A singleton or a three-member integral-mean fibre of multiples of four
must consist entirely of multiples of nine. -/
theorem all_nine {s : Finset ℕ} {k : ℕ}
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) (hf : ∀ v ∈ s, 4 ∣ v)
    (hc : s.card = 1 ∨ s.card = 3) (hm : s.card = 3 → 3 ∣ ∑ v ∈ s, v) :
    ∀ v ∈ s, 9 ∣ v := by
  intro v hv
  by_contra h9
  obtain ⟨t, ht, ht3, h2t, h3t, _⟩ := paired hs (hf v hv) hv h9
  have hab : 2*t ≠ 3*t := by omega
  rcases hc with hc | hc
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
    simp only [hu, Finset.mem_singleton] at h2t h3t
    omega
  have hb : 3*t ∈ s.erase (2*t) := Finset.mem_erase.mpr ⟨hab.symm, h3t⟩
  have hc1 : ((s.erase (2*t)).erase (3*t)).card = 1 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem h2t, hc]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
  have hum : u ∈ (s.erase (2*t)).erase (3*t) := by simp [hu]
  obtain ⟨hub, hum'⟩ := Finset.mem_erase.mp hum
  obtain ⟨hua, hus⟩ := Finset.mem_erase.mp hum'
  have hset : s = {2*t, 3*t, u} := calc
    s = insert (2*t) (s.erase (2*t)) := (Finset.insert_erase h2t).symm
    _ = insert (2*t) (insert (3*t) ((s.erase (2*t)).erase (3*t))) := by rw [Finset.insert_erase hb]
    _ = _ := by rw [hu]
  have hsum := hm hc
  simp [hset, hab, hua.symm, hub.symm] at hsum
  have hu3 : ¬ 3 ∣ u := by omega
  obtain ⟨r, _, _, _, h3r, hur⟩ := paired hs (hf u hus) hus (by omega)
  simp only [hset, Finset.mem_insert, Finset.mem_singleton] at h3r
  omega

/-- A counterexample of odd multiplicity in the original problem must have
its totient divisible by 27. -/
theorem integral_mean_forces_twenty_seven {n k : ℕ} (hn : n = 1 ∨ n = 3)
    (s : Finset ℕ) (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (hc : s.card = n) (hm : n ∣ ∑ v ∈ s, v) : 27 ∣ k := by
  obtain ⟨_, hf | ⟨x, y, hx, hy, shape, _, hyk, hset⟩⟩ :=
    OMA.R_oeis_a389860_R1.integral_mean_cases (by omega) s hs hc hm
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have ht9 := all_nine hs hf (by omega) (by intro h; simpa only [← hc, h] using hm) t ht
    obtain ⟨hp, he⟩ := (hs t).mp ht
    rcases nine_alternatives hp ht9 with ⟨z, hz, hz3, heq, _⟩ | h
    · have h9z := all_nine hs hf (by omega) (by intro h; simpa only [← hc, h] using hm)
        z ((hs z).mpr ⟨hz, heq.trans he⟩)
      omega
    · exact he ▸ blocker_totient h
  · rcases nine_alternatives hy (by omega : 9 ∣ y) with ⟨z, hz, hz3, he, h4⟩ | h
    · have hz4 := h4 (by omega)
      have hmem := (hs z).mpr ⟨hz, he.trans hyk⟩
      simp only [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hxo := Nat.odd_iff.mp hx
      omega
    · exact hyk ▸ blocker_totient h

/-- Exclude a three-member fibre when all its members are multiples of 108. -/
def H1 : Prop := ∀ k : ℕ, 27 ∣ k → ∀ s : Finset ℕ,
  (∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) → (∀ v ∈ s, 108 ∣ v) → s.card ≠ 3

/-- Exclude three members when all are multiples of 36 and a member with
exactly two factors of three contains one of the forced odd divisors. -/
def H2 : Prop := ∀ k : ℕ, 27 ∣ k → ∀ s : Finset ℕ,
  (∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) → (∀ v ∈ s, 36 ∣ v) →
  (∃ a ∈ s, ¬ 27 ∣ a ∧ (63 * 37 ∣ a ∨ 9 * 49 * 43 ∣ a)) → s.card ≠ 3

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1.H2 := by
  intro high exactNine k _ s hs hc hf hm
  have h9 := all_nine hs hf (Or.inr hc) (fun _ => hm)
  have h36 (a : ℕ) (ha : a ∈ s) := (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd
    (hf a ha) (h9 a ha)
  have hk := integral_mean_forces_twenty_seven (Or.inr rfl) s hs hc hm
  by_cases hall : ∀ a ∈ s, 27 ∣ a
  · exact high k hk s hs (fun a ha => (by decide : Nat.Coprime 4 27).mul_dvd_of_dvd_of_dvd
      (hf a ha) (hall a ha)) hc
  push Not at hall
  obtain ⟨a, ha, ha27⟩ := hall
  obtain ⟨hp, he⟩ := (hs a).mp ha
  rcases nine_alternatives hp (h9 a ha) with ⟨z, hz, hz3, heq, _⟩ | h
  · have hn := h9 z ((hs z).mpr ⟨hz, heq.trans he⟩)
    omega
  · exact exactNine k hk s hs h36 ⟨a, ha, ha27, by omega⟩ hc

end OMA.R_oeis_a389860_R1_H2_R1
