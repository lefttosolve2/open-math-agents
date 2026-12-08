import OMAReductions.R_oeis_a075788_R1_H3_R1

-- Proof of oeis-a075788.R1.H3.R1.H1

section MordellHelpers

private lemma nat_mod_of_zmod {y m r : ℕ} (hr : r < m) (h : (y : ZMod m) = (r : ℕ)) :
    y % m = r := by
  have : NeZero m := ⟨by omega⟩
  have hv := congr_arg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hv
  exact hv

private lemma jacobiSym_obstruction
    (D A : ℤ) (c X L : ℤ) (Q : ℕ)
    (hQ_pos : 0 < Q)
    (h_eq : c * X ^ 2 - D * A ^ 2 = L * (Q : ℤ))
    (h_dvd_D : ∀ p : ℕ, p.Prime → p ∣ Q → jacobiSym (c * D) p ≠ 0)
    (h_dvd_A : ∀ p : ℕ, p.Prime → p ∣ Q → (p : ℤ) ∣ A → jacobiSym (c * D) p = 1)
    (h_neg : jacobiSym (c * D) Q = -1) : False := by
  have hQ_all : ∀ p : ℕ, p.Prime → p ∣ Q → jacobiSym (c * D) p = 1 := by
    intro p hp hpQ
    by_cases hA : (p : ℤ) ∣ A
    · exact h_dvd_A p hp hpQ hA
    · have : Fact p.Prime := ⟨hp⟩
      have hAz : (A : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hdiv : ((p : ℤ) ∣ c * X ^ 2 - D * A ^ 2) := by
        obtain ⟨q, hq⟩ := hpQ
        refine ⟨L * (q : ℤ), ?_⟩
        rw [h_eq, hq]
        push_cast
        ring
      have hmod : ((c * X ^ 2 - D * A ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
      have hsq : IsSquare (((c * D : ℤ) : ZMod p)) := by
        refine ⟨(c : ZMod p) * (X : ZMod p) * (A : ZMod p)⁻¹, ?_⟩
        push_cast at hmod ⊢
        have hcx : (c : ZMod p) * (X : ZMod p) ^ 2 = (D : ZMod p) * (A : ZMod p) ^ 2 :=
          sub_eq_zero.mp hmod
        symm
        calc
          ((c : ZMod p) * (X : ZMod p) * (A : ZMod p)⁻¹) *
              ((c : ZMod p) * (X : ZMod p) * (A : ZMod p)⁻¹)
              = ((c : ZMod p) * ((c : ZMod p) * (X : ZMod p) ^ 2)) * ((A : ZMod p)⁻¹ ^ 2) := by
                ring
          _ = ((c : ZMod p) * ((D : ZMod p) * (A : ZMod p) ^ 2)) * ((A : ZMod p)⁻¹ ^ 2) := by
                rw [hcx]
          _ = (c : ZMod p) * (D : ZMod p) * ((A : ZMod p) * (A : ZMod p)⁻¹) ^ 2 := by ring
          _ = (c : ZMod p) * (D : ZMod p) := by rw [mul_inv_cancel₀ hAz, one_pow, mul_one]
      have hne_neg : jacobiSym (c * D) p ≠ -1 :=
        mt ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp (not_not.mpr hsq)
      have hne_zero : jacobiSym (c * D) p ≠ 0 := h_dvd_D p hp hpQ
      rcases jacobiSym.trichotomy (c * D) p with h0 | h1 | hneg
      · exact (hne_zero h0).elim
      · exact h1
      · exact (hne_neg hneg).elim
  have hprod : jacobiSym (c * D) Q = 1 := by
    have hf0 : ∀ p ∈ Q.primeFactorsList, p ≠ 0 :=
      fun p hp => (Nat.pos_of_mem_primeFactorsList hp).ne'
    conv_lhs => rw [← Nat.prod_primeFactorsList hQ_pos.ne', jacobiSym.list_prod_right hf0]
    refine List.prod_eq_one ?_
    intro z hz
    rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
    exact hQ_all p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  rw [hprod] at h_neg
  omega

private lemma jacobiSym_two_ne_zero {p Q : ℕ} (hp : p.Prime) (hpQ : p ∣ Q) (hQ2 : Q % 2 = 1) :
    jacobiSym 2 p ≠ 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  refine jacobiSym.ne_zero ?_
  change Nat.gcd 2 p = 1
  exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)).symm

private lemma jacobiSym_neg_two_ne_zero {p Q : ℕ} (hp : p.Prime) (hpQ : p ∣ Q) (hQ2 : Q % 2 = 1) :
    jacobiSym (-2) p ≠ 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  refine jacobiSym.ne_zero ?_
  change Nat.gcd 2 p = 1
  exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)).symm

private lemma jacobiSym_six_ne_zero {p Q : ℕ} (hp : p.Prime) (hpQ : p ∣ Q)
    (hQ2 : Q % 2 = 1) (hQ3 : Q % 3 = 1) : jacobiSym 6 p ≠ 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    omega
  refine jacobiSym.ne_zero ?_
  change Nat.gcd 6 p = 1
  have h2 : Nat.Coprime 2 p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)).symm
  have h3 : Nat.Coprime 3 p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
    hp3 ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left hp.ne_one)).symm
  exact h2.mul_left h3

private lemma jacobiSym_two_eq_neg_one_of_mod_eight {Q : ℕ} (hQ : Q % 8 = 3 ∨ Q % 8 = 5) :
    jacobiSym 2 Q = -1 := by
  have hodd : Odd Q := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

private lemma jacobiSym_two_seven : jacobiSym 2 7 = 1 := by
  rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
  decide

private lemma jacobiSym_neg_two_eq_neg_one_of_mod_eight {Q : ℕ} (hQ : Q % 8 = 5) :
    jacobiSym (-2) Q = -1 := by
  have hodd : Odd Q := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_neg_two hodd, ZMod.χ₈'_nat_eq_if_mod_eight]
  split_ifs <;> omega

private lemma jacobiSym_six_eq_neg_one {Q : ℕ} (hQ8 : Q % 8 = 5) (hQ3 : Q % 3 = 1) :
    jacobiSym 6 Q = -1 := by
  have h2 : jacobiSym 2 Q = -1 := jacobiSym_two_eq_neg_one_of_mod_eight (Or.inr hQ8)
  have h3 : jacobiSym (3 : ℕ) Q = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) (by omega),
      jacobiSym.mod_left, ← Int.natCast_mod, hQ3]
    simp
  rw [show (6 : ℤ) = 2 * ((3 : ℕ) : ℤ) by norm_num, jacobiSym.mul_left, h2, h3]
  norm_num

end MordellHelpers

section EightCases

private lemma case_14 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 14) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 14 → b = 3 := by decide
  have hy8 : y % 8 = 3 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hQp : 0 < ((y : ℤ) ^ 2 - 4 * y + 16) := by nlinarith
  let Q : ℕ := ((y : ℤ) ^ 2 - 4 * y + 16).natAbs
  have hQ_coe : (Q : ℤ) = (y : ℤ) ^ 2 - 4 * y + 16 := Int.natAbs_of_nonneg hQp.le
  have hQ_pos : 0 < Q := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  have hQ8 : Q % 8 = 5 := by
    have hQz : (Q : ℤ) = 8 * (8 * (t : ℤ) ^ 2 + 2 * t + 1) + 5 := by
      rw [hQ_coe, ht]
      push_cast
      ring
    omega
  refine jacobiSym_obstruction (-2) 5 1 x ((y : ℤ) + 4) Q hQ_pos ?_ ?_ ?_ ?_
  · have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 14 := by exact_mod_cast h
    rw [hQ_coe]
    linear_combination hz
  · intro p hp hpQ
    simpa using jacobiSym_neg_two_ne_zero hp hpQ (by omega)
  · intro p hp hpQ hp5
    have hp_eq : p = 5 := by
      have : p ∣ 5 := Int.natCast_dvd_natCast.mp hp5
      exact (Nat.dvd_prime Nat.prime_five).mp this |>.resolve_left hp.ne_one
    subst hp_eq
    have hz5 : ((y : ZMod 5) ^ 2 - 4 * (y : ZMod 5) + 16) = 0 := by
      have hdiv : ((5 : ℤ) ∣ (Q : ℤ)) := Int.natCast_dvd_natCast.mpr hpQ
      rw [hQ_coe] at hdiv
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hdiv
      push_cast at this
      exact this
    have hbad : ∀ z : ZMod 5, z ^ 2 - 4 * z + 16 ≠ 0 := by decide
    exact (hbad (y : ZMod 5) hz5).elim
  · simpa using jacobiSym_neg_two_eq_neg_one_of_mod_eight hQ8

private lemma case_34 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 34) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 34 → b = 7 := by decide
  have hy8 : y % 8 = 7 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hQp : 0 < ((y : ℤ) ^ 2 + 4 * y + 16) := by nlinarith
  let Q : ℕ := ((y : ℤ) ^ 2 + 4 * y + 16).natAbs
  have hQ_coe : (Q : ℤ) = (y : ℤ) ^ 2 + 4 * y + 16 := Int.natAbs_of_nonneg hQp.le
  have hQ_pos : 0 < Q := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y = 8 * t + 7 := ⟨y / 8, by omega⟩
  have hQ8 : Q % 8 = 5 := by
    have hQz : (Q : ℤ) = 8 * (8 * (t : ℤ) ^ 2 + 18 * t + 11) + 5 := by
      rw [hQ_coe, ht]
      push_cast
      ring
    omega
  refine jacobiSym_obstruction 2 7 1 x ((y : ℤ) - 4) Q hQ_pos ?_ ?_ ?_ ?_
  · have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 34 := by exact_mod_cast h
    rw [hQ_coe]
    linear_combination hz
  · intro p hp hpQ
    simpa using jacobiSym_two_ne_zero hp hpQ (by omega)
  · intro p hp hpQ hp7
    have hp_eq : p = 7 := by
      have : p ∣ 7 := Int.natCast_dvd_natCast.mp hp7
      exact (Nat.dvd_prime (by decide)).mp this |>.resolve_left hp.ne_one
    subst hp_eq
    simpa using jacobiSym_two_seven
  · simpa using jacobiSym_two_eq_neg_one_of_mod_eight (Or.inr hQ8)

private lemma case_42 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 42) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 42 → b = 7 := by decide
  have hy8 : y % 8 = 7 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hQp : 0 < ((y : ℤ) ^ 2 + 2 * y + 4) := by nlinarith
  let Q : ℕ := ((y : ℤ) ^ 2 + 2 * y + 4).natAbs
  have hQ_coe : (Q : ℤ) = (y : ℤ) ^ 2 + 2 * y + 4 := Int.natAbs_of_nonneg hQp.le
  have hQ_pos : 0 < Q := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y = 8 * t + 7 := ⟨y / 8, by omega⟩
  have hQ8 : Q % 8 = 3 := by
    have hQz : (Q : ℤ) = 8 * (8 * (t : ℤ) ^ 2 + 16 * t + 8) + 3 := by
      rw [hQ_coe, ht]
      push_cast
      ring
    omega
  refine jacobiSym_obstruction 2 5 1 x ((y : ℤ) - 2) Q hQ_pos ?_ ?_ ?_ ?_
  · have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 42 := by exact_mod_cast h
    rw [hQ_coe]
    linear_combination hz
  · intro p hp hpQ
    simpa using jacobiSym_two_ne_zero hp hpQ (by omega)
  · intro p hp hpQ hp5
    have hp_eq : p = 5 := by
      have : p ∣ 5 := Int.natCast_dvd_natCast.mp hp5
      exact (Nat.dvd_prime Nat.prime_five).mp this |>.resolve_left hp.ne_one
    subst hp_eq
    have hz5 : ((y : ZMod 5) ^ 2 + 2 * (y : ZMod 5) + 4) = 0 := by
      have hdiv : ((5 : ℤ) ∣ (Q : ℤ)) := Int.natCast_dvd_natCast.mpr hpQ
      rw [hQ_coe] at hdiv
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hdiv
      push_cast at this
      exact this
    have hbad : ∀ z : ZMod 5, z ^ 2 + 2 * z + 4 ≠ 0 := by decide
    exact (hbad (y : ZMod 5) hz5).elim
  · simpa using jacobiSym_two_eq_neg_one_of_mod_eight (Or.inl hQ8)

private lemma case_58 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 58) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 58 → b = 7 := by decide
  have hy8 : y % 8 = 7 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hQp : 0 < (4 * (y : ℤ) ^ 2 - 14 * y + 49) := by nlinarith
  let Q : ℕ := (4 * (y : ℤ) ^ 2 - 14 * y + 49).natAbs
  have hQ_coe : (Q : ℤ) = 4 * (y : ℤ) ^ 2 - 14 * y + 49 := Int.natAbs_of_nonneg hQp.le
  have hQ_pos : 0 < Q := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y = 8 * t + 7 := ⟨y / 8, by omega⟩
  have hQ8 : Q % 8 = 3 := by
    have hQz : (Q : ℤ) = 8 * (32 * (t : ℤ) ^ 2 + 42 * t + 18) + 3 := by
      rw [hQ_coe, ht]
      push_cast
      ring
    omega
  refine jacobiSym_obstruction 1 11 2 (2 * (x : ℤ)) (2 * (y : ℤ) + 7) Q hQ_pos ?_ ?_ ?_ ?_
  · have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 58 := by exact_mod_cast h
    rw [hQ_coe]
    linear_combination 8 * hz
  · intro p hp hpQ
    simpa using jacobiSym_two_ne_zero hp hpQ (by omega)
  · intro p hp hpQ hp11
    have hp_eq : p = 11 := by
      have : p ∣ 11 := Int.natCast_dvd_natCast.mp hp11
      exact (Nat.dvd_prime (by decide)).mp this |>.resolve_left hp.ne_one
    subst hp_eq
    have hz11 : (4 * (y : ZMod 11) ^ 2 - 14 * (y : ZMod 11) + 49) = 0 := by
      have hdiv : ((11 : ℤ) ∣ (Q : ℤ)) := Int.natCast_dvd_natCast.mpr hpQ
      rw [hQ_coe] at hdiv
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hdiv
      push_cast at this
      exact this
    have hbad : ∀ z : ZMod 11, 4 * z ^ 2 - 14 * z + 49 ≠ 0 := by decide
    exact (hbad (y : ZMod 11) hz11).elim
  · simpa using jacobiSym_two_eq_neg_one_of_mod_eight (Or.inl hQ8)

private lemma case_70 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 70) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 70 → b = 3 := by decide
  have hy8 : y % 8 = 3 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hm9 : ∀ a b : ZMod 9, a ^ 2 = b ^ 3 + 70 → b ≠ 2 ∧ b ≠ 5 ∧ b ≠ 8 := by decide
  have hy9 : (y : ZMod 9) ≠ 2 ∧ (y : ZMod 9) ≠ 5 ∧ (y : ZMod 9) ≠ 8 := by
    refine hm9 (x : ZMod 9) (y : ZMod 9) ?_
    have := congr_arg (Nat.cast (R := ZMod 9)) h
    push_cast at this
    exact this
  have hy3 : y % 3 = 0 ∨ y % 3 = 1 := by
    have hm3 : (y : ZMod 9) ≠ 2 ∧ (y : ZMod 9) ≠ 5 ∧ (y : ZMod 9) ≠ 8 := hy9
    by_contra hne
    have hy3_2 : y % 3 = 2 := by omega
    have h9 : y % 9 = 2 ∨ y % 9 = 5 ∨ y % 9 = 8 := by omega
    rcases h9 with h9 | h9 | h9
    · exact hm3.1 (by rw [← ZMod.natCast_mod y 9, h9]; rfl)
    · exact hm3.2.1 (by rw [← ZMod.natCast_mod y 9, h9]; rfl)
    · exact hm3.2.2 (by rw [← ZMod.natCast_mod y 9, h9]; rfl)
  have hQp : 0 < ((y : ℤ) ^ 2 - 4 * y + 16) := by nlinarith
  let Q : ℕ := ((y : ℤ) ^ 2 - 4 * y + 16).natAbs
  have hQ_coe : (Q : ℤ) = (y : ℤ) ^ 2 - 4 * y + 16 := Int.natAbs_of_nonneg hQp.le
  have hQ_pos : 0 < Q := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  have hQ8 : Q % 8 = 5 := by
    have hQz : (Q : ℤ) = 8 * (8 * (t : ℤ) ^ 2 + 2 * t + 1) + 5 := by
      rw [hQ_coe, ht]
      push_cast
      ring
    omega
  have hQ3 : Q % 3 = 1 := by
    rcases hy3 with hy0 | hy1
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, y = 3 * s := ⟨y / 3, by omega⟩
      have hQz : (Q : ℤ) = 3 * (3 * (s : ℤ) ^ 2 - 4 * s + 5) + 1 := by
        rw [hQ_coe, hs]
        push_cast
        ring
      omega
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, y = 3 * s + 1 := ⟨y / 3, by omega⟩
      have hQz : (Q : ℤ) = 3 * (3 * (s : ℤ) ^ 2 - 2 * s + 4) + 1 := by
        rw [hQ_coe, hs]
        push_cast
        ring
      omega
  refine jacobiSym_obstruction 6 1 1 x ((y : ℤ) + 4) Q hQ_pos ?_ ?_ ?_ ?_
  · have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 70 := by exact_mod_cast h
    rw [hQ_coe]
    linear_combination hz
  · intro p hp hpQ
    simpa using jacobiSym_six_ne_zero hp hpQ (by omega) hQ3
  · intro p hp _ hp1
    have hp_eq : p = 1 := Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hp1)
    exact (hp.ne_one hp_eq).elim
  · simpa using jacobiSym_six_eq_neg_one hQ8 hQ3

private lemma case_78 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 78) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 78 → b = 3 := by decide
  have hy8 : y % 8 = 3 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hQp : 0 < (4 * (y : ℤ) ^ 2 + 2 * y + 1) := by nlinarith
  let Q : ℕ := (4 * (y : ℤ) ^ 2 + 2 * y + 1).natAbs
  have hQ_coe : (Q : ℤ) = 4 * (y : ℤ) ^ 2 + 2 * y + 1 := Int.natAbs_of_nonneg hQp.le
  have hQ_pos : 0 < Q := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  have hQ8 : Q % 8 = 3 := by
    have hQz : (Q : ℤ) = 8 * (32 * (t : ℤ) ^ 2 + 26 * t + 5) + 3 := by
      rw [hQ_coe, ht]
      push_cast
      ring
    omega
  refine jacobiSym_obstruction 1 25 2 (2 * (x : ℤ)) (2 * (y : ℤ) - 1) Q hQ_pos ?_ ?_ ?_ ?_
  · have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 78 := by exact_mod_cast h
    rw [hQ_coe]
    linear_combination 8 * hz
  · intro p hp hpQ
    simpa using jacobiSym_two_ne_zero hp hpQ (by omega)
  · intro p hp hpQ hp25
    have hp_eq : p = 5 := by
      have hdiv : p ∣ 5 ^ 2 := Int.natCast_dvd_natCast.mp hp25
      exact (Nat.dvd_prime (Nat.prime_five)).mp (hp.dvd_of_dvd_pow hdiv) |>.resolve_left hp.ne_one
    subst hp_eq
    have hz5 : (4 * (y : ZMod 5) ^ 2 + 2 * (y : ZMod 5) + 1) = 0 := by
      have hdiv : ((5 : ℤ) ∣ (Q : ℤ)) := Int.natCast_dvd_natCast.mpr hpQ
      rw [hQ_coe] at hdiv
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hdiv
      push_cast at this
      exact this
    have hbad : ∀ z : ZMod 5, 4 * z ^ 2 + 2 * z + 1 ≠ 0 := by decide
    exact (hbad (y : ZMod 5) hz5).elim
  · simpa using jacobiSym_two_eq_neg_one_of_mod_eight (Or.inl hQ8)

private lemma case_86 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 86) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 86 → b = 3 := by decide
  have hy8 : y % 8 = 3 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hm9 : ∀ a b : ZMod 9, a ^ 2 = b ^ 3 + 86 → b ≠ 1 ∧ b ≠ 4 ∧ b ≠ 7 := by decide
  have hy9 : (y : ZMod 9) ≠ 1 ∧ (y : ZMod 9) ≠ 4 ∧ (y : ZMod 9) ≠ 7 := by
    refine hm9 (x : ZMod 9) (y : ZMod 9) ?_
    have := congr_arg (Nat.cast (R := ZMod 9)) h
    push_cast at this
    exact this
  have hy3 : y % 3 = 0 ∨ y % 3 = 2 := by
    by_contra hne
    have hy3_1 : y % 3 = 1 := by omega
    have h9 : y % 9 = 1 ∨ y % 9 = 4 ∨ y % 9 = 7 := by omega
    rcases h9 with h9 | h9 | h9
    · exact hy9.1 (by rw [← ZMod.natCast_mod y 9, h9]; rfl)
    · exact hy9.2.1 (by rw [← ZMod.natCast_mod y 9, h9]; rfl)
    · exact hy9.2.2 (by rw [← ZMod.natCast_mod y 9, h9]; rfl)
  have hQp : 0 < ((y : ℤ) ^ 2 + 4 * y + 16) := by nlinarith
  let Q : ℕ := ((y : ℤ) ^ 2 + 4 * y + 16).natAbs
  have hQ_coe : (Q : ℤ) = (y : ℤ) ^ 2 + 4 * y + 16 := Int.natAbs_of_nonneg hQp.le
  have hQ_pos : 0 < Q := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  have hQ8 : Q % 8 = 5 := by
    have hQz : (Q : ℤ) = 8 * (8 * (t : ℤ) ^ 2 + 10 * t + 4) + 5 := by
      rw [hQ_coe, ht]
      push_cast
      ring
    omega
  have hQ3 : Q % 3 = 1 := by
    rcases hy3 with hy0 | hy2
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, y = 3 * s := ⟨y / 3, by omega⟩
      have hQz : (Q : ℤ) = 3 * (3 * (s : ℤ) ^ 2 + 4 * s + 5) + 1 := by
        rw [hQ_coe, hs]
        push_cast
        ring
      omega
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, y = 3 * s + 2 := ⟨y / 3, by omega⟩
      have hQz : (Q : ℤ) = 3 * (3 * (s : ℤ) ^ 2 + 8 * s + 9) + 1 := by
        rw [hQ_coe, hs]
        push_cast
        ring
      omega
  refine jacobiSym_obstruction 6 5 1 x ((y : ℤ) - 4) Q hQ_pos ?_ ?_ ?_ ?_
  · have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 86 := by exact_mod_cast h
    rw [hQ_coe]
    linear_combination hz
  · intro p hp hpQ
    simpa using jacobiSym_six_ne_zero hp hpQ (by omega) hQ3
  · intro p hp hpQ hp5
    have hp_eq : p = 5 := by
      have : p ∣ 5 := Int.natCast_dvd_natCast.mp hp5
      exact (Nat.dvd_prime Nat.prime_five).mp this |>.resolve_left hp.ne_one
    subst hp_eq
    have hz5 : ((y : ZMod 5) ^ 2 + 4 * (y : ZMod 5) + 16) = 0 := by
      have hdiv : ((5 : ℤ) ∣ (Q : ℤ)) := Int.natCast_dvd_natCast.mpr hpQ
      rw [hQ_coe] at hdiv
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hdiv
      push_cast at this
      exact this
    have hbad : ∀ z : ZMod 5, z ^ 2 + 4 * z + 16 ≠ 0 := by decide
    exact (hbad (y : ZMod 5) hz5).elim
  · simpa using jacobiSym_six_eq_neg_one hQ8 hQ3

private lemma case_90 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 90) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 90 → b = 7 := by decide
  have hy8 : y % 8 = 7 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hQp : 0 < ((y : ℤ) ^ 2 + 2 * y + 4) := by nlinarith
  let Q : ℕ := ((y : ℤ) ^ 2 + 2 * y + 4).natAbs
  have hQ_coe : (Q : ℤ) = (y : ℤ) ^ 2 + 2 * y + 4 := Int.natAbs_of_nonneg hQp.le
  have hQ_pos : 0 < Q := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y = 8 * t + 7 := ⟨y / 8, by omega⟩
  have hQ8 : Q % 8 = 3 := by
    have hQz : (Q : ℤ) = 8 * (8 * (t : ℤ) ^ 2 + 16 * t + 8) + 3 := by
      rw [hQ_coe, ht]
      push_cast
      ring
    omega
  refine jacobiSym_obstruction 2 7 1 x ((y : ℤ) - 2) Q hQ_pos ?_ ?_ ?_ ?_
  · have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 90 := by exact_mod_cast h
    rw [hQ_coe]
    linear_combination hz
  · intro p hp hpQ
    simpa using jacobiSym_two_ne_zero hp hpQ (by omega)
  · intro p hp hpQ hp7
    have hp_eq : p = 7 := by
      have : p ∣ 7 := Int.natCast_dvd_natCast.mp hp7
      exact (Nat.dvd_prime (by decide)).mp this |>.resolve_left hp.ne_one
    subst hp_eq
    simpa using jacobiSym_two_seven
  · simpa using jacobiSym_two_eq_neg_one_of_mod_eight (Or.inl hQ8)

end EightCases

section Case50

private def roundDiv (a b : ℤ) : ℤ :=
  if b = 0 then 0 else if 0 < b then (2 * a + b) / (2 * b) else -((2 * a - b) / (-2 * b))

private lemma sq_sub_mul_roundDiv_le (a b : ℤ) (hb : b ≠ 0) :
    4 * (a - b * roundDiv a b) ^ 2 ≤ b ^ 2 := by
  unfold roundDiv
  rw [if_neg hb]
  split_ifs with hb0
  · have h2b : 0 < 2 * b := by omega
    have hdiv := Int.mul_ediv_add_emod (2 * a + b) (2 * b)
    have hr0 : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ h2b.ne'
    have hr1 : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ h2b
    have hlin : 2 * (a - b * ((2 * a + b) / (2 * b))) = (2 * a + b) % (2 * b) - b := by
      linarith
    have hbd : -b ≤ 2 * (a - b * ((2 * a + b) / (2 * b))) ∧
        2 * (a - b * ((2 * a + b) / (2 * b))) ≤ b := by omega
    nlinarith
  · have h2b : 0 < -2 * b := by omega
    have hdiv := Int.mul_ediv_add_emod (2 * a - b) (-2 * b)
    have hr0 : 0 ≤ (2 * a - b) % (-2 * b) := Int.emod_nonneg _ h2b.ne'
    have hr1 : (2 * a - b) % (-2 * b) < -2 * b := Int.emod_lt_of_pos _ h2b
    have hlin : 2 * (a - b * -((2 * a - b) / (-2 * b))) = (2 * a - b) % (-2 * b) + b := by
      linarith
    have hbd : b ≤ 2 * (a - b * -((2 * a - b) / (-2 * b))) ∧
        2 * (a - b * -((2 * a - b) / (-2 * b))) ≤ -b := by omega
    nlinarith

private def z2Div (x y : Zsqrtd 2) : Zsqrtd 2 :=
  ⟨roundDiv (x * star y).re y.norm, roundDiv (x * star y).im y.norm⟩

private def z2Mod (x y : Zsqrtd 2) : Zsqrtd 2 :=
  x - y * z2Div x y

private lemma two_nonsquare_int : ∀ n : ℤ, (2 : ℤ) ≠ n * n := by
  intro n
  have h : n = -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n ∨ n ≤ -2 := by omega
  rcases h with rfl | rfl | rfl | hn | hn <;> nlinarith

private lemma z2_norm_ne_zero {y : Zsqrtd 2} (hy : y ≠ 0) : y.norm ≠ 0 := by
  intro h
  exact hy ((Zsqrtd.norm_eq_zero two_nonsquare_int y).mp h)

private lemma z2_remainder_lt (x : Zsqrtd 2) {y : Zsqrtd 2} (hy : y ≠ 0) :
    (z2Mod x y).norm.natAbs < y.norm.natAbs := by
  have hm : y.norm ≠ 0 := z2_norm_ne_zero hy
  let r : Zsqrtd 2 := z2Mod x y * star y
  have hr_eq : r = x * star y - (y.norm : Zsqrtd 2) * z2Div x y := by
    dsimp [r, z2Mod]
    rw [sub_mul, mul_assoc (y : Zsqrtd 2) (z2Div x y) (star y), mul_comm (z2Div x y) (star y),
      ← mul_assoc y (star y) (z2Div x y), ← Zsqrtd.norm_eq_mul_conj y]
  have hr_re : r.re = (x * star y).re - y.norm * roundDiv (x * star y).re y.norm := by
    rw [hr_eq, Zsqrtd.re_sub, Zsqrtd.re_smul]
    rfl
  have hr_im : r.im = (x * star y).im - y.norm * roundDiv (x * star y).im y.norm := by
    rw [hr_eq, Zsqrtd.im_sub, Zsqrtd.im_smul]
    rfl
  have hre4 : 4 * r.re ^ 2 ≤ y.norm ^ 2 := by
    rw [hr_re]
    exact sq_sub_mul_roundDiv_le _ _ hm
  have him4 : 4 * r.im ^ 2 ≤ y.norm ^ 2 := by
    rw [hr_im]
    exact sq_sub_mul_roundDiv_le _ _ hm
  have hm2 : 0 < y.norm ^ 2 := sq_pos_iff.mpr hm
  have hrnorm : r.norm = r.re * r.re - 2 * r.im * r.im := rfl
  have hup : 4 * r.norm < 4 * y.norm ^ 2 := by nlinarith [sq_nonneg r.im]
  have hlo : -(4 * y.norm ^ 2) < 4 * r.norm := by nlinarith [sq_nonneg r.re]
  have habs_r : |r.norm| < |y.norm| * |y.norm| := by
    rw [← abs_mul, abs_mul_self]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hr_norm : |r.norm| = |(z2Mod x y).norm| * |y.norm| := by
    dsimp [r]
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, abs_mul]
  rw [hr_norm] at habs_r
  have hlt_abs : |(z2Mod x y).norm| < |y.norm| :=
    lt_of_mul_lt_mul_right habs_r (abs_nonneg y.norm)
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact hlt_abs

private lemma z2_mul_left_not_lt (x : Zsqrtd 2) {y : Zsqrtd 2} (hy : y ≠ 0) :
    ¬ (x * y).norm.natAbs < x.norm.natAbs := by
  have hy1 : 1 ≤ y.norm.natAbs := Int.natAbs_pos.mpr (z2_norm_ne_zero hy)
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact not_lt_of_ge (Nat.le_mul_of_pos_right _ hy1)

private instance instEuclideanDomainZsqrtd2 : EuclideanDomain (Zsqrtd 2) :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := z2Div
    remainder := z2Mod
    quotient_zero := fun x => by
      simp [z2Div, roundDiv]
      rfl
    quotient_mul_add_remainder_eq := fun x y => by
      dsimp [z2Mod]
      ring
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (fun z : Zsqrtd 2 => z.norm.natAbs)).wf
    remainder_lt := z2_remainder_lt
    mul_left_not_lt := z2_mul_left_not_lt }

private lemma z2_unit_decomp :
    ∀ (k : ℕ) (u : Zsqrtd 2), u.im.natAbs = k → IsUnit u →
      ∃ w v : Zsqrtd 2, (v = 1 ∨ v = ⟨1, 1⟩ ∨ v = ⟨1, -1⟩) ∧ u = v * w ^ 3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hk hu
    rcases u with ⟨a, b⟩
    dsimp only at hk
    have hnorm : a ^ 2 - 2 * b ^ 2 = 1 ∨ a ^ 2 - 2 * b ^ 2 = -1 := by
      rcases Int.natAbs_eq_iff.mp ((Zsqrtd.norm_eq_one_iff).mpr hu) with h1 | h1 <;>
        rw [Zsqrtd.norm_def] at h1
      · exact Or.inl (by linear_combination h1)
      · exact Or.inr (by linear_combination h1)
    by_cases hb0 : b = 0
    · subst hb0
      have ha2 : a ^ 2 = 1 := by
        rcases hnorm with h1 | h1 <;> nlinarith
      rcases sq_eq_one_iff.mp ha2 with rfl | rfl
      · exact ⟨1, 1, Or.inl rfl, by ext <;> simp⟩
      · exact ⟨-1, 1, Or.inl rfl, by rw [one_mul]; ext <;> simp [pow_succ]⟩
    · have ha0 : a ≠ 0 := by
        rintro rfl
        have : b ≤ -1 ∨ 1 ≤ b := by omega
        rcases this with hb | hb <;> rcases hnorm with h1 | h1 <;> nlinarith
      have hpair : (⟨1, 1⟩ : Zsqrtd 2) * ⟨1, -1⟩ = -1 := by ext <;> simp
      by_cases hsign : 0 < a ↔ 0 < b
      · let u' : Zsqrtd 2 := ⟨a, b⟩ * ⟨1, -1⟩
        have hu' : IsUnit u' := hu.mul ((Zsqrtd.norm_eq_one_iff).mp (by decide))
        have hlt : u'.im.natAbs < k := by
          have him : u'.im = b - a := by simp [u']; ring
          rw [← hk, him]
          have hcases : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by omega
          have habs : a ^ 2 ≤ 2 * b ^ 2 + 1 := by rcases hnorm with h1 | h1 <;> linarith
          rcases (by omega : b = 1 ∨ b = -1 ∨ 2 ≤ b ∨ b ≤ -2) with
              rfl | rfl | hb_ge | hb_le
          · have ha1 : a = 1 := by
              by_contra hne
              have : 2 ≤ a := by omega
              nlinarith
            subst ha1; simp
          · have ha1 : a = -1 := by
              by_contra hne
              have : a ≤ -2 := by omega
              nlinarith
            subst ha1; simp
          · have h4 : a ^ 2 < 4 * b ^ 2 := by nlinarith
            have ha_lt : a < 2 * b := by
              by_contra hge
              nlinarith
            omega
          · have h4 : a ^ 2 < 4 * b ^ 2 := by nlinarith
            have ha_gt : 2 * b < a := by
              by_contra hle
              nlinarith
            omega
        obtain ⟨w, v, hv, hu'eq⟩ := ih u'.im.natAbs hlt u' rfl hu'
        have hu_eq : (⟨a, b⟩ : Zsqrtd 2) = -u' * ⟨1, 1⟩ := by
          dsimp [u']
          ext <;> simp <;> ring
        rcases hv with rfl | rfl | rfl
        · refine ⟨-w, ⟨1, 1⟩, Or.inr (Or.inl rfl), ?_⟩
          rw [hu_eq, hu'eq]; ring
        · refine ⟨⟨1, 1⟩ * w, ⟨1, -1⟩, Or.inr (Or.inr rfl), ?_⟩
          calc
            (⟨a, b⟩ : Zsqrtd 2) = -(⟨1, 1⟩ * w ^ 3) * ⟨1, 1⟩ := by rw [hu_eq, hu'eq]
            _ = (-1 : Zsqrtd 2) * ⟨1, 1⟩ ^ 2 * w ^ 3 := by ring
            _ = (⟨1, 1⟩ * ⟨1, -1⟩) * ⟨1, 1⟩ ^ 2 * w ^ 3 := by rw [hpair]
            _ = ⟨1, -1⟩ * (⟨1, 1⟩ * w) ^ 3 := by ring
        · refine ⟨w, 1, Or.inl rfl, ?_⟩
          calc
            (⟨a, b⟩ : Zsqrtd 2) = -(⟨1, -1⟩ * w ^ 3) * ⟨1, 1⟩ := by rw [hu_eq, hu'eq]
            _ = -(⟨1, 1⟩ * ⟨1, -1⟩) * w ^ 3 := by ring
            _ = 1 * w ^ 3 := by rw [hpair]; ring
      · let u' : Zsqrtd 2 := ⟨a, b⟩ * ⟨1, 1⟩
        have hu' : IsUnit u' := hu.mul ((Zsqrtd.norm_eq_one_iff).mp (by decide))
        have hlt : u'.im.natAbs < k := by
          have him : u'.im = a + b := by simp [u']
          rw [← hk, him]
          have hcases : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by omega
          have habs : a ^ 2 ≤ 2 * b ^ 2 + 1 := by rcases hnorm with h1 | h1 <;> linarith
          rcases (by omega : b = 1 ∨ b = -1 ∨ 2 ≤ b ∨ b ≤ -2) with
              rfl | rfl | hb_ge | hb_le
          · have ha1 : a = -1 := by
              by_contra hne
              have : a ≤ -2 := by omega
              nlinarith
            subst ha1; simp
          · have ha1 : a = 1 := by
              by_contra hne
              have : 2 ≤ a := by omega
              nlinarith
            subst ha1; simp
          · have h4 : a ^ 2 < 4 * b ^ 2 := by nlinarith
            have ha_gt : -(2 * b) < a := by
              by_contra hle
              nlinarith
            omega
          · have h4 : a ^ 2 < 4 * b ^ 2 := by nlinarith
            have ha_lt : a < -(2 * b) := by
              by_contra hge
              nlinarith
            omega
        obtain ⟨w, v, hv, hu'eq⟩ := ih u'.im.natAbs hlt u' rfl hu'
        have hu_eq : (⟨a, b⟩ : Zsqrtd 2) = -u' * ⟨1, -1⟩ := by
          dsimp [u']
          ext <;> simp <;> ring
        rcases hv with rfl | rfl | rfl
        · refine ⟨-w, ⟨1, -1⟩, Or.inr (Or.inr rfl), ?_⟩
          rw [hu_eq, hu'eq]; ring
        · refine ⟨w, 1, Or.inl rfl, ?_⟩
          calc
            (⟨a, b⟩ : Zsqrtd 2) = -(⟨1, 1⟩ * w ^ 3) * ⟨1, -1⟩ := by rw [hu_eq, hu'eq]
            _ = -(⟨1, 1⟩ * ⟨1, -1⟩) * w ^ 3 := by ring
            _ = 1 * w ^ 3 := by rw [hpair]; ring
        · refine ⟨⟨1, -1⟩ * w, ⟨1, 1⟩, Or.inr (Or.inl rfl), ?_⟩
          calc
            (⟨a, b⟩ : Zsqrtd 2) = -(⟨1, -1⟩ * w ^ 3) * ⟨1, -1⟩ := by rw [hu_eq, hu'eq]
            _ = (-1 : Zsqrtd 2) * ⟨1, -1⟩ ^ 2 * w ^ 3 := by ring
            _ = (⟨1, 1⟩ * ⟨1, -1⟩) * ⟨1, -1⟩ ^ 2 * w ^ 3 := by rw [hpair]
            _ = ⟨1, 1⟩ * (⟨1, -1⟩ * w) ^ 3 := by ring

private lemma case_50 {x y : ℕ} (h : x ^ 2 = y ^ 3 + 50) : False := by
  have hm8 : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 50 → b = 7 := by decide
  have hy8 : y % 8 = 7 := nat_mod_of_zmod (by decide) <| hm8 (x : ZMod 8) (y : ZMod 8) <| by
    have := congr_arg (Nat.cast (R := ZMod 8)) h
    push_cast at this
    exact this
  have hy2 : ¬ 2 ∣ y := by omega
  have hy5 : ¬ 5 ∣ y := by
    rintro ⟨y', rfl⟩
    have hsq0 : ∀ z : ZMod 5, z ^ 2 = 0 → z = 0 := by decide
    have h5x : 5 ∣ x := by
      have hzm : ((x : ℤ) : ZMod 5) ^ 2 = 0 := by
        have := congr_arg (Nat.cast (R := ZMod 5)) h
        push_cast at this
        rw [show (5 : ZMod 5) = 0 by decide, show (50 : ZMod 5) = 0 by decide] at this
        simpa using this
      exact Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (x : ℤ) 5).mp (hsq0 _ hzm))
    rcases h5x with ⟨x', rfl⟩
    have h25 : x' ^ 2 = 5 * y' ^ 3 + 2 := by nlinarith
    have hzm : (x' : ZMod 5) ^ 2 = 2 := by
      have := congr_arg (Nat.cast (R := ZMod 5)) h25
      push_cast at this
      rw [show (5 : ZMod 5) = 0 by decide] at this
      simpa using this
    have hbad : ∀ z : ZMod 5, z ^ 2 ≠ 2 := by decide
    exact hbad (x' : ZMod 5) hzm
  let α : Zsqrtd 2 := ⟨(x : ℤ), 5⟩
  let β : Zsqrtd 2 := ⟨(x : ℤ), -5⟩
  have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 50 := by exact_mod_cast h
  have hy3 : ((y : Zsqrtd 2) ^ 3) = ⟨(y : ℤ) ^ 3, 0⟩ := by
    rw [← Nat.cast_pow, Zsqrtd.natCast_val, Nat.cast_pow]
  have hαβ : α * β = (y : Zsqrtd 2) ^ 3 := by
    rw [hy3]
    ext
    · dsimp [α, β]
      linear_combination hz
    · dsimp [α, β]
      ring
  have hcop : IsCoprime α β := by
    refine isCoprime_of_irreducible_dvd (fun h0 => by
      have := congr_arg Zsqrtd.im h0.1
      simp [α] at this) ?_
    intro d hd_irr hdα hdβ
    have hd_prod : d ∣ (y : Zsqrtd 2) ^ 3 := hαβ ▸ dvd_mul_of_dvd_left hdα β
    have hd_diff : d ∣ α - β := dvd_sub hdα hdβ
    have hdiff_eq : α - β = ⟨0, 10⟩ := by ext <;> simp [α, β]
    have hd_n1 : d.norm.natAbs ∣ y ^ 6 := by
      rcases hd_prod with ⟨q, hq⟩
      rw [hy3] at hq
      have hn : d.norm ∣ (y : ℤ) ^ 6 := ⟨q.norm, by
        have := congr_arg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_def] at this
        simpa using by linear_combination this⟩
      exact Int.natAbs_dvd_natAbs.mpr hn
    have hd_n2 : d.norm.natAbs ∣ 200 := by
      rcases hd_diff with ⟨q, hq⟩
      rw [hdiff_eq] at hq
      have hn : d.norm ∣ (-200 : ℤ) := ⟨q.norm, by
        have := congr_arg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul] at this
        simpa [Zsqrtd.norm_def] using this⟩
      simpa using Int.natAbs_dvd_natAbs.mpr hn
    have hcop_y200 : Nat.Coprime (y ^ 6) 200 := by
      refine Nat.Coprime.pow_left 6 ?_
      rw [show (200 : ℕ) = 2 ^ 3 * 5 ^ 2 by decide]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hy2).symm.pow_right 3 |>.mul_right
        ((Nat.prime_five.coprime_iff_not_dvd.mpr hy5).symm.pow_right 2)
    have hd1 : d.norm.natAbs = 1 :=
      Nat.dvd_one.mp (hcop_y200.gcd_eq_one ▸ Nat.dvd_gcd hd_n1 hd_n2)
    exact hd_irr.not_isUnit ((Zsqrtd.norm_eq_one_iff).mp hd1)
  obtain ⟨γ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hαβ
  obtain ⟨w, v, hv, huv⟩ := z2_unit_decomp u.val.im.natAbs (u : Zsqrtd 2) rfl u.isUnit
  let δ : Zsqrtd 2 := γ * w
  have hα_eq : α = v * δ ^ 3 := by
    dsimp [δ]
    rw [← hu, huv]
    ring
  rcases δ with ⟨a, b⟩
  rcases hv with rfl | rfl | rfl
  · have him : (5 : ℤ) = b * (3 * a ^ 2 + 2 * b ^ 2) := by
      have hthis := congr_arg Zsqrtd.im hα_eq
      change (5 : ℤ) = ((1 : Zsqrtd 2) * (⟨a, b⟩ : Zsqrtd 2) ^ 3).im at hthis
      have hc : ((1 : Zsqrtd 2) * (⟨a, b⟩ : Zsqrtd 2) ^ 3).im = b * (3 * a ^ 2 + 2 * b ^ 2) := by
        simp [pow_succ]; ring
      rw [hc] at hthis
      exact hthis
    have hb1 : b = 1 := by
      by_contra hne
      have : b ≤ 0 ∨ 2 ≤ b := by omega
      rcases this with hb_le | hb_ge <;> nlinarith [sq_nonneg a]
    subst hb1
    have ha2 : a ^ 2 = 1 := by nlinarith
    have hy_norm : (y : ℤ) ^ 3 = (a ^ 2 - 2) ^ 3 := by
      have hthis := congr_arg Zsqrtd.norm hα_eq
      have hαn : α.norm = (y : ℤ) ^ 3 := by
        simp [α, Zsqrtd.norm_def]
        linarith
      have hδn : ((1 : Zsqrtd 2) * (⟨a, 1⟩ : Zsqrtd 2) ^ 3).norm = (a ^ 2 - 2) ^ 3 := by
        simp [pow_succ, Zsqrtd.norm_def]; ring
      rw [hαn, hδn] at hthis
      exact hthis
    have hy_neg : (y : ℤ) = -1 := by
      have hpow : ((y : ℤ) - (a ^ 2 - 2)) *
          ((y : ℤ) ^ 2 + (y : ℤ) * (a ^ 2 - 2) + (a ^ 2 - 2) ^ 2) = 0 := by
        linear_combination hy_norm
      have hyeq : (y : ℤ) = a ^ 2 - 2 := by
        by_contra hne
        have hpos : 0 < (y : ℤ) ^ 2 + (y : ℤ) * (a ^ 2 - 2) + (a ^ 2 - 2) ^ 2 := by
          have : 0 < (2 * (y : ℤ) + (a ^ 2 - 2)) ^ 2 + 3 * (a ^ 2 - 2) ^ 2 := by
            by_cases hzero : a ^ 2 - 2 = 0
            · have : (y : ℤ) ≠ 0 := fun hy0 => hne (by linarith)
              nlinarith
            · nlinarith [sq_nonneg (2 * (y : ℤ) + (a ^ 2 - 2)), sq_pos_iff.mpr hzero]
          linarith
        nlinarith
      linarith
    omega
  · have him : (5 : ℤ) = a ^ 3 + 3 * a ^ 2 * b + 6 * a * b ^ 2 + 2 * b ^ 3 := by
      have hthis := congr_arg Zsqrtd.im hα_eq
      change (5 : ℤ) = ((⟨1, 1⟩ : Zsqrtd 2) * (⟨a, b⟩ : Zsqrtd 2) ^ 3).im at hthis
      have hc : ((⟨1, 1⟩ : Zsqrtd 2) * (⟨a, b⟩ : Zsqrtd 2) ^ 3).im =
          a ^ 3 + 3 * a ^ 2 * b + 6 * a * b ^ 2 + 2 * b ^ 3 := by
        simp [pow_succ]; ring
      rw [hc] at hthis
      exact hthis
    have hzm : (a : ZMod 5) ^ 3 + 3 * (a : ZMod 5) ^ 2 * (b : ZMod 5) +
        6 * (a : ZMod 5) * (b : ZMod 5) ^ 2 + 2 * (b : ZMod 5) ^ 3 = 0 := by
      have := congr_arg (Int.cast (R := ZMod 5)) him
      push_cast at this
      exact this.symm
    have h5z : ∀ r s : ZMod 5,
        r ^ 3 + 3 * r ^ 2 * s + 6 * r * s ^ 2 + 2 * s ^ 3 = 0 → r = 0 ∧ s = 0 := by decide
    obtain ⟨ha0, hb0⟩ := h5z _ _ hzm
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha0
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb0
    have him' : (5 : ℤ) = 125 * (a' ^ 3 + 3 * a' ^ 2 * b' + 6 * a' * b' ^ 2 + 2 * b' ^ 3) := by
      linear_combination him
    omega
  · have him : (5 : ℤ) = -a ^ 3 + 3 * a ^ 2 * b - 6 * a * b ^ 2 + 2 * b ^ 3 := by
      have hthis := congr_arg Zsqrtd.im hα_eq
      change (5 : ℤ) = ((⟨1, -1⟩ : Zsqrtd 2) * (⟨a, b⟩ : Zsqrtd 2) ^ 3).im at hthis
      have hc : ((⟨1, -1⟩ : Zsqrtd 2) * (⟨a, b⟩ : Zsqrtd 2) ^ 3).im =
          -a ^ 3 + 3 * a ^ 2 * b - 6 * a * b ^ 2 + 2 * b ^ 3 := by
        simp [pow_succ]; ring
      rw [hc] at hthis
      exact hthis
    have hzm : -(a : ZMod 5) ^ 3 + 3 * (a : ZMod 5) ^ 2 * (b : ZMod 5) -
        6 * (a : ZMod 5) * (b : ZMod 5) ^ 2 + 2 * (b : ZMod 5) ^ 3 = 0 := by
      have := congr_arg (Int.cast (R := ZMod 5)) him
      push_cast at this
      exact this.symm
    have h5z : ∀ r s : ZMod 5,
        -r ^ 3 + 3 * r ^ 2 * s - 6 * r * s ^ 2 + 2 * s ^ 3 = 0 → r = 0 ∧ s = 0 := by decide
    obtain ⟨ha0, hb0⟩ := h5z _ _ hzm
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha0
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb0
    have him' : (5 : ℤ) = 125 * (-a' ^ 3 + 3 * a' ^ 2 * b' - 6 * a' * b' ^ 2 + 2 * b' ^ 3) := by
      linear_combination him
    omega

end Case50

theorem OMA.solution : OMA.R_oeis_a075788_R1_H3_R1.H1 := by
  intro k hk x y h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_14 h
  · exact case_34 h
  · exact case_42 h
  · exact case_50 h
  · exact case_58 h
  · exact case_70 h
  · exact case_78 h
  · exact case_86 h
  · exact case_90 h
