import OMAReductions.R_BealConjecture_beal_conjecture_R5

-- Proof of BealConjecture.beal_conjecture.R5.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `BealConjecture.beal_conjecture.R5.H1`

Proves the complete arithmetic normalization for the Beal Conjecture:
1. Any integer `e > 2` has a divisor `d ∣ e` with `d = 4 ∨ (d.Prime ∧ Odd d)`.
2. From `A^x + B^y = C^z` and `¬ 1 < Finset.gcd {A, B, C} id`, `A, B, C` are pairwise coprime,
   and raising them to the quotient exponents preserves pairwise coprimality.
3. Exactly one of `a, b, c` is even, and when `c` is even, `a^p + b^q ≡ 2 (mod 4)` if both
   `p` and `q` are even, contradicting `4 ∣ c^r`, so `Odd p ∨ Odd q`.
-/

namespace OMA.P_BealConjecture_beal_conjecture_R5_H1

lemma exists_four_or_odd_prime_dvd {e : ℕ} (he : 2 < e) :
    ∃ d : ℕ, d ∣ e ∧ (d = 4 ∨ (d.Prime ∧ Odd d)) := by
  by_cases h4 : 4 ∣ e
  · exact ⟨4, h4, Or.inl rfl⟩
  · -- Divide out at most one factor of 2; the cofactor is odd and ≥ 3.
    let m : ℕ := if 2 ∣ e then e / 2 else e
    have hm_dvd : m ∣ e := by
      dsimp only [m]
      split_ifs with h2
      · exact Nat.div_dvd_of_dvd h2
      · exact dvd_rfl
    have hm_odd : Odd m := by
      dsimp only [m]
      split_ifs with h2
      · obtain ⟨k, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left k (by decide : 0 < 2)]
        have hk : ¬ 2 ∣ k := fun hk => h4 (by obtain ⟨t, rfl⟩ := hk; exact ⟨t, by ring⟩)
        exact Nat.odd_iff.mpr (by omega)
      · exact Nat.odd_iff.mpr (by omega)
    have hm_ge3 : 3 ≤ m := by
      dsimp only [m]
      split_ifs with h2
      · obtain ⟨k, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left k (by decide : 0 < 2)]
        have : k ≠ 2 := fun hk => h4 ⟨1, by omega⟩
        omega
      · omega
    let p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_odd : Odd p := by
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hp_dvd)
      exact hp.odd_of_ne_two hp2
    exact ⟨p, hp_dvd.trans hm_dvd, Or.inr ⟨hp, hp_odd⟩⟩

lemma coprime_of_sum_pow {A B C x y z : ℕ} (hA : A ≠ 0) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (heq : A ^ x + B ^ y = C ^ z) (hgcd : ¬ (1 < Finset.gcd ({A, B, C} : Finset ℕ) id)) :
    A.Coprime B ∧ B.Coprime C ∧ A.Coprime C := by
  have hno_common : ∀ p : ℕ, p.Prime → ¬ (p ∣ A ∧ p ∣ B ∧ p ∣ C) := by
    intro p hp ⟨hAp, hBp, hCp⟩
    have hdvd : p ∣ Finset.gcd ({A, B, C} : Finset ℕ) id := by
      apply Finset.dvd_gcd
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hgcd_pos : 0 < Finset.gcd ({A, B, C} : Finset ℕ) id := by
      by_contra h0
      have h0' : Finset.gcd ({A, B, C} : Finset ℕ) id = 0 := by omega
      have hA0 : A = 0 := by
        have := Finset.gcd_dvd (s := ({A, B, C} : Finset ℕ)) (f := id) (by simp : A ∈ ({A, B, C} : Finset ℕ))
        rw [h0'] at this
        exact zero_dvd_iff.mp this
      exact hA hA0
    have hle : p ≤ Finset.gcd ({A, B, C} : Finset ℕ) id := Nat.le_of_dvd hgcd_pos hdvd
    have := hp.two_le
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd A B).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpA : p ∣ A := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left A B)
    have hpB : p ∣ B := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right A B)
    have hpCz : p ∣ C ^ z := by
      rw [← heq]
      exact dvd_add (dvd_pow hpA (by omega)) (dvd_pow hpB (by omega))
    exact hno_common p hp ⟨hpA, hpB, hp.dvd_of_dvd_pow hpCz⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd B C).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpB : p ∣ B := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left B C)
    have hpC : p ∣ C := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right B C)
    have hpAx : p ∣ A ^ x := by
      have h1 : p ∣ A ^ x + B ^ y := heq.symm ▸ dvd_pow hpC (by omega)
      have h2 : p ∣ B ^ y := dvd_pow hpB (by omega)
      exact (Nat.dvd_add_left h2).mp h1
    exact hno_common p hp ⟨hp.dvd_of_dvd_pow hpAx, hpB, hpC⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd A C).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpA : p ∣ A := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left A C)
    have hpC : p ∣ C := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right A C)
    have hpBy : p ∣ B ^ y := by
      have h1 : p ∣ A ^ x + B ^ y := heq.symm ▸ dvd_pow hpC (by omega)
      have h2 : p ∣ A ^ x := dvd_pow hpA (by omega)
      exact (Nat.dvd_add_right h2).mp h1
    exact hno_common p hp ⟨hpA, hp.dvd_of_dvd_pow hpBy, hpC⟩

lemma odd_pow_four_mod_four {a : ℕ} (ha : Odd a) : a ^ 4 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h : (2 * k + 1) ^ 4 = 4 * (4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k) + 1 := by ring
  omega

end OMA.P_BealConjecture_beal_conjecture_R5_H1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R5.H1 := by
  intro A B C x y z hA hB hC hx hy hz heq hgcd
  have hcop := OMA.P_BealConjecture_beal_conjecture_R5_H1.coprime_of_sum_pow
    hA (by omega) (by omega) (by omega) heq hgcd
  obtain ⟨p, ⟨kx, hkx⟩, hp_spec⟩ :=
    OMA.P_BealConjecture_beal_conjecture_R5_H1.exists_four_or_odd_prime_dvd hx
  obtain ⟨q, ⟨ky, hky⟩, hq_spec⟩ :=
    OMA.P_BealConjecture_beal_conjecture_R5_H1.exists_four_or_odd_prime_dvd hy
  obtain ⟨r, ⟨kz, hkz⟩, hr_spec⟩ :=
    OMA.P_BealConjecture_beal_conjecture_R5_H1.exists_four_or_odd_prime_dvd hz
  let a : ℕ := A ^ kx
  let b : ℕ := B ^ ky
  let c : ℕ := C ^ kz
  have ha1 : 1 ≤ a := Nat.one_le_pow kx A (Nat.pos_of_ne_zero hA)
  have hb1 : 1 ≤ b := Nat.one_le_pow ky B (Nat.pos_of_ne_zero hB)
  have heq' : a ^ p + b ^ q = c ^ r := by
    dsimp only [a, b, c]
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm kx p, mul_comm ky q, mul_comm kz r,
      ← hkx, ← hky, ← hkz]
    exact heq
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have hc1 : c ≤ 1 := by omega
    have hcr : c ^ r ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
      · have hr_pos : 0 < r := by
          rcases hr_spec with rfl | ⟨hrp, _⟩
          · decide
          · exact hrp.pos
        rw [h0, zero_pow hr_pos.ne']
        exact zero_le_one
      · rw [h1, one_pow]
    have hap : 1 ≤ a ^ p := Nat.one_le_pow p a ha1
    have hbq : 1 ≤ b ^ q := Nat.one_le_pow q b hb1
    omega
  have hab : a.Coprime b := (hcop.1.pow kx ky)
  have hbc : b.Coprime c := (hcop.2.1.pow ky kz)
  have hac : a.Coprime c := (hcop.2.2.pow kx kz)
  have hp_ne : p ≠ 0 := by
    rcases hp_spec with rfl | ⟨hp, _⟩
    · decide
    · exact hp.ne_zero
  have hq_ne : q ≠ 0 := by
    rcases hq_spec with rfl | ⟨hq, _⟩
    · decide
    · exact hq.ne_zero
  have hr_ne : r ≠ 0 := by
    rcases hr_spec with rfl | ⟨hr, _⟩
    · decide
    · exact hr.ne_zero
  have hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c ∧ (Odd p ∨ Odd q)) := by
    rcases Nat.even_or_odd a with haE | haO <;> rcases Nat.even_or_odd b with hbE | hbO
    · exfalso
      have h2a : 2 ∣ a := even_iff_two_dvd.mp haE
      have h2b : 2 ∣ b := even_iff_two_dvd.mp hbE
      have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
      rw [hab.gcd_eq_one] at h2g
      omega
    · left
      refine ⟨haE, hbO, ?_⟩
      have haEp : Even (a ^ p) := haE.pow_of_ne_zero hp_ne
      have hbOq : Odd (b ^ q) := hbO.pow
      have hcOr : Odd (c ^ r) := by rw [← heq']; exact haEp.add_odd hbOq
      rcases Nat.even_or_odd c with hcE | hcO
      · exfalso
        have hcEr : Even (c ^ r) := hcE.pow_of_ne_zero hr_ne
        exact (Nat.not_even_iff_odd.mpr hcOr) hcEr
      · exact hcO
    · right; left
      refine ⟨haO, hbE, ?_⟩
      have haOp : Odd (a ^ p) := haO.pow
      have hbEq : Even (b ^ q) := hbE.pow_of_ne_zero hq_ne
      have hcOr : Odd (c ^ r) := by rw [← heq']; exact haOp.add_even hbEq
      rcases Nat.even_or_odd c with hcE | hcO
      · exfalso
        have hcEr : Even (c ^ r) := hcE.pow_of_ne_zero hr_ne
        exact (Nat.not_even_iff_odd.mpr hcOr) hcEr
      · exact hcO
    · right; right
      have haOp : Odd (a ^ p) := haO.pow
      have hbOq : Odd (b ^ q) := hbO.pow
      have hcEr : Even (c ^ r) := by rw [← heq']; exact haOp.add_odd hbOq
      have hcE : Even c := by
        rcases Nat.even_or_odd c with hcE | hcO
        · exact hcE
        · exact absurd hcEr (Nat.not_even_iff_odd.mpr hcO.pow)
      refine ⟨haO, hbO, hcE, ?_⟩
      rcases hp_spec with rfl | ⟨_, hpO⟩
      · rcases hq_spec with rfl | ⟨_, hqO⟩
        · exfalso
          have h1 : a ^ 4 % 4 = 1 := OMA.P_BealConjecture_beal_conjecture_R5_H1.odd_pow_four_mod_four haO
          have h2 : b ^ 4 % 4 = 1 := OMA.P_BealConjecture_beal_conjecture_R5_H1.odd_pow_four_mod_four hbO
          have h4c : 4 ∣ c ^ r := by
            obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hcE
            have hr2 : 2 ≤ r := by
              rcases hr_spec with rfl | ⟨hrp, _⟩
              · decide
              · exact hrp.two_le
            have h2pow : 2 ^ 2 ∣ 2 ^ r := Nat.pow_dvd_pow 2 hr2
            have hcr : 2 ^ r ∣ c ^ r := by rw [ht]; rw [mul_pow]; exact dvd_mul_right _ _
            exact h2pow.trans hcr
          have h3 : c ^ r % 4 = 0 := Nat.mod_eq_zero_of_dvd h4c
          omega
        · exact Or.inr hqO
      · exact Or.inl hpO
  exact ⟨a, b, c, p, q, r, ha1, hb1, hc2, heq', hab, hbc, hac, hp_spec, hq_spec, hr_spec, hpar⟩
