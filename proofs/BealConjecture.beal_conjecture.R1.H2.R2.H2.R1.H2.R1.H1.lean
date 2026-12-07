import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
Proof of BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H2.R1.H1:
Unconditional mod-16, parity, mod-5, quadratic-reciprocity (q % 4 = 1), and Fermat
Little Theorem mod-p obstructions for a ^ 4 + b ^ 4 = (p ^ 2 * s ^ 4 + t ^ 4) ^ p.
-/

namespace BealR1H2R2H2R1H2R1H1

private lemma odd_pow_four_mod_sixteen {u : ℕ} (hu : Odd u) : u ^ 4 % 16 = 1 := by
  have hmod : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by
    obtain ⟨m, rfl⟩ := hu; omega
  rw [Nat.pow_mod]
  rcases hmod with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma even_pow_four_mod_sixteen {u : ℕ} (hu : 2 ∣ u) : u ^ 4 % 16 = 0 := by
  obtain ⟨k, rfl⟩ := hu
  rw [show (2 * k) ^ 4 = 16 * k ^ 4 by ring]
  exact Nat.mul_mod_right 16 (k ^ 4)

private lemma nine_pow_odd_mod_sixteen {p : ℕ} (hp : Odd p) : 9 ^ p % 16 = 9 := by
  obtain ⟨m, rfl⟩ := hp
  have h92 : 9 ^ 2 % 16 = 1 := by decide
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (9 ^ 2) m 16, h92, one_pow]
  decide

private lemma prime_mod_four_of_dvd_sum_sq {X Y q : ℕ} (hcop : X.Coprime Y)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ X ^ 2 + Y ^ 2) : q % 4 = 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hY_not : ¬ q ∣ Y := by
    intro hY
    have hX2 : q ∣ X ^ 2 := (Nat.dvd_add_left (dvd_pow hY (by decide))).mp hdvd
    have hX : q ∣ X := hq.dvd_of_dvd_pow hX2
    have hg := Nat.dvd_gcd hX hY
    rw [hcop.gcd_eq_one] at hg
    exact hq.ne_one (Nat.dvd_one.mp hg)
  have hY_ne : (Y : ZMod q) ≠ 0 := fun h0 => hY_not ((ZMod.natCast_eq_zero_iff Y q).mp h0)
  have hsum0 : (X : ZMod q) ^ 2 + (Y : ZMod q) ^ 2 = 0 := by
    have h0 : ((X ^ 2 + Y ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    simpa using h0
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(X : ZMod q) * (Y : ZMod q)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, eq_neg_of_add_eq_zero_left hsum0, neg_mul,
      mul_inv_cancel₀ (pow_ne_zero 2 hY_ne)]
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
  obtain ⟨m, hm⟩ := hq.odd_of_ne_two hq2
  omega

end BealR1H2R2H2R1H2R1H1

open BealR1H2R2H2R1H2R1H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro a b s t p ha hb hs ht hab hst hp hp5 hpab hpt hp5c heq
  dsimp only
  let c := p ^ 2 * s ^ 4 + t ^ 4
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcp16 : c ^ p % 16 = 1 := by
    rw [← heq]
    rcases Nat.even_or_odd a with hae | hao
    · have h2a : 2 ∣ a := even_iff_two_dvd.mp hae
      have hbo : Odd b := by
        rcases Nat.even_or_odd b with hbe | hbo
        · exfalso
          have hg := Nat.dvd_gcd h2a (even_iff_two_dvd.mp hbe)
          rw [hab.gcd_eq_one] at hg; omega
        · exact hbo
      rw [Nat.add_mod, even_pow_four_mod_sixteen h2a, odd_pow_four_mod_sixteen hbo]
    · rcases Nat.even_or_odd b with hbe | hbo
      · rw [Nat.add_mod, odd_pow_four_mod_sixteen hao, even_pow_four_mod_sixteen (even_iff_two_dvd.mp hbe)]
      · exfalso
        have hsum2 : (a ^ 4 + b ^ 4) % 4 = 2 := by
          have ha4 : a ^ 4 % 4 = 1 := by
            have := odd_pow_four_mod_sixteen hao
            have h4 : a ^ 4 % 16 % 4 = a ^ 4 % 4 := Nat.mod_mod_of_dvd _ (by decide)
            omega
          have hb4 : b ^ 4 % 4 = 1 := by
            have := odd_pow_four_mod_sixteen hbo
            have h4 : b ^ 4 % 16 % 4 = b ^ 4 % 4 := Nat.mod_mod_of_dvd _ (by decide)
            omega
          omega
        have h2c : 2 ∣ c := by
          have h2cp : 2 ∣ c ^ p := by rw [← heq]; omega
          exact Nat.prime_two.dvd_of_dvd_pow h2cp
        have h4cp : 4 ∣ c ^ p := by
          have h2p : 2 ^ p ∣ c ^ p := pow_dvd_pow_of_dvd h2c p
          have h42p : 2 ^ 2 ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
          exact dvd_trans h42p h2p
        rw [heq] at hsum2
        change c ^ p % 4 = 2 at hsum2
        have h0 := Nat.mod_eq_zero_of_dvd h4cp
        omega
  have hc_odd : Odd c := by
    by_contra hnc
    have h2c : 2 ∣ c := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnc)
    have h2cp : 2 ∣ c ^ p := dvd_pow h2c (by omega)
    have h1 : c ^ p % 16 % 2 = c ^ p % 2 := Nat.mod_mod_of_dvd _ (by decide)
    have h0 := Nat.mod_eq_zero_of_dvd h2cp
    omega
  have hp2_16 : p ^ 2 % 16 = 1 ∨ p ^ 2 % 16 = 9 := by
    have hmod : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
        p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by
      obtain ⟨m, rfl⟩ := hp_odd; omega
    rw [Nat.pow_mod]
    rcases hmod with h | h | h | h | h | h | h | h <;> rw [h] <;> [left; right; right; left; left; right; right; left] <;> decide
  have hpar_and_c16 : c % 16 = 1 ∧ ((2 ∣ s ∧ Odd t) ∨ (Odd s ∧ 2 ∣ t ∧ (p % 8 = 1 ∨ p % 8 = 7))) := by
    rcases Nat.even_or_odd s with hse | hso
    · have h2s : 2 ∣ s := even_iff_two_dvd.mp hse
      have hto : Odd t := by
        rcases Nat.even_or_odd t with hte | hto
        · exfalso
          have hg := Nat.dvd_gcd h2s (even_iff_two_dvd.mp hte)
          rw [hst.gcd_eq_one] at hg; omega
        · exact hto
      have hc16 : c % 16 = 1 := by
        dsimp only [c]
        rw [Nat.add_mod, Nat.mul_mod, even_pow_four_mod_sixteen h2s, mul_zero,
          odd_pow_four_mod_sixteen hto]
        decide
      exact ⟨hc16, Or.inl ⟨h2s, hto⟩⟩
    · rcases Nat.even_or_odd t with hte | hto
      · have h2t : 2 ∣ t := even_iff_two_dvd.mp hte
        have hc_eq_p2 : c % 16 = p ^ 2 % 16 := by
          dsimp only [c]
          rw [Nat.add_mod, Nat.mul_mod, odd_pow_four_mod_sixteen hso, mul_one,
            even_pow_four_mod_sixteen h2t, add_zero, Nat.mod_mod, Nat.mod_mod]
        rcases hp2_16 with h1 | h9
        · have hc16 : c % 16 = 1 := by omega
          have hp8 : p % 8 = 1 ∨ p % 8 = 7 := by
            have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
              obtain ⟨m, rfl⟩ := hp_odd; omega
            rcases hmod with hm | hm | hm | hm
            · exact Or.inl hm
            · exfalso
              have h16 : p % 16 = 3 ∨ p % 16 = 11 := by omega
              rcases h16 with h | h <;> (rw [Nat.pow_mod, h] at h1; norm_num at h1)
            · exfalso
              have h16 : p % 16 = 5 ∨ p % 16 = 13 := by omega
              rcases h16 with h | h <;> (rw [Nat.pow_mod, h] at h1; norm_num at h1)
            · exact Or.inr hm
          exact ⟨hc16, Or.inr ⟨hso, h2t, hp8⟩⟩
        · exfalso
          have hc9 : c % 16 = 9 := by omega
          have h9p : c ^ p % 16 = 9 := by
            rw [Nat.pow_mod, hc9]
            exact nine_pow_odd_mod_sixteen hp_odd
          omega
      · exfalso
        have hc_even : c % 2 = 0 := by
          dsimp only [c]
          have hp2_o : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, Nat.odd_iff.mp hp_odd]
          have hs4_o : s ^ 4 % 2 = 1 := by rw [Nat.pow_mod, Nat.odd_iff.mp hso]
          have ht4_o : t ^ 4 % 2 = 1 := by rw [Nat.pow_mod, Nat.odd_iff.mp hto]
          rw [Nat.add_mod, Nat.mul_mod, hp2_o, hs4_o, ht4_o]
        have hco := Nat.odd_iff.mp hc_odd
        omega
  have hc5 : ¬ 5 ∣ c := by
    intro h5c
    have h5cp : 5 ∣ a ^ 4 + b ^ 4 := by
      rw [heq]; exact dvd_pow h5c (by omega)
    have h5a4 : a ^ 4 % 5 = 0 ∨ a ^ 4 % 5 = 1 := by
      have : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
      rw [Nat.pow_mod]
      rcases this with h | h | h | h | h <;> rw [h] <;> [left; right; right; right; right] <;> decide
    have h5b4 : b ^ 4 % 5 = 0 ∨ b ^ 4 % 5 = 1 := by
      have : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rw [Nat.pow_mod]
      rcases this with h | h | h | h | h <;> rw [h] <;> [left; right; right; right; right] <;> decide
    have h0 := Nat.mod_eq_zero_of_dvd h5cp
    rcases h5a4 with ha0 | ha1 <;> rcases h5b4 with hb0 | hb1
    · have h5a : 5 ∣ a := Nat.prime_five.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero ha0)
      have h5b : 5 ∣ b := Nat.prime_five.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hb0)
      have hg := Nat.dvd_gcd h5a h5b
      rw [hab.gcd_eq_one] at hg; omega
    · omega
    · omega
    · omega
  have hq4 : ∀ q : ℕ, q.Prime → q ∣ c → q % 4 = 1 := by
    intro q hqp hqc
    have hq2 : q ≠ 2 := by
      intro h2; subst h2
      have h0 := Nat.mod_eq_zero_of_dvd hqc
      have ho := Nat.odd_iff.mp hc_odd
      omega
    have hc_sq : c = (p * s ^ 2) ^ 2 + (t ^ 2) ^ 2 := by dsimp only [c]; ring
    have hcop_pt : p.Coprime t := (hp.coprime_iff_not_dvd).mpr hpt
    have hcop_sum : (p * s ^ 2).Coprime (t ^ 2) :=
      (hcop_pt.mul_left (hst.pow_left 2)).pow_right 2
    rw [hc_sq] at hqc
    exact prime_mod_four_of_dvd_sum_sq hcop_sum hqp hq2 hqc
  have hmodp : (p ∣ a ∧ ¬ p ∣ b ∧ b ^ 4 % p = t ^ 4 % p) ∨
      (¬ p ∣ a ∧ p ∣ b ∧ a ^ 4 % p = t ^ 4 % p) := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hcp_mod : ((c ^ p : ℕ) : ZMod p) = ((t ^ 4 : ℕ) : ZMod p) := by
      have hc_z : (c : ZMod p) = (t : ZMod p) ^ 4 := by
        dsimp only [c]; push_cast; simp
      push_cast
      rw [hc_z, ZMod.pow_card]
    have heq_z : (a : ZMod p) ^ 4 + (b : ZMod p) ^ 4 = (t : ZMod p) ^ 4 := by
      have h1 : ((a ^ 4 + b ^ 4 : ℕ) : ZMod p) = ((c ^ p : ℕ) : ZMod p) := by rw [heq]
      rw [hcp_mod] at h1
      simpa using h1
    rcases hp.dvd_mul.mp hpab with hpa | hpb
    · left
      have hnpb : ¬ p ∣ b := fun hpb' => by
        have hg := Nat.dvd_gcd hpa hpb'
        rw [hab.gcd_eq_one] at hg
        exact hp.ne_one (Nat.dvd_one.mp hg)
      have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
      rw [ha0, zero_pow (by decide), zero_add] at heq_z
      have hcast : ((b ^ 4 : ℕ) : ZMod p) = ((t ^ 4 : ℕ) : ZMod p) := by simpa using heq_z
      exact ⟨hpa, hnpb, (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast⟩
    · right
      have hnpa : ¬ p ∣ a := fun hpa' => by
        have hg := Nat.dvd_gcd hpa' hpb
        rw [hab.gcd_eq_one] at hg
        exact hp.ne_one (Nat.dvd_one.mp hg)
      have hb0 : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
      rw [hb0, zero_pow (by decide), add_zero] at heq_z
      have hcast : ((a ^ 4 : ℕ) : ZMod p) = ((t ^ 4 : ℕ) : ZMod p) := by simpa using heq_z
      exact ⟨hnpa, hpb, (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast⟩
  exact ⟨hpar_and_c16.1, hc5, hq4, hmodp, hpar_and_c16.2⟩
