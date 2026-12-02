import OMAReductions.R_oeis_a110073_R1_H2_R1
import Mathlib

/-!
For a prime p coprime to 30030 with 5 dividing p + 1 and b at least 3,
the equation sigma(2 * 5^b * p) = 2 * (2 * 5^b * p) - phi(phi(2 * 5^b * p))
simplifies to the exact identity
  16 * 5^(b - 2) * (4 * phi(p - 1) + 25) = (5^b + 3) * (p + 1).
This forces 5^(b - 2) | p + 1 and compares 2-adic valuations to eliminate
b ≡ 3 (mod 4), forcing b ≥ 4 and 25 | p + 1. The upper bound 3 * phi(p - 1) ≤ p - 1
when 6 | p - 1 then rules out p ≡ 1 (mod 3), leaving p ≡ 2 (mod 3) and
phi(p - 1) ≡ 2 (mod 3), split into the even-b case (p ≡ 3 mod 8) and the
b ≡ 1 (mod 4) case (p ≡ 1 mod 4).
-/

namespace OMA.R_oeis_a110073_R1_H2_R1_H2_R1

section Helpers

private lemma totient_four_mul_of_even {m : ℕ} (hm : 2 ∣ m) :
    (4 * m).totient = 4 * m.totient := by
  have h1 : (2 * m).totient = 2 * m.totient :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two hm
  have h2 : (2 * (2 * m)).totient = 2 * (2 * m).totient :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 m)
  calc
    (4 * m).totient = (2 * (2 * m)).totient := by ring_nf
    _ = 2 * (2 * m).totient := h2
    _ = 2 * (2 * m.totient) := by rw [h1]
    _ = 4 * m.totient := by ring

private lemma four_mul_sigma_five_pow (b : ℕ) :
    4 * ArithmeticFunction.sigma 1 (5 ^ b) + 1 = 5 ^ (b + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_five]
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hpow : 5 ^ (b + 2) = 5 * 5 ^ (b + 1) := by ring
    omega

private lemma master_identity {b p : ℕ} (hb : 3 ≤ b) (hp : p.Prime)
    (hcop : Nat.Coprime p 30030) (h5p : 5 ∣ p + 1)
    (heq : (ArithmeticFunction.sigma 1 (2 * 5 ^ b * p) : ℤ) =
      2 * ((2 * 5 ^ b * p : ℕ) : ℤ) - ((2 * 5 ^ b * p).totient.totient : ℤ)) :
    16 * 5 ^ (b - 2) * (4 * (p - 1).totient + 25) = (5 ^ b + 3) * (p + 1) := by
  have hp2 : Nat.Coprime p 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 30030)
  have hp5 : Nat.Coprime p 5 := hcop.coprime_dvd_right (by decide : 5 ∣ 30030)
  have h2_5b : Nat.Coprime 2 (5 ^ b) :=
    (Nat.coprime_pow_right_iff (by omega) _ _).mpr (by decide)
  have h25b_p : Nat.Coprime (2 * 5 ^ b) p :=
    (hp2.symm).mul_left ((Nat.coprime_pow_left_iff (by omega) _ _).mpr hp5.symm)
  have hsig : ArithmeticFunction.sigma 1 (2 * 5 ^ b * p) =
      3 * ArithmeticFunction.sigma 1 (5 ^ b) * (p + 1) := by
    have hsigp : ArithmeticFunction.sigma 1 p = p + 1 := by
      simpa [Finset.sum_range_succ, add_comm] using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h25b_p,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2_5b,
      show ArithmeticFunction.sigma 1 2 = 3 by decide, hsigp]
  have h2_dvd_pm1 : 2 ∣ p - 1 := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd hp2 (by decide)
      · exact h
    omega
  have h5_ndvd_pm1 : ¬ 5 ∣ p - 1 := by
    intro h5m
    have h5_2 : 5 ∣ (p + 1) - (p - 1) := Nat.dvd_sub h5p h5m
    have h2eq : (p + 1) - (p - 1) = 2 := by
      have := hp.two_le
      omega
    rw [h2eq] at h5_2
    omega
  have htot1 : (2 * 5 ^ b * p).totient = 5 ^ (b - 1) * (4 * (p - 1)) := by
    rw [Nat.totient_mul h25b_p, Nat.totient_mul h2_5b, Nat.totient_two, one_mul,
      Nat.totient_prime hp]
    have hb1 : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb1]
    rw [Nat.totient_prime_pow_succ Nat.prime_five]
    ring
  have hcop_tot : Nat.Coprime (5 ^ (b - 1)) (4 * (p - 1)) := by
    refine (Nat.coprime_pow_left_iff (by omega) _ _).mpr ?_
    refine (Nat.prime_five.coprime_iff_not_dvd).mpr ?_
    intro hdvd
    rcases Nat.prime_five.dvd_mul.mp hdvd with h54 | h5m
    · omega
    · exact h5_ndvd_pm1 h5m
  have htot2 : (2 * 5 ^ b * p).totient.totient = 16 * 5 ^ (b - 2) * (p - 1).totient := by
    rw [htot1, Nat.totient_mul hcop_tot, totient_four_mul_of_even h2_dvd_pm1]
    have hb2 : b - 1 = (b - 2) + 1 := by omega
    conv_lhs => rw [hb2]
    rw [Nat.totient_prime_pow_succ Nat.prime_five]
    ring
  have hsig4 := four_mul_sigma_five_pow b
  have h5b_eq : 5 ^ b = 25 * 5 ^ (b - 2) := by
    have hb2 : b = (b - 2) + 2 := by omega
    conv_lhs => rw [hb2, pow_add]
    ring
  have h5b1_eq : 5 ^ (b + 1) = 5 * 5 ^ b := by ring
  rw [hsig, htot2] at heq
  have h4z : (4 : ℤ) * (3 * ArithmeticFunction.sigma 1 (5 ^ b) * (p + 1) : ℕ) =
      4 * (2 * ((2 * 5 ^ b * p : ℕ) : ℤ) - ((16 * 5 ^ (b - 2) * (p - 1).totient : ℕ) : ℤ)) :=
    congrArg (4 * ·) heq
  have hsig4z : (4 : ℤ) * (ArithmeticFunction.sigma 1 (5 ^ b) : ℤ) = (5 : ℤ) ^ (b + 1) - 1 := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hsig4
    push_cast at h
    linarith
  have h5bz : (5 : ℤ) ^ b = 25 * (5 : ℤ) ^ (b - 2) := by exact_mod_cast h5b_eq
  have h5b1z : (5 : ℤ) ^ (b + 1) = 5 * (5 : ℤ) ^ b := by exact_mod_cast h5b1_eq
  zify
  push_cast at h4z
  have hcalc : (4 : ℤ) * (3 * (ArithmeticFunction.sigma 1 (5 ^ b) : ℤ) * ((p : ℤ) + 1)) =
      3 * ((5 : ℤ) ^ (b + 1) - 1) * ((p : ℤ) + 1) := by
    calc
      (4 : ℤ) * (3 * (ArithmeticFunction.sigma 1 (5 ^ b) : ℤ) * ((p : ℤ) + 1))
          = 3 * (4 * (ArithmeticFunction.sigma 1 (5 ^ b) : ℤ)) * ((p : ℤ) + 1) := by ring
      _ = 3 * ((5 : ℤ) ^ (b + 1) - 1) * ((p : ℤ) + 1) := by rw [hsig4z]
  rw [hcalc, h5b1z] at h4z
  linarith

private lemma five_pow_mod_sixteen (b : ℕ) :
    (b % 4 = 0 → 5 ^ b % 16 = 1) ∧
    (b % 4 = 1 → 5 ^ b % 16 = 5) ∧
    (b % 4 = 2 → 5 ^ b % 16 = 9) ∧
    (b % 4 = 3 → 5 ^ b % 16 = 13) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hb; rw [pow_succ, Nat.mul_mod, h3 (by omega)]
    · intro hb; rw [pow_succ, Nat.mul_mod, h0 (by omega)]
    · intro hb; rw [pow_succ, Nat.mul_mod, h1 (by omega)]
    · intro hb; rw [pow_succ, Nat.mul_mod, h2 (by omega)]

private lemma card_coprime_six_range (m : ℕ) :
    ((Finset.range (6 * m)).filter (fun x => x % 6 = 1 ∨ x % 6 = 5)).card = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h6 : 6 * (m + 1) = 6 * m + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h6]
    simp only [Finset.range_add_one, Finset.filter_insert]
    simp [show (6 * m) % 6 = 0 by omega,
      show (6 * m + 1) % 6 = 1 by omega,
      show (6 * m + 1 + 1) % 6 = 2 by omega,
      show (6 * m + 1 + 1 + 1) % 6 = 3 by omega,
      show (6 * m + 1 + 1 + 1 + 1) % 6 = 4 by omega,
      show (6 * m + 1 + 1 + 1 + 1 + 1) % 6 = 5 by omega, ih]
    omega

private lemma three_mul_totient_le_of_six_dvd {n : ℕ} (h6 : 6 ∣ n) :
    3 * n.totient ≤ n := by
  rcases h6 with ⟨m, rfl⟩
  rw [Nat.totient]
  have hsub : (Finset.range (6 * m)).filter (fun a => (6 * m).Coprime a) ⊆
      (Finset.range (6 * m)).filter (fun x => x % 6 = 1 ∨ x % 6 = 5) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hcop6 : Nat.Coprime 6 x := hx.2.coprime_dvd_left (dvd_mul_right 6 m)
    have hcop2 : Nat.Coprime 2 x := hcop6.coprime_dvd_left (by decide : 2 ∣ 6)
    have hcop3 : Nat.Coprime 3 x := hcop6.coprime_dvd_left (by decide : 3 ∣ 6)
    have h2 : x % 2 ≠ 0 := fun h => by
      have hd : 2 ∣ x := Nat.dvd_of_mod_eq_zero h
      have h1 : 2 ∣ 1 := hcop2.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd
      omega
    have h3 : x % 3 ≠ 0 := fun h => by
      have hd : 3 ∣ x := Nat.dvd_of_mod_eq_zero h
      have h1 : 3 ∣ 1 := hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd
      omega
    omega
  have hle := Finset.card_le_card hsub
  rw [card_coprime_six_range] at hle
  omega

private lemma structural_constraints {b p : ℕ} (hb : 3 ≤ b) (hp : p.Prime)
    (hcop : Nat.Coprime p 30030) (h5p : 5 ∣ p + 1)
    (hid : 16 * 5 ^ (b - 2) * (4 * (p - 1).totient + 25) = (5 ^ b + 3) * (p + 1)) :
    5 ^ (b - 2) ∣ p + 1 ∧ p % 3 = 2 ∧ (p - 1).totient % 3 = 2 ∧
      ((4 ≤ b ∧ b % 2 = 0 ∧ p % 8 = 3) ∨ (5 ≤ b ∧ b % 4 = 1 ∧ p % 4 = 1)) := by
  have hp2 : Nat.Coprime p 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 30030)
  have hp3 : Nat.Coprime p 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 30030)
  have hodd_p : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd hp2 (by decide)
    · exact h
  have h5_dvd_p1 : 5 ^ (b - 2) ∣ p + 1 := by
    have hcop5 : Nat.Coprime (5 ^ (b - 2)) (5 ^ b + 3) := by
      refine (Nat.coprime_pow_left_iff (by omega) _ _).mpr ?_
      refine (Nat.prime_five.coprime_iff_not_dvd).mpr ?_
      intro hdvd
      have h5b : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
      have h53 : 5 ∣ 3 := (Nat.dvd_add_right h5b).mp hdvd
      omega
    have hdvd_prod : 5 ^ (b - 2) ∣ (5 ^ b + 3) * (p + 1) := by
      rw [← hid]
      exact ⟨16 * (4 * (p - 1).totient + 25), by ring⟩
    exact hcop5.dvd_of_dvd_mul_left hdvd_prod
  have hlhs_mod32 : ¬ 32 ∣ (5 ^ b + 3) * (p + 1) := by
    rw [← hid]
    intro h32
    rcases h32 with ⟨k, hk⟩
    have heq16 : 16 * (5 ^ (b - 2) * (4 * (p - 1).totient + 25)) = 16 * (2 * k) := by
      calc
        16 * (5 ^ (b - 2) * (4 * (p - 1).totient + 25))
            = 16 * 5 ^ (b - 2) * (4 * (p - 1).totient + 25) := by ring
        _ = 32 * k := hk
        _ = 16 * (2 * k) := by ring
    have heq : 5 ^ (b - 2) * (4 * (p - 1).totient + 25) = 2 * k :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) heq16
    have hodd5 : (5 ^ (b - 2)) % 2 = 1 := by
      rw [Nat.pow_mod]; simp
    have hodd_prod : (5 ^ (b - 2) * (4 * (p - 1).totient + 25)) % 2 = 1 := by
      rw [Nat.mul_mod, hodd5]; omega
    omega
  have hlhs_dvd16 : 16 ∣ (5 ^ b + 3) * (p + 1) := by
    rw [← hid]
    exact ⟨5 ^ (b - 2) * (4 * (p - 1).totient + 25), by ring⟩
  have hmod16 := five_pow_mod_sixteen b
  have hb_ne3 : b % 4 ≠ 3 := by
    intro hb3
    have h5_13 : 5 ^ b % 16 = 13 := hmod16.2.2.2 hb3
    have h16_dvd : 16 ∣ 5 ^ b + 3 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2_dvd : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact hlhs_mod32 (by
      rcases h16_dvd with ⟨u, hu⟩
      rcases h2_dvd with ⟨v, hv⟩
      exact ⟨u * v, by rw [hu, hv]; ring⟩)
  have hb4 : 4 ≤ b := by omega
  have h25_dvd : 25 ∣ p + 1 :=
    (show 5 ^ 2 ∣ 5 ^ (b - 2) from Nat.pow_dvd_pow 5 (by omega)).trans h5_dvd_p1
  have hp_mod3 : p % 3 = 2 := by
    have hne0 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have h1 : 3 ∣ 1 := hp3.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl
      omega
    by_contra hne2
    have hp1 : p % 3 = 1 := by omega
    have h6_dvd : 6 ∣ p - 1 := by
      have hp2le := hp.two_le
      clear * - hodd_p hp1 hp2le
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have htot_le : 3 * (p - 1).totient ≤ p - 1 := three_mul_totient_le_of_six_dvd h6_dvd
    have h5b_eq : 5 ^ b = 25 * 5 ^ (b - 2) := by
      have hb2 : b = (b - 2) + 2 := by omega
      conv_lhs => rw [hb2, pow_add]
      ring
    have h5pos : 0 < 5 ^ (b - 2) := pow_pos (by decide) _
    have hineq : 3 * (5 ^ b + 3) * (p + 1) ≤ 16 * 5 ^ (b - 2) * (4 * (p - 1) + 75) := by
      calc
        3 * (5 ^ b + 3) * (p + 1) = 3 * ((5 ^ b + 3) * (p + 1)) := by ring
        _ = 3 * (16 * 5 ^ (b - 2) * (4 * (p - 1).totient + 25)) := by rw [← hid]
        _ = 16 * 5 ^ (b - 2) * (4 * (3 * (p - 1).totient) + 75) := by ring
        _ ≤ 16 * 5 ^ (b - 2) * (4 * (p - 1) + 75) := by gcongr
    rw [h5b_eq] at hineq
    have h75 : 75 * 5 ^ (b - 2) * (p + 1) ≤ 16 * 5 ^ (b - 2) * (4 * (p - 1) + 75) := by
      have hle1 : 75 * 5 ^ (b - 2) * (p + 1) ≤ 3 * (25 * 5 ^ (b - 2) + 3) * (p + 1) := by
        have h1 : 75 * 5 ^ (b - 2) ≤ 3 * (25 * 5 ^ (b - 2) + 3) := by omega
        exact Nat.mul_le_mul_right (p + 1) h1
      exact hle1.trans hineq
    have hcancel : 75 * (p + 1) ≤ 16 * (4 * (p - 1) + 75) := by
      have hmul : 5 ^ (b - 2) * (75 * (p + 1)) ≤ 5 ^ (b - 2) * (16 * (4 * (p - 1) + 75)) := by
        calc
          5 ^ (b - 2) * (75 * (p + 1)) = 75 * 5 ^ (b - 2) * (p + 1) := by ring
          _ ≤ 16 * 5 ^ (b - 2) * (4 * (p - 1) + 75) := h75
          _ = 5 ^ (b - 2) * (16 * (4 * (p - 1) + 75)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul h5pos
    clear * - hcancel hp h25_dvd
    have hple : p ≤ 96 := by omega
    rcases h25_dvd with ⟨k, hk⟩
    have hk_le : k ≤ 3 := by omega
    interval_cases k
    · omega
    · have hp24 : p = 24 := by omega
      rw [hp24] at hp; exact absurd hp (by decide)
    · have hp49 : p = 49 := by omega
      rw [hp49] at hp; exact absurd hp (by decide)
    · have hp74 : p = 74 := by omega
      rw [hp74] at hp; exact absurd hp (by decide)
  have htot_mod3 : (p - 1).totient % 3 = 2 := by
    have h3_rhs : 3 ∣ (5 ^ b + 3) * (p + 1) :=
      dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by clear * - hp_mod3; omega)) _
    rw [← hid] at h3_rhs
    have hcop3 : Nat.Coprime 3 (16 * 5 ^ (b - 2)) := by
      refine (by decide : Nat.Coprime 3 16).mul_right ?_
      exact (Nat.coprime_pow_right_iff (by clear * - hb4; omega) _ _).mpr (by decide)
    have h3_fac : 3 ∣ 4 * (p - 1).totient + 25 := hcop3.dvd_of_dvd_mul_left h3_rhs
    rcases h3_fac with ⟨t, ht⟩
    clear * - ht
    omega
  have hbranch : (4 ≤ b ∧ b % 2 = 0 ∧ p % 8 = 3) ∨ (5 ≤ b ∧ b % 4 = 1 ∧ p % 4 = 1) := by
    clear * - hb4 hb_ne3 hmod16 hlhs_dvd16 hlhs_mod32 hodd_p
    have hb_cases : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 := by omega
    rcases hb_cases with hb0 | hb1 | hb2
    · left
      refine ⟨hb4, by omega, ?_⟩
      have h5_1 : 5 ^ b % 16 = 1 := hmod16.1 hb0
      have h53_4 : (5 ^ b + 3) % 8 = 4 := by omega
      have h4_p1 : 4 ∣ p + 1 := by
        rcases hlhs_dvd16 with ⟨u, hu⟩
        have h1 : ((5 ^ b + 3) * (p + 1)) % 16 = 0 := by rw [hu]; omega
        have h2 : (5 ^ b + 3) % 16 = 4 := by omega
        rw [Nat.mul_mod, h2] at h1
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hn8_p1 : ¬ 8 ∣ p + 1 := by
        intro h8
        have h4_53 : 4 ∣ 5 ^ b + 3 := Nat.dvd_of_mod_eq_zero (by omega)
        exact hlhs_mod32 (by
          rcases h4_53 with ⟨u, hu⟩
          rcases h8 with ⟨v, hv⟩
          exact ⟨u * v, by rw [hu, hv]; ring⟩)
      omega
    · right
      refine ⟨by omega, hb1, ?_⟩
      have h5_5 : 5 ^ b % 16 = 5 := hmod16.2.1 hb1
      have h8_53 : 8 ∣ 5 ^ b + 3 := Nat.dvd_of_mod_eq_zero (by omega)
      have hn4_p1 : ¬ 4 ∣ p + 1 := by
        intro h4
        exact hlhs_mod32 (by
          rcases h8_53 with ⟨u, hu⟩
          rcases h4 with ⟨v, hv⟩
          exact ⟨u * v, by rw [hu, hv]; ring⟩)
      omega
    · left
      refine ⟨hb4, by omega, ?_⟩
      have h5_9 : 5 ^ b % 16 = 9 := hmod16.2.2.1 hb2
      have h4_p1 : 4 ∣ p + 1 := by
        rcases hlhs_dvd16 with ⟨u, hu⟩
        have h1 : ((5 ^ b + 3) * (p + 1)) % 16 = 0 := by rw [hu]; omega
        have h2 : (5 ^ b + 3) % 16 = 12 := by omega
        rw [Nat.mul_mod, h2] at h1
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hn8_p1 : ¬ 8 ∣ p + 1 := by
        intro h8
        have h4_53 : 4 ∣ 5 ^ b + 3 := Nat.dvd_of_mod_eq_zero (by omega)
        exact hlhs_mod32 (by
          rcases h4_53 with ⟨u, hu⟩
          rcases h8 with ⟨v, hv⟩
          exact ⟨u * v, by rw [hu, hv]; ring⟩)
      omega
  exact ⟨h5_dvd_p1, hp_mod3, htot_mod3, hbranch⟩

end Helpers

/-- Even exponent case: b ≥ 4 even, p ≡ 3 (mod 8), p ≡ 2 (mod 3),
    phi(p - 1) ≡ 2 (mod 3), and 5^(b - 2) | p + 1. -/
def H1 : Prop :=
  ∀ b p : ℕ, 4 ≤ b → b % 2 = 0 → p.Prime → Nat.Coprime p 30030 →
    5 ^ (b - 2) ∣ p + 1 → p % 8 = 3 → p % 3 = 2 → (p - 1).totient % 3 = 2 →
    16 * 5 ^ (b - 2) * (4 * (p - 1).totient + 25) ≠ (5 ^ b + 3) * (p + 1)

/-- Odd exponent case: b ≥ 5 with b ≡ 1 (mod 4), p ≡ 1 (mod 4), p ≡ 2 (mod 3),
    phi(p - 1) ≡ 2 (mod 3), and 5^(b - 2) | p + 1. -/
def H2 : Prop :=
  ∀ b p : ℕ, 5 ≤ b → b % 4 = 1 → p.Prime → Nat.Coprime p 30030 →
    5 ^ (b - 2) ∣ p + 1 → p % 4 = 1 → p % 3 = 2 → (p - 1).totient % 3 = 2 →
    16 * 5 ^ (b - 2) * (4 * (p - 1).totient + 25) ≠ (5 ^ b + 3) * (p + 1)

theorem main : H1 → H2 → OMA.R_oeis_a110073_R1_H2_R1.H2 := by
  intro h1 h2 b p hb hp hcop h5p heq
  have hid := master_identity hb hp hcop h5p heq
  obtain ⟨h5_dvd, hp3, htot3, hbranch⟩ := structural_constraints hb hp hcop h5p hid
  rcases hbranch with ⟨hb4, hbeven, hp8⟩ | ⟨hb5, hb1, hp4⟩
  · exact h1 b p hb4 hbeven hp hcop h5_dvd hp8 hp3 htot3 hid
  · exact h2 b p hb5 hb1 hp hcop h5_dvd hp4 hp3 htot3 hid

end OMA.R_oeis_a110073_R1_H2_R1_H2_R1
