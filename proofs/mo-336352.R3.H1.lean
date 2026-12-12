import OMAReductions.R_mo_336352_R3
import Mathlib

private lemma exists_prime_dvd_mod_three_eq_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    set p := m.minFac with hp_def
    have hp_prime : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_mod_ne0 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have h3m : 3 ∣ m := dvd_trans h3p hp_dvd
      omega
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with hp1 | hp2
    · obtain ⟨k, hk⟩ := hp_dvd
      have hk_lt : k < m := by
        have hp_gt1 : 1 < p := hp_prime.one_lt
        have hk_pos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hk
            omega
          · exact hpos
        nlinarith
      have hk_mod : k % 3 = 2 := by
        have hmul : (p * k) % 3 = (p % 3 * (k % 3)) % 3 := Nat.mul_mod p k 3
        rw [← hk, hm, hp1] at hmul
        omega
      obtain ⟨q, hq_prime, hq_mod, hq_dvd⟩ := ih k hk_lt hk_mod
      exact ⟨q, hq_prime, hq_mod, dvd_trans hq_dvd ⟨p, by rw [hk, mul_comm]⟩⟩
    · exact ⟨p, hp_prime, hp2, hp_dvd⟩

theorem OMA.solution : OMA.R_mo_336352_R3.H1 := by
  intro n
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, habc, heq⟩
    rcases habc with rfl | rfl | rfl
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso
        set d : ℕ := (3 * b - 1).toNat
        set e : ℕ := (3 * c - 1).toNat
        have hd_cast : (d : ℤ) = 3 * b - 1 := by omega
        have he_cast : (e : ℤ) = 3 * c - 1 := by omega
        have hmul_nat : 3 * n ^ 2 + 1 = d * e := by
          zify
          nlinarith
        have hd_mod : d % 3 = 2 := by omega
        obtain ⟨p, hp_prime, hp_mod, hp_dvd_d⟩ := exists_prime_dvd_mod_three_eq_two d hd_mod
        have hp_dvd : p ∣ 3 * n ^ 2 + 1 := by
          rw [hmul_nat]
          exact dvd_trans hp_dvd_d ⟨e, rfl⟩
        have hp_ne2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨t, ht⟩ := hp_dvd
          rw [hk] at ht
          have : 3 * (k + k) ^ 2 + 1 = 2 * (6 * k ^ 2) + 1 := by ring
          omega
        have hp_ne3 : p ≠ 3 := by omega
        have : Fact p.Prime := ⟨hp_prime⟩
        have hz0 : ((3 * n ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff (3 * n ^ 2 + 1) p).2 hp_dvd
        have hz1 : (3 : ZMod p) * (n : ZMod p) ^ 2 + 1 = 0 := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hz0
        have hx2 : (3 * (n : ZMod p)) ^ 2 + 3 = 0 := by
          linear_combination 3 * hz1
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h2
          have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
          have := Nat.le_of_dvd (by norm_num) h2dvd
          have := hp_prime.two_le
          omega
        have h3ne : (3 : ZMod p) ≠ 0 := by
          intro h3
          have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by simpa using h3)
          have := Nat.le_of_dvd (by norm_num) h3dvd
          have := hp_prime.two_le
          omega
        set ω : ZMod p := (-1 + 3 * (n : ZMod p)) * (2 : ZMod p)⁻¹
        have h2ω : 2 * ω = -1 + 3 * (n : ZMod p) := by
          dsimp [ω]
          rw [mul_comm (2 : ZMod p), mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
        have h4 : (4 : ZMod p) * (ω ^ 2 + ω + 1) = 0 := by
          calc
            (4 : ZMod p) * (ω ^ 2 + ω + 1)
                = (2 * ω) ^ 2 + 2 * (2 * ω) + 4 := by ring
            _ = (-1 + 3 * (n : ZMod p)) ^ 2 + 2 * (-1 + 3 * (n : ZMod p)) + 4 := by rw [h2ω]
            _ = (3 * (n : ZMod p)) ^ 2 + 3 := by ring
            _ = 0 := hx2
        have h4ne : (4 : ZMod p) ≠ 0 := by
          have : (4 : ZMod p) = 2 * 2 := by norm_num
          rw [this]
          exact mul_ne_zero h2ne h2ne
        have hω_quad : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp h4).resolve_left h4ne
        have hω3 : ω ^ 3 = 1 := by
          have : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
          rw [hω_quad, mul_zero] at this
          exact sub_eq_zero.mp this
        have hω_ne1 : ω ≠ 1 := by
          intro h1
          rw [h1] at hω_quad
          apply h3ne
          linear_combination hω_quad
        let u : (ZMod p)ˣ :=
          ⟨ω, ω ^ 2, by rw [← pow_succ', hω3], by rw [← pow_succ, hω3]⟩
        have hu3 : u ^ 3 = 1 := by
          ext
          exact hω3
        have hu_ne1 : u ≠ 1 := by
          intro h1
          apply hω_ne1
          exact congrArg Units.val h1
        have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
        have hord_ne1 : orderOf u ≠ 1 := by
          rwa [ne_eq, orderOf_eq_one_iff]
        have hord_eq3 : orderOf u = 3 :=
          ((Nat.dvd_prime Nat.prime_three).mp hord_dvd3).resolve_left hord_ne1
        have h3_dvd : 3 ∣ p - 1 := by
          rw [← hord_eq3, ← ZMod.card_units p]
          exact orderOf_dvd_card
        have := hp_prime.two_le
        omega
      · refine Or.inr ⟨2 * n ^ 2 + 1, ?_, dvd_refl _⟩
        rw [hk]
        ring_nf
        omega
    · set q : ℕ := (3 * a - 1).toNat
      set c' : ℕ := c.toNat
      have hq_cast : (q : ℤ) = 3 * a - 1 := by omega
      have hc'_cast : (c' : ℤ) = c := by omega
      refine Or.inl ⟨q, by omega, ⟨c', ?_⟩⟩
      zify
      nlinarith
    · set q : ℕ := (4 * b - 1).toNat
      set a' : ℕ := (2 * a - 1).toNat
      have hq_cast : (q : ℤ) = 4 * b - 1 := by omega
      have ha'_cast : (a' : ℤ) = 2 * a - 1 := by omega
      refine Or.inr ⟨q, by omega, ⟨a', ?_⟩⟩
      zify
      nlinarith
  · rintro (⟨q, hq3, m, hm⟩ | ⟨q, hq4, m, hm⟩)
    · have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm
        · exact hpos
      refine ⟨((q / 3 : ℕ) : ℤ) + 1, 1, (m : ℤ), by omega, by omega, by omega,
        Or.inr (Or.inl rfl), ?_⟩
      have h1 : (n : ℤ) ^ 2 + 1 = (q : ℤ) * (m : ℤ) := by exact_mod_cast hm
      have hq : (q : ℤ) = 3 * ((q / 3 : ℕ) : ℤ) + 2 := by omega
      nlinarith
    · have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm
        · exact hpos
      have hm_odd : m % 2 = 1 := by
        have hq_odd : q % 2 = 1 := by omega
        have hmod : (2 * n ^ 2 + 1) % 2 = (q * m) % 2 := congrArg (· % 2) hm
        rw [Nat.mul_mod, hq_odd] at hmod
        omega
      refine ⟨((m / 2 : ℕ) : ℤ) + 1, ((q / 4 : ℕ) : ℤ) + 1, 1, by omega, by omega, by omega,
        Or.inr (Or.inr rfl), ?_⟩
      have h1 : 2 * (n : ℤ) ^ 2 + 1 = (q : ℤ) * (m : ℤ) := by exact_mod_cast hm
      have hq : (q : ℤ) = 4 * ((q / 4 : ℕ) : ℤ) + 3 := by omega
      have hm2 : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + 1 := by omega
      nlinarith
