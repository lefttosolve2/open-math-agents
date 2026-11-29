import OMAStatements.S_arxiv_2504_09429
import Mathlib

-- Section 2.1.3 of arXiv:2504.09429. Lucas' theorem gives the congruence for C(2n, n); when
-- 2u >= p both sides vanish mod p. The degree of the truncation follows since p divides
-- C(2n, n) for p <= 2n, n < p, while C(p - 1, (p - 1)/2) is prime to p.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09429.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have h3 : ∀ n : ℕ, p ≤ 2 * n → n < p → p ∣ (2 * n).choose n := by
    intro n h1 h2
    have hfac : (2 * n).choose n * n.factorial * (2 * n - n).factorial = (2 * n).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hd : p ∣ (2 * n).choose n * n.factorial * (2 * n - n).factorial := by
      rw [hfac]; exact (hp.dvd_factorial).2 h1
    have hn : ¬ p ∣ n.factorial := fun h => by
      have := (hp.dvd_factorial).1 h; omega
    have hn2 : ¬ p ∣ (2 * n - n).factorial := fun h => by
      have := (hp.dvd_factorial).1 h; omega
    rcases (hp.dvd_mul).1 hd with h | h
    · rcases (hp.dvd_mul).1 h with h | h
      · exact h
      · exact absurd h hn
    · exact absurd h hn2
  have h1 : ∀ u v : ℕ, u < p →
      (2 * (u + p * v)).choose (u + p * v) ≡ (2 * u).choose u * (2 * v).choose v [MOD p] := by
    intro u v hu
    have hl := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 * (u + p * v)) (u + p * v) p _
    have hk1 : (u + p * v) % p = u := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hu
    have hk2 : (u + p * v) / p = v := by
      rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hu, zero_add]
    rw [hk1, hk2] at hl
    by_cases h : 2 * u < p
    · have e : 2 * (u + p * v) = 2 * u + p * (2 * v) := by ring
      have hn1 : (2 * (u + p * v)) % p = 2 * u := by
        rw [e, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt h
      have hn2 : (2 * (u + p * v)) / p = 2 * v := by
        rw [e, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h, zero_add]
      rw [hn1, hn2] at hl
      exact hl
    · have e : 2 * (u + p * v) = (2 * u - p) + p * (2 * v + 1) := by
        have : p ≤ 2 * u := by omega
        zify [this]; ring
      have hn1 : (2 * (u + p * v)) % p = 2 * u - p := by
        rw [e, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
      rw [hn1, Nat.choose_eq_zero_of_lt (by omega : 2 * u - p < u), zero_mul] at hl
      have hz : (2 * u).choose u * (2 * v).choose v ≡ 0 [MOD p] :=
        (Nat.modEq_zero_iff_dvd).2 (Dvd.dvd.mul_right (h3 u (by omega) hu) _)
      exact hl.trans hz.symm
  refine ⟨h1, ?_, h3, ?_⟩
  · intro u v hu
    have := (h1 u v hu).pow 2
    rwa [mul_pow] at this
  · intro hp2
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    have hcoeff : ∀ m : ℕ, (OMA.S_arxiv_2504_09429.truncation p).coeff m =
        if m < p then ((((2 * m).choose m) ^ 2 : ℕ) : ZMod p) else 0 := by
      intro m
      unfold OMA.S_arxiv_2504_09429.truncation
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hcoeff]
      split_ifs with hmp
      · rw [ZMod.natCast_eq_zero_iff]
        exact Dvd.dvd.pow (h3 m (by omega) hmp) (by norm_num)
      · rfl
    · rw [hcoeff, if_pos (by omega)]
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hd' := hp.dvd_of_dvd_pow hd
      have hcd : (2 * ((p - 1) / 2)).choose ((p - 1) / 2) ∣ (2 * ((p - 1) / 2)).factorial :=
        ⟨((p - 1) / 2).factorial * (2 * ((p - 1) / 2) - (p - 1) / 2).factorial, by
          rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]⟩
      have hle : p ≤ 2 * ((p - 1) / 2) := (hp.dvd_factorial).1 (Dvd.dvd.trans hd' hcd)
      omega
