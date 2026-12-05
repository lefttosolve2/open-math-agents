import OMAReductions.R_OeisA208425_conjecture_1_R1
import Mathlib

-- Proof of OeisA208425.conjecture_1.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `OeisA208425.conjecture_1.R1.H1`

Uses `padicValRat.div`, `padicValRat.of_int`, `padicValRat.pow`, and `padicValInt_dvd_iff`
(after handling the trivial `a (p * n) = a n` case) to translate the rational $p$-adic valuation
inequality into exact integer divisibility by `p ^ (3 * (padicValNat p n + 1))`.
-/

namespace OMA.P_OeisA208425_conjecture_1_R1_H1

open OeisA208425

private lemma padicValRat_iff_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    0 ≤ padicValRat p (((a (p * n) : ℚ) - (a n : ℚ)) / ((p * n : ℚ) ^ 3)) ↔
    ((p : ℤ) ^ (3 * (padicValNat p n + 1))) ∣ ((a (p * n) : ℤ) - (a n : ℤ)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set d : ℤ := (a (p * n) : ℤ) - (a n : ℤ)
  have hcast : ((a (p * n) : ℚ) - (a n : ℚ)) = (d : ℚ) := by simp [d]
  rw [hcast]
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    have hpn_pos : 0 < p * n := Nat.mul_pos hp.pos hn
    have hpn_ne : (p * n : ℕ) ≠ 0 := ne_of_gt hpn_pos
    have hden_ne : ((p * n : ℚ) ^ 3) ≠ 0 :=
      pow_ne_zero 3 (mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast (ne_of_gt hn)))
    have hden_cast : ((p * n : ℚ) ^ 3) = ((((p * n) ^ 3 : ℕ) : ℤ) : ℚ) := by push_cast; rfl
    rw [padicValRat.div hdq hden_ne, hden_cast, padicValRat.of_int, padicValRat.of_int,
      padicValInt.of_nat]
    have hval_den : padicValNat p ((p * n) ^ 3) = 3 * (padicValNat p n + 1) := by
      rw [show (p * n) ^ 3 = (p * n) * ((p * n) * (p * n)) by ring,
        padicValNat.mul hpn_ne (mul_ne_zero hpn_ne hpn_ne),
        padicValNat.mul hpn_ne hpn_ne,
        padicValNat.mul hp.ne_zero (ne_of_gt hn), padicValNat.self hp.one_lt]
      ring
    rw [hval_den]
    have hiff1 : (0 : ℤ) ≤ (padicValInt p d : ℤ) - ((3 * (padicValNat p n + 1) : ℕ) : ℤ) ↔
        3 * (padicValNat p n + 1) ≤ padicValInt p d := by omega
    rw [hiff1]
    have hiff2 := padicValInt_dvd_iff (p := p) (a := d) (n := 3 * (padicValNat p n + 1))
    simpa [hd0] using hiff2.symm

theorem proof : OMA.R_OeisA208425_conjecture_1_R1.H1 := by
  constructor
  · intro h p hp hp5 n hn
    exact (padicValRat_iff_dvd hp hn).mp (h p hp (by omega) n hn)
  · intro h p hp hp3 n hn
    have hp5 : 5 ≤ p := by
      by_contra hlt
      push_neg at hlt
      interval_cases p
      all_goals
        first
        | exact absurd hp (by decide)
        | omega
    exact (padicValRat_iff_dvd hp hn).mpr (h p hp hp5 n hn)

end OMA.P_OeisA208425_conjecture_1_R1_H1

theorem OMA.solution : OMA.R_OeisA208425_conjecture_1_R1.H1 :=
  OMA.P_OeisA208425_conjecture_1_R1_H1.proof
