import OMAReductions.R_oeis_a353960_R2_H1_R1
import Mathlib

/-!
A prime `p` has two divisors, so `10 < p / 2` forces `22 ≤ p`; in particular `p` is coprime
to `8`. Then `8 * p` has `4 * 2 = 8` divisors and `(8 * p) / 8 = p`, so `x = 8 * p` works.
-/

theorem OMA.solution : OMA.R_oeis_a353960_R2_H1_R1.H1 := by
  intro p hp hbig
  have hcard : p.divisors.card = 2 := by
    rw [Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]
  rw [hcard] at hbig
  have hp22 : 22 ≤ p := by omega
  have hcop : Nat.Coprime 8 p := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  refine ⟨8 * p, by omega, ?_⟩
  have h8 : (Nat.divisors 8).card = 4 := by decide
  rw [Nat.Coprime.card_divisors_mul hcop, hcard, h8]
  omega
