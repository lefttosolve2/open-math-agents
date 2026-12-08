import Research.HarmonicFactorialResidues
import Mathlib.NumberTheory.Harmonic.Int

/-!
# The exact 2-adic valuation of every A000276 term

At index n+2 the valuation is the valuation of (n+1)! minus floor(log₂ n).
Legendre's formula evaluates the factorial valuation using the binary digits.
-/

namespace HarmonicFactorialResidues

private theorem harmonic_sub_one {n : ℕ} (hn : 2 ≤ n) :
    padicValRat 2 (harmonic n - 1) = -(Nat.log 2 n : ℤ) := by
  have hlog := Nat.log_pos (by decide : 1 < 2) hn
  have hne : harmonic n ≠ 1 := by
    intro h
    have he := padicValRat_two_harmonic n
    rw [h, padicValRat.one] at he
    omega
  have hdiff : padicValRat 2 (harmonic n) ≠ padicValRat 2 (-1) := by
    rw [padicValRat.neg, padicValRat.one, padicValRat_two_harmonic]
    omega
  rw [sub_eq_add_neg, padicValRat.add_eq_min (by simpa [← sub_eq_add_neg] using sub_ne_zero.mpr hne)
    (harmonic_pos (by omega)).ne' (by decide) hdiff,
    padicValRat.neg, padicValRat.one, padicValRat_two_harmonic, min_eq_left (by omega)]

theorem binary_valuation (n : ℕ) (hn : 2 ≤ n) :
    padicValInt 2 (term (n+2)) = n + 1 - (Nat.digits 2 (n+1)).sum - Nat.log 2 n := by
  have hlog := Nat.log_pos (by decide : 1 < 2) hn
  have hne : harmonic n - 1 ≠ 0 := by
    intro hz
    have he := harmonic_sub_one hn
    rw [hz, padicValRat.zero] at he
    omega
  have hv := congrArg (padicValRat 2) (term_eq n)
  rw [padicValRat.of_int, padicValRat.mul (by positivity) hne,
    padicValRat.of_nat, harmonic_sub_one hn] at hv
  have hf := sub_one_mul_padicValNat_factorial (p := 2) (n+1)
  simp only [Nat.reduceSub, one_mul] at hf
  rw [hf] at hv
  omega

#print axioms binary_valuation

end HarmonicFactorialResidues
