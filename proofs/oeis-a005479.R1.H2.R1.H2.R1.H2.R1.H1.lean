import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1

/-! # Four proper divisors of power-of-two-index Lucas numbers

The divisors are the four published witnesses in @1-13rm0d’s OMA reduction (#253566).
The proof uses the modular Lucas doubling formula from @mushfique-dgist’s preceding OMA reduction (#183939). Five doublings compute a common lower bound for the four terms.
Checked adaptation by @vincentkoc with OpenAI Codex.
-/

open OMA.S_oeis_a005479
open private lucas_two_pow_mod_eq lucas_two_pow_eq lucas_le_mono_ge1 from
  OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1

namespace LucasFourFactors

private theorem proper_factor (a q : ℕ) (ha : 6 ≤ a)
    (hq : 2 ≤ q) (hsmall : q < 23725150497407)
    (hzero : Nat.iterate (fun x => (x * x + (q - 2)) % q) (a - 1) (3 % q) = 0) :
    q ∣ lucas (2 ^ a) ∧ q < lucas (2 ^ a) := by
  constructor
  · exact Nat.dvd_iff_mod_eq_zero.mpr ((lucas_two_pow_mod_eq q hq a (by omega)).trans hzero)
  · have hbase : lucas (2 ^ 6) = 23725150497407 := by
      rw [lucas_two_pow_eq 6 (by decide)]
      decide
    refine hsmall.trans_le ?_
    rw [← hbase]
    exact lucas_le_mono_ge1 (by decide) (Nat.pow_le_pow_right (by decide) ha)

end LucasFourFactors

open LucasFourFactors in
theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1.H1 :=
  ⟨proper_factor 19 16074670081 (by decide) (by decide) (by decide) (by decide),
   proper_factor 22 1811939329 (by decide) (by decide) (by decide) (by decide),
   proper_factor 23 167772161 (by decide) (by decide) (by decide) (by decide),
   proper_factor 28 3758096383 (by decide) (by decide) (by decide) (by decide)⟩
