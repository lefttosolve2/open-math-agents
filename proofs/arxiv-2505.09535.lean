import OMAStatements.S_arxiv_2505_09535
import Mathlib

/-!
Writing P for the pairing of z with itself, the pairing of the lift with its conjugate is
-P/2 + conj (-P/2) + complexPairing B z (z.1, -z.2). The first two terms add up to -Re P and
the last one is B z.1 z.1 + B z.2 z.2 by symmetry of B, so the total is 2 B z.2 z.2.
-/

open OMA.S_arxiv_2505_09535 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V _ _ B hB z
  have key : hyperbolicPairing B (tubeLift B z) (conjugate (tubeLift B z)) =
      2 * (B z.2 z.2 : ℂ) := by
    apply Complex.ext
    · simp only [hyperbolicPairing, tubeLift, complexPairing, conjugate, star_div₀, star_neg,
        RCLike.star_def, star_ofNat, star_one, mul_one, map_neg, sub_neg_eq_add, one_mul,
        Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, neg_sub, Complex.conj_re,
        Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im,
        mul_zero, sub_zero]
      linarith
    · simp only [hyperbolicPairing, tubeLift, complexPairing, conjugate, star_div₀, star_neg,
        RCLike.star_def, star_ofNat, star_one, mul_one, map_neg, sub_neg_eq_add, one_mul,
        Complex.add_im, Complex.div_ofNat_im, Complex.neg_im, neg_add_rev, Complex.conj_im, neg_neg,
        Complex.mul_im, Complex.re_ofNat, Complex.ofReal_im, mul_zero, Complex.im_ofNat,
        Complex.ofReal_re, zero_mul, add_zero]
      linarith [hB z.1 z.2]
  rw [key]
  ring
