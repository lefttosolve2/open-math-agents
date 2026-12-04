import OMAStatements.S_arxiv_2303_13398

open OMA.S_arxiv_2303_13398

namespace OMA.S_arxiv_2303_13398

lemma magneticTranslate_comp (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (magneticTranslate r a b φ) p q =
      phase r ^ (a * d - b * c) * magneticTranslate r (a + c) (b + d) φ p q := by
  simp only [magneticTranslate, phase, ← Complex.exp_int_mul, ← mul_assoc,
    ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_intCast,
    Int.cast_add, Int.cast_sub, Int.cast_mul, div_eq_mul_inv]
  congr 1
  · congr 1
    ring
  · congr 1 <;> ring

end OMA.S_arxiv_2303_13398

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  have translate_curve (x y : ℤ) :
      magneticTranslate r x y (curve r a b φ) p q =
        -(magneticTranslate r x y (magneticTranslate r a b φ) p q +
          magneticTranslate r x y (magneticTranslate r (-a) (-b) φ) p q) := by
    simp only [magneticTranslate, curve, mul_neg, mul_add]
  change -(magneticTranslate r c d (curve r a b φ) p q +
    magneticTranslate r (-c) (-d) (curve r a b φ) p q) = _
  rw [translate_curve c d, translate_curve (-c) (-d)]
  simp only [magneticTranslate_comp, curve]
  ring_nf
