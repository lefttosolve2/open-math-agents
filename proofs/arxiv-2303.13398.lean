import OMAStatements.S_arxiv_2303_13398
import Mathlib

open OMA.S_arxiv_2303_13398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  simp only [curve, magneticTranslate, phase]
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
  push_cast
  simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, neg_add, ← mul_assoc, ← Complex.exp_add]
  ring_nf
