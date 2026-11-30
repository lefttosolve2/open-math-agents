import OMAStatements.S_arxiv_1908_06041
import Mathlib

/-!
The matrix has the form `[[P, Q], [Q, P]]` with `P = -k cot z` and `Q = k / sin z`. A scalar `α`
is in the spectrum iff `α • 1 - M` is singular, i.e. `det = (α - P)² - Q² = 0`, i.e.
`α = P + Q` or `α = P - Q`, which are the two stated eigenvalues.
-/

/-- Spectrum of a symmetric `2 × 2` matrix with equal diagonal entries. -/
lemma spectrum_sym2 (P Q α : ℂ) :
    α ∈ spectrum ℂ !![P, Q; Q, P] ↔ α = P + Q ∨ α = P - Q := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons, Fin.isValue]
  simp
  constructor
  · intro h
    have : (α - (P + Q)) * (α - (P - Q)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · rintro (h | h) <;> subst h <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ k _ α
  simp only [OMA.S_arxiv_1908_06041.intervalDtN]
  rw [spectrum_sym2]
  constructor <;> rintro (h | h)
  · left; rw [h]; ring
  · right; rw [h]; ring
  · left; rw [h]; ring
  · right; rw [h]; ring
