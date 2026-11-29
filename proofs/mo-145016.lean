import OMAStatements.S_mo_145016

/-!
# Proof of mo-145016

Every real-valued functional `H` on `L²[0,1]` satisfying `H (conv f g) = H f + H g`
vanishes identically on `L²[0,1]`. Indeed, the zero function `0` lies in `L²[0,1]`
and satisfies `conv f 0 = 0` for every `f`, so `H 0 = H (conv f 0) = H f + H 0`,
yielding `H f = 0`.
-/

open MeasureTheory OMA.S_mo_145016

/-- Convolving any function with the zero function yields the zero function. -/
private lemma conv_zero (f : ℝ → ℝ) : conv f 0 = 0 := by
  ext x
  simp [conv]

/-- A real functional on `L²[0,1]` turning convolution into addition is identically zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_145016.main := by
  intro H hH f hf
  have h := hH f 0 hf MemLp.zero
  rw [conv_zero] at h
  linarith
