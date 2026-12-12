import OMAStatements.S_mo_415014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415014.main := by
  refine ⟨fun a b u v => a*v - b*u, Polynomial.X, Polynomial.X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b u v; rfl
  · intro a b t
    simp only [Polynomial.eval_X]
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  · intro a b s
    simp only [Polynomial.eval_X]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · intro a b; ring
  · intro a b u v hab huv hF
    simp only at hF
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := by grind
      have hu : u = 0 := by grind
      refine ⟨v / b, ?_, ?_, ?_⟩
      · grind
      · simp [hu]
      · field_simp
    · refine ⟨u / a, ?_, ?_, ?_⟩
      · grind
      · field_simp
      · field_simp
        linear_combination hF
  · simp
  · intro u v; simp
