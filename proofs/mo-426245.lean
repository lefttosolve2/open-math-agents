import OMAStatements.S_mo_426245
import Mathlib

open OMA.S_mo_426245

private def k (x y z : F) : F := if x = y ∧ y = z then η else 0

private lemma kk (x y z w : F) :
    k x y w + k (x+y+z) (x+y+w) y = k x z w + k (x+y+z) (x+z+w) z := by
  revert x y z w
  decide +kernel

private lemma twiceF (x : F) : 2 • x = 0 := by
  revert x
  decide

private lemma calcE (x y z w : A) : o (o x y z) (o x y w) y = o (o x y z) (o x z w) z := by
  apply Prod.ext
  · change x.1+y.1+z.1+(x.1+y.1+w.1)+y.1 = x.1+y.1+z.1+(x.1+z.1+w.1)+z.1
    linear_combination (norm := abel_nf) twiceF y.1 - twiceF z.1
  · change x.2+y.2+z.2+k x.1 y.1 z.1+(x.2+y.2+w.2+k x.1 y.1 w.1)+y.2+k (x.1+y.1+z.1) (x.1+y.1+w.1) y.1 = x.2+y.2+z.2+k x.1 y.1 z.1+(x.2+z.2+w.2+k x.1 z.1 w.1)+z.2+k (x.1+y.1+z.1) (x.1+z.1+w.1) z.1
    linear_combination (norm := abel_nf) kk x.1 y.1 z.1 w.1 + twiceF y.2 - twiceF z.2

theorem OMA.solution : type_of% @OMA.S_mo_426245.main := by
  refine ⟨?_, ?_, ?_, calcE, ?_⟩
  · intro x y z
    unfold o
    by_cases h : x.1 = y.1 ∧ y.1 = z.1 <;> by_cases h' : x.1 = z.1 ∧ z.1 = y.1 <;> simp_all [add_comm, add_left_comm, add_assoc] <;> grind
  · intro x y z
    unfold o
    by_cases h : x.1 = y.1 ∧ y.1 = z.1 <;> by_cases h' : y.1 = z.1 ∧ z.1 = x.1 <;> simp_all [add_comm, add_left_comm, add_assoc] <;> grind
  · decide +kernel
  · norm_num [Distinct3, o, a, b, c, d, e, η] <;> decide
