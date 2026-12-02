import OMAStatements.S_mo_216251
import Mathlib

theorem OMA.evalLin {m : ℕ} (t : OMA.S_mo_216251.AddTerm m) (x : Fin m → ℤ) :
    t.eval x = t.constant + ∑ j, t.coeffs j * x j := by
  induction t with
  | atom i => simp [OMA.S_mo_216251.AddTerm.eval, OMA.S_mo_216251.AddTerm.constant, OMA.S_mo_216251.AddTerm.coeffs]
  | integer z => simp [OMA.S_mo_216251.AddTerm.eval, OMA.S_mo_216251.AddTerm.constant, OMA.S_mo_216251.AddTerm.coeffs]
  | plus a b iha ihb =>
    simp only [OMA.S_mo_216251.AddTerm.eval, OMA.S_mo_216251.AddTerm.constant, OMA.S_mo_216251.AddTerm.coeffs, iha, ihb, add_mul, Finset.sum_add_distrib]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_216251.main := by
  intro n m s _ F G
  refine ⟨fun i => (F i).constant, fun i => (G i).constant, fun i => (F i).coeffs, fun i => (G i).coeffs, fun x => ?_, ?_⟩
  · simp only [OMA.evalLin]
  · simp only [OMA.evalLin]
