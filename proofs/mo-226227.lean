import OMAStatements.S_mo_226227
import Mathlib
open OMA.S_mo_226227
theorem OMA.solution : type_of% @OMA.S_mo_226227.main := by
  intro A inst d
  induction d with
  | zero =>
    intro f
    simp only [DegreeLE, pow_zero, one_smul, sub_eq_zero]
    constructor
    · intro hf
      simpa using hf 1 0
    · intro hf h x
      have cases2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      have hc (t : ZMod 2) : f t = f 0 := by
        rcases cases2 t with rfl | rfl
        · rfl
        · exact hf
      exact (hc _).trans (hc _).symm
  | succ d ih =>
    intro f
    change (∀ h : ZMod 2, DegreeLE d (fun x => f (x+h) - f x)) ↔ _
    simp only [ih, pow_succ, mul_smul, two_smul]
    have hh : (1+1 : ZMod 2) = 0 := by decide
    have he : (f 0 - f 1) - (f 1 - f 0) = -((f 1 - f 0) + (f 1 - f 0)) := by abel
    constructor
    · intro H
      simpa only [hh, zero_add, he, smul_neg, neg_eq_zero] using H 1
    · intro H h
      have cases2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases cases2 h with rfl | rfl
      · simp
      · simpa only [hh, zero_add, he, smul_neg, neg_eq_zero] using H
