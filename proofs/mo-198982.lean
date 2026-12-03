import OMAStatements.S_mo_198982
import Mathlib

namespace OMA.Aux198982
open OMA.S_mo_198982

theorem key (n : ℕ) : ∀ i : ℤ, (n : ℤ) ≤ i → rule90^[n] single i = decide (i = n) := by
  induction n with
  | zero => intro i _; simp [single]
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    show xor (rule90^[k] single (i - 1)) (rule90^[k] single (i + 1)) = _
    have hi' : (k : ℤ) + 1 ≤ i := by push_cast at hi; exact hi
    rw [ih (i - 1) (by omega), ih (i + 1) (by omega)]
    have h1 : ¬ (i + 1 = (k : ℤ)) := by omega
    have h2 : (i - 1 = (k : ℤ)) ↔ (i = ((k + 1 : ℕ) : ℤ)) := by push_cast; omega
    rw [show decide (i + 1 = (k : ℤ)) = false from decide_eq_false h1, Bool.xor_false]
    exact decide_eq_decide.mpr h2

end OMA.Aux198982

theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  intro n hn h
  have h1 := OMA.Aux198982.key n n le_rfl
  have h2 : OMA.S_mo_198982.single (n : ℤ) = false := by
    show decide ((n : ℤ) = 0) = false
    apply decide_eq_false
    omega
  rw [h, h2] at h1
  simp at h1
