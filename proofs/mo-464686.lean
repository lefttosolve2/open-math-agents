import OMAStatements.S_mo_464686
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_464686.main := by
  intro n l
  induction l with
  | nil => intro _; simp
  | cons p l ih =>
    intro h
    rw [List.map_cons, List.prod_cons, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (h p (by simp)),
      ih (fun q hq => h q (by simp [hq])), List.length_cons, pow_succ']
