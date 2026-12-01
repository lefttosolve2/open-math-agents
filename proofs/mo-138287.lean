import OMAStatements.S_mo_138287

open OMA.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w h1 h2
  cases u <;> cases v <;> cases w <;>
    simp only [weight, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
      not_true_eq_false, ite_false, ite_true] at *
  all_goals try contradiction
  all_goals nlinarith [le_max_left (2*a+b) (a+2*b), le_max_right (2*a+b) (a+2*b)]