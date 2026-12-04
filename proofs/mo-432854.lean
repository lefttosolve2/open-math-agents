import OMAStatements.S_mo_432854

open OMA.S_mo_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  constructor
  · intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    funext i
    fin_cases i <;> simp_all [plane]
  constructor
  · intro a b h
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    funext i
    fin_cases i <;> simp_all [line]
  · intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp only [plane, line, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at h0 h1 h2 h3 h4
    constructor <;> funext i <;> fin_cases i <;> simp_all