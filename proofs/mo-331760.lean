import OMAStatements.S_mo_331760

open OMA.S_mo_331760


theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if x > 1/2 then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    constructor
    · nlinarith [hx.1]
    · ring
  · intro x hx
    dsimp only
    rw [if_pos hx.1]
    constructor
    · linarith [hx.1]
    constructor
    · ring
    constructor
    · nlinarith [hx.1]
    · ring
  · intro x hx
    dsimp only
    have hxle : ¬ x > 1/2 := by linarith [hx.2]
    rw [if_neg hxle]
    constructor
    · nlinarith [hx.1]
    constructor
    · ring
    constructor
    · nlinarith [hx.2]
    · intro h
      linarith
  · exact Set.Ioo_infinite (by norm_num : (1/2 : ℝ) < 1)
  · intro x hx y hy hxy
    have hsq : x^2 = y^2 := by linarith
    have hsum : x + y ≠ 0 := by nlinarith [hx.1, hy.1]
    have hfac : (x - y) * (x + y) = 0 := by
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum)
