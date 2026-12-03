import OMAStatements.S_mo_381732

open OMA.S_mo_381732 in
theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  constructor
  · intro x y hx hy
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
    let e (j i : Fin n) : ℝ := if i=j then 1 else 0
    have h (j) : cone n (e j) := fun i => by simp [e]; positivity
    refine ⟨e a,e b,h a,h b,?_,?_,?_⟩ <;> simp [dot,e,Ne.symm hab]
