import OMAStatements.S_mo_232871

open OMA.S_mo_232871

theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G inst u hu
  constructor
  · intro p q
    ext <;> simp [shear] <;> abel
  constructor
  · intro x
    simp [shear]
  constructor
  · intro f heq
    have h0 := congrArg Prod.fst (congrFun heq (0,0))
    have h1 := congrArg Prod.fst (congrFun heq (0,u))
    simp [shear] at h0 h1
    have hu0 : -u = 0 := h1.trans h0.symm
    have : u = 0 := neg_eq_zero.mp hu0
    subst u
    exact hu (by simp)
  · intro f heq
    have h0 := congrArg Prod.fst (congrFun heq (u,u))
    have h1 := congrArg Prod.fst (congrFun heq (0,u))
    simp [shear] at h0 h1
    apply hu
    rw [← h0] at h1
    have hh := congrArg (fun x => x + u) h1
    simpa using hh.symm