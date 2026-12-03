import OMAStatements.S_mo_232871

open OMA.S_mo_232871

theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    ext <;> simp [shear] <;> abel
  · intro x
    ext <;> simp [shear]
  · intro f hf
    have h1 := congrArg Prod.fst (congr_fun hf (0, u))
    have h2 := congrArg Prod.fst (congr_fun hf (0, 0))
    simp only [shear, Equiv.coe_fn_mk, add_zero, zero_sub, sub_zero] at h1 h2
    have hneg : -u = 0 := h1.trans h2.symm
    have hu0 : u = 0 := neg_eq_zero.mp hneg
    rw [hu0, add_zero] at hu
    exact hu rfl
  · intro f hf
    have h1 := congrArg Prod.fst (congr_fun hf (u, 0))
    have h2 := congrArg Prod.fst (congr_fun hf (0, 0))
    simp only [shear, Equiv.coe_fn_mk, sub_zero, add_zero] at h1 h2
    exact hu (h1.trans h2.symm)
