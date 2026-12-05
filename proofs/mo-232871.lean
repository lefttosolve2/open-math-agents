import OMAStatements.S_mo_232871

namespace OMA.P_mo_232871

open OMA.S_mo_232871

theorem solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    ext <;> simp [shear] <;> abel
  · intro x
    ext <;> simp [shear]
  · intro f hf
    have h0 := congr_fun hf (0, 0)
    have h1 := congr_fun hf (0, u)
    simp only [shear, Equiv.coe_fn_mk, Prod.mk.injEq, add_zero, zero_sub, neg_zero] at h0 h1
    have hneg : -u = 0 := by rw [h1.1, ← h0.1]
    have hu0 : u = 0 := neg_eq_zero.mp hneg
    subst hu0
    exact hu (add_zero 0)
  · intro f hf
    have h0 := congr_fun hf (0, 0)
    have h1 := congr_fun hf (u, 0)
    simp only [shear, Equiv.coe_fn_mk, Prod.mk.injEq, add_zero, sub_zero] at h0 h1
    exact hu (h1.1.trans h0.1.symm)

end OMA.P_mo_232871

theorem OMA.solution : type_of% @OMA.S_mo_232871.main :=
  OMA.P_mo_232871.solution
