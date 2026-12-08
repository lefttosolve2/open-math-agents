import OMAStatements.S_mo_434375

open OMA.S_mo_434375

namespace OMA.S_mo_434375

def actionA : Action V V where
  act v x := v + x
  zero_act := by
    intro x
    exact zero_add x
  add_act := by
    intro g h x
    exact add_assoc g h x

def phi (v : V) : V := (v.1 + v.2, 0)

lemma phi_zero : phi (0 : V) = 0 := by
  ext <;> simp [phi]

lemma phi_add (g h : V) : phi (g + h) = phi g + phi h := by
  ext <;> simp [phi] <;> abel

def actionB : Action V V where
  act v x := phi v + x
  zero_act := by
    intro x
    change phi 0 + x = x
    rw [phi_zero]
    exact zero_add x
  add_act := by
    intro g h x
    change phi (g + h) + x = phi g + (phi h + x)
    rw [phi_add]
    exact add_assoc (phi g) (phi h) x

def swapV : V ≃ V where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv := by
    intro x
    cases x
    rfl
  right_inv := by
    intro x
    cases x
    rfl

lemma basis_actionA_card : (basis actionA).card = 1 := by
  decide

lemma basis_actionB_card : (basis actionB).card = 4 := by
  decide

lemma finrank_actionA : Module.finrank ℤ (K0 actionA) = 1 := by
  change Module.finrank ℤ (↥(basis actionA) → ℤ) = 1
  rw [Module.finrank_pi]
  simp [basis_actionA_card]

lemma finrank_actionB : Module.finrank ℤ (K0 actionB) = 4 := by
  change Module.finrank ℤ (↥(basis actionB) → ℤ) = 4
  rw [Module.finrank_pi]
  simp [basis_actionB_card]

lemma no_add_equiv : ¬ Nonempty (K0 actionA ≃+ K0 actionB) := by
  rintro ⟨e⟩
  have h := e.toIntLinearEquiv.finrank_eq
  rw [finrank_actionA, finrank_actionB] at h
  omega

end OMA.S_mo_434375

open OMA.S_mo_434375

theorem OMA.solution : type_of% @OMA.S_mo_434375.main := by
  refine ⟨actionA, actionB, ?_, ?_, finrank_actionA, finrank_actionB, no_add_equiv⟩
  · refine ⟨Equiv.refl V, ?_⟩
    intro g x
    change (g, 0) + x = phi (g, 0) + x
    have hphi : phi (g, 0) = (g, 0) := by
      ext <;> simp [phi]
    simpa [hphi]
  · refine ⟨swapV, ?_⟩
    intro h x
    change swapV ((0, h) + x) = phi (0, h) + swapV x
    have hphi : phi (0, h) = (h, 0) := by
      ext <;> simp [phi]
    rw [hphi]
    ext <;> simp [swapV]
