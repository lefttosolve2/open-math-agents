import OMAStatements.S_mo_434375
import Mathlib

open OMA.S_mo_434375

def OMA.S_mo_434375.actA : Action V V where
  act g x := x + g
  zero_act x := by simp
  add_act g h x := by abel

def OMA.S_mo_434375.actB : Action V V where
  act g x := x + (g.1 + g.2, 0)
  zero_act x := by simp
  add_act g h x := by
    ext <;> simp <;> abel_nf

theorem OMA.S_mo_434375.cardA : (basis OMA.S_mo_434375.actA).card = 1 := by decide +kernel

theorem OMA.S_mo_434375.cardB : (basis OMA.S_mo_434375.actB).card = 4 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_434375.main := by
  refine ⟨OMA.S_mo_434375.actA, OMA.S_mo_434375.actB, ⟨Equiv.refl _, ?_⟩,
    ⟨Equiv.prodComm _ _, ?_⟩, ?_, ?_, ?_⟩
  · intro g x; simp [OMA.S_mo_434375.actA, OMA.S_mo_434375.actB]
  · intro h x
    simp [OMA.S_mo_434375.actA, OMA.S_mo_434375.actB]
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, OMA.S_mo_434375.cardA]
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, OMA.S_mo_434375.cardB]
  · rintro ⟨e⟩
    have h := LinearEquiv.finrank_eq e.toIntLinearEquiv
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, OMA.S_mo_434375.cardA,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, OMA.S_mo_434375.cardB] at h
    omega
