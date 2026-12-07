import OMAStatements.S_mse_4660927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4660927.main := by
  intro p k hp hk h
  haveI := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← hord, orderOf_dvd_iff_pow_eq_one]
  have hv : 0 < (g : ZMod p).val := by
    rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]
    exact g.ne_zero
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h _ hv)
  rw [Nat.cast_pow, ZMod.natCast_zmod_val] at e
  have e2 : g ^ k = g := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)
  have e3 : g ^ (k - 1) * g = g ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  exact mul_right_cancel (e3.trans (e2.trans (one_mul g).symm))
