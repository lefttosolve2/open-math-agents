import OMAStatements.S_mse_1729727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1729727.main := by
  intro p k hp hk h
  haveI := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  have hgk : ((g : ZMod p)) ^ k = g := by
    have := h ((g : ZMod p).val : ℤ)
    rw [← ZMod.intCast_eq_intCast_iff] at this
    push_cast at this
    rwa [ZMod.natCast_zmod_val] at this
  have h1 : g ^ (k - 1) = 1 := by
    have e : g ^ (k - 1) * g = 1 * g := by
      rw [← pow_succ, one_mul, Nat.sub_add_cancel hk]
      ext
      push_cast
      exact hgk
    exact mul_right_cancel e
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one h1
