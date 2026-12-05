import OMAStatements.S_mse_2649985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2649985.main := by
  intro p a hp _
  haveI := Fact.mk hp
  have h1 : (p : ℤ) ∣ a ^ p - a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.pow_card, sub_self]
  have h2 := dvd_sub_pow_of_dvd_sub h1 1
  simp only [pow_one, Nat.reduceAdd] at h2
  have e : a ^ (p ^ 2) = (a ^ p) ^ p := by rw [← pow_mul, sq]
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  rw [e]
  exact h2
