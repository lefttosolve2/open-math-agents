import OMAStatements.S_mse_3005414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3005414.main := by
  intro G _ _ _ φ h
  let H : Subgroup G :=
    { carrier := {g | φ g = g}
      mul_mem' := fun ha hb => by simp_all [map_mul]
      one_mem' := map_one φ
      inv_mem' := fun ha => by simp_all [map_inv] }
  have hc : Nat.card H = (Finset.univ.filter (fun g => φ g = g)).card := by
    have e : Nat.card H = Nat.card {g : G // φ g = g} := rfl
    rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hidx := H.card_mul_index
  have hi : H.index = 1 := by
    rcases Nat.lt_or_ge H.index 2 with h2 | h2
    · have : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      omega
    · nlinarith
  have htop := Subgroup.index_eq_one.1 hi
  intro g
  show g ∈ H
  rw [htop]
  exact Subgroup.mem_top g
