import OMAStatements.S_mo_193957
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_193957.main := fun g hg htop => by
  have h1 : Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) = Subgroup.zpowers g :=
    (Subgroup.zpowers_eq_closure g).symm
  rw [h1] at htop
  have h2 : Nat.card (Subgroup.zpowers g) = orderOf g := Nat.card_zpowers g
  rw [htop, Subgroup.card_top] at h2
  have h3 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hg)
  have h4 := Nat.le_of_dvd (by norm_num) h3
  have h5 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  omega
