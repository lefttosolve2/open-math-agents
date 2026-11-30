import OMAStatements.S_mo_292536

-- Problem: Transitive extensions of faithful representations of cyclic groups (MathOverflow 292536)
-- Counterexample from a comment on MathOverflow: the dihedral group of order 8 acting on the
-- 4 vertices of a square is transitive, and its point stabiliser has order 2, which does not
-- divide 3.

namespace OMA.P292536

open OMA.S_mo_292536

abbrev c : Equiv.Perm (Fin 4) := finRotate 4
abbrev t : Equiv.Perm (Fin 4) := Equiv.swap 0 2

def L : Finset (Equiv.Perm (Fin 4)) :=
  {1, c, c * c, c * c * c, t, c * t, c * c * t, c * c * c * t}

def D : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | g ∈ L}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    revert a b
    decide
  one_mem' := by simp only [Set.mem_setOf_eq]; decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    revert a
    decide

theorem mem_D (g : Equiv.Perm (Fin 4)) : g ∈ D ↔ g ∈ L := Iff.rfl

theorem trans_D : MulAction.IsPretransitive D (Fin 4) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ x y : Fin 4, ∃ g ∈ L, g x = y := by decide
  obtain ⟨g, hg, hxy⟩ := key x y
  exact ⟨⟨g, hg⟩, hxy⟩

def stabEquiv :
    MulAction.stabilizer D (Fin.last 3) ≃ {g : Equiv.Perm (Fin 4) // g ∈ L ∧ g 3 = 3} where
  toFun x := ⟨x.1.1, x.1.2, by
    have := (MulAction.mem_stabilizer_iff).1 x.2
    exact this⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, (MulAction.mem_stabilizer_iff).2 y.2.2⟩
  left_inv x := rfl
  right_inv y := rfl

theorem card_stab : Nat.card (MulAction.stabilizer D (Fin.last 3)) = 2 := by
  rw [Nat.card_congr stabEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

end OMA.P292536

open OMA.P292536 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292536.main) := by
  intro H
  have hcyc : IsCyclic (MulAction.stabilizer D (Fin.last 3)) := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card card_stab
  have := H 3 D trans_D hcyc
  rw [card_stab] at this
  exact absurd this (by decide)
