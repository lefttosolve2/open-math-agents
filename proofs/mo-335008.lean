import OMAStatements.S_mo_335008
import Mathlib

/-!
Let the stage be `{false}` over the first copy of `ℕ` and all of `Bool` over the second copy. This
is monotone and constant along successors. The Boolean value of a vertex is invariant under
transitions, so it descends to the quotient; the vertex with value `true` in the second copy is
therefore not in the image of the first stage, whose only value is `false`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  have hpointed : ∀ i : OMA.S_mo_335008.Index,
      false ∈ (if (ofLex i).1 = 0 then ({false} : Set Bool) else Set.univ) := by
    intro i
    split_ifs
    · exact Set.mem_singleton false
    · exact Set.mem_univ false
  have hmono : Monotone (fun i : OMA.S_mo_335008.Index =>
      if (ofLex i).1 = 0 then ({false} : Set Bool) else Set.univ) := by
    intro i j hij
    have h1 : (ofLex i).1 ≤ (ofLex j).1 := (Prod.Lex.le_iff'.mp hij).1
    show (if (ofLex i).1 = 0 then ({false} : Set Bool) else Set.univ) ≤
      (if (ofLex j).1 = 0 then ({false} : Set Bool) else Set.univ)
    by_cases hj : (ofLex j).1 = 0
    · rw [hj] at h1
      have hi : (ofLex i).1 = 0 := nonpos_iff_eq_zero.mp h1
      have e : (if (ofLex i).1 = 0 then ({false} : Set Bool) else Set.univ) =
          (if (ofLex j).1 = 0 then ({false} : Set Bool) else Set.univ) := by
        rw [if_pos hi, if_pos hj]
      exact le_of_eq e
    · exact le_of_le_of_eq (Set.subset_univ _) (if_neg hj).symm
  obtain ⟨D, hD⟩ : ∃ D : OMA.S_mo_335008.Diagram, D.stage =
      fun i => if (ofLex i).1 = 0 then ({false} : Set Bool) else Set.univ :=
    ⟨⟨_, hpointed, hmono, fun _ _ hx => hx⟩, rfl⟩
  refine ⟨D, fun hsurj => ?_⟩
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have htrue : true ∈ D.stage (toLex (1, 0)) := by
    rw [hD]
    show true ∈ (if (1 : Fin 2) = 0 then ({false} : Set Bool) else Set.univ)
    rw [if_neg h10]
    exact Set.mem_univ true
  have hD0 : D.stage OMA.S_mo_335008.first = {false} := by
    rw [hD]
    exact if_pos rfl
  obtain ⟨val, hval⟩ : ∃ val : Quot (OMA.S_mo_335008.Transition D) → Bool,
      ∀ v : OMA.S_mo_335008.Vertex D, val (Quot.mk _ v) = v.2.val :=
    ⟨Quot.lift (fun v : OMA.S_mo_335008.Vertex D => v.2.val) (fun _ _ hab => hab.2),
      fun _ => rfl⟩
  obtain ⟨x, hx⟩ := hsurj (Quot.mk _ ⟨toLex (1, 0), ⟨true, htrue⟩⟩)
  have e1 : val (OMA.S_mo_335008.componentAtFirst D x) = (x : Bool) :=
    hval ⟨OMA.S_mo_335008.first, x⟩
  have e2 : val (Quot.mk _ ⟨toLex (1, 0), ⟨true, htrue⟩⟩) = true :=
    hval ⟨toLex (1, 0), ⟨true, htrue⟩⟩
  have h2 : (x : Bool) = true := e1.symm.trans ((congrArg val hx).trans e2)
  have hx3 : (x : Bool) ∈ ({false} : Set Bool) := (Set.ext_iff.mp hD0 (x : Bool)).mp x.2
  rw [h2] at hx3
  exact Bool.noConfusion (Set.mem_singleton_iff.mp hx3)
