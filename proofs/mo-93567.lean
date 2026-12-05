import OMAStatements.S_mo_93567

-- Problem: Exactness for sequential unions of monomorphisms?
-- Upstream: formal-conjectures statements/mo-93567.lean:0 (declaration OMA.S_mo_93567.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Proof: IsVanKampenColimit quantifies over equifibered transformations; for an ℕ-indexed diagram,
-- equifiberedness is equivalent to the successive squares being pullbacks (pasting lemma by
-- induction on j - i, identity squares are pullbacks). The mono and colimit hypotheses are unused.

namespace OMA.P_mo_93567

open CategoryTheory CategoryTheory.Limits

theorem equif {C : Type*} [Category C] {B A : ℕ ⥤ C} (α : B ⟶ A)
    (hs : ∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
      (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n)))) :
    NatTrans.Equifibered α := by
  have key : ∀ i j (h : i ≤ j), IsPullback (B.map (homOfLE h)) (α.app i) (α.app j)
      (A.map (homOfLE h)) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base =>
      rw [show homOfLE _ = 𝟙 i from Subsingleton.elim _ _, B.map_id, A.map_id]
      exact IsPullback.of_id_fst
    | succ j hij ih =>
      rw [show homOfLE _ = homOfLE hij ≫ homOfLE (Nat.le_succ j) from Subsingleton.elim _ _,
        B.map_comp, A.map_comp]
      exact ih.paste_horiz (hs j)
  intro i j g
  have hg : g = homOfLE (leOfHom g) := Subsingleton.elim _ _
  rw [hg]
  exact key i j (leOfHom g)

end OMA.P_mo_93567

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro H B b α f hf hs
    exact H b α f hf (OMA.P_mo_93567.equif α hs)
  · intro H B b α f hf he
    exact H B b α f hf (fun n => he (CategoryTheory.homOfLE (Nat.le_succ n)))
