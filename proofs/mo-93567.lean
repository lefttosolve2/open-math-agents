import OMAStatements.S_mo_93567
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem equifib_iff_93567 {C : Type*} [Category C] {A B : ℕ ⥤ C} (α : B ⟶ A) :
    NatTrans.Equifibered α ↔ ∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
      (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n))) := by
  constructor
  · intro h n; exact h _
  · intro h
    have key : ∀ i j (hij : i ≤ j), IsPullback (B.map (homOfLE hij)) (α.app i) (α.app j)
        (A.map (homOfLE hij)) := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base =>
        have e1 : (homOfLE (le_refl i) : i ⟶ i) = 𝟙 i := rfl
        rw [e1, B.map_id, A.map_id]
        exact IsPullback.id_horiz _
      | succ k hik ih =>
        have e : (homOfLE (hik.trans (Nat.le_succ k)) : i ⟶ k + 1) =
            homOfLE hik ≫ homOfLE (Nat.le_succ k) := rfl
        rw [e, B.map_comp, A.map_comp]
        exact ih.paste_horiz (h k)
    intro i j f
    have : f = homOfLE (leOfHom f) := rfl
    rw [this]
    exact key i j _

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro hvk B b α f hcomm hsucc
    exact hvk b α f hcomm ((equifib_iff_93567 α).mpr hsucc)
  · intro H F' c' α f hcomm heq
    exact H F' c' α f hcomm ((equifib_iff_93567 α).mp heq)
