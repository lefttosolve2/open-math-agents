import OMAStatements.S_mo_93567

namespace OMA.X_mo_93567

open CategoryTheory CategoryTheory.Limits

universe v u

theorem equifibered_iff {C : Type u} [Category.{v} C] {B A : ℕ ⥤ C} (α : B ⟶ A) :
    NatTrans.Equifibered α ↔
      ∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
        (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n))) := by
  constructor
  · intro h n
    exact h _
  · intro h i j f
    have key : ∀ (k : ℕ) (hik : i ≤ i + k),
        IsPullback (B.map (homOfLE hik)) (α.app i) (α.app (i + k)) (A.map (homOfLE hik)) := by
      intro k
      induction k with
      | zero =>
        intro hik
        have e : homOfLE hik = 𝟙 i := Subsingleton.elim _ _
        rw [e, B.map_id, A.map_id]
        exact IsPullback.of_horiz_isIso ⟨by simp⟩
      | succ k ih =>
        intro hik
        have e : homOfLE hik = homOfLE (Nat.le_add_right i k) ≫ homOfLE (Nat.le_succ (i + k)) :=
          Subsingleton.elim _ _
        rw [e, B.map_comp, A.map_comp]
        exact (ih _).paste_horiz (h (i + k))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
    have e : f = homOfLE (Nat.le_add_right i k) := Subsingleton.elim _ _
    rw [e]
    exact key k _

end OMA.X_mo_93567

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro hvk B b α f hcomm hpb
    exact hvk b α f hcomm ((OMA.X_mo_93567.equifibered_iff α).mpr hpb)
  · intro h B b α f hcomm heq
    exact h B b α f hcomm ((OMA.X_mo_93567.equifibered_iff α).mp heq)
