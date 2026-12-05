import OMAStatements.S_mo_93567

open CategoryTheory CategoryTheory.Limits

theorem OMA.aux {C : Type*} [Category C] {B A : ℕ ⥤ C} (α : B ⟶ A)
    (h : ∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
            (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n)))) :
    NatTrans.Equifibered α := by
  intro i j f
  have key : ∀ k, ∀ hk : i ≤ k, IsPullback (B.map (homOfLE hk)) (α.app i)
      (α.app k) (A.map (homOfLE hk)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have : (homOfLE (le_refl i) : i ⟶ i) = 𝟙 i := rfl
      rw [this, B.map_id, A.map_id]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    | succ k hk ih =>
      have : (homOfLE (hk.trans (Nat.le_succ k)) : i ⟶ k + 1) =
          homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
      rw [this, B.map_comp, A.map_comp]
      exact ih.paste_horiz (h k)
  have : f = homOfLE (leOfHom f) := rfl
  rw [this]
  exact key j (leOfHom f)

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro hV B b α f e h
    exact hV b α f e (OMA.aux α h)
  · intro H B b α f e hα
    exact H B b α f e (fun n => hα _)
