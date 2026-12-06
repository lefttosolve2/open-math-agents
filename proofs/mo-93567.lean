import OMAStatements.S_mo_93567

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro hvk B b α f hcomm hpb
    refine hvk b α f hcomm ?_
    intro i j g
    have hij : i ≤ j := leOfHom g
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k := ⟨j - i, by omega⟩
    induction k with
    | zero =>
      have hg : g = 𝟙 i := Subsingleton.elim g (𝟙 i)
      rw [hg]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    | succ k ih =>
      have h1 : IsPullback (B.map (homOfLE (Nat.le_add_right i k))) (α.app i)
          (α.app (i + k)) (A.map (homOfLE (Nat.le_add_right i k))) :=
        ih (homOfLE (Nat.le_add_right i k)) (Nat.le_add_right i k)
      have h2 : IsPullback (B.map (homOfLE (Nat.le_succ (i + k)))) (α.app (i + k))
          (α.app (i + k + 1)) (A.map (homOfLE (Nat.le_succ (i + k)))) :=
        hpb (i + k)
      have hcomp : homOfLE (Nat.le_add_right i k) ≫ homOfLE (Nat.le_succ (i + k)) = g :=
        Subsingleton.elim _ _
      have hp := h1.paste_horiz h2
      rwa [← Functor.map_comp, ← Functor.map_comp, hcomp] at hp
  · intro h B b α f hcomm heq
    exact h B b α f hcomm fun n => heq (homOfLE (Nat.le_succ n))
