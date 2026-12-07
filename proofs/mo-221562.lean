import OMAStatements.S_mo_221562

open OMA.S_mo_221562

private noncomputable def toPerm (k d : ℕ) (c : CoverPartition k d) :
    Fin k → Equiv.Perm (Fin d) := by
  unfold CoverPartition at c
  exact fun i =>
    Equiv.ofBijective (fun j : Fin d => c.val (i, j)) (by
      have hsurj : Function.Surjective (fun j : Fin d => c.val (i, j)) := by
        intro a
        obtain ⟨y, hy1, hy2⟩ := c.property.1 (i, a) a
        rcases y with ⟨y1, y2⟩
        have hy1' : i = y1 := hy1
        refine ⟨y2, ?_⟩
        show c.val (i, y2) = a
        rw [hy1']
        exact hy2
      have hinj : Function.Injective (fun j : Fin d => c.val (i, j)) :=
        Finite.injective_iff_surjective.mpr hsurj
      exact ⟨hinj, hsurj⟩)

private noncomputable def ofPerm (k d : ℕ) (σ : Fin k → Equiv.Perm (Fin d)) :
    CoverPartition k d :=
  ⟨fun x => σ x.1 x.2, ⟨by
    intro x a
    exact ⟨(x.1, (σ x.1).symm a), rfl, Equiv.apply_symm_apply _ _⟩
  , by
    intro a
    have e : { y : Vertex k d // (fun x : Vertex k d => σ x.1 x.2) y = a } ≃ Fin k :=
    { toFun := fun y => y.val.1
      invFun := fun i => ⟨(i, (σ i).symm a), Equiv.apply_symm_apply _ _⟩
      left_inv := by
        intro y
        obtain ⟨⟨i, j⟩, hj⟩ := y
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · show (σ i).symm a = j
          rw [Equiv.symm_apply_eq]
          exact hj.symm
      right_inv := fun i => rfl }
    calc
      Nat.card { y : Vertex k d // (fun x : Vertex k d => σ x.1 x.2) y = a }
          = Nat.card (Fin k) := Nat.card_congr e
      _ = k := by simp
  ⟩⟩

private noncomputable def coverEquiv (k d : ℕ) :
    CoverPartition k d ≃ (Fin k → Equiv.Perm (Fin d)) where
  toFun := toPerm k d
  invFun := ofPerm k d
  left_inv := by
    intro c
    unfold CoverPartition at c
    apply Subtype.ext
    funext x
    obtain ⟨i, j⟩ := x
    rfl
  right_inv := by
    intro σ
    funext i
    apply Equiv.ext
    intro j
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_221562.main := by
  intro k d _
  rw [Nat.card_congr (coverEquiv k d), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
