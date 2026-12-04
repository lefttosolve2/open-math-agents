import OMAStatements.S_arxiv_2507_14033

namespace D8RankInterval

lemma preserved {I J : Type} [PartialOrder I] [PartialOrder J]
    [BoundedOrder I] [BoundedOrder J] [Finite I] [Finite J]
    [GradeMinOrder ℕ I] [GradeMinOrder ℕ J] (e : I ≃o J) :
    ∀ x : I, grade ℕ x = grade ℕ (e x) := by
  intro x
  refine (show WellFounded ((· < ·) : I → I → Prop) from wellFounded_lt).induction (C := fun z : I => grade ℕ z = grade ℕ (e z)) x ?_
  intro x ih
  by_cases hx : x = ⊥
  · subst x
    simp
  · obtain ⟨y,hy⟩ := exists_covBy_of_wellFoundedGT (a := x)
      (by intro h; exact hx h.eq_bot)
    have h₁ := Nat.covBy_iff_add_one_eq.mp (hy.grade ℕ)
    have he : e y ⋖ e x := (apply_covBy_apply_iff e).2 hy
    have h₂ := Nat.covBy_iff_add_one_eq.mp (he.grade ℕ)
    rw [← h₁,← h₂,ih y hy.lt]

lemma whole : ∀ (I J : Type) [PartialOrder I] [PartialOrder J]
    [BoundedOrder I] [BoundedOrder J] [Finite I] [Finite J]
    [GradeMinOrder ℕ I] [GradeMinOrder ℕ J] (e : I ≃o J),
    (∀ x : I, grade ℕ x = grade ℕ (e x)) ∧
    Nat.card {x : I // x ⋖ (⊤ : I)} = Nat.card {y : J // y ⋖ (⊤ : J)} := by
  intro I J _ _ _ _ _ _ _ _ e
  refine ⟨preserved e,?_⟩
  let E : {x : I // x ⋖ (⊤ : I)} ≃ {y : J // y ⋖ (⊤ : J)} :=
    { toFun := fun x => ⟨e x,by simpa using (apply_covBy_apply_iff e).2 x.property⟩
      invFun := fun y => ⟨e.symm y,by simpa using (apply_covBy_apply_iff e.symm).2 y.property⟩
      left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply x.val
      right_inv := by intro y; apply Subtype.ext; exact e.apply_symm_apply y.val }
  exact Nat.card_congr E

end D8RankInterval

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := D8RankInterval.whole
