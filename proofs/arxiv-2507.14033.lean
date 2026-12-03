import OMAStatements.S_arxiv_2507_14033
import Mathlib

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {a b : α} : e a ⋖ e b ↔ a ⋖ b := by
  constructor
  · intro ⟨hlt, hno⟩
    refine ⟨e.lt_iff_lt.mp hlt, fun c hac hcb =>
      hno (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩
  · intro ⟨hlt, hno⟩
    refine ⟨e.lt_iff_lt.mpr hlt, fun c hac hcb => ?_⟩
    have h1 : a < e.symm c := by simpa using e.symm.lt_iff_lt.mpr hac
    have h2 : e.symm c < b := by simpa using e.symm.lt_iff_lt.mpr hcb
    exact hno h1 h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  have hgrade : ∀ x : I, grade ℕ x = grade ℕ (e x) := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hbot : x = ⊥
      · subst hbot
        have hI : grade ℕ (⊥ : I) = 0 :=
          isMin_iff_eq_bot.mp (GradeMinOrder.isMin_grade isMin_bot)
        have hJ : grade ℕ (e (⊥ : I)) = 0 := by
          rw [map_bot]
          exact isMin_iff_eq_bot.mp (GradeMinOrder.isMin_grade isMin_bot)
        rw [hI, hJ]
      · have hne : ({y : I | y < x} : Set I).Nonempty := ⟨⊥, bot_lt_iff_ne_bot.mpr hbot⟩
        obtain ⟨y, hy, hmax⟩ := (Set.toFinite {y : I | y < x}).exists_maximal hne
        have hcov : y ⋖ x := by
          refine ⟨hy, fun z hyz hzx => ?_⟩
          exact not_lt_of_ge (hmax hzx hyz.le) hyz
        have hcov' : e y ⋖ e x := (orderIso_covBy_iff e).mpr hcov
        have h1 : grade ℕ y ⋖ grade ℕ x := hcov.grade ℕ
        have h2 : grade ℕ (e y) ⋖ grade ℕ (e x) := hcov'.grade ℕ
        have hsucc : ∀ a b : ℕ, a ⋖ b → b = a + 1 := fun a b ⟨hlt, hno⟩ => by
          by_contra hne
          exact hno (lt_add_one a) (by omega)
        rw [hsucc _ _ h1, hsucc _ _ h2, ih y hy]
  refine ⟨hgrade, ?_⟩
  refine Nat.card_congr
    { toFun := fun x => ⟨e x.1, by simpa [map_top] using (orderIso_covBy_iff e).mpr x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simpa [map_top] using (orderIso_covBy_iff e.symm).mpr y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
