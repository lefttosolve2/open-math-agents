import OMAStatements.S_arxiv_2507_14033
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  have hcov (x y : I) : e x ⋖ e y ↔ x ⋖ y := by
    simp only [covBy_iff_lt_and_eq_or_eq,e.lt_iff_lt]
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨h,fun z hz hz' => ?_⟩
      rcases h' (e z) (e.monotone hz) (e.monotone hz') with he|he
      · exact Or.inl (e.injective he)
      · exact Or.inr (e.injective he)
    · rintro ⟨h,h'⟩
      refine ⟨h,fun z hz hz' => ?_⟩
      obtain ⟨z,rfl⟩ := e.surjective z
      exact (h' z (e.le_iff_le.mp hz) (e.le_iff_le.mp hz')).imp
        (congrArg e) (congrArg e)
  constructor
  · intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hx : x = ⊥
      · simp [hx,grade_bot]
      · obtain ⟨y,_,hy⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 hx)
        have hy' := (hcov y x).2 hy
        rw [← Nat.covBy_iff_add_one_eq.mp (hy.grade ℕ),
          ← Nat.covBy_iff_add_one_eq.mp (hy'.grade ℕ),ih y hy.lt]
  · apply Nat.card_congr
    refine e.toEquiv.subtypeEquiv ?_
    intro x
    simpa using (hcov x ⊤).symm
