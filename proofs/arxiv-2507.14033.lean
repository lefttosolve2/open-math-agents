import OMAStatements.S_arxiv_2507_14033

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  have lc : ∀ x : I, x ≠ ⊥ → ∃ y, y ⋖ x := by
    intro x hx
    have hne : ({y | y < x} : Set I).Nonempty := ⟨⊥, bot_lt_iff_ne_bot.2 hx⟩
    obtain ⟨y, hy⟩ := (Set.toFinite _).exists_maximal hne
    refine ⟨y, hy.prop, fun z hyz hzx => ?_⟩
    have := hy.2 hzx hyz.le
    exact absurd (lt_of_lt_of_le hyz this) (lt_irrefl _)
  have hbot : ∀ {K : Type} [PartialOrder K] [BoundedOrder K] [GradeMinOrder ℕ K],
      grade ℕ (⊥ : K) = 0 := by
    intro K _ _ _
    have := GradeMinOrder.isMin_grade (𝕆 := ℕ) (isMin_bot (α := K))
    exact this.eq_bot
  have key : ∀ x : I, grade ℕ x = grade ℕ (e x) := by
    intro x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      by_cases hx : x = ⊥
      · rw [hx, OrderIso.map_bot, hbot, hbot]
      · obtain ⟨y, hy⟩ := lc x hx
        have h1 := hy.grade (𝕆 := ℕ)
        have h2 := ((apply_covBy_apply_iff e).2 hy).grade (𝕆 := ℕ)
        rw [Nat.covBy_iff_add_one_eq] at h1 h2
        rw [← h1, ← h2, ih y hy.lt]
  refine ⟨key, ?_⟩
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv (fun x => ?_)
  show x ⋖ ⊤ ↔ e x ⋖ ⊤
  rw [← OrderIso.map_top e, apply_covBy_apply_iff]
