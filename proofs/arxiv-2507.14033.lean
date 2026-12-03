import OMAStatements.S_arxiv_2507_14033

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  constructor
  · intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hx : x = ⊥
      · subst x
        simp
      · obtain ⟨y, _, hy⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.mpr hx)
        have hy' := (apply_covBy_apply_iff e).2 hy
        have hg := (Order.covBy_iff_add_one_eq).1 (hy.grade ℕ)
        have hg' := (Order.covBy_iff_add_one_eq).1 (hy'.grade ℕ)
        rw [← hg, ← hg', ih y hy.lt]
  · apply Nat.card_congr
    exact e.toEquiv.subtypeEquiv (fun x => by
      change (x ⋖ (⊤ : I)) ↔ e x ⋖ (⊤ : J)
      rw [← e.map_top, apply_covBy_apply_iff])
