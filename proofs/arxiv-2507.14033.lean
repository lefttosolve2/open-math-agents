import OMAStatements.S_arxiv_2507_14033

namespace OMA.P_arxiv_2507_14033

open OMA.S_arxiv_2507_14033

theorem solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  have hcov_iff : ∀ {a b : I}, e a ⋖ e b ↔ a ⋖ b := by
    intro a b
    constructor
    · rintro ⟨hlt, hbet⟩
      refine ⟨e.lt_iff_lt.mp hlt, fun c hac hcb =>
        hbet (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩
    · rintro ⟨hlt, hbet⟩
      refine ⟨e.lt_iff_lt.mpr hlt, fun c hac hcb => ?_⟩
      have h1 : a < e.symm c := by simpa using e.symm.lt_iff_lt.mpr hac
      have h2 : e.symm c < b := by simpa using e.symm.lt_iff_lt.mpr hcb
      exact hbet h1 h2
  constructor
  · have hwf : WellFounded ((· < ·) : I → I → Prop) := Finite.wellFounded_of_trans_of_irrefl _
    intro x
    refine hwf.induction (C := fun x => grade ℕ x = grade ℕ (e x)) x ?_
    intro x ih
    by_cases hbot : x = ⊥
    · subst hbot
      rw [e.map_bot, grade_bot, grade_bot]
    · classical
      let _ : Fintype I := Fintype.ofFinite I
      let S : Finset I := Finset.univ.filter (· < x)
      have hS_ne : S.Nonempty :=
        ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊥, bot_lt_iff_ne_bot.mpr hbot⟩⟩
      obtain ⟨y, hyS, hy_max⟩ := S.exists_maximal hS_ne
      have hy_lt : y < x := (Finset.mem_filter.mp hyS).2
      have hy_cov : y ⋖ x := by
        refine ⟨hy_lt, fun z hyz hzx => ?_⟩
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzx⟩
        exact not_le_of_gt hyz (hy_max hzS hyz.le)
      have hey_cov : e y ⋖ e x := hcov_iff.mpr hy_cov
      have hgx : grade ℕ x = Order.succ (grade ℕ y) := (CovBy.grade (𝕆 := ℕ) hy_cov).succ_eq.symm
      have hgex : grade ℕ (e x) = Order.succ (grade ℕ (e y)) := (CovBy.grade (𝕆 := ℕ) hey_cov).succ_eq.symm
      rw [hgx, hgex, ih y hy_lt]
  · refine Nat.card_congr ?_
    exact
      { toFun := fun x => ⟨e x.1, by rw [← e.map_top]; exact hcov_iff.mpr x.2⟩
        invFun := fun y => ⟨e.symm y.1, by
          have h1 : e (e.symm y.1) ⋖ e ⊤ := by simpa [e.map_top] using y.2
          exact hcov_iff.mp h1⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

end OMA.P_arxiv_2507_14033

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main :=
  OMA.P_arxiv_2507_14033.solution
