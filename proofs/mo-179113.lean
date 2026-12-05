import OMAStatements.S_mo_179113

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_179113.main := by
  intro E B _ _ _ _ g hg hgEmb a b ha hb hne
  constructor
  · rintro ⟨F, hF, he, hp, h0, h1⟩ x
    let δ := fun t : ℝ => (F (t, (x, 1))).2 - (F (t, (x, 0))).2
    have hc : Continuous δ := by
      have h1 : Continuous (fun t : ℝ => (t, (x, (1 : ℝ)))) :=
        continuous_id.prodMk continuous_const
      have h0 : Continuous (fun t : ℝ => (t, (x, (0 : ℝ)))) :=
        continuous_id.prodMk continuous_const
      exact (continuous_snd.comp (hF.continuous.comp h1)).sub
        (continuous_snd.comp (hF.continuous.comp h0))
    have ha0 : δ 0 = a x := by simp [δ, h0]
    have hb1 : δ 1 = b x := by simp [δ, h1]
    have hδ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : δ t ≠ 0 := by
      intro hz
      have hf : F (t, (x, 1)) = F (t, (x, 0)) :=
        Prod.ext ((hp t ht (x, 1)).trans (hp t ht (x, 0)).symm) (sub_eq_zero.mp hz)
      have hbad := congrArg Prod.snd ((he t ht).injective hf)
      exact one_ne_zero hbad
    by_contra! hbad
    have hw : 0 ∈ δ '' Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne (hne x).1 with hs | hs
      · apply intermediate_value_Icc zero_le_one hc.continuousOn
        rw [ha0, hb1]
        exact ⟨hs.le, le_of_not_gt fun hh => (mul_pos_of_neg_of_neg hs hh).not_ge hbad⟩
      · apply intermediate_value_Icc' zero_le_one hc.continuousOn
        rw [ha0, hb1]
        exact ⟨le_of_not_gt fun hh => (mul_pos hs hh).not_ge hbad, hs.le⟩
    rcases hw with ⟨t, ht, hz⟩
    exact hδ t ht hz
  · intro hsign
    let c := fun t x => (1 - t) * a x + t * b x
    have hcn t (ht : t ∈ Icc (0 : ℝ) 1) x : c t x ≠ 0 := by
      change (1 - t) * a x + t * b x ≠ 0
      obtain ⟨ht0, ht1⟩ := ht
      rcases mul_pos_iff.mp (hsign x) with ⟨hax, hbx⟩ | ⟨hax, hbx⟩
      · by_cases ht' : t = 0
        · simp [ht', hax.ne']
        · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hax.le)
            (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht')) hbx)).ne'
      · by_cases ht' : t = 0
        · simp [ht', hax.ne]
        · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr ht1) hax.le)
            (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht0 (Ne.symm ht')) hbx)).ne
    let F := fun p : ℝ × (E × ℝ) => (g (p.1, p.2.1), c p.1 p.2.1 * p.2.2)
    have hF : ContDiff ℝ ⊤ F := by
      have hx : ContDiff ℝ ⊤ (fun p : ℝ × (E × ℝ) => p.2.1) :=
        contDiff_fst.comp contDiff_snd
      have hA := ha.comp hx
      have hB := hb.comp hx
      exact (hg.comp (contDiff_fst.prodMk hx)).prodMk
        ((((contDiff_const.sub contDiff_fst).mul hA).add (contDiff_fst.mul hB)).mul
          (contDiff_snd.comp contDiff_snd))
    refine ⟨F, hF, ?_, fun _ _ _ => rfl, ?_, ?_⟩
    · intro t ht
      have hC : Continuous (c t) :=
        (continuous_const.mul ha.continuous).add (continuous_const.mul hb.continuous)
      let H : (E × ℝ) ≃ₜ (E × ℝ) :=
        { toFun := fun p => (p.1, c t p.1 * p.2)
          invFun := fun p => (p.1, p.2 / c t p.1)
          left_inv := fun p => Prod.ext rfl (mul_div_cancel_left₀ _ (hcn t ht _))
          right_inv := fun p => Prod.ext rfl (mul_div_cancel₀ _ (hcn t ht _))
          continuous_toFun := continuous_fst.prodMk ((hC.comp continuous_fst).mul continuous_snd)
          continuous_invFun := continuous_fst.prodMk
            (continuous_snd.div (hC.comp continuous_fst) fun p => hcn t ht p.1) }
      exact ((hgEmb t ht).prodMap (Homeomorph.refl ℝ).isOpenEmbedding).comp H.isOpenEmbedding
    · intro v
      simp [F, c]
    · intro v
      simp [F, c]
