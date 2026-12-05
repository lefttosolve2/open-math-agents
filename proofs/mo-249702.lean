import OMAStatements.S_mo_249702

namespace OMA.P_mo_249702
open OMA.S_mo_249702 Set

theorem solution :
    ∀ (γ : ℝ → ℝ × ℝ), ContinuousOn γ (Icc 0 1) → InjOn γ (Icc 0 1) →
      γ 0 = (0, 0) → γ 1 = (1, 0) →
      let chords := {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        ∃ t ∈ Icc (0 : ℝ) 1, γ t - γ s = (d, 0)}
      IsCompact chords ∧ 1 ∈ chords ∧ 0 ∈ closure (chords \ {0}) := by
  intro γ hcont hinj h0 h1
  dsimp only
  set chords := {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ t - γ s = (d, 0)}
  refine ⟨?_, ?_, ?_⟩
  · let K : Set (ℝ × ℝ) := {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 |
      (γ p.2).2 = (γ p.1).2 ∧ (γ p.1).1 ≤ (γ p.2).1}
    have hK_closed : IsClosed K := by
      let g : ℝ × ℝ → ℝ × ℝ := fun p => ((γ p.2).2 - (γ p.1).2, (γ p.2).1 - (γ p.1).1)
      have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => γ p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
          hcont.comp continuous_fst.continuousOn (fun p hp => hp.1)
        have h2 : ContinuousOn (fun p : ℝ × ℝ => γ p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
          hcont.comp continuous_snd.continuousOn (fun p hp => hp.2)
        exact ((continuous_snd.comp_continuousOn h2).sub (continuous_snd.comp_continuousOn h1)).prodMk
          ((continuous_fst.comp_continuousOn h2).sub (continuous_fst.comp_continuousOn h1))
      have hK_eq : K = (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' ({0} ×ˢ Ici (0 : ℝ)) := by
        ext p
        simp only [K, g, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_Ici, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hp, hy, hx⟩ => ⟨hp, sub_eq_zero.mpr hy, sub_nonneg.mpr hx⟩,
          fun ⟨hp, hy, hx⟩ => ⟨hp, sub_eq_zero.mp hy, sub_nonneg.mp hx⟩⟩
      rw [hK_eq]
      exact hg_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
        (isClosed_singleton.prod isClosed_Ici)
    have hK_comp : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed (fun _ hp => hp.1)
    have hchords_img : (fun p : ℝ × ℝ => (γ p.2).1 - (γ p.1).1) '' K = chords := by
      ext d
      simp only [Set.mem_image, K, chords, Set.mem_ofPred_eq, Set.mem_prod]
      constructor
      · rintro ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, hy, hx⟩, rfl⟩
        refine ⟨sub_nonneg.mpr hx, s, hs, t, ht, ?_⟩
        exact Prod.ext rfl (sub_eq_zero.mpr hy)
      · rintro ⟨hd, s, hs, t, ht, hst⟩
        have hx : (γ t).1 - (γ s).1 = d := congrArg Prod.fst hst
        have hy : (γ t).2 - (γ s).2 = 0 := congrArg Prod.snd hst
        exact ⟨(s, t), ⟨⟨hs, ht⟩, sub_eq_zero.mp hy, by linarith⟩, hx⟩
    rw [← hchords_img]
    have hcont_diff : ContinuousOn (fun p : ℝ × ℝ => (γ p.2).1 - (γ p.1).1) K := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => γ p.1) K :=
        hcont.comp continuous_fst.continuousOn (fun p hp => hp.1.1)
      have h2 : ContinuousOn (fun p : ℝ × ℝ => γ p.2) K :=
        hcont.comp continuous_snd.continuousOn (fun p hp => hp.1.2)
      exact (continuous_fst.comp_continuousOn h2).sub (continuous_fst.comp_continuousOn h1)
    exact hK_comp.image_of_continuousOn hcont_diff
  · refine ⟨zero_le_one, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [h0, h1]
    simp
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ, hdist⟩ := hunif ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    set M : ℕ := max N 2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : 2 ≤ M := le_max_right N 2
      positivity
    have hstep_lt : 1 / (M : ℝ) < δ := by
      have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N 2
      have h1 : 1 / δ < (M : ℝ) := lt_of_lt_of_le hN hNM
      rw [div_lt_iff₀ hM_pos]
      rw [div_lt_iff₀ hδ] at h1
      linarith
    set step : ℝ := 1 / (M : ℝ)
    have hstep_pos : 0 < step := by positivity
    have hstep_le1 : step ≤ 1 := by
      dsimp only [step]
      have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N 2
      rw [div_le_one hM_pos]
      linarith
    let y : ℝ → ℝ := fun t => (γ t).2
    let h : ℝ → ℝ := fun t => y (t + step) - y t
    have hy0 : y 0 = 0 := by simp [y, h0]
    have hy1 : y 1 = 0 := by simp [y, h1]
    have hsum : ∑ k ∈ Finset.range M, h ((k : ℝ) * step) = 0 := by
      have htel : ∀ k : ℕ, h ((k : ℝ) * step) =
          y (((k + 1 : ℕ) : ℝ) * step) - y ((k : ℝ) * step) := by
        intro k
        dsimp only [h]
        congr 2
        push_cast; ring
      simp_rw [htel]
      rw [Finset.sum_range_sub (fun k => y ((k : ℝ) * step)) M]
      simp only [Nat.cast_zero, zero_mul, hy0, sub_zero]
      have hM1 : (M : ℝ) * step = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
      rw [hM1, hy1]
    have hex_s : ∃ s ∈ Icc (0 : ℝ) (1 - step), h s = 0 := by
      by_cases hex0 : ∃ k ∈ Finset.range M, h ((k : ℝ) * step) = 0
      · obtain ⟨k, hk, hkz⟩ := hex0
        have hk_le : k + 1 ≤ M := Finset.mem_range.mp hk
        refine ⟨(k : ℝ) * step, ⟨by positivity, ?_⟩, hkz⟩
        have hcast : ((k : ℝ) + 1) * step ≤ (M : ℝ) * step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (le_of_lt hstep_pos)
        have hM1 : (M : ℝ) * step = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
        linarith
      · push Not at hex0
        have hpos_ex : ∃ k ∈ Finset.range M, 0 < h ((k : ℝ) * step) := by
          by_contra hall
          push Not at hall
          have hneg : ∀ k ∈ Finset.range M, h ((k : ℝ) * step) < 0 := fun k hk =>
            lt_of_le_of_ne (hall k hk) (hex0 k hk)
          have hne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
          have hlt0 : ∑ k ∈ Finset.range M, h ((k : ℝ) * step) < 0 :=
            Finset.sum_neg hneg hne
          linarith
        have hneg_ex : ∃ k ∈ Finset.range M, h ((k : ℝ) * step) < 0 := by
          by_contra hall
          push Not at hall
          have hpos : ∀ k ∈ Finset.range M, 0 < h ((k : ℝ) * step) := fun k hk =>
            lt_of_le_of_ne (hall k hk) (Ne.symm (hex0 k hk))
          have hne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
          have hgt0 : 0 < ∑ k ∈ Finset.range M, h ((k : ℝ) * step) :=
            Finset.sum_pos hpos hne
          linarith
        obtain ⟨k₁, hk₁, hgt₁⟩ := hpos_ex
        obtain ⟨k₂, hk₂, hlt₂⟩ := hneg_ex
        set a := (k₁ : ℝ) * step
        set b := (k₂ : ℝ) * step
        have ha_mem : a ∈ Icc (0 : ℝ) (1 - step) := by
          have hk_le : k₁ + 1 ≤ M := Finset.mem_range.mp hk₁
          have hcast : ((k₁ : ℝ) + 1) * step ≤ (M : ℝ) * step :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (le_of_lt hstep_pos)
          have hM1 : (M : ℝ) * step = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
          exact ⟨by positivity, by linarith⟩
        have hb_mem : b ∈ Icc (0 : ℝ) (1 - step) := by
          have hk_le : k₂ + 1 ≤ M := Finset.mem_range.mp hk₂
          have hcast : ((k₂ : ℝ) + 1) * step ≤ (M : ℝ) * step :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (le_of_lt hstep_pos)
          have hM1 : (M : ℝ) * step = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
          exact ⟨by positivity, by linarith⟩
        have hh_cont : ContinuousOn h (Icc (0 : ℝ) (1 - step)) := by
          have h1' : ContinuousOn (fun t => γ (t + step)) (Icc (0 : ℝ) (1 - step)) :=
            hcont.comp (continuous_id.add continuous_const).continuousOn
              (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          have h2' : ContinuousOn γ (Icc (0 : ℝ) (1 - step)) :=
            hcont.mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
          exact (continuous_snd.comp_continuousOn h1').sub (continuous_snd.comp_continuousOn h2')
        rcases le_total a b with hab | hba
        · have hsub : Icc a b ⊆ Icc (0 : ℝ) (1 - step) := Icc_subset_Icc ha_mem.1 hb_mem.2
          have hmem : (0 : ℝ) ∈ Icc (h b) (h a) := ⟨le_of_lt hlt₂, le_of_lt hgt₁⟩
          obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc' hab (hh_cont.mono hsub) hmem
          exact ⟨s, hsub hs, hsz⟩
        · have hsub : Icc b a ⊆ Icc (0 : ℝ) (1 - step) := Icc_subset_Icc hb_mem.1 ha_mem.2
          have hmem : (0 : ℝ) ∈ Icc (h b) (h a) := ⟨le_of_lt hlt₂, le_of_lt hgt₁⟩
          obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc hba (hh_cont.mono hsub) hmem
          exact ⟨s, hsub hs, hsz⟩
    obtain ⟨s, hs, hsz⟩ := hex_s
    set t := s + step
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hy_eq : (γ t).2 = (γ s).2 := sub_eq_zero.mp hsz
    have hst_ne : s ≠ t := by dsimp only [t]; linarith
    have hx_ne : (γ t).1 ≠ (γ s).1 := by
      intro hx_eq
      exact hst_ne (hinj hs_mem ht_mem (Prod.ext hx_eq.symm hy_eq.symm))
    have hdist_ts : dist (γ t) (γ s) < ε := by
      apply hdist t ht_mem s hs_mem
      rw [Real.dist_eq]
      dsimp only [t]
      rw [add_sub_cancel_left, abs_of_pos hstep_pos]
      exact hstep_lt
    have hx_dist : |(γ t).1 - (γ s).1| < ε := by
      have hle : |(γ t).1 - (γ s).1| ≤ dist (γ t) (γ s) := by
        rw [← Real.dist_eq]
        exact le_max_left _ _
      exact lt_of_le_of_lt hle hdist_ts
    set d := |(γ t).1 - (γ s).1|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hx_ne)
    refine ⟨d, ⟨⟨le_of_lt hd_pos, ?_⟩, ne_of_gt hd_pos⟩, ?_⟩
    · rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · refine ⟨t, ht_mem, s, hs_mem, Prod.ext ?_ (sub_eq_zero.mpr hy_eq.symm)⟩
        change (γ s).1 - (γ t).1 = d
        dsimp only [d]
        rw [abs_of_neg (sub_neg.mpr hlt)]
        ring
      · refine ⟨s, hs_mem, t, ht_mem, Prod.ext ?_ (sub_eq_zero.mpr hy_eq)⟩
        change (γ t).1 - (γ s).1 = d
        dsimp only [d]
        rw [abs_of_pos (sub_pos.mpr hgt)]
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hd_pos]
      exact hx_dist

end OMA.P_mo_249702

theorem OMA.solution : type_of% @OMA.S_mo_249702.main := OMA.P_mo_249702.solution
