import OMAStatements.S_arxiv_2611_23279

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23279.main := by
  intro sm sp cL cR hs hc g gs gss gc hcont hgs hgss hgc T1 T2 T3 T4
  set S := Icc sm sp with hS
  set J := Icc cL cR with hJ
  -- Part 1: the critical point in `s` and its maximality.
  have hA : ∀ c ∈ J, ∃ s ∈ Ioo sm sp, gs s c = 0 ∧ IsMaxOn (fun t => g t c) S s ∧
      ∀ t ∈ S, gs t c = 0 → t = s := by
    intro c hc'
    have contg : ContinuousOn (fun t => g t c) S :=
      fun t ht => (hgs t ht c hc').continuousWithinAt
    have contgs : ContinuousOn (fun t => gs t c) S :=
      fun t ht => (hgss t ht c hc').continuousWithinAt
    have anti : StrictAntiOn (fun t => gs t c) S :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) contgs
        (fun x hx => (hgss x (interior_subset hx) c hc').mono interior_subset)
        (fun x hx => T1 x (interior_subset hx) c hc')
    obtain ⟨h1, h2⟩ := T2 c hc'
    obtain ⟨s, hsS, hs0⟩ : ∃ s ∈ S, gs s c = 0 :=
      intermediate_value_Icc' hs.le contgs ⟨h2.le, h1.le⟩
    have hsI : s ∈ Ioo sm sp := by
      refine ⟨lt_of_le_of_ne hsS.1 ?_, lt_of_le_of_ne hsS.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    refine ⟨s, hsI, hs0, ?_, fun t ht h0 => anti.injOn ht hsS (show gs t c = gs s c by rw [h0, hs0])⟩
    intro t ht
    show g t c ≤ g s c
    rcases le_total t s with hts | hts
    · have hmono : MonotoneOn (fun t => g t c) (Icc sm s) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (contg.mono (Icc_subset_Icc le_rfl hsS.2))
          (fun x hx => (hgs x (Icc_subset_Icc le_rfl hsS.2 (interior_subset hx)) c hc').mono
            (interior_subset.trans (Icc_subset_Icc le_rfl hsS.2)))
          (fun x hx => by
            rw [interior_Icc] at hx
            have := anti ⟨hx.1.le, hx.2.le.trans hsS.2⟩ hsS hx.2
            simp only at this; linarith)
      exact hmono ⟨ht.1, hts⟩ ⟨hsS.1, le_rfl⟩ hts
    · have hanti : AntitoneOn (fun t => g t c) (Icc s sp) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (contg.mono (Icc_subset_Icc hsS.1 le_rfl))
          (fun x hx => (hgs x (Icc_subset_Icc hsS.1 le_rfl (interior_subset hx)) c hc').mono
            (interior_subset.trans (Icc_subset_Icc hsS.1 le_rfl)))
          (fun x hx => by
            rw [interior_Icc] at hx
            have := anti hsS ⟨hsS.1.trans hx.1.le, hx.2.le⟩ hx.1
            simp only at this; linarith)
      exact hanti ⟨le_rfl, hsS.2⟩ ⟨hts, ht.2⟩ hts
  -- `G c` is the value at the maximiser.
  have hGeq : ∀ c ∈ J, ∀ s ∈ S, IsMaxOn (fun t => g t c) S s →
      OMA.S_arxiv_2611_23279.G g sm sp c = g s c := by
    intro c _ s hsS hmax
    exact IsGreatest.csSup_eq ⟨mem_image_of_mem _ hsS, by
      rintro _ ⟨t, ht, rfl⟩; exact hmax ht⟩
  have hGge : ∀ c ∈ J, ∀ t ∈ S, g t c ≤ OMA.S_arxiv_2611_23279.G g sm sp c := by
    intro c hc' t ht
    obtain ⟨s, hsI, -, hmax, -⟩ := hA c hc'
    rw [hGeq c hc' s (Ioo_subset_Icc_self hsI) hmax]
    exact hmax ht
  -- Strict monotonicity in `c`.
  have hgmono : ∀ s ∈ S, StrictMonoOn (fun u => g s u) J := by
    intro s hsS
    exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun u hu => (hgc s hsS u hu).continuousWithinAt)
      (fun x hx => (hgc s hsS x (interior_subset hx)).mono interior_subset)
      (fun x hx => T4 s hsS x (interior_subset hx))
  have hGmono : StrictMonoOn (OMA.S_arxiv_2611_23279.G g sm sp) J := by
    intro c1 hc1 c2 hc2 h12
    obtain ⟨s, hsI, -, hmax, -⟩ := hA c1 hc1
    have hsS := Ioo_subset_Icc_self hsI
    rw [hGeq c1 hc1 s hsS hmax]
    exact (hgmono s hsS hc1 hc2 h12).trans_le (hGge c2 hc2 s hsS)
  -- Continuity of `G`, via a globally continuous extension of `g`.
  have hGcont : ContinuousOn (OMA.S_arxiv_2611_23279.G g sm sp) J := by
    let F : ℝ → ℝ → ℝ := fun c s => g (max sm (min sp s)) (max cL (min cR c))
    have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
      have := hcont.comp_continuous
        (f := fun p : ℝ × ℝ => (max sm (min sp p.2), max cL (min cR p.1))) (by fun_prop)
        (fun p => ⟨⟨le_max_left _ _, max_le hs.le (min_le_left _ _)⟩,
          ⟨le_max_left _ _, max_le hc.le (min_le_left _ _)⟩⟩)
      exact this
    have hcF := (isCompact_Icc (a := sm) (b := sp)).continuous_sSup (f := F) hF
    refine hcF.continuousOn.congr (fun c hc' => ?_)
    show sSup ((fun s => g s c) '' S) = sSup (F c '' S)
    congr 1
    refine image_congr (fun s hsS => ?_)
    simp only [F, max_eq_right hsS.1, min_eq_right hsS.2, max_eq_right hc'.1,
      min_eq_right hc'.2]
  -- The unique zero of `G`.
  have hcL : cL ∈ J := ⟨le_rfl, hc.le⟩
  have hcR : cR ∈ J := ⟨hc.le, le_rfl⟩
  have hGL : OMA.S_arxiv_2611_23279.G g sm sp cL < 0 := by
    obtain ⟨s, hsI, -, hmax, -⟩ := hA cL hcL
    rw [hGeq cL hcL s (Ioo_subset_Icc_self hsI) hmax]
    exact T3.1 s (Ioo_subset_Icc_self hsI)
  have hGR : 0 < OMA.S_arxiv_2611_23279.G g sm sp cR := by
    obtain ⟨s₀, hs₀, h₀⟩ := T3.2
    exact h₀.trans_le (hGge cR hcR s₀ hs₀)
  obtain ⟨cs, hcsJ, hGcs⟩ := intermediate_value_Icc hc.le hGcont ⟨hGL.le, hGR.le⟩
  have hcsI : cs ∈ Ioo cL cR := by
    refine ⟨lt_of_le_of_ne hcsJ.1 ?_, lt_of_le_of_ne hcsJ.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hGuniq : ∀ c' ∈ J, OMA.S_arxiv_2611_23279.G g sm sp c' = 0 → c' = cs :=
    fun c' hc' h => hGmono.injOn hc' hcsJ (h.trans hGcs.symm)
  obtain ⟨ss, hssI, hgs0, hmax, huniq⟩ := hA cs hcsJ
  have hssS := Ioo_subset_Icc_self hssI
  refine ⟨hA, hGcont, hGmono, ⟨cs, hcsI, hGcs, hGuniq⟩, ss, hssI, cs, hcsI, hGcs, ?_, hgs0,
    T1 ss hssS cs hcsJ, T4 ss hssS cs hcsJ, ?_⟩
  · rw [← hGeq cs hcsJ ss hssS hmax, hGcs]
  · intro s' hs' c' hc' hg0 hgs0'
    obtain ⟨s'', -, -, hmax', huniq'⟩ := hA c' hc'
    have e1 : s' = s'' := huniq' s' hs' hgs0'
    have hc'eq : c' = cs := by
      refine hGuniq c' hc' ?_
      rw [hGeq c' hc' s' hs' (e1 ▸ hmax'), hg0]
    subst hc'eq
    exact ⟨huniq s' hs' hgs0', rfl⟩
