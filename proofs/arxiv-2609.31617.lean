import OMAStatements.S_arxiv_2609_31617

open OMA.S_arxiv_2609_31617 Filter Topology

private lemma deriv_nonneg_of_pos_right {g : ℝ → ℝ} {t b dg : ℝ}
    (htb : t < b) (hg : HasDerivAt g dg t) (hgt : g t = 0)
    (hpos : ∀ s ∈ Set.Ioo t b, 0 < g s) : 0 ≤ dg := by
  by_contra hlt
  have hneg : dg < 0 := lt_of_not_ge hlt
  have hε : 0 < -dg / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp hg).bound hε)
  let d := min (δ / 2) ((b - t) / 2)
  have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
  let s := t + d
  have hs_mem : s ∈ Set.Ioo t b := ⟨by dsimp [s]; linarith, by dsimp [s, d]; linarith [min_le_right (δ / 2) ((b - t) / 2)]⟩
  have hs_dist : dist s t < δ := by
    rw [Real.dist_eq]
    have h1 : s - t = d := by dsimp [s]; ring
    rw [h1, abs_of_pos hd_pos]
    linarith [min_le_left (δ / 2) ((b - t) / 2)]
  have hbound := hδ hs_dist
  rw [hgt, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hbound
  have hs_sub : s - t = d := by dsimp [s]; ring
  rw [hs_sub, abs_of_pos hd_pos] at hbound
  have hle : g s - d * dg ≤ (-dg / 2) * d := le_trans (le_abs_self _) hbound
  have hgs_pos : 0 < g s := hpos s hs_mem
  nlinarith

private lemma deriv_nonpos_of_pos_left {g : ℝ → ℝ} {a t dg : ℝ}
    (hat : a < t) (hg : HasDerivAt g dg t) (hgt : g t = 0)
    (hpos : ∀ s ∈ Set.Ioo a t, 0 < g s) : dg ≤ 0 := by
  by_contra hlt
  have hpos_dg : 0 < dg := lt_of_not_ge hlt
  have hε : 0 < dg / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp hg).bound hε)
  let d := min (δ / 2) ((t - a) / 2)
  have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
  let s := t - d
  have hs_mem : s ∈ Set.Ioo a t := ⟨by dsimp [s, d]; linarith [min_le_right (δ / 2) ((t - a) / 2)], by dsimp [s]; linarith⟩
  have hs_dist : dist s t < δ := by
    rw [Real.dist_eq]
    have h1 : s - t = -d := by dsimp [s]; ring
    rw [h1, abs_neg, abs_of_pos hd_pos]
    linarith [min_le_left (δ / 2) ((t - a) / 2)]
  have hbound := hδ hs_dist
  rw [hgt, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hbound
  have hs_sub : s - t = -d := by dsimp [s]; ring
  rw [hs_sub, abs_neg, abs_of_pos hd_pos] at hbound
  have hle : g s - (-d) * dg ≤ (dg / 2) * d := le_trans (le_abs_self _) hbound
  have hgs_pos : 0 < g s := hpos s hs_mem
  nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31617.main := by
  intro I lam σ τ H φ hIopen hIconn hH hHpos hlam hσ hτ hστ hφ hode hφσ hdφσ hφτ hφpos
  have hIcc : Set.Icc σ τ ⊆ I := hIconn.out hσ hτ
  have hIoo : Set.Ioo σ τ ⊆ I := Set.Subset.trans Set.Ioo_subset_Icc_self hIcc
  have hH_diff : ∀ x ∈ I, DifferentiableAt ℝ H x := fun x hx =>
    (hH.differentiableOn (by simp)).differentiableAt (hIopen.mem_nhds hx)
  have hφ_cd1 : ContDiffOn ℝ 1 (deriv φ) I := by
    have h2 : ContDiffOn ℝ ((1 : ℕ) + 1) φ I := hφ.of_le (by norm_num)
    exact h2.deriv_of_isOpen hIopen (by simp)
  have hφ_diff : ∀ x ∈ I, DifferentiableAt ℝ φ x := fun x hx =>
    (hφ.differentiableOn (by norm_num)).differentiableAt (hIopen.mem_nhds hx)
  have hdφ_diff : ∀ x ∈ I, DifferentiableAt ℝ (deriv φ) x := fun x hx =>
    (hφ_cd1.differentiableOn (by simp)).differentiableAt (hIopen.mem_nhds hx)
  let u : ℝ → ℝ := fun x => deriv φ x / φ x
  let g : ℝ → ℝ := fun x => u x ^ 2 - H x * u x + lam
  have hu_diff : ∀ x ∈ Set.Ioo σ τ, DifferentiableAt ℝ u x := fun x hx =>
    (hdφ_diff x (hIoo hx)).div (hφ_diff x (hIoo hx)) (ne_of_gt (hφpos x hx))
  have hg_diff : ∀ x ∈ Set.Ioo σ τ, HasDerivAt g (-(2 * u x - H x) * g x - deriv H x * u x) x := by
    intro x hx
    have hxI : x ∈ I := hIoo hx
    have hφx_pos : 0 < φ x := hφpos x hx
    have hφx_ne : φ x ≠ 0 := ne_of_gt hφx_pos
    have hd1 : HasDerivAt φ (deriv φ x) x := (hφ_diff x hxI).hasDerivAt
    have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x := (hdφ_diff x hxI).hasDerivAt
    have hdu : HasDerivAt u ((deriv (deriv φ) x * φ x - deriv φ x * deriv φ x) / φ x ^ 2) x :=
      hd2.div hd1 hφx_ne
    have hdu' : HasDerivAt u (-g x) x := by
      have hval : (deriv (deriv φ) x * φ x - deriv φ x * deriv φ x) / φ x ^ 2 = -g x := by
        have hode_x : deriv (deriv φ) x = H x * deriv φ x - lam * φ x := by
          linarith [hode x hxI]
        dsimp [g, u]
        rw [hode_x]
        field_simp
        ring
      rwa [hval] at hdu
    have hdH : HasDerivAt H (deriv H x) x := (hH_diff x hxI).hasDerivAt
    have hdu2 : HasDerivAt (fun t => u t ^ 2) (2 * u x * (-g x)) x :=
      (hdu'.fun_pow 2).congr_deriv (by norm_num [pow_one])
    have hHu : HasDerivAt (fun t => H t * u t) (deriv H x * u x + H x * (-g x)) x :=
      hdH.fun_mul hdu'
    have hdg : HasDerivAt (fun t => u t ^ 2 - H t * u t + lam)
        (-(2 * u x - H x) * g x - deriv H x * u x) x :=
      ((hdu2.fun_sub hHu).add_const lam).congr_deriv (by ring)
    exact hdg
  have hg_cont : ContinuousOn g (Set.Ioo σ τ) := by
    intro x hx
    exact (hg_diff x hx).continuousAt.continuousWithinAt
  have hg_pos : ∀ s ∈ Set.Ioo σ τ, 0 < g s := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀, hgs₀⟩ := hnot
    have hu_cont : ContinuousOn u (Set.Ioo σ τ) := fun x hx =>
      (hu_diff x hx).continuousAt.continuousWithinAt
    have hu_ne : ∀ x, g x ≤ 0 → u x ≠ 0 := by
      intro x hgx hux
      dsimp [g] at hgx
      rw [hux] at hgx
      linarith
    have hno_pos : ¬∃ s₁ ∈ Set.Ioo σ τ, g s₁ ≤ 0 ∧ 0 < u s₁ := by
      rintro ⟨s₁, hs₁, hgs₁, hus₁⟩
      have hs₁τ : s₁ < τ := hs₁.2
      have hφ_cont_Icc : ContinuousOn φ (Set.Icc s₁ τ) :=
        (hφ.continuousOn.mono (Set.Subset.trans (Set.Icc_subset_Icc_left (le_of_lt hs₁.1)) hIcc))
      have hφ_diff_Ioo : ∀ x ∈ Set.Ioo s₁ τ, DifferentiableAt ℝ φ x := fun x hx =>
        hφ_diff x (hIoo ⟨lt_trans hs₁.1 hx.1, hx.2⟩)
      obtain ⟨b, hb, hfb⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hs₁τ hφ_cont_Icc
        (fun x hx => (hφ_diff_Ioo x hx).hasDerivAt)
      have hb_mem : b ∈ Set.Ioo σ τ := ⟨lt_trans hs₁.1 hb.1, hb.2⟩
      have hub_neg : u b < 0 := by
        have hslope_neg : deriv φ b < 0 := by
          rw [hfb, hφτ, zero_sub]
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hφpos s₁ hs₁)) (sub_pos.mpr hs₁τ)
        exact div_neg_of_neg_of_pos hslope_neg (hφpos b hb_mem)
      let Su : Set ℝ := {x ∈ Set.Icc s₁ b | u x ≤ 0}
      have hSu_sub : Set.Icc s₁ b ⊆ Set.Ioo σ τ :=
        Set.Icc_subset_Ioo hs₁.1 hb_mem.2
      have hSu_closed : IsClosed Su :=
        (hu_cont.mono hSu_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hSu_ne : Su.Nonempty := ⟨b, ⟨le_of_lt hb.1, le_rfl⟩, le_of_lt hub_neg⟩
      have hSu_bdd : BddBelow Su := ⟨s₁, fun _ hx => hx.1.1⟩
      let t₂ := sInf Su
      have ht₂_mem : t₂ ∈ Su := hSu_closed.csInf_mem hSu_ne hSu_bdd
      have ht₂_ne : t₂ ≠ s₁ := by
        intro h
        have := ht₂_mem.2
        rw [h] at this
        linarith
      have ht₂_gt : s₁ < t₂ := lt_of_le_of_ne ht₂_mem.1.1 (Ne.symm ht₂_ne)
      have ht₂_Ioo : t₂ ∈ Set.Ioo σ τ := hSu_sub ht₂_mem.1
      have hu_pos_before : ∀ x ∈ Set.Ico s₁ t₂, 0 < u x := by
        intro x hx
        by_contra hle
        push Not at hle
        have hxSu : x ∈ Su := ⟨⟨hx.1, le_trans (le_of_lt hx.2) ht₂_mem.1.2⟩, hle⟩
        exact not_lt_of_ge (csInf_le hSu_bdd hxSu) hx.2
      have hut₂ : u t₂ = 0 := by
        apply le_antisymm ht₂_mem.2
        have hlim : Filter.Tendsto u (nhdsWithin t₂ (Set.Iio t₂)) (𝓝 (u t₂)) :=
          (hu_diff t₂ ht₂_Ioo).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht₂_gt] with x hx
        exact le_of_lt (hu_pos_before x ⟨le_of_lt hx.1, hx.2⟩)
      have hgt₂ : g t₂ = lam := by
        dsimp [g]
        rw [hut₂]
        ring
      let Sg : Set ℝ := {x ∈ Set.Icc s₁ t₂ | g x ≤ 0}
      have hSg_sub : Set.Icc s₁ t₂ ⊆ Set.Ioo σ τ :=
        Set.Icc_subset_Ioo hs₁.1 ht₂_Ioo.2
      have hSg_closed : IsClosed Sg :=
        (hg_cont.mono hSg_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hSg_ne : Sg.Nonempty := ⟨s₁, ⟨le_rfl, le_of_lt ht₂_gt⟩, hgs₁⟩
      have hSg_bdd : BddAbove Sg := ⟨t₂, fun _ hx => hx.1.2⟩
      let t₃ := sSup Sg
      have ht₃_mem : t₃ ∈ Sg := hSg_closed.csSup_mem hSg_ne hSg_bdd
      have ht₃_lt : t₃ < t₂ := by
        have hne : t₃ ≠ t₂ := by
          intro h
          have := ht₃_mem.2
          rw [h, hgt₂] at this
          linarith
        exact lt_of_le_of_ne ht₃_mem.1.2 hne
      have ht₃_Ioo : t₃ ∈ Set.Ioo σ τ := hSg_sub ht₃_mem.1
      have hg_pos_after : ∀ x ∈ Set.Ioo t₃ t₂, 0 < g x := by
        intro x hx
        by_contra hle
        push Not at hle
        have hxSg : x ∈ Sg := ⟨⟨le_trans ht₃_mem.1.1 (le_of_lt hx.1), le_of_lt hx.2⟩, hle⟩
        exact not_lt_of_ge (le_csSup hSg_bdd hxSg) hx.1
      have hgt₃ : g t₃ = 0 := by
        apply le_antisymm ht₃_mem.2
        have hlim : Filter.Tendsto g (nhdsWithin t₃ (Set.Ioi t₃)) (𝓝 (g t₃)) :=
          (hg_diff t₃ ht₃_Ioo).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT ht₃_lt] with x hx
        exact le_of_lt (hg_pos_after x hx)
      have hderiv_nonneg : 0 ≤ -(2 * u t₃ - H t₃) * g t₃ - deriv H t₃ * u t₃ :=
        deriv_nonneg_of_pos_right ht₃_lt (hg_diff t₃ ht₃_Ioo) hgt₃ hg_pos_after
      rw [hgt₃, mul_zero] at hderiv_nonneg
      have hut₃_pos : 0 < u t₃ := hu_pos_before t₃ ⟨ht₃_mem.1.1, ht₃_lt⟩
      have hHt₃_pos : 0 < deriv H t₃ := hHpos t₃ (hIoo ht₃_Ioo)
      nlinarith
    have hus₀_neg : u s₀ < 0 := by
      rcases lt_trichotomy (u s₀) 0 with hlt | heq | hgt
      · exact hlt
      · exact absurd heq (hu_ne s₀ hgs₀)
      · exact absurd ⟨s₀, hs₀, hgs₀, hgt⟩ hno_pos
    have ha_ex : ∃ a ∈ Set.Ioo σ s₀, 0 < u a := by
      have hdφ_cont_σ : ContinuousAt (deriv φ) σ :=
        (hdφ_diff σ hσ).continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hdφ_cont_σ (1 / 2) (by norm_num)
      let d := min (δ / 2) ((s₀ - σ) / 2)
      have hd_pos : 0 < d := lt_min (by linarith) (by linarith [hs₀.1])
      let a := σ + d
      have ha_Ioo : a ∈ Set.Ioo σ s₀ :=
        ⟨by dsimp [a]; linarith, by dsimp [a, d]; linarith [min_le_right (δ / 2) ((s₀ - σ) / 2)]⟩
      have ha_dist : dist a σ < δ := by
        rw [Real.dist_eq]
        have h1 : a - σ = d := by dsimp [a]; ring
        rw [h1, abs_of_pos hd_pos]
        linarith [min_le_left (δ / 2) ((s₀ - σ) / 2)]
      have hdφa : 0 < deriv φ a := by
        have hsub := hδ ha_dist
        rw [Real.dist_eq, hdφσ] at hsub
        linarith [(abs_lt.mp hsub).1]
      have ha_mem : a ∈ Set.Ioo σ τ := ⟨ha_Ioo.1, lt_trans ha_Ioo.2 hs₀.2⟩
      exact ⟨a, ha_Ioo, div_pos hdφa (hφpos a ha_mem)⟩
    obtain ⟨a, ha_Ioo, hua_pos⟩ := ha_ex
    let Su' : Set ℝ := {x ∈ Set.Icc a s₀ | 0 ≤ u x}
    have hSu'_sub : Set.Icc a s₀ ⊆ Set.Ioo σ τ := Set.Icc_subset_Ioo ha_Ioo.1 hs₀.2
    have hSu'_closed : IsClosed Su' :=
      (hu_cont.mono hSu'_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSu'_ne : Su'.Nonempty := ⟨a, ⟨le_rfl, le_of_lt ha_Ioo.2⟩, le_of_lt hua_pos⟩
    have hSu'_bdd : BddAbove Su' := ⟨s₀, fun _ hx => hx.1.2⟩
    let t₀ := sSup Su'
    have ht₀_mem : t₀ ∈ Su' := hSu'_closed.csSup_mem hSu'_ne hSu'_bdd
    have ht₀_lt : t₀ < s₀ := by
      have hne : t₀ ≠ s₀ := by
        intro h
        have := ht₀_mem.2
        rw [h] at this
        linarith
      exact lt_of_le_of_ne ht₀_mem.1.2 hne
    have ht₀_Ioo : t₀ ∈ Set.Ioo σ τ := hSu'_sub ht₀_mem.1
    have hu_neg_after : ∀ x ∈ Set.Ioc t₀ s₀, u x < 0 := by
      intro x hx
      by_contra hge
      push Not at hge
      have hxSu' : x ∈ Su' := ⟨⟨le_trans ht₀_mem.1.1 (le_of_lt hx.1), hx.2⟩, hge⟩
      exact not_lt_of_ge (le_csSup hSu'_bdd hxSu') hx.1
    have hut₀ : u t₀ = 0 := by
      apply le_antisymm _ ht₀_mem.2
      have hlim : Filter.Tendsto u (nhdsWithin t₀ (Set.Ioi t₀)) (𝓝 (u t₀)) :=
        (hu_diff t₀ ht₀_Ioo).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with x hx
      exact le_of_lt (hu_neg_after x ⟨hx.1, le_of_lt hx.2⟩)
    have hgt₀ : g t₀ = lam := by
      dsimp [g]
      rw [hut₀]
      ring
    let Sg' : Set ℝ := {x ∈ Set.Icc t₀ s₀ | g x ≤ 0}
    have hSg'_sub : Set.Icc t₀ s₀ ⊆ Set.Ioo σ τ := Set.Icc_subset_Ioo ht₀_Ioo.1 hs₀.2
    have hSg'_closed : IsClosed Sg' :=
      (hg_cont.mono hSg'_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSg'_ne : Sg'.Nonempty := ⟨s₀, ⟨le_of_lt ht₀_lt, le_rfl⟩, hgs₀⟩
    have hSg'_bdd : BddBelow Sg' := ⟨t₀, fun _ hx => hx.1.1⟩
    let t₁ := sInf Sg'
    have ht₁_mem : t₁ ∈ Sg' := hSg'_closed.csInf_mem hSg'_ne hSg'_bdd
    have ht₁_gt : t₀ < t₁ := by
      have hne : t₁ ≠ t₀ := by
        intro h
        have := ht₁_mem.2
        rw [h, hgt₀] at this
        linarith
      exact lt_of_le_of_ne ht₁_mem.1.1 (Ne.symm hne)
    have ht₁_Ioo : t₁ ∈ Set.Ioo σ τ := hSg'_sub ht₁_mem.1
    have hg_pos_before : ∀ x ∈ Set.Ioo t₀ t₁, 0 < g x := by
      intro x hx
      by_contra hle
      push Not at hle
      have hxSg' : x ∈ Sg' := ⟨⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) ht₁_mem.1.2⟩, hle⟩
      exact not_lt_of_ge (csInf_le hSg'_bdd hxSg') hx.2
    have hgt₁ : g t₁ = 0 := by
      apply le_antisymm ht₁_mem.2
      have hlim : Filter.Tendsto g (nhdsWithin t₁ (Set.Iio t₁)) (𝓝 (g t₁)) :=
        (hg_diff t₁ ht₁_Ioo).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁_gt] with x hx
      exact le_of_lt (hg_pos_before x hx)
    have hderiv_nonpos : -(2 * u t₁ - H t₁) * g t₁ - deriv H t₁ * u t₁ ≤ 0 :=
      deriv_nonpos_of_pos_left ht₁_gt (hg_diff t₁ ht₁_Ioo) hgt₁ hg_pos_before
    rw [hgt₁, mul_zero] at hderiv_nonpos
    have hut₁_neg : u t₁ < 0 := hu_neg_after t₁ ⟨ht₁_gt, ht₁_mem.1.2⟩
    have hHt₁_pos : 0 < deriv H t₁ := hHpos t₁ (hIoo ht₁_Ioo)
    nlinarith
  intro s hs
  have hval : deriv φ s ^ 2 - φ s * deriv (deriv φ) s = φ s ^ 2 * g s := by
    have hode_s : deriv (deriv φ) s = H s * deriv φ s - lam * φ s := by
      linarith [hode s (hIoo hs)]
    have hφs_ne : φ s ≠ 0 := ne_of_gt (hφpos s hs)
    dsimp [g, u]
    rw [hode_s]
    field_simp
    ring
  rw [hval]
  exact mul_pos (pow_pos (hφpos s hs) 2) (hg_pos s hs)
