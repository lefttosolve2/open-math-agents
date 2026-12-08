import OMAStatements.S_mo_173567

open OMA.S_mo_173567

lemma rev_dom (f : ℝ → ℝ) (x t : ℝ) (h : InFlowDomain f x t) :
    InFlowDomain (fun y => -f y) x (-t) := by
  obtain ⟨a, b, ha, hb, hat, htb, γ, h0, hγ⟩ := h
  refine ⟨-b, -a, by linarith, by linarith, by linarith, by linarith, fun s => γ (-s), by simpa using h0, ?_⟩
  · intro s hs
    have h1 := hγ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 := h1.comp s (hasDerivAt_neg s)
    exact h2.congr_deriv (by ring)

lemma core (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : ∀ x t : ℝ, InFlowDomain f x t ↔ (0 < x ∨ |t| < 1 / (1 - x))) (h0 : f 0 < 0) : False := by
  obtain ⟨a, b, ha, hb, -, -, γ, hγ0, hγ⟩ := (h 0 0).2 (Or.inr (by simp))
  have hd : HasDerivAt γ (f 0) 0 := by
    have := hγ 0 ⟨ha, hb⟩
    rwa [hγ0] at this
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ : ∃ τ, a < τ ∧ τ < 0 ∧ 0 < γ τ := by
    by_contra hne
    push Not at hne
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Iio (0:ℝ)) (by simp)).1
      hd.hasDerivWithinAt
    have hev : ∀ᶠ τ in nhdsWithin (0:ℝ) (Set.Iio 0), 0 ≤ slope γ 0 τ := by
      filter_upwards [Ioo_mem_nhdsLT ha] with τ hτ
      rw [slope_def_field]
      have := hne τ hτ.1 hτ.2
      rw [hγ0]
      exact div_nonneg_of_nonpos (by linarith) (by linarith [hτ.2])
    have := ge_of_tendsto hs hev
    linarith
  have hq := (h (γ τ) (2 - τ)).2 (Or.inl hτ3)
  obtain ⟨a', b', ha', hb', -, hb2, σ, hσ0, hσ⟩ := hq
  have hb3 : 2 - τ < b' := hb2
  -- uniqueness on [τ, 0]
  have hcont1 : ContinuousOn γ (Set.Icc τ 0) := fun s hs =>
    (hγ s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
  have hder : ∀ s : ℝ, a' < s - τ → s - τ < b' →
      HasDerivAt (fun s => σ (s - τ)) (f (σ (s - τ))) s := by
    intro s h1 h2
    exact ((hσ (s - τ) ⟨h1, h2⟩).comp s ((hasDerivAt_id s).sub_const τ)).congr_deriv (by ring)
  have hcont2 : ContinuousOn (fun s => σ (s - τ)) (Set.Icc τ 0) := fun s hs =>
    (hder s (by linarith [hs.1]) (by linarith [hs.2])).continuousAt.continuousWithinAt
  have hK : IsCompact (γ '' Set.Icc τ 0 ∪ (fun s => σ (s - τ)) '' Set.Icc τ 0) :=
    (isCompact_Icc.image_of_continuousOn hcont1).union
      (isCompact_Icc.image_of_continuousOn hcont2)
  obtain ⟨K, hKl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    (((hf.of_le (by exact_mod_cast le_top)).locallyLipschitz).locallyLipschitzOn)
  have hEq := ODE_solution_unique_of_mem_Icc_right (a := τ) (b := 0)
    (v := fun _ y => f y) (s := fun _ => γ '' Set.Icc τ 0 ∪ (fun s => σ (s - τ)) '' Set.Icc τ 0)
    (K := K) (f := γ) (g := fun s => σ (s - τ))
    (fun _ _ => hKl) hcont1
    (fun t ht => (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) hcont2
    (fun t ht => (hder t (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
    (by simp [hσ0])
  have hz : σ (0 - τ) = 0 := by
    have := hEq ⟨hτ2.le, le_rfl⟩
    simpa [hγ0] using this.symm
  have hdom : InFlowDomain f 0 2 := by
    refine ⟨a' + τ, b' + τ, by linarith, by linarith, by linarith, by linarith,
      fun s => σ (s - τ), by simpa using hz, ?_⟩
    intro s hs
    exact hder s (by linarith [hs.1]) (by linarith [hs.2])
  have := (h 0 2).1 hdom
  norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_173567.main := by
  intro f hf h
  rcases lt_trichotomy (f 0) 0 with h0 | h0 | h0
  · exact core f hf h h0
  · have hdom : InFlowDomain f 0 2 :=
      ⟨-1, 3, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => 0, rfl,
        fun s _ => by simpa [h0] using hasDerivAt_const s (0:ℝ)⟩
    have := (h 0 2).1 hdom
    norm_num at this
  · refine core (fun y => -f y) (hf.neg) ?_ (by simpa using h0)
    intro x t
    constructor
    · intro hd
      have := (h x (-t)).1 (by simpa using rev_dom _ x t hd)
      simpa using this
    · intro hx
      have h1 : InFlowDomain f x (-t) := (h x (-t)).2 (by simpa using hx)
      simpa using rev_dom f x (-t) h1
