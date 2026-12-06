import OMAStatements.S_arxiv_1910_08260

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_08260.main := by
  intro x y dx dy t₀ t₁ a b ht01 ha hb hx₀ hy₀ hx₁ hy₁ hx hy hxneg hypos Δ α β
  have hx_anti : AntitoneOn x (Set.Icc t₀ t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
      (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => le_of_lt (hxneg t (interior_subset ht)))
  have hy_mono : MonotoneOn y (Set.Icc t₀ t₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
      (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hy t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => le_of_lt (hypos t (interior_subset ht)))
  have hΔpos : ∀ t ∈ Set.Icc t₀ t₁, 0 < Δ t := by
    intro t ht
    have hx_nonneg : 0 ≤ x t := by
      have := hx_anti ht ⟨le_of_lt ht01, le_rfl⟩ ht.2
      linarith
    have hy_nonneg : 0 ≤ y t := by
      have := hy_mono ⟨le_rfl, le_of_lt ht01⟩ ht ht.1
      linarith
    have hdx_neg : dx t < 0 := hxneg t ht
    have hdy_pos : 0 < dy t := hypos t ht
    show 0 < x t * dy t - dx t * y t
    by_cases hteq : t = t₀
    · subst hteq
      rw [hx₀, hy₀]
      nlinarith
    · have hty : 0 < y t := by
        have hstrict : StrictMonoOn y (Set.Icc t₀ t₁) :=
          strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t₀ t₁)
            (fun u hu => (hy u hu).continuousAt.continuousWithinAt)
            (fun u hu => (hy u (interior_subset hu)).hasDerivWithinAt)
            (fun u hu => hypos u (interior_subset hu))
        have := hstrict ⟨le_rfl, le_of_lt ht01⟩ ht (lt_of_le_of_ne ht.1 (Ne.symm hteq))
        linarith
      nlinarith
  have hcongr : Set.EqOn (fun t => (α t + β t) / (α t * β t) * Δ t)
      (fun t => dy t - dx t) (Set.uIcc t₀ t₁) := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt ht01)] at ht
    have hΔ0 : Δ t ≠ 0 := ne_of_gt (hΔpos t ht)
    have hdx0 : dx t ≠ 0 := ne_of_lt (hxneg t ht)
    have hdy0 : dy t ≠ 0 := ne_of_gt (hypos t ht)
    simp only [α, β]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (fun u => y u - x u) (dy t - dx t) t := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt ht01)] at ht
    exact (hy t ht).sub (hx t ht)
  have hint : IntervalIntegrable (fun t => dy t - dx t) MeasureTheory.volume t₀ t₁ := by
    have hcont : ContinuousOn (fun u => y u - x u) (Set.uIcc t₀ t₁) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ ?_
    · intro t ht
      exact hderiv t (Set.Ioo_subset_Icc_self ht)
    · intro t ht
      have ht' : t ∈ Set.Icc t₀ t₁ := by
        have h := Set.Ioo_subset_Icc_self ht
        rwa [← Set.uIcc, Set.uIcc_of_le (le_of_lt ht01)] at h
      linarith [hxneg t ht', hypos t ht']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hx₀, hy₀, hx₁, hy₁]
  ring
