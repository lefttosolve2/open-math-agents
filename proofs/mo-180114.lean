import OMAStatements.S_mo_180114

open OMA.S_mo_180114

namespace OMA.P180114

def K (n : ℕ) : Set NNReal := Set.Icc 0 (n : NNReal)

instance (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.mp isCompact_Icc

/-- extension of a function on `[0,n]` to `R_+` by constancy -/
noncomputable def ext (n : ℕ) (h : C(K n, ℝ)) : C(NNReal, ℝ) :=
  h.comp ⟨Set.projIcc (0 : NNReal) (n : NNReal) (zero_le), continuous_projIcc⟩

lemma ext_apply (n : ℕ) (h : C(K n, ℝ)) (u : NNReal) (hu : u ≤ n) :
    ext n h u = h ⟨u, zero_le, hu⟩ := by
  have : Set.projIcc (0 : NNReal) (n : NNReal) zero_le u = ⟨u, zero_le, hu⟩ :=
    Set.projIcc_of_mem _ ⟨zero_le, hu⟩
  show h (Set.projIcc (0 : NNReal) (n : NNReal) zero_le u) = _
  rw [this]; rfl

lemma ext_zero (n : ℕ) (h : C(K n, ℝ)) (h0 : h ⟨0, le_refl _, zero_le⟩ = 0) :
    ext n h 0 = 0 := by
  rw [ext_apply n h 0 (zero_le)]; exact h0

end OMA.P180114

open OMA.P180114 in
theorem OMA.solution : type_of% @OMA.S_mo_180114.main := by
  classical
  -- countable dense families
  have hsep : ∀ n : ℕ, ∃ T : Set C(K n, ℝ), T ⊆ {h | h ⟨0, le_refl _, zero_le⟩ = 0} ∧
      T.Countable ∧ {h : C(K n, ℝ) | h ⟨0, le_refl _, zero_le⟩ = 0} ⊆ closure T := fun n =>
    (TopologicalSpace.IsSeparable.of_separableSpace _).exists_countable_dense_subset
  choose T hTsub hTc hTd using hsep
  refine ⟨⋃ n : ℕ, (fun p : ℚ × C(K n, ℝ) => (Real.toNNReal (p.1 : ℝ), ext n p.2)) '' (Set.univ ×ˢ T n),
    ?_, ?_, ?_⟩
  · exact Set.countable_iUnion fun n => (Set.countable_univ.prod (hTc n)).image _
  · intro p hp
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and] at hp
    obtain ⟨n, ⟨q, h⟩, hh, rfl⟩ := hp
    exact ext_zero n h (hTsub n hh)
  · rintro ⟨t, f⟩ hf ε hε
    simp only at hf
    obtain ⟨n, hn⟩ := exists_nat_ge ((t : ℝ) + 1)
    -- restriction of f to [0,n]
    let h0 : C(K n, ℝ) := ⟨fun x => f x.1, f.continuous.comp continuous_subtype_val⟩
    have h0z : h0 ⟨0, le_refl _, zero_le⟩ = 0 := hf
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous h0.continuous) (ε / 4) (by positivity)
    obtain ⟨h, hhT, hh⟩ := Metric.mem_closure_iff.mp (hTd n h0z) (ε / 4) (by positivity)
    set δ' : ℝ := min δ (min (ε / 4) 1) with hδ'def
    have hδ'pos : 0 < δ' := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < t + δ' by linarith)
    have hqn : (0 : ℝ) ≤ q := le_trans t.coe_nonneg hq1.le
    have hcast : ((Real.toNNReal (q : ℝ) : NNReal) : ℝ) = q := Real.coe_toNNReal _ hqn
    refine ⟨(Real.toNNReal (q : ℝ), ext n h), ?_, ?_⟩
    · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and]
      exact ⟨n, (q, h), hhT, rfl⟩
    · unfold d
      simp only
      have hmin : δ' ≤ δ := min_le_left _ _
      have hmin2 : δ' ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmin3 : δ' ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have habs : |(t : ℝ) - ((Real.toNNReal (q : ℝ) : NNReal) : ℝ)| < δ' := by
        rw [hcast, abs_lt]; constructor <;> linarith
      have ht'n : Real.toNNReal (q : ℝ) ≤ (n : NNReal) := by
        rw [← NNReal.coe_le_coe, hcast]; push_cast; linarith
      have htn : t ≤ (n : NNReal) := by
        rw [← NNReal.coe_le_coe]; push_cast; linarith
      have hsup : (⨆ u : NNReal, |f (min t u) - ext n h (min (Real.toNNReal (q : ℝ)) u)|) ≤ ε / 2 := by
        apply ciSup_le
        intro u
        have h1 : min t u ≤ (n : NNReal) := le_trans (min_le_left _ _) htn
        have h2 : min (Real.toNNReal (q : ℝ)) u ≤ (n : NNReal) := le_trans (min_le_left _ _) ht'n
        rw [ext_apply n h _ h2]
        set a : K n := ⟨min t u, zero_le, h1⟩
        set b : K n := ⟨min (Real.toNNReal (q : ℝ)) u, zero_le, h2⟩
        have hdab : dist a b < δ := by
          show dist (min t u : NNReal) (min (Real.toNNReal (q : ℝ)) u) < δ
          rw [NNReal.dist_eq]
          have := abs_min_sub_min_le_max (t : ℝ) u (Real.toNNReal (q : ℝ) : ℝ) u
          have h3 : |((min t u : NNReal) : ℝ) - ((min (Real.toNNReal (q : ℝ)) u : NNReal) : ℝ)| ≤ |(t : ℝ) - ((Real.toNNReal (q : ℝ) : NNReal) : ℝ)| := by
            have h4 : ((min t u : NNReal) : ℝ) = min (t : ℝ) u := by push_cast; rfl
            have h5 : ((min (Real.toNNReal (q : ℝ)) u : NNReal) : ℝ) = min (Real.toNNReal (q : ℝ) : ℝ) u := by push_cast; rfl
            rw [h4, h5]
            refine this.trans ?_
            simp
          linarith
        have e1 : dist (h0 a) (h0 b) < ε / 4 := hδ' hdab
        have e2 : dist (h0 b) (h b) ≤ dist h0 h := ContinuousMap.dist_apply_le_dist b
        have e3 : f (min t u) = h0 a := rfl
        have e4 : f (min (Real.toNNReal (q : ℝ)) u) = h0 b := rfl
        rw [Real.dist_eq] at e1 e2
        have : |f (min t u) - h b| ≤ ε / 2 := by
          rw [e3]
          calc |h0 a - h b| = |(h0 a - h0 b) + (h0 b - h b)| := by ring_nf
            _ ≤ |h0 a - h0 b| + |h0 b - h b| := abs_add_le _ _
            _ ≤ ε / 2 := by
              have : dist h0 h < ε / 4 := hh
              linarith
        exact this
      linarith
