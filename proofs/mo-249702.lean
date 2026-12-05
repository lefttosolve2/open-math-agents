import OMAStatements.S_mo_249702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249702.main := by
  intro γ hγ hinj h0 h1 chords
  have hch : chords = {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t - γ s = (d, 0)} := rfl
  clear_value chords
  subst hch
  have hx : ContinuousOn (fun s => (γ s).1) (Set.Icc 0 1) := continuous_fst.comp_continuousOn hγ
  have hy : ContinuousOn (fun s => (γ s).2) (Set.Icc 0 1) := continuous_snd.comp_continuousOn hγ
  refine ⟨?_, ?_, ?_⟩
  · have hK : IsCompact ((fun st : ℝ × ℝ => γ st.2 - γ st.1) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
      apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      exact (hγ.comp continuousOn_snd (fun st hst => hst.2)).sub
        (hγ.comp continuousOn_fst (fun st hst => hst.1))
    have hC : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} :=
      (isClosed_le continuous_const continuous_fst).inter
        (isClosed_eq continuous_snd continuous_const)
    have hcomp := (hK.inter_right hC).image continuous_fst
    convert hcomp using 1
    ext d
    constructor
    · rintro ⟨hd, s, hs, t, ht, hst⟩
      exact ⟨(d, 0), ⟨⟨(s, t), ⟨hs, ht⟩, hst⟩, hd, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, hst⟩, hd, hp2⟩, rfl⟩
      exact ⟨hd, s, hs, t, ht, hst.trans (Prod.ext rfl hp2)⟩
  · exact ⟨zero_le_one, 0, ⟨le_refl _, zero_le_one⟩, 1, ⟨zero_le_one, le_refl _⟩,
      by rw [h0, h1]; simp⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hx) ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hc] at hn
    have hcpos : 0 < c := by rw [hc]; positivity
    have hNc : ((n : ℝ) + 1) * c = 1 := by rw [hc]; field_simp
    have hh : ContinuousOn (fun s => (γ (s + c)).2 - (γ s).2) (Set.Icc 0 (1 - c)) := by
      apply ContinuousOn.sub
      · exact hy.comp (continuous_id.add continuous_const).continuousOn
          (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      · exact hy.mono (fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
    have hsum : ∑ i ∈ Finset.range (n + 1),
        ((γ ((i : ℝ) * c + c)).2 - (γ ((i : ℝ) * c)).2) = 0 := by
      have e1 : ((n + 1 : ℕ) : ℝ) * c = 1 := by push_cast; exact hNc
      calc ∑ i ∈ Finset.range (n + 1), ((γ ((i : ℝ) * c + c)).2 - (γ ((i : ℝ) * c)).2)
          = ∑ i ∈ Finset.range (n + 1), ((fun i : ℕ => (γ ((i : ℝ) * c)).2) (i + 1)
              - (fun i : ℕ => (γ ((i : ℝ) * c)).2) i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        _ = (γ (((n + 1 : ℕ) : ℝ) * c)).2 - (γ (((0 : ℕ) : ℝ) * c)).2 :=
            Finset.sum_range_sub (fun i : ℕ => (γ ((i : ℝ) * c)).2) (n + 1)
        _ = 0 := by rw [e1, Nat.cast_zero, zero_mul, h0, h1]; simp
    have key1 : ∃ i ∈ Finset.range (n + 1),
        (γ ((i : ℝ) * c + c)).2 - (γ ((i : ℝ) * c)).2 ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have := Finset.sum_pos hcon Finset.nonempty_range_add_one
      linarith
    have key2 : ∃ j ∈ Finset.range (n + 1),
        0 ≤ (γ ((j : ℝ) * c + c)).2 - (γ ((j : ℝ) * c)).2 := by
      by_contra hcon
      push_neg at hcon
      have := Finset.sum_neg hcon Finset.nonempty_range_add_one
      linarith
    obtain ⟨i, hi, hile⟩ := key1
    obtain ⟨j, hj, hjge⟩ := key2
    have hmem : ∀ k ∈ Finset.range (n + 1), (k : ℝ) * c ∈ Set.Icc 0 (1 - c) := by
      intro k hk
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      constructor
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_right hkn hcpos.le, hNc]
    have hivt := intermediate_value_uIcc (hh.mono (Set.uIcc_subset_Icc (hmem i hi) (hmem j hj)))
    obtain ⟨s, hs, hs0⟩ := hivt (Set.mem_uIcc.mpr (Or.inl ⟨hile, hjge⟩))
    have hs' := Set.uIcc_subset_Icc (hmem i hi) (hmem j hj) hs
    have hs0' : (γ (s + c)).2 - (γ s).2 = 0 := hs0
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs'.1, by linarith [hs'.2]⟩
    have htI : s + c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have hdist : dist (γ s).1 (γ (s + c)).1 < ε := by
      apply hunif s hsI (s + c) htI
      rw [Real.dist_eq]
      have e2 : s - (s + c) = -c := by ring
      rw [e2, abs_neg, abs_of_pos hcpos]
      exact hn
    have hne : (γ s).1 ≠ (γ (s + c)).1 := by
      intro heq
      have h3 : γ s = γ (s + c) := Prod.ext heq (by linarith)
      have h4 := hinj hsI htI h3
      linarith
    rw [Real.dist_eq, abs_lt] at hdist
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(γ (s + c)).1 - (γ s).1, ⟨⟨by linarith, s, hsI, s + c, htI,
        Prod.ext rfl hs0'⟩, fun h => ?_⟩, ?_⟩
      · have h5 : (γ (s + c)).1 - (γ s).1 = 0 := h
        linarith
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
    · refine ⟨(γ s).1 - (γ (s + c)).1, ⟨⟨by linarith, s + c, htI, s, hsI,
        Prod.ext rfl (by show (γ s).2 - (γ (s + c)).2 = 0; linarith)⟩, fun h => ?_⟩, ?_⟩
      · have h5 : (γ s).1 - (γ (s + c)).1 = 0 := h
        linarith
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
