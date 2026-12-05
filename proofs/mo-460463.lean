import OMAStatements.S_mo_460463

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_460463

lemma segment_null (a b : ℂ) : volume (segment ℝ a b) = 0 := by
  have hsub : segment ℝ a b ⊆ (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, -, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t a b
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace _ _ ?_)
  intro htop
  have h1 : (affineSpan ℝ ({a, b} : Set ℂ)).direction = ⊤ := by
    rw [htop]; exact AffineSubspace.direction_top _ _ _
  rw [direction_affineSpan, vectorSpan_pair] at h1
  have h2 := finrank_span_le_card (R := ℝ) ({a -ᵥ b} : Set ℂ)
  rw [h1, finrank_top, Complex.finrank_real_complex] at h2
  simp at h2

lemma roots_finite (m : ℕ) : {a : ℂ | a ^ (m+1) = 1}.Finite := by
  refine (Polynomial.nthRoots (m+1) (1:ℂ)).toFinset.finite_toSet.subset ?_
  intro x hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots (Nat.succ_pos m)).2 hx

def Z : Set ℂ := ⋃ m : ℕ, ⋃ a ∈ {a : ℂ | a ^ (m+1) = 1}, ⋃ b ∈ {a : ℂ | a ^ (m+1) = 1},
  segment ℝ a b

lemma Z_null : volume Z = 0 := by
  unfold Z
  refine measure_iUnion_null fun m => ?_
  refine (measure_biUnion_null_iff (roots_finite m).countable).2 fun a _ => ?_
  refine (measure_biUnion_null_iff (roots_finite m).countable).2 fun b _ => ?_
  exact segment_null a b

lemma inter_sub (n : ℕ) (hn : 1 ≤ n) : intersections n ⊆ Z := by
  rintro z ⟨-, s, t, ⟨a, b, ha, hb, rfl⟩, -, -, hz, -⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold Z
  simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨m, a, ha, b, hb, hz⟩

end OMA.S_mo_460463

open OMA.S_mo_460463 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460463.main) := by
  rintro ⟨d, hd, hprob, hcompl, hU⟩
  set μ := volume.withDensity d with hμ
  have hZ : μ Z = 0 := withDensity_absolutelyContinuous _ _ Z_null
  obtain ⟨U, hZU, hUo, hUlt⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) Z 1 (by rw [hZ]; exact one_pos)
  have h1 := hU U hUo
  have h2 := hU univ isOpen_univ
  have heq : (fun n : ℕ ↦ proportion n (U ∩ disk)) =ᶠ[atTop] (fun n : ℕ ↦ proportion n (univ ∩ disk)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold proportion
    congr 3
    have hs := inter_sub n hn
    have hd : intersections n ⊆ disk := fun z hz => hz.1
    rw [inter_eq_left.2 (subset_inter (hs.trans hZU) hd), inter_eq_left.2 (subset_inter (subset_univ _) hd)]
  have := tendsto_nhds_unique (h1.congr' heq) h2
  have hdisk : μ (univ ∩ disk) = 1 := by
    rw [univ_inter]
    exact (prob_compl_eq_zero_iff (μ := μ) (Metric.isClosed_closedBall.measurableSet : MeasurableSet disk)).1 hcompl
  rw [hdisk] at this
  have hlt : μ (U ∩ disk) < 1 := lt_of_le_of_lt (measure_mono inter_subset_left) hUlt
  have hne : μ (U ∩ disk) ≠ ⊤ := ne_top_of_lt hlt
  have : μ (U ∩ disk) = 1 := by
    rw [← ENNReal.ofReal_toReal hne, this]; simp
  exact absurd this hlt.ne
