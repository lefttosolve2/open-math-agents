import OMAStatements.S_arxiv_2605_06962

open OMA.S_arxiv_2605_06962 Filter MeasureTheory Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_06962.main) := by
  intro h
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let : MeasureSpace (AddCircle (1 : ℝ)) := AddCircle.measureSpace (1 : ℝ)
  have hprob : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by rw [AddCircle.measure_univ]; simp⟩
  have hmp : MeasurePreserving doubling (volume : Measure (AddCircle (1 : ℝ))) volume :=
    MeasureTheory.Measure.measurePreserving_zsmul volume (by norm_num : (2 : ℤ) ≠ 0)
  have hmax : Maximizes (observable 1 (fun _ => 0) (fun _ => 0))
      (volume : Measure (AddCircle (1 : ℝ))) := by
    intro ν _
    have hobs : observable 1 (fun _ => 0) (fun _ => 0) = 0 := by
      ext x
      simp [observable]
    simp [hobs]
  obtain ⟨F, ⟨η, jumps, _, hdoub, _, hcont, rfl⟩, hsupp⟩ :=
    h 1 zero_lt_one odd_one (fun _ => 0) (fun _ => 0) volume ⟨hprob, hmp⟩ hmax
  have hinf : Infinite (AddCircle (1 : ℝ)) := by
    refine Infinite.of_injective (fun k : ℕ => ((1 / (k + 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))) ?_
    intro i j hij
    have hsub : (((1 / (i + 2 : ℝ) - 1 / (j + 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hij
    rw [AddCircle.coe_eq_zero_iff] at hsub
    obtain ⟨n, hn⟩ := hsub
    simp only [zsmul_eq_mul, mul_one] at hn
    have hi0 : (0 : ℝ) < 1 / (i + 2 : ℝ) := by positivity
    have hj0 : (0 : ℝ) < 1 / (j + 2 : ℝ) := by positivity
    have hi1 : 1 / (i + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hj1 : 1 / (j + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hn0 : n = 0 := by
      have hlt1 : (n : ℝ) < 1 := by linarith
      have hgt1 : (-1 : ℝ) < (n : ℝ) := by linarith
      have hlt1' : n < 1 := by exact_mod_cast hlt1
      have hgt1' : -1 < n := by exact_mod_cast hgt1
      omega
    rw [hn0, Int.cast_zero] at hn
    have heq : (1 : ℝ) / (i + 2 : ℝ) = 1 / (j + 2 : ℝ) := by linarith
    have heq' : (i : ℝ) + 2 = (j : ℝ) + 2 := by
      have := congrArg (fun x : ℝ => x⁻¹) heq
      simpa using this
    exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ))
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset jumps
  have hc : ContinuousAt η x₀ := hcont x₀ hx₀
  let half : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  let y₁ : AddCircle (1 : ℝ) := η x₀ + half
  have hy₁_mem : y₁ ∈ closure (range η) := by
    apply hsupp
    rw [Measure.support_eq_univ]
    trivial
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hy₁_mem
  have hη_doub : ∀ k, η (doubling (u k)) = u k := by
    intro k
    obtain ⟨t, ht⟩ := hu_mem k
    rw [← ht, hdoub t]
  have hdoub_half : doubling half = 0 := by
    change (2 : ℤ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← QuotientAddGroup.mk_zsmul]
    have h1 : (2 : ℤ) • (1 / 2 : ℝ) = (1 : ℝ) := by norm_num
    rw [h1]
    exact AddCircle.coe_period (1 : ℝ)
  have hdoub_y₁ : doubling y₁ = x₀ := by
    change (2 : ℤ) • (η x₀ + half) = x₀
    rw [smul_add]
    change doubling (η x₀) + doubling half = x₀
    rw [hdoub x₀, hdoub_half, add_zero]
  have hdoub_cont : Continuous doubling := continuous_zsmul 2
  have hdu_tend : Tendsto (fun k => doubling (u k)) atTop (𝓝 x₀) := by
    rw [← hdoub_y₁]
    exact (hdoub_cont.tendsto y₁).comp hu_tend
  have hu_tend' : Tendsto u atTop (𝓝 (η x₀)) := by
    have h1 := hc.tendsto.comp hdu_tend
    simpa only [Function.comp_def, hη_doub] using h1
  have heq : y₁ = η x₀ := tendsto_nhds_unique hu_tend hu_tend'
  have hhalf_zero : half = 0 := by
    have : η x₀ + half = η x₀ + 0 := by simpa [y₁] using heq
    exact add_left_cancel this
  rw [AddCircle.coe_eq_zero_iff] at hhalf_zero
  obtain ⟨n, hn⟩ := hhalf_zero
  simp only [zsmul_eq_mul, mul_one] at hn
  have hle : (n : ℝ) ≤ 0 ∨ 1 ≤ (n : ℝ) := by
    rcases le_or_gt n 0 with h0 | h1
    · exact Or.inl (by exact_mod_cast h0)
    · exact Or.inr (by exact_mod_cast Int.add_one_le_iff.mpr h1)
  rcases hle with h0 | h1 <;> linarith
