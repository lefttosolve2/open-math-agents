import OMAStatements.S_mo_286824

open OMA.S_mo_286824 Set

private lemma slices (μ : ℝ) :
    sliceDensity μ =
      max (min 1 μ - max 0 (μ - 1)) 0 := by
  have hset : {y : ℝ | y ∈ Icc 0 1 ∧ ∃ x ∈ Icc (0 : ℝ) 1, x + y = μ} =
      Icc (max 0 (μ - 1)) (min 1 μ) := by
    ext y
    simp only [mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hl, hu⟩, x, ⟨hxl, hxu⟩, he⟩
      exact ⟨⟨hl, by linarith⟩, ⟨hu, by linarith⟩⟩
    · rintro ⟨⟨hl, h₁⟩, ⟨hu, h₂⟩⟩
      exact ⟨⟨hl, hu⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩
  rw [sliceDensity, hset, Real.volume_real_Icc]

theorem OMA.solution : type_of% @OMA.S_mo_286824.main := by
  constructor
  · intro x y
    exact ((hasDerivAt_id x).add_const y).deriv
  · have hl : EqOn sliceDensity id (Ioc (0 : ℝ) 1) := by
      intro t ht
      have hm : t - 1 ≤ 0 := sub_nonpos.mpr ht.2
      rw [slices, min_eq_right ht.2, max_eq_left hm, sub_zero, max_eq_left ht.1.le]
      rfl
    have hr : EqOn sliceDensity (fun t : ℝ => 2 - t) (Ico (1 : ℝ) 2) := by
      intro t ht
      have hm : 0 ≤ t - 1 := sub_nonneg.mpr ht.1
      rw [slices, min_eq_left ht.1, max_eq_right hm]
      have hnonneg : 0 ≤ 1 - (t - 1) := by linarith [show t < 2 from ht.2]
      rw [max_eq_left hnonneg]
      ring
    have hmeml : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
    have hmemr : (1 : ℝ) ∈ Ico 1 2 := by norm_num
    have hdl : HasDerivWithinAt sliceDensity 1 (Ioc 0 1) 1 :=
      (hasDerivAt_id 1).hasDerivWithinAt.congr hl (hl hmeml)
    have hright : HasDerivAt (fun t : ℝ => 2 - t) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 2
    have hdr : HasDerivWithinAt sliceDensity (-1) (Ico 1 2) 1 :=
      hright.hasDerivWithinAt.congr hr (hr hmemr)
    intro h
    have ul := uniqueDiffOn_Ioc 0 1 1 hmeml
    have ur := uniqueDiffOn_Ico 1 2 1 hmemr
    have el := h.hasDerivAt.hasDerivWithinAt.derivWithin ul
    have er := h.hasDerivAt.hasDerivWithinAt.derivWithin ur
    rw [hdl.derivWithin ul] at el
    rw [hdr.derivWithin ur] at er
    linarith
