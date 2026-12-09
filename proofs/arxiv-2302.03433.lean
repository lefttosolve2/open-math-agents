import OMAStatements.S_arxiv_2302_03433

open OMA.S_arxiv_2302_03433

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03433.main := by
  classical
  intro X _ _ _ A hsep htrunc F hF x hxF
  have exists_real_sep : ∀ y : X, y ≠ x →
      ∃ r ∈ A, (∀ z, (r z).im = 0) ∧ (r x).re ≠ (r y).re := by
    intro y hyx
    obtain ⟨_, ⟨g, hgA, rfl⟩, hgne⟩ := hsep hyx.symm
    have hgstar : star g ∈ A := star_mem hgA
    by_cases hre : (g x).re = (g y).re
    · refine ⟨Complex.I • (g - star g), A.smul_mem (A.sub_mem hgA hgstar) Complex.I, ?_, ?_⟩
      · intro z
        simp [Complex.mul_im]
      · intro h
        simp [Complex.mul_re] at h
        exact hgne (Complex.ext hre (by linarith))
    · refine ⟨g + star g, A.add_mem hgA hgstar, ?_, ?_⟩
      · intro z
        simp
      · intro h
        simp at h
        exact hre (by linarith)
  have exists_loc_zero : ∀ y ∈ F,
      ∃ u ∈ A, u x = 1 ∧ ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, u z = 0 := by
    intro y hyF
    have hyx : y ≠ x := fun h => hxF (h ▸ hyF)
    obtain ⟨r, hrA, hrim, hrne⟩ := exists_real_sep y hyx
    let a := (r x).re
    let b := (r y).re
    let c : ℝ := 2 / (b - a)
    let g : C(X, ℂ) := (c : ℂ) • (r - (a : ℂ) • 1)
    have hgA : g ∈ A := A.smul_mem (A.sub_mem hrA (A.smul_mem A.one_mem _)) _
    have hgim (z : X) : (g z).im = 0 := by
      simp [g, Complex.mul_im, hrim]
    have hgx : (g x).re = 0 := by
      simp [g, a, Complex.mul_re]
    have hgy : (g y).re = 2 := by
      have hc : c * ((r y).re - (r x).re) = 2 :=
        div_mul_cancel₀ (2 : ℝ) (sub_ne_zero.mpr hrne.symm)
      simpa [g, a, Complex.mul_re] using hc
    refine ⟨1 - truncate g, A.sub_mem A.one_mem (htrunc g hgA hgim), ?_,
      {z | 1 < (g z).re}, isOpen_lt continuous_const (Complex.continuous_re.comp g.continuous), ?_, ?_⟩
    · apply Complex.ext <;> simp [truncate, hgx]
    · change 1 < (g y).re
      rw [hgy]
      norm_num
    · intro z hz
      change 1 < (g z).re at hz
      apply Complex.ext <;> simp [truncate, min_eq_right (le_of_lt hz)]
  choose u huA hux U hUopen hyU hUz using fun y : F => exists_loc_zero y.1 y.2
  have hcov : F ⊆ ⋃ y : F, U y := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hF.isCompact.elim_finite_subcover U hUopen hcov
  refine ⟨∏ y ∈ s, u y, A.prod_mem (fun y _ => huA y), ?_, ?_⟩
  · simp [hux]
  · intro y hyF
    have hycov : y ∈ ⋃ i ∈ s, U i := hs hyF
    simp only [Set.mem_iUnion, exists_prop] at hycov
    obtain ⟨i, his, hyUi⟩ := hycov
    rw [ContinuousMap.prod_apply]
    exact Finset.prod_eq_zero his (hUz i y hyUi)
