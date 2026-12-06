import OMAStatements.S_arxiv_2302_03433

open OMA.S_arxiv_2302_03433

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03433.main := by
  intro X _ _ _ A hsep htrunc F hF x hxF
  have hpoint : ∀ y ∈ F, ∃ r ∈ A, r x = 1 ∧ ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, r z = 0 := by
    intro y hy
    have hxy : x ≠ y := fun h => hxF (h ▸ hy)
    rcases hsep hxy with ⟨_, ⟨g, hgA, rfl⟩, hgx⟩
    let g0 : C(X, ℂ) := g - algebraMap ℂ C(X, ℂ) (g y)
    have hg0A : g0 ∈ A := A.sub_mem hgA (A.algebraMap_mem (g y))
    let h0 : C(X, ℂ) := star g0 * g0
    have hsg0A : star g0 ∈ A := star_mem hg0A
    have hh0A : h0 ∈ A := A.mul_mem hsg0A hg0A
    have hh0_val : ∀ z : X, h0 z = ((‖g z - g y‖ ^ 2 : ℝ) : ℂ) := fun z => by
      have hg0z : g0 z = g z - g y := by simp [g0]
      change star (g0 z) * g0 z = _
      rw [hg0z, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hh0_real : ∀ z : X, (h0 z).im = 0 := fun z => by
      rw [hh0_val z]
      exact Complex.ofReal_im _
    have hx_pos : 0 < (h0 x).re := by
      rw [hh0_val x, Complex.ofReal_re]
      have hne : g x - g y ≠ 0 := sub_ne_zero.mpr hgx
      positivity
    let c : ℝ := 2 / (h0 x).re
    let h1 : C(X, ℂ) := (c : ℂ) • h0
    have hh1A : h1 ∈ A := A.smul_mem hh0A (c : ℂ)
    have hh1_im : ∀ z : X, (h1 z).im = 0 := fun z => by
      change ((c : ℂ) * h0 z).im = 0
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hh0_real z]
      ring
    have hh1_x : (h1 x).re = 2 := by
      change ((c : ℂ) * h0 x).re = 2
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hh0_real x, zero_mul, sub_zero]
      dsimp [c]
      have hx_ne : (h0 x).re ≠ 0 := ne_of_gt hx_pos
      field_simp
    have hh1_y : (h1 y).re = 0 := by
      change ((c : ℂ) * h0 y).re = 0
      simp [hh0_val y]
    let f2 : C(X, ℂ) := algebraMap ℂ C(X, ℂ) (3 / 2 : ℂ) - h1
    have hf2A : f2 ∈ A := A.sub_mem (A.algebraMap_mem _) hh1A
    have hf2_im : ∀ z : X, (f2 z).im = 0 := fun z => by
      change ((3 / 2 : ℂ) - h1 z).im = 0
      rw [Complex.sub_im, hh1_im z]
      norm_num
    let tf2 : C(X, ℂ) := truncate f2
    have htf2A : tf2 ∈ A := htrunc f2 hf2A hf2_im
    let q : C(X, ℂ) := algebraMap ℂ C(X, ℂ) 1 - tf2
    have hqA : q ∈ A := A.sub_mem (A.algebraMap_mem 1) htf2A
    let r : C(X, ℂ) := ((2 / 3 : ℝ) : ℂ) • q
    have hrA : r ∈ A := A.smul_mem hqA _
    have hr_x : r x = 1 := by
      have hf2x : (f2 x).re = -1 / 2 := by
        change ((3 / 2 : ℂ) - h1 x).re = -1 / 2
        rw [Complex.sub_re, hh1_x]
        norm_num
      have htf2x : tf2 x = (-1 / 2 : ℂ) := by
        dsimp [tf2, truncate]
        rw [hf2x, min_eq_left (by norm_num)]
        norm_num
      change ((2 / 3 : ℝ) : ℂ) * (1 - tf2 x) = 1
      rw [htf2x]
      norm_num
    let U : Set X := {z : X | (h1 z).re < 1 / 2}
    have hU_open : IsOpen U :=
      isOpen_lt (Complex.continuous_re.comp h1.continuous) continuous_const
    have hyU : y ∈ U := by
      change (h1 y).re < 1 / 2
      rw [hh1_y]
      norm_num
    have hU_zero : ∀ z ∈ U, r z = 0 := fun z hz => by
      have hf2z : 1 ≤ (f2 z).re := by
        change 1 ≤ ((3 / 2 : ℂ) - h1 z).re
        rw [Complex.sub_re]
        have hre32 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
        rw [hre32]
        have hz' : (h1 z).re < 1 / 2 := hz
        linarith
      have htf2z : tf2 z = 1 := by
        dsimp [tf2, truncate]
        rw [min_eq_right hf2z]
        simp
      change ((2 / 3 : ℝ) : ℂ) * (1 - tf2 z) = 0
      rw [htf2z, sub_self, mul_zero]
    exact ⟨r, hrA, hr_x, U, hU_open, hyU, hU_zero⟩
  choose r hrA hrx U hU_open hyU hU_zero using fun y : F => hpoint y.1 y.2
  have hF_compact : IsCompact F := hF.isCompact
  have hcover : F ⊆ ⋃ y : F, U y := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hF_compact.elim_finite_subcover U hU_open hcover
  refine ⟨∏ y ∈ s, r y, A.prod_mem fun y _ => hrA y, ?_, ?_⟩
  · simp only [ContinuousMap.coe_prod, Finset.prod_apply]
    exact Finset.prod_eq_one fun y _ => hrx y
  · intro z hz
    have hz' := hs hz
    simp only [Set.mem_iUnion, exists_prop] at hz'
    obtain ⟨y, hys, hzy⟩ := hz'
    simp only [ContinuousMap.coe_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero hys (hU_zero y z hzy)
