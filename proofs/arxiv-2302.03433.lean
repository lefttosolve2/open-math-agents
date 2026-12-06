import OMAStatements.S_arxiv_2302_03433

open OMA.S_arxiv_2302_03433

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03433.main := by
  classical
  intro X _ _ _ A hsep htrunc F hF x hx
  -- Squaring the modulus of a point separator gives a real-valued member of A.
  have localSeparator (y : F) :
      ∃ g : C(X, ℂ), g ∈ A ∧ (∀ z, (g z).im = 0) ∧ g x = 0 ∧ 1 < (g y).re := by
    have hxy : x ≠ (y : X) := fun h => hx (h ▸ y.property)
    obtain ⟨f, hf, hfx, hfy⟩ :=
      hsep.strongly (fun z => if z = x then (0 : ℂ) else 2) x y
    have hfx' : f x = 0 := by simpa using hfx
    have hfy' : f y = 2 := by simpa [hxy.symm] using hfy
    have hstar : star f ∈ A := star_mem hf
    refine ⟨f * star f, A.mul_mem hf hstar, ?_, ?_, ?_⟩
    · intro z
      rw [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def, Complex.mul_conj]
      exact Complex.ofReal_im _
    · simp [hfx']
    · norm_num [ContinuousMap.mul_apply, ContinuousMap.star_apply, hfy', Complex.mul_re]
  choose g hg hreal hgx hgy using localSeparator
  let U (y : F) : Set X := {z | 1 < (g y z).re}
  have hU (y : F) : IsOpen (U y) :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (g y).continuous)
  have hcover : F ⊆ ⋃ y, U y := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hgy ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := hF.isCompact.elim_finite_subcover U hU hcover
  -- The corresponding cutoff equals one at x and vanishes on its open set.
  let cutoff (y : F) : C(X, ℂ) := 1 - truncate (g y)
  have hcut (y : F) : cutoff y ∈ A :=
    A.sub_mem A.one_mem (htrunc (g y) (hg y) (hreal y))
  refine ⟨∏ y ∈ s, cutoff y, prod_mem fun y _ => hcut y, ?_, ?_⟩
  · rw [ContinuousMap.prod_apply]
    apply Finset.prod_eq_one
    intro y _
    simp [cutoff, truncate, hgx y]
  · intro z hz
    obtain ⟨y, hy, hzU⟩ := Set.mem_iUnion₂.mp (hs hz)
    rw [ContinuousMap.prod_apply]
    apply Finset.prod_eq_zero hy
    have hle : 1 ≤ (g y z).re := le_of_lt hzU
    simp [cutoff, truncate, min_eq_right hle]
