import OMAStatements.S_mo_321989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  rintro T hT ⟨f, hf, h1, -, h3⟩
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have key1 : ∀ t x : ℝ, deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
    intro t x
    have hc : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hf1 (t, x)).hasFDerivAt.comp_hasDerivAt t hc).deriv
  have key2 : ∀ (g : ℝ × ℝ → ℝ), Differentiable ℝ g → ∀ t y : ℝ,
      deriv (fun z => g (t, z)) y = fderiv ℝ g (t, y) (0, 1) := by
    intro g hg t y
    have hc : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    exact ((hg (t, y)).hasFDerivAt.comp_hasDerivAt y hc).deriv
  set K : ℝ × ℝ → ℝ := fun p => fderiv ℝ f p (0, 1) with hKdef
  have hK : ContDiff ℝ 1 K :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hK1 : Differentiable ℝ K := hK.differentiable (by norm_num)
  have key3 : ∀ t x : ℝ, deriv (fun y => deriv (fun z => f (t, z)) y) x =
      fderiv ℝ K (t, x) (0, 1) := by
    intro t x
    have : (fun y => deriv (fun z => f (t, z)) y) = fun y => K (t, y) := by
      funext y; exact key2 f hf1 t y
    rw [this]; exact key2 K hK1 t x
  have hG : Continuous (fun p : ℝ × ℝ => fderiv ℝ f p (1, 0)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hH : Continuous (fun p : ℝ × ℝ => fderiv ℝ K p (0, 1)) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ : Continuous (fun t : ℝ => 4 * fderiv ℝ f (t, 0) (1, 0) * fderiv ℝ K (t, 0) (0, 1)) := by
    have hm : Continuous (fun t : ℝ => ((t, 0) : ℝ × ℝ)) := by fun_prop
    exact (continuous_const.mul (hG.comp hm)).mul (hH.comp hm)
  have hcl : IsClosed {t : ℝ | 4 * fderiv ℝ f (t, 0) (1, 0) * fderiv ℝ K (t, 0) (0, 1) = 1} :=
    isClosed_eq hφ continuous_const
  have hsub : Set.Ico (0 : ℝ) T ⊆
      {t : ℝ | 4 * fderiv ℝ f (t, 0) (1, 0) * fderiv ℝ K (t, 0) (0, 1) = 1} := by
    intro t ht
    have := h3 t ht 0 ⟨by norm_num, by norm_num⟩
    rw [key1, key3] at this
    exact this
  have hT1 : T ∈ {t : ℝ | 4 * fderiv ℝ f (t, 0) (1, 0) * fderiv ℝ K (t, 0) (0, 1) = 1} := by
    apply hcl.closure_subset_iff.mpr hsub
    rw [closure_Ico hT.ne]
    exact ⟨hT.le, le_rfl⟩
  have hz : fderiv ℝ K (T, 0) (0, 1) = 0 := by
    rw [← key3]
    have hin : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, deriv (fun z => f (T, z)) y = 0 := by
      intro y hy
      have he : (fun z => f (T, z)) =ᶠ[nhds y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) (fun z hz => h1 z hz)
      rw [he.deriv_eq]; simp
    have he : (fun y => deriv (fun z => f (T, z)) y) =ᶠ[nhds 0] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) hin
    rw [he.deriv_eq]; simp
  simp only [Set.mem_setOf_eq] at hT1
  rw [hz] at hT1
  norm_num at hT1
