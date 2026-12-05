import OMAStatements.S_mo_321989
import Mathlib

open Topology

lemma OMA.deriv_snd321989 (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g) (t y : ℝ) :
    deriv (fun z => g (t, z)) y = fderiv ℝ g (t, y) (0, 1) := by
  have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  have h2 : HasFDerivAt g (fderiv ℝ g (t, y)) ((fun z : ℝ => (t, z)) y) :=
    (hg (t, y)).hasFDerivAt
  exact (h2.comp_hasDerivAt y h1).deriv

lemma OMA.deriv_fst321989 (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g) (t x : ℝ) :
    deriv (fun s => g (s, x)) t = fderiv ℝ g (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h2 : HasFDerivAt g (fderiv ℝ g (t, x)) ((fun s : ℝ => (s, x)) t) :=
    (hg (t, x)).hasFDerivAt
  exact (h2.comp_hasDerivAt t h1).deriv

theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  rintro T hT ⟨f, hf, hT0, -, hpde⟩
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hh : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) :=
    (hf.fderiv_right (m := 1) one_add_one_eq_two.le).clm_apply contDiff_const
  have hhd : Differentiable ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) := hh.differentiable_one
  have hpair : Continuous fun t : ℝ => (t, (0 : ℝ)) := continuous_id.prodMk continuous_const
  have hA : Continuous (fun t : ℝ => fderiv ℝ f (t, 0) (1, 0)) :=
    ((hf.continuous_fderiv (by simp)).comp hpair).clm_apply continuous_const
  have hB : Continuous (fun t : ℝ =>
      fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, 0) (0, 1)) :=
    ((hh.continuous_fderiv one_ne_zero).comp hpair).clm_apply continuous_const
  have hF : ∀ t ∈ Set.Ico (0 : ℝ) T, 4 * fderiv ℝ f (t, 0) (1, 0) *
      fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, 0) (0, 1) = 1 := by
    intro t ht
    have h0 := hpde t ht 0 (by norm_num)
    have h1 : deriv (fun s => f (s, 0)) t = fderiv ℝ f (t, 0) (1, 0) :=
      OMA.deriv_fst321989 f hfd t 0
    have h2 : (fun y => deriv (fun z => f (t, z)) y)
        = fun y => (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, y) :=
      funext fun y => OMA.deriv_snd321989 f hfd t y
    have h3 : deriv (fun y => deriv (fun z => f (t, z)) y) 0
        = fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, 0) (0, 1) :=
      (congrArg (fun F : ℝ → ℝ => deriv F 0) h2).trans (OMA.deriv_snd321989 _ hhd t 0)
    rw [h1, h3] at h0
    exact h0
  have hclosed : IsClosed {t : ℝ | 4 * fderiv ℝ f (t, 0) (1, 0) *
      fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, 0) (0, 1) = 1} :=
    isClosed_eq ((continuous_const.mul hA).mul hB) continuous_const
  have hTmem : T ∈ closure (Set.Ico (0 : ℝ) T) := by
    rw [closure_Ico hT.ne]
    exact ⟨hT.le, le_rfl⟩
  have hFT := hclosed.closure_subset_iff.mpr hF hTmem
  have hev : (fun y : ℝ => (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (T, y))
      =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with y hy
    have h4 : (fun z => f (T, z)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using hT0 z hz
    exact (OMA.deriv_snd321989 f hfd T y).symm.trans (h4.deriv_eq.trans (deriv_const _ _))
  have hBT : fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (T, 0) (0, 1) = 0 :=
    (OMA.deriv_snd321989 _ hhd T 0).symm.trans (hev.deriv_eq.trans (deriv_const _ _))
  simp only [Set.mem_setOf_eq] at hFT
  rw [hBT] at hFT
  simp at hFT
