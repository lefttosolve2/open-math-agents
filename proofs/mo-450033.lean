import OMAStatements.S_mo_450033
import Mathlib

open scoped Manifold ContDiff

noncomputable def YshF : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Real.smoothTransition q.1)
noncomputable def YshG : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 - Real.smoothTransition q.1)

theorem YshF_cd : ContDiff ℝ ∞ YshF :=
  contDiff_fst.prodMk (contDiff_snd.add (Real.smoothTransition.contDiff.comp contDiff_fst))
theorem YshG_cd : ContDiff ℝ ∞ YshG :=
  contDiff_fst.prodMk (contDiff_snd.sub (Real.smoothTransition.contDiff.comp contDiff_fst))

noncomputable def YshD : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toFun := YshF
  invFun := YshG
  left_inv q := by simp [YshF, YshG]
  right_inv q := by simp [YshF, YshG]
  contMDiff_toFun := contMDiff_iff_contDiff.2 YshF_cd
  contMDiff_invFun := contMDiff_iff_contDiff.2 YshG_cd

theorem Ysh_jet (n : ℕ) : iteratedFDeriv ℝ n YshF 0 = iteratedFDeriv ℝ n id 0 := by
  have hc1 : Continuous (iteratedFDeriv ℝ n YshF) :=
    YshF_cd.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hc2 : Continuous (iteratedFDeriv ℝ n (id : ℝ × ℝ → ℝ × ℝ)) :=
    contDiff_id.continuous_iteratedFDeriv (n := ∞) (by exact_mod_cast le_top)
  have hcl : IsClosed {q : ℝ × ℝ | iteratedFDeriv ℝ n YshF q = iteratedFDeriv ℝ n id q} :=
    isClosed_eq hc1 hc2
  have ht : Filter.Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    have : Filter.Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (nhds 0) (nhds ((0:ℝ), (0:ℝ))) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  apply hcl.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (htn : t < 0)
  show iteratedFDeriv ℝ n YshF (t, 0) = iteratedFDeriv ℝ n id (t, 0)
  have hev : YshF =ᶠ[nhds ((t, 0) : ℝ × ℝ)] id := by
    have hop : IsOpen {q : ℝ × ℝ | q.1 < 0} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hop.mem_nhds (show ((t, 0) : ℝ × ℝ).1 < 0 from htn)] with q (hq : q.1 < 0)
    simp [YshF, Real.smoothTransition.zero_of_nonpos hq.le]
  exact (hev.iteratedFDeriv ℝ n).eq_of_nhds

theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  intro h
  have := h (ℝ × ℝ) (ℝ × ℝ) 0 YshD (show YshF 0 = 0 by simp [YshF, Real.smoothTransition.zero_of_nonpos (le_refl (0:ℝ))])
    (by
      intro n
      simp only [writtenInExtChartAt_model_space, extChartAt_self_apply, modelWithCornersSelf_coe, id]
      exact Ysh_jet n) (1, 0)
  have h2 : YshF (1, 0) = (1, 0) := this
  simp [YshF, Real.smoothTransition.one] at h2
