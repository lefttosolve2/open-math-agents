import OMAStatements.S_mo_321989
import Mathlib

open Set

namespace OMA.X_mo_321989

private theorem dy (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f) (t x : ℝ) :
    deriv (fun y => f (t,y)) x = fderiv ℝ f (t,x) (0,1) := by
  have h := (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hf (t,x)).hasFDerivAt.comp_hasDerivAt x h).deriv

private theorem dt (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f) (t x : ℝ) :
    deriv (fun s => f (s,x)) t = fderiv ℝ f (t,x) (1,0) := by
  have h := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hf (t,x)).hasFDerivAt.comp_hasDerivAt t h).deriv

end OMA.X_mo_321989

open OMA.X_mo_321989 in
theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  intro T hT h
  obtain ⟨f,hf,hend,_,hpde⟩ := h
  have hdf := hf.differentiable (by decide)
  let g (z : ℝ × ℝ) := fderiv ℝ f z (0,1)
  have hg : ContDiff ℝ 1 g := (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hdg := hg.differentiable (by decide)
  have hyd (t y : ℝ) : deriv (fun z => f (t,z)) y = g (t,y) := dy f hdf t y
  have hg0 : ∀ y ∈ Ioo (-1:ℝ) 1, g (T,y)=0 := by
    intro y hy
    rw [← hyd]
    apply HasDerivAt.deriv
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact hend z hz
  have hgT : fderiv ℝ g (T,0) (0,1) = 0 := by
    rw [← dy g hdg]
    apply HasDerivAt.deriv
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1)] with z hz
    exact hg0 z hz
  let L (t : ℝ) := 4*fderiv ℝ f (t,0) (1,0)*fderiv ℝ g (t,0) (0,1)
  have hcont : Continuous L := by
    have hcf := (hf.fderiv_right (m := 1) (by decide)).continuous
    have hcg := (hg.fderiv_right (m := 0) (by decide)).continuous
    unfold L
    fun_prop
  have hEq : EqOn L (fun _ => 1) (Ico 0 T) := by
    intro t ht
    have he := hpde t ht 0 (by norm_num)
    rw [dt f hdf] at he
    simp_rw [hyd] at he
    rw [dy g hdg] at he
    exact he
  have hTc : T ∈ closure (Ico 0 T) := by
    rw [closure_Ico hT.ne]
    exact ⟨hT.le,le_rfl⟩
  have hL := hEq.closure hcont continuous_const hTc
  change 4*fderiv ℝ f (T,0) (1,0)*fderiv ℝ g (T,0) (0,1)=1 at hL
  rw [hgT,mul_zero] at hL
  exact zero_ne_one hL
