import OMAStatements.S_mo_321989
import Mathlib

/-!
# Proof of nonexistence of a `C²` solution to `4 f_t f_xx = 1` (`mo-321989`)

If `f : ℝ × ℝ → ℝ` is `C²` and satisfies `f(T, x) = 0` on `(-1, 1)` for `T > 0`,
then `f_xx(T, 0) = 0`. By continuity of `f_t(t, 0)` and `f_xx(t, 0)` at `t = T`,
we have `4 f_t(t, 0) f_xx(t, 0) → 0` as `t → T⁻`, contradicting the PDE value `1`
along the sequence `tₙ = T (1 - 1 / (n + 2)) ∈ [0, T)`.
-/

namespace OMA.P_mo_321989

private lemma solve_main :
    ∀ T : ℝ, 0 < T → ¬ ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, f (T, x) = 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, f (t, 1) = T - t ∧ f (t, -1) = T - t) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        4 * deriv (fun s => f (s, x)) t * deriv (fun y => deriv (fun z => f (t, z)) y) x = 1 := by
  intro T hT ⟨f, hf, hfT, _, hpde⟩
  let g₁ : ℝ → ℝ := fun t => deriv (fun s => f (s, (0 : ℝ))) t
  let g₂ : ℝ → ℝ := fun t => deriv (fun y => deriv (fun z => f (t, z)) y) 0
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hF₁ : ContDiff ℝ 1 (fun s : ℝ => f (s, (0 : ℝ))) :=
    hf1.comp (contDiff_id.prodMk contDiff_const)
  have hg₁_cont : Continuous g₁ := by
    have heq : g₁ = fun t => fderiv ℝ (fun s : ℝ => f (s, (0 : ℝ))) t 1 := by
      ext t
      have hd : HasDerivAt (fun s : ℝ => f (s, (0 : ℝ)))
          (fderiv ℝ (fun s : ℝ => f (s, (0 : ℝ))) t 1) t :=
        (hF₁.differentiable (by norm_num) t).hasFDerivAt.hasDerivAt
      exact hd.deriv
    rw [heq]
    exact (hF₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  let H : ℝ × ℝ → ℝ := fun p => fderiv ℝ f p ((0 : ℝ), (1 : ℝ))
  have hH_contDiff : ContDiff ℝ 1 H := by
    have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    exact hdf.clm_apply contDiff_const
  have hderiv_z : ∀ t y : ℝ, deriv (fun z => f (t, z)) y = H (t, y) := by
    intro t y
    have hψ : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    have hd : HasDerivAt (fun z : ℝ => f (t, z)) (fderiv ℝ f (t, y) ((0 : ℝ), (1 : ℝ))) y :=
      (hf_diff (t, y)).hasFDerivAt.comp_hasDerivAt y hψ
    exact hd.deriv
  have hg₂_cont : Continuous g₂ := by
    have heq : g₂ = fun t => fderiv ℝ H (t, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
      ext t
      have hψ : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ))
      have hd : HasDerivAt (fun y : ℝ => H (t, y))
          (fderiv ℝ H (t, (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) 0 :=
        (hH_contDiff.differentiable (by norm_num) (t, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hψ
      have hfun : (fun y => deriv (fun z => f (t, z)) y) = fun y => H (t, y) := by
        ext y
        exact hderiv_z t y
      dsimp [g₂]
      rw [hfun, hd.deriv]
    rw [heq]
    have hcont_fderivH : Continuous (fderiv ℝ H) := hH_contDiff.continuous_fderiv (by norm_num)
    have hcomp : Continuous (fun t : ℝ => fderiv ℝ H (t, (0 : ℝ))) :=
      hcont_fderivH.comp (continuous_id.prodMk continuous_const)
    exact hcomp.clm_apply continuous_const
  have hg₂_T : g₂ T = 0 := by
    have hinner : (fun y => deriv (fun z => f (T, z)) y) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) :=
        isOpen_Ioo.mem_nhds (by constructor <;> norm_num)
      filter_upwards [hmem] with y hy
      have hloc : (fun z => f (T, z)) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hfT z hz
      rw [hloc.deriv_eq, deriv_const]
    dsimp [g₂]
    rw [hinner.deriv_eq, deriv_const]
  let u : ℕ → ℝ := fun n => T * (1 - 1 / ((n : ℝ) + 2))
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ico (0 : ℝ) T := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hn]
      linarith
    constructor
    · exact mul_nonneg hT.le (sub_nonneg.mpr hfrac1)
    · have hfrac0 : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn
      have : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith
      calc
        T * (1 - 1 / ((n : ℝ) + 2)) < T * 1 := mul_lt_mul_of_pos_left this hT
        _ = T := mul_one T
  have hconst : ∀ n : ℕ, 4 * g₁ (u n) * g₂ (u n) = 1 := fun n =>
    hpde (u n) (hu_mem n) 0 (by constructor <;> norm_num)
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds T) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    have hsub : Filter.Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simpa [u] using Filter.Tendsto.const_mul T hsub
  have hprod_cont : Continuous (fun t => 4 * g₁ t * g₂ t) :=
    (continuous_const.mul hg₁_cont).mul hg₂_cont
  have hlim0 : Filter.Tendsto (fun n => 4 * g₁ (u n) * g₂ (u n)) Filter.atTop
      (nhds (4 * g₁ T * g₂ T)) :=
    (hprod_cont.tendsto T).comp hu_tend
  rw [hg₂_T, mul_zero] at hlim0
  have hlim1 : Filter.Tendsto (fun n => 4 * g₁ (u n) * g₂ (u n)) Filter.atTop (nhds 1) := by
    simp_rw [hconst]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end OMA.P_mo_321989

theorem OMA.solution : type_of% @OMA.S_mo_321989.main :=
  OMA.P_mo_321989.solve_main
