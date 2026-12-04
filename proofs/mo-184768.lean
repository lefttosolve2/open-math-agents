import OMAStatements.S_mo_184768
import Mathlib

/-!
It suffices to show `Φ f = Φ (const (f 0))`. Compose `f` with the clamps
`x ↦ max (-1/(n+1)) (min x (1/(n+1)))`: the composites have the same germ as `f` at `0`, and
they converge uniformly on `ℝ` (hence in the compact-open topology) to the constant `f 0`.
By continuity of `Φ` the constant sequence `Φ f` tends to `Φ (const (f 0))`.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro Φ hΦ hgerm
  have key : ∀ f : C(ℝ, ℝ), Φ f = Φ (ContinuousMap.const ℝ (f 0)) := by
    intro f
    let c : ℕ → C(ℝ, ℝ) := fun n =>
      ⟨fun x => max (-(1 / ((n : ℝ) + 1))) (min x (1 / ((n : ℝ) + 1))),
        continuous_const.max (continuous_id.min continuous_const)⟩
    have hc : ∀ n x, |c n x| ≤ 1 / ((n : ℝ) + 1) := by
      intro n x
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      show |max (-(1 / ((n : ℝ) + 1))) (min x (1 / ((n : ℝ) + 1)))| ≤ 1 / ((n : ℝ) + 1)
      rw [abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_right _ _)
    have h1 : ∀ n, Φ (f.comp (c n)) = Φ f := by
      intro n
      apply hgerm
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hpos) hpos] with x hx
      have hcx : c n x = x := by
        show max (-(1 / ((n : ℝ) + 1))) (min x (1 / ((n : ℝ) + 1))) = x
        rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
      rw [ContinuousMap.comp_apply, hcx]
    have h2 : Tendsto (fun n => f.comp (c n)) atTop (nhds (ContinuousMap.const ℝ (f 0))) := by
      apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
      apply TendstoUniformly.tendstoLocallyUniformly
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨δ, hδ, hf⟩ := Metric.continuous_iff.mp f.continuous 0 ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      filter_upwards [eventually_ge_atTop N] with n hn x
      have hcx : dist (c n x) 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
        calc |c n x| ≤ 1 / ((n : ℝ) + 1) := hc n x
          _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
          _ < δ := hN
      show dist (f 0) (f (c n x)) < ε
      rw [dist_comm]
      exact hf _ hcx
    have h3 := (hΦ.tendsto _).comp h2
    have h4 : Tendsto (fun n => Φ (f.comp (c n))) atTop (nhds (Φ f)) :=
      tendsto_const_nhds.congr (fun n => (h1 n).symm)
    exact tendsto_nhds_unique h4 h3
  intro f g hfg
  rw [key f, key g, hfg]
