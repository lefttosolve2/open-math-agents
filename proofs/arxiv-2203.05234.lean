import OMAStatements.S_arxiv_2203_05234
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha hb hbL hL hS
  have hsum : ∀ (f : ℕ → ℝ) (N : ℕ),
      ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
    intro f N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  simp only [hsum] at hS ⊢
  have hb0 : Tendsto (fun k => b (k + 1) - L) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr hbL
    simpa using this.sub_const L
  have hfg : (fun k => a (k + 1) * (b (k + 1) - L)) =o[atTop] (fun k => a (k + 1)) := by
    have h1 := (Asymptotics.isBigO_refl (fun k => a (k + 1)) atTop).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).mpr hb0)
    simpa using h1
  have hlo := hfg.sum_range (fun k => ha (k + 1) (by omega)) hS
  have hlim := hlo.tendsto_div_nhds_zero
  have hpos : ∀ᶠ N in atTop, 0 < ∑ k ∈ Finset.range N, a (k + 1) := hS.eventually_gt_atTop 0
  have hlim2 : Tendsto (fun N => (∑ k ∈ Finset.range N, a (k + 1) * (b (k + 1) - L)) /
      (∑ k ∈ Finset.range N, a (k + 1)) / L + 1) atTop (𝓝 1) := by
    simpa using (hlim.div_const L).add_const 1
  refine hlim2.congr' ?_
  filter_upwards [hpos] with N hN
  have e1 : ∑ k ∈ Finset.range N, a (k + 1) * b (k + 1) =
      (∑ k ∈ Finset.range N, a (k + 1) * (b (k + 1) - L)) +
        L * ∑ k ∈ Finset.range N, a (k + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have e2 : ∑ k ∈ Finset.range N, a (k + 1) * L = L * ∑ k ∈ Finset.range N, a (k + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [e1, e2]
  have hL' : L ≠ 0 := hL.ne'
  have hN' : (∑ k ∈ Finset.range N, a (k + 1)) ≠ 0 := hN.ne'
  field_simp
