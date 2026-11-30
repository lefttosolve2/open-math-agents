import OMAStatements.S_mo_410542
import Mathlib

open MeasureTheory Filter OMA.S_mo_410542
open scoped FourierTransform SchwartzMap Pointwise Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_410542.main := by
  intro n c r α C hr hα u _ _ hnorm
  have hgeom : Summable (fun k : ℕ => C * (2 : ℝ) ^ (-(k - 1 : ℝ) * α)) := by
    have hq : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
    have hq1 : (2 : ℝ) ^ (-α) < 1 := by
      have : (2 : ℝ) ^ (-α) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    have hsum : Summable (fun k : ℕ => (C * (2 : ℝ) ^ α) * ((2 : ℝ) ^ (-α)) ^ k) :=
      (summable_geometric_of_lt_one hq hq1).mul_left (C * (2 : ℝ) ^ α)
    refine hsum.congr fun k => ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  have hu : Summable u := Summable.of_norm_bounded hgeom hnorm
  let L := Lp.toTemperedDistributionCLM (E := Space n) ℂ (volume : Measure (Space n)) ⊤
  refine ⟨L (∑' k, u k), ?_⟩
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, u k) atTop (𝓝 (∑' k, u k)) :=
    hu.hasSum.tendsto_sum_nat
  have hcont : Tendsto (fun N : ℕ => L (∑ k ∈ Finset.range N, u k)) atTop (𝓝 (L (∑' k, u k))) :=
    (L.continuous.tendsto _).comp htend
  refine hcont.congr fun N => ?_
  rw [map_sum]
  rfl
