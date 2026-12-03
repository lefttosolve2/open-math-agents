import OMAStatements.S_mo_111229

namespace OMA.P_mo_111229

open OMA.S_mo_111229
open Filter MeasureTheory
open scoped Topology

theorem solution : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ),
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ n, |f n x| ≤ C := by
  intro Ω _ μ f g h
  refine h.mono fun x hx => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx 1 zero_lt_one
  refine ⟨(∑ k ∈ Finset.range N, |f k x|) + |g x| + 1, fun n => ?_⟩
  by_cases hn : n < N
  · have h1 : |f n x| ≤ ∑ k ∈ Finset.range N, |f k x| :=
      Finset.single_le_sum (f := fun k => |f k x|) (fun k _ => abs_nonneg _) (Finset.mem_range.mpr hn)
    have h2 : 0 ≤ |g x| := abs_nonneg _
    linarith
  · have h1 := hN n (Nat.le_of_not_lt hn)
    rw [Real.dist_eq] at h1
    have h2 : |f n x| ≤ |g x| + 1 := by
      have := abs_sub_abs_le_abs_sub (f n x) (g x)
      linarith
    have h3 : 0 ≤ ∑ k ∈ Finset.range N, |f k x| :=
      Finset.sum_nonneg fun k _ => abs_nonneg _
    linarith

end OMA.P_mo_111229

theorem OMA.solution : type_of% @OMA.S_mo_111229.main := OMA.P_mo_111229.solution
