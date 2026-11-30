import OMAStatements.S_mo_479292
import Mathlib

/-!
Disproof of MathOverflow 479292 as stated: directional porosity of the support does not force
any uniform decay of Fourier coefficients.

For any `α ∈ (0, 1]` the closed set `E = {0}` is directionally `α`-porous. For `0 < ε < 1/2`,
take `δ = min ε ((1 - ε^α) / 4)`. The arc `[δ, 1 - δ]` misses `0`, has length
`1 - 2δ ≥ ε^α`, and lies within `δ ≤ ε` of `0`. The Dirac mass `μ = δ₀` is a finite measure
with `μ Eᶜ = 0`. But `|μ̂(n)| = |e_{-n}(0)| = 1` for every `n`, so `|μ̂(n)| ≤ C φ(n)` fails
eventually whenever `φ → 0`.
-/

open OMA.S_mo_479292
open MeasureTheory Filter Topology

namespace OMA.P479292

lemma porous (α : ℝ) (hα : 0 < α) : DirPorous α {(0 : UnitAddCircle)} := by
  refine ⟨1 / 2, by norm_num, fun θ hθ ε hε0 hε1 => ?_⟩
  rw [Set.mem_singleton_iff] at hθ
  subst hθ
  have hεα : ε ^ α < 1 := Real.rpow_lt_one hε0.le (by linarith) hα
  have hεα0 : 0 ≤ ε ^ α := Real.rpow_nonneg hε0.le α
  set δ := min ε ((1 - ε ^ α) / 4) with hδ
  have hδpos : 0 < δ := lt_min hε0 (by linarith)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδq : δ ≤ (1 - ε ^ α) / 4 := min_le_right _ _
  refine ⟨δ, 1 - δ, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [Set.disjoint_singleton_right]
    rintro ⟨t, ⟨ht1, ht2⟩, ht⟩
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp ht
    rw [zsmul_eq_mul, mul_one] at hn
    have h0 : (0 : ℝ) < n := by rw [hn]; linarith
    have h1 : (n : ℝ) < 1 := by rw [hn]; linarith
    have h0' : (0 : ℤ) < n := by exact_mod_cast h0
    have h1' : n < (1 : ℤ) := by exact_mod_cast h1
    omega
  · have hmem : ((δ : ℝ) : UnitAddCircle) ∈ arc δ (1 - δ) := ⟨δ, ⟨le_rfl, by linarith⟩, rfl⟩
    refine le_trans (Metric.infDist_le_dist_of_mem hmem) ?_
    rw [dist_zero_left]
    have hn : ‖((δ : ℝ) : UnitAddCircle)‖ = |δ| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
        (by rw [abs_of_pos hδpos, abs_one]; linarith)
    rw [hn, abs_of_pos hδpos]
    exact hδε

end OMA.P479292

open OMA.P479292 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα0, -, φ, -, hφ, H⟩
  obtain ⟨C, hC⟩ := H (Measure.dirac 0) inferInstance {0} isClosed_singleton (porous α hα0)
    (by simp)
  have h1 : ∀ n : ℕ, ‖∫ θ, fourier (-(n : ℤ)) θ ∂(Measure.dirac (0 : UnitAddCircle))‖ = 1 := by
    intro n
    rw [integral_dirac, fourier_eval_zero]
    simp
  have h2 : ∀ᶠ n : ℕ in atTop, C * φ n < 1 := by
    have : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by simpa using hφ.const_mul C
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨n, hn1, hn2⟩ := (hC.and h2).exists
  rw [h1 n] at hn1
  linarith
