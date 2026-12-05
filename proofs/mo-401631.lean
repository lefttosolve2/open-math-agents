import OMAStatements.S_mo_401631
import Mathlib

/-!
# Proof for MathOverflow 401631: Volatility discontinuity for bounded Lipschitz drift

Proves `OMA.S_mo_401631.main`: for `v x = 1 / (1 + if 0 < Real.sin x then 1 else 0)`,
`Real.sin` is `1`-Lipschitz and bounded in absolute value by `1`, `v 0 = 1`,
`v x → 1 / 2` as `x → 0⁺`, and therefore `v` is discontinuous at `0`.
-/

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hLip : LipschitzWith 1 Real.sin := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hs : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
    have hc : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : |Real.sin x - Real.sin y| =
        2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)| := by
      rw [Real.sin_sub_sin]
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      |Real.sin x - Real.sin y|
        = 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)| := h2
      _ ≤ 2 * |(x - y) / 2| * 1 := by gcongr
      _ = |x - y| := by
            rw [mul_one, abs_div, abs_two]
            ring
  have hBdd : ∀ x, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
  have hv0 : v 0 = 1 := by simp [v, Real.sin_zero]
  have htend : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hmem : Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
    have hev : v =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 / 2 : ℝ) := by
      filter_upwards [hmem] with x hx
      have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      simp [v, hsin]
      norm_num
    exact tendsto_const_nhds.congr' hev.symm
  have hnc : ¬ ContinuousAt v 0 := by
    intro hcont
    have ht0 : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (1 / 2 : ℝ) = v 0 := tendsto_nhds_unique htend ht0
    linarith
  exact ⟨hLip, hBdd, hv0, htend, hnc⟩
