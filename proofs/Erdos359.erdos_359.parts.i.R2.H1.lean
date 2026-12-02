import OMAReductions.R_Erdos359_erdos_359_parts_i_R2
import Mathlib

-- Credit: @MBimrose

/-!
# Erdős 359 (i), step R2.H1: the asymptotic forces `A k / k → ∞`

Suppose `A k ~ k log k / log log k`. Then

`A k / k = (A k / (k log k / log log k)) * (log k / log log k)`,

the first factor tends to `1` (an equivalence of sequences has ratio tending to one, hence is
eventually at least `1/2`), and the second factor tends to `+∞`. The latter is the reciprocal of
`log log k / log k`, which tends to `0` because `log = o(id)`; a sequence that tends to `0`
through positive values has a reciprocal tending to `+∞`. So `A k / k`, being eventually at
least `(1/2) * log k / log log k`, tends to `+∞`.
-/

open Filter Asymptotics

namespace MB359i

/-- `log u / u → 0`, from `log = o(id)`. -/
lemma tendsto_log_div_self : Tendsto (fun u : ℝ => Real.log u / u) atTop (nhds 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-- `u / log u → +∞`, as the reciprocal of `log u / u → 0⁺`. -/
lemma tendsto_self_div_log : Tendsto (fun u : ℝ => u / Real.log u) atTop atTop := by
  have hpos : ∀ᶠ u : ℝ in atTop, 0 < Real.log u / u := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have h1 : 0 < Real.log u := Real.log_pos hu
    have h2 : (0 : ℝ) < u := by linarith
    positivity
  have hinv : Tendsto (fun u : ℝ => (Real.log u / u)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_log_div_self, hpos⟩)
  refine Tendsto.congr' ?_ hinv
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u _
  exact inv_div (Real.log u) u

/-- `log k / log log k → +∞` along the natural numbers. -/
lemma tendsto_log_div_log_log : Tendsto (fun k : ℕ => Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))
    atTop atTop :=
  tendsto_self_div_log.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- For `k ≥ 3` the sequence `k log k / log log k` is positive. -/
lemma aux_pos (k : ℕ) (hk : 3 ≤ k) :
    0 < (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp : Real.exp 1 < (k : ℝ) := Real.exp_one_lt_three.trans_le hk3
  have hl1 : (1 : ℝ) < Real.log (k : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hlpos : (0 : ℝ) < Real.log (k : ℝ) := by linarith
  have hll : (0 : ℝ) < Real.log (Real.log (k : ℝ)) := Real.log_pos hl1
  positivity

/-- For `k > 0` the quotient `(k log k / log log k) / k` equals `log k / log log k`. -/
lemma div_self_mul (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) / (k : ℝ)
      = Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc (k : ℝ) * Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ)))⁻¹ * (k : ℝ)⁻¹
      = ((k : ℝ) * (k : ℝ)⁻¹) * (Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ)))⁻¹) := by
        ring
    _ = Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ)))⁻¹ := by
        rw [mul_inv_cancel₀ hkne, one_mul]

/-- `(x / y) * (y / z) = x / z` for `y ≠ 0`. -/
lemma div_mul_div_cancel (x y z : ℝ) (hy : y ≠ 0) : x / y * (y / z) = x / z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc x * y⁻¹ * (y * z⁻¹) = x * (y⁻¹ * y) * z⁻¹ := by ring
    _ = x * z⁻¹ := by rw [inv_mul_cancel₀ hy, mul_one]

theorem solution : OMA.R_Erdos359_erdos_359_parts_i_R2.H1 := by
  intro h A hA
  have hBpos : ∀ᶠ k : ℕ in atTop,
      0 < (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    exact aux_pos k hk
  have hBne : ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) ≠ 0 :=
    hBpos.mono fun k hk => hk.ne'
  have hratio : Tendsto
      (fun k : ℕ => (A k : ℝ) / ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))
      atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one hBne).1 (h A hA)
  have hhalf : ∀ᶠ k : ℕ in atTop,
      (1 / 2 : ℝ) ≤ (A k : ℝ) / ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) :=
    hratio.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hg : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))
      atTop atTop :=
    tendsto_log_div_log_log.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hg
  filter_upwards [hhalf, hBpos, eventually_ge_atTop 3] with k hh hbp hk
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : (0 : ℕ) < k := by omega
    exact_mod_cast this
  have hquot : 0 ≤ ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) / (k : ℝ) :=
    div_nonneg hbp.le hkpos.le
  calc (1 / 2 : ℝ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))
      = (1 / 2 : ℝ) * (((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) / (k : ℝ)) := by
        rw [div_self_mul k hk1]
    _ ≤ ((A k : ℝ) / ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))
          * (((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hh hquot
    _ = (A k : ℝ) / (k : ℝ) :=
        div_mul_div_cancel (A k)
          ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) (k : ℝ) hbp.ne'

end MB359i

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_i_R2.H1 := MB359i.solution
