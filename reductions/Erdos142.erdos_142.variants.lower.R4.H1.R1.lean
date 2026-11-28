import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R4.H1.R1 of step Erdos142.erdos_142.variants.lower.R4.H1
-- Credit: @jktcv2kz4f-cyber

/-!
# Split polylogarithmic r_k(N) bound into Kelley-Meka (k=3) and super-polylogarithmic bounds (k=4, k>=5)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1

open Erdos142 Filter Real
open scoped Topology

/-- Kelley-Meka quasipolynomial upper bound for 3-term arithmetic progressions. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r 3 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ (1 / 12 : ℝ))

/-- Super-polylogarithmic upper bound for 4-term arithmetic progressions. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r 4 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

/-- Super-polylogarithmic upper bound for k-term progressions with k >= 5. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

lemma polylog_of_super_polylog {k : ℕ}
    (h : ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by
  obtain ⟨A, c, hA, hc, hb⟩ := h
  refine ⟨1, by norm_num, ?_⟩
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < A - 1)).comp hll
  filter_upwards [hb, eventually_ge_atTop (3 : ℕ), hll.eventually_gt_atTop 1,
    hpow.eventually_ge_atTop (2 / c)] with N hN hN3 hll1 hpowN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hsplit : Real.log (Real.log (N : ℝ)) ^ A =
      Real.log (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) ^ (A - 1) := by
    conv_lhs => rw [show A = 1 + (A - 1) by ring]
    rw [Real.rpow_add hll_pos, Real.rpow_one]
  have hmul : 2 * Real.log (Real.log (N : ℝ)) ≤ c * Real.log (Real.log (N : ℝ)) ^ A := by
    rw [hsplit]
    have h2 : 2 ≤ c * Real.log (Real.log (N : ℝ)) ^ (A - 1) := by
      have := (div_le_iff₀ hc).mp hpowN; linarith
    nlinarith
  have hexp : Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤
      (Real.log (N : ℝ) ^ ((1 : ℝ) + 1))⁻¹ := by
    calc Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)
        ≤ Real.exp (-(2 * Real.log (Real.log (N : ℝ)))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (2 * Real.log (Real.log (N : ℝ))))⁻¹ := Real.exp_neg _
      _ = (Real.log (N : ℝ) ^ ((1 : ℝ) + 1))⁻¹ := by
          congr 1
          rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_def_of_pos hlogN_pos, mul_comm]
  calc (r k N : ℝ)
      ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := hN
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) ^ ((1 : ℝ) + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg N)
    _ = (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) + 1) := by rw [div_eq_mul_inv]

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R4.H1 := by
  intro h3 h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hgt3
  · obtain ⟨c, hc, hb⟩ := h3
    refine ⟨1, by norm_num, ?_⟩
    have htend : Tendsto (fun u : ℝ => u ^ (1 : ℕ) * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hdiv12 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / 12) atTop atTop :=
      hll.atTop_div_const (by norm_num : (0 : ℝ) < 12)
    have hcomp := htend.comp hdiv12
    filter_upwards [hb, eventually_ge_atTop (3 : ℕ), hll.eventually_gt_atTop 1,
      (tendsto_order.1 hcomp).2 (c / 24) (by positivity)] with N hN hN3 hll1 hsmall
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    set y : ℝ := Real.log (Real.log (N : ℝ))
    have hsmall' : y * Real.exp (-(1 / 12 : ℝ) * y) < c / 2 := by
      have h1 : (y / 12) * Real.exp (-(y / 12)) < c / 24 := by
        simpa only [Function.comp, pow_one] using hsmall
      have harg : -(y / 12) = -(1 / 12 : ℝ) * y := by ring
      rw [harg] at h1
      linarith
    have hexpy : Real.exp ((1 / 12 : ℝ) * y) = Real.log (N : ℝ) ^ (1 / 12 : ℝ) := by
      rw [Real.rpow_def_of_pos hlogN_pos, mul_comm]
    have h2y : 2 * y ≤ c * Real.log (N : ℝ) ^ (1 / 12 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hsmall'.le (Real.exp_pos ((1 / 12 : ℝ) * y)).le
      have hcancel : Real.exp (-(1 / 12 : ℝ) * y) * Real.exp ((1 / 12 : ℝ) * y) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [mul_assoc, hcancel, mul_one, hexpy] at h1
      linarith
    have hexp : Real.exp (-c * Real.log (N : ℝ) ^ (1 / 12 : ℝ)) ≤
        (Real.log (N : ℝ) ^ ((1 : ℝ) + 1))⁻¹ := by
      calc Real.exp (-c * Real.log (N : ℝ) ^ (1 / 12 : ℝ))
          ≤ Real.exp (-(2 * y)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (2 * y))⁻¹ := Real.exp_neg _
        _ = (Real.log (N : ℝ) ^ ((1 : ℝ) + 1))⁻¹ := by
            congr 1
            rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_def_of_pos hlogN_pos, mul_comm]
    calc (r 3 N : ℝ)
        ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ (1 / 12 : ℝ)) := hN
      _ ≤ (N : ℝ) * (Real.log (N : ℝ) ^ ((1 : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg N)
      _ = (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) + 1) := by rw [div_eq_mul_inv]
  · have hk4 : 4 ≤ k := by omega
    rcases eq_or_lt_of_le hk4 with rfl | hgt4
    · exact polylog_of_super_polylog h4
    · exact polylog_of_super_polylog (h5 k (by omega))

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1
