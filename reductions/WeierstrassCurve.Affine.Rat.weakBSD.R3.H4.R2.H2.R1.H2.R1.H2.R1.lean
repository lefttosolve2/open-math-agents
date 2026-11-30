import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the odd-sign high-rank central order bound (`4 ≤ rank`, `deriv F 1 = 0`) into two inputs:

1. `H1`: vanishing of the third central derivative `iteratedDeriv 3 F 1 = 0`.
2. `H2`: the central rank bound for `6 ≤ rank` once `(5 : ℕ∞) ≤ analyticOrderAt F 1`.

Combining odd central reflection with `deriv F 1 = 0` and `iteratedDeriv 3 F 1 = 0` forces
`(5 : ℕ∞) ≤ analyticOrderAt F 1` by local differentiation of the functional equation, closing
ranks 4 and 5 automatically and leaving only `6 ≤ rank`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1_H2_R1

open Filter
open scoped Topology

/-- Vanishing of the third central derivative for rank at least four under odd reflection. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N : ℕ),
  HasseWeil.HasAnalyticContinuation E F → 0 < N → 4 ≤ Module.finrank ℤ E.Point → deriv F 1 = 0 →
  let B (z : ℂ) := Complex.exp (Complex.«log» (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
  (fun z ↦ B (2-z)) =ᶠ[𝓝 1] (fun z ↦ -B z) →
  iteratedDeriv 3 F 1 = 0

/-- Central rank bound for rank at least six once analytic order is at least five. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N : ℕ),
  HasseWeil.HasAnalyticContinuation E F → 0 < N → 6 ≤ Module.finrank ℤ E.Point →
  (5 : ℕ∞) ≤ analyticOrderAt F 1 →
  let B (z : ℂ) := Complex.exp (Complex.«log» (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
  (fun z ↦ B (2-z)) =ᶠ[𝓝 1] (fun z ↦ -B z) →
  (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt F 1

lemma five_le_order_of_antisymmetric (F u : ℂ → ℂ) (hF : AnalyticAt ℂ F 1)
    (hu : AnalyticAt ℂ u 1) (hu0 : u 1 ≠ 0)
    (hd1 : deriv F 1 = 0) (hd3 : iteratedDeriv 3 F 1 = 0)
    (hneg : (fun z ↦ (u * F) (2 - z)) =ᶠ[𝓝 1] (fun z ↦ -(u * F) z)) :
    (5 : ℕ∞) ≤ analyticOrderAt F 1 := by
  by_contra! h
  have hfin : analyticOrderAt F 1 ≠ ⊤ := fun he ↦ by simp [he] at h
  let n := analyticOrderNatAt F 1
  have hn : analyticOrderAt F 1 = n := (Nat.cast_analyticOrderNatAt hfin).symm
  rw [hn] at h
  have hlt : n < 5 := ENat.«natCast_lt_natCast».mp (show (n : ℕ∞) < ((5 : ℕ) : ℕ∞) from h)
  have hB : analyticOrderAt (u * F) 1 = n := by
    rw [analyticOrderAt_mul hu hF, hu.analyticOrderAt_eq_zero.mpr hu0, zero_add, hn]
  have hc : ∀ j : ℕ, (-1 : ℂ) ^ j * iteratedDeriv j (u * F) 1 =
      -iteratedDeriv j (u * F) 1 := by
    intro j
    have hneg' : (fun z ↦ (u * F) (2 - z)) =ᶠ[𝓝 (1 : ℂ)] (fun z ↦ (-1 : ℂ) * (u * F) z) := by
      simpa only [neg_one_mul] using hneg
    have hh := hneg'.iteratedDeriv_eq j
    rw [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at hh
    simpa only [smul_eq_mul, neg_one_mul, show (2 : ℂ) - 1 = 1 by norm_num] using hh
  have hnz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hu.mul hF)).mp hB).2
  have hnzF := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp hn).2
  interval_cases n
  · apply hnz
    have hh := hc 0
    norm_num only [pow_zero, one_mul] at hh
    linear_combination hh / 2
  · exact hnzF (by simpa only [iteratedDeriv_one] using hd1)
  · apply hnz
    have hh := hc 2
    norm_num [neg_pow] at hh
    linear_combination hh / 2
  · exact hnzF hd3
  · apply hnz
    have hh := hc 4
    norm_num [neg_pow] at hh
    linear_combination hh / 2

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1 (gammaUnit)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 E _ F N hF hN hr hd1 hneg
  obtain ⟨hu, hu0⟩ := gammaUnit N
  have h5 : (5 : ℕ∞) ≤ analyticOrderAt F 1 :=
    five_le_order_of_antisymmetric F _ (hF.1 1) hu hu0 hd1 (h1 E F N hF hN hr hd1 hneg) hneg
  by_cases hr6 : 6 ≤ Module.finrank ℤ E.Point
  · exact h2 E F N hF hN hr6 h5 hneg
  · exact le_trans
      (show (Module.finrank ℤ E.Point : ℕ∞) ≤ ((5 : ℕ) : ℕ∞) from
        ENat.«natCast_le_natCast».mpr (by omega)) h5

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1_H2_R1
