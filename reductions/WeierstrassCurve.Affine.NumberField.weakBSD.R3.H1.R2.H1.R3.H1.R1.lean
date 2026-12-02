import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H1
-- Credit: @LiJiaHua1024

/-!
# Undamped partial-sum convergence and vanishing damping discrepancy on Re(s) > 3/2

Splits pointwise convergence of the exponentially smoothed partial sums to the Euler
L-series on the half-plane of absolute convergence into two analytic inputs:
1. `H1`: convergence of the raw Dirichlet partial sums to the L-series.
2. `H2`: vanishing of the difference between the exponentially damped and raw partial sums.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H1_R1

/-- On Re(s) > 3/2, the undamped Dirichlet partial sums converge to the L-series. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (s : ℂ),
    3 / 2 < s.«re» →
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.«range» n,
        LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
      Filter.«atTop» (nhds (E.LSeries s))

/-- On Re(s) > 3/2, the exponential-smoothing discrepancy tends to zero. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (s : ℂ),
    3 / 2 < s.«re» →
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.«range» n,
        (Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) - 1) *
          LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
      Filter.«atTop» (nhds 0)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3.H1 := by
  intro hraw hdiff K _ _ _ E _ s hs
  have hsum :
      Filter.Tendsto
        (fun n : ℕ ↦
          (∑ m ∈ Finset.«range» n,
            (Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) - 1) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m) +
          (∑ m ∈ Finset.«range» n,
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m))
        Filter.«atTop» (nhds (0 + E.LSeries s)) :=
    (hdiff K E s hs).«add» (hraw K E s hs)
  rw [zero_add] at hsum
  have heq :
      (fun n : ℕ ↦
        (∑ m ∈ Finset.«range» n,
          (Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) - 1) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m) +
        (∑ m ∈ Finset.«range» n,
          LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)) =
      (fun n : ℕ ↦ ∑ m ∈ Finset.«range» n,
        Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
          LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m) := by
    funext n
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [heq] at hsum
  exact hsum

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H1_R1
