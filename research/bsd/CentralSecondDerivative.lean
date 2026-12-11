-- SPDX-License-Identifier: Apache-2.0
import FormalConjectures.Millennium.BSD
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The remaining second derivative for a rank-four curve

A nonzero completion factor preserves the central order. For a completed
function symmetric about one, the first and third derivatives vanish. If the
central value is zero and the fourth completed derivative is nonzero, the
uncompleted second derivative is the exact test for order four.

The last theorem connects this test to the registered weak BSD proposition.
For 234446.a1 the rank, central value, functional equation and fourth derivative
are separate inputs. The scalar equality is the proposed problem
`bsd-234446-second-derivative`.
-/

namespace LeftToSolve.BSD

private theorem oddTaylorCoefficient_zero {f : ℂ → ℂ} {n : ℕ}
    (reflection : ∀ s, f (2 - s) = f s) (hn : (-1 : ℂ) ^ n = -1) :
    iteratedDeriv n f 1 = 0 := by
  have h := congrArg (fun g : ℂ → ℂ ↦ iteratedDeriv n g 1)
    (funext reflection : (fun s : ℂ ↦ f (2 - s)) = f)
  simp only [iteratedDeriv_comp_const_sub, smul_eq_mul, hn,
    show (2 - 1 : ℂ) = 1 by norm_num] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- The order-four test uses the ordinary L-function's second derivative. -/
theorem orderFour_iff_ordinarySecondDerivative_zero {L C : ℂ → ℂ}
    (analyticL : AnalyticAt ℂ L 1) (analyticC : AnalyticAt ℂ C 1) (nonzeroC : C 1 ≠ 0)
    (centralZero : L 1 = 0) (reflection : ∀ s, (C * L) (2 - s) = (C * L) s)
    (fourthNonzero : iteratedDeriv 4 (C * L) 1 ≠ 0) :
    analyticOrderAt L 1 = 4 ↔ iteratedDeriv 2 L 1 = 0 := by
  have analyticCompleted : AnalyticAt ℂ (C * L) 1 := analyticC.mul analyticL
  have sameOrder : analyticOrderAt (C * L) 1 = analyticOrderAt L 1 := by
    rw [analyticOrderAt_mul analyticC analyticL,
      analyticC.analyticOrderAt_eq_zero.mpr nonzeroC, zero_add]
  have completedZero : iteratedDeriv 0 (C * L) 1 = 0 := by simp [centralZero]
  have completedFirst : iteratedDeriv 1 (C * L) 1 = 0 :=
    oddTaylorCoefficient_zero reflection (by norm_num)
  have completedThird : iteratedDeriv 3 (C * L) 1 = 0 :=
    oddTaylorCoefficient_zero reflection (by norm_num)
  have orderTwo : (2 : ℕ∞) ≤ analyticOrderAt L 1 := by
    rw [← sameOrder]
    have h := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 2) analyticCompleted).mpr
    apply h
    intro k hk
    interval_cases k <;> assumption
  constructor
  · intro orderFour
    exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := 4) analyticL).mp
      orderFour |>.1 2 (by decide)
  · intro secondZero
    have orderThree : (3 : ℕ∞) ≤ analyticOrderAt L 1 := by
      apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 3) analyticL).mpr
      intro k hk
      by_cases hlt : k < 2
      · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 2) analyticL).mp orderTwo k hlt
      · have : k = 2 := by omega
        simpa [this] using secondZero
    have completedOrderThree : (3 : ℕ∞) ≤ analyticOrderAt (C * L) 1 := sameOrder ▸ orderThree
    have belowThree := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 3)
      analyticCompleted).mp completedOrderThree
    rw [← sameOrder]
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := 4) analyticCompleted).mpr
    refine ⟨fun k hk ↦ ?_, fourthNonzero⟩
    by_cases hlt : k < 3
    · exact belowThree k hlt
    · have : k = 3 := by omega
      simpa [this] using completedThird

/-- For an elliptic curve of algebraic rank four, the central order test is
independent of the choice of meromorphic continuation in weak BSD. -/
theorem weakBSD_four_iff_ordinarySecondDerivative_zero
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {L C : ℂ → ℂ}
    (rankFour : Module.finrank ℤ E.Point = 4) (ellipticL : HasseWeil.HasAnalyticContinuation E L)
    (analyticC : AnalyticAt ℂ C 1) (nonzeroC : C 1 ≠ 0) (centralZero : L 1 = 0)
    (reflection : ∀ s, (C * L) (2 - s) = (C * L) s)
    (fourthNonzero : iteratedDeriv 4 (C * L) 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ iteratedDeriv 2 L 1 = 0 := by
  have hLmer := ellipticL.hasMeromorphicContinuation
  have orderTest : WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ meromorphicOrderAt L 1 = 4 := by
    rw [WeierstrassCurve.Affine.NumberField.WeakBSD, rankFour]
    refine ⟨?_, fun h ↦ ⟨L, hLmer, h⟩⟩
    rintro ⟨other, continuation, order⟩
    rwa [meromorphicOrderAt_congr (hLmer.unique continuation 1)]
  rw [orderTest, (ellipticL.1 1).meromorphicOrderAt_eq]
  change (analyticOrderAt L 1).map (Nat.cast : ℕ → ℤ) = ((4 : ℤ) : WithTop ℤ) ↔ _
  have mapFour : ((4 : ℤ) : WithTop ℤ) = (4 : ℕ∞).map (Nat.cast : ℕ → ℤ) :=
    (ENat.map_natCast (Nat.cast : ℕ → ℤ) 4).symm
  rw [mapFour, ENat.map_natCast_inj]
  exact orderFour_iff_ordinarySecondDerivative_zero (ellipticL.1 1) analyticC nonzeroC
    centralZero reflection fourthNonzero

end LeftToSolve.BSD
