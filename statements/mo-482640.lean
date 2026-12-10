import Mathlib.Analysis.Normed.Group.AddCircle

namespace OMA.S_mo_482640

/-- A continuous degree-`2` piecewise linear lift `F : Real -> Real` normalized by `F 0 in [0, 1)`,
with constant slope strictly greater than `1` on `[0, 1/2]` and constant slope in `(0, 1)` on
`[1/2, 1]`. -/
def IsDegreeTwoPLLift (F : ℝ → ℝ) : Prop :=
  Continuous F ∧
    F 0 ∈ Set.Ico (0 : ℝ) 1 ∧
    (∀ x : ℝ, F (x + 1) = F x + 2) ∧
    ∃ a b : ℝ,
      1 < a ∧ 0 < b ∧ b < 1 ∧
        (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), F x = F 0 + a * x) ∧
        ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, F x = F (1 / 2) + b * (x - 1 / 2)

/-- `F : Real -> Real` is a lift of `f : AddCircle 1 -> AddCircle 1` under the quotient map. -/
def IsCircleLift (F : ℝ → ℝ) (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) : Prop :=
  ∀ x : ℝ, f (x : AddCircle (1 : ℝ)) = (F x : AddCircle (1 : ℝ))

/-- `p` is a periodic point of `f` of minimal (prime) period `n >= 1`. -/
def IsMinimalPeriod (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Prop :=
  1 ≤ n ∧ f^[n] p = p ∧ ∀ m : ℕ, 1 ≤ m → m < n → f^[m] p ≠ p

/-- `p` is a topologically attracting periodic point of `f` of minimal period `n`. -/
def IsAttractingPeriodicPoint (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Prop :=
  IsMinimalPeriod f p n ∧
    ∃ U : Set (AddCircle (1 : ℝ)),
      IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, Filter.Tendsto (fun m : ℕ => f^[m * n] q) Filter.atTop (nhds p)

/-- `f` has a unique attracting periodic cycle, represented by `p` of minimal period `n`. -/
def HasUniqueAttractingCycle (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Prop :=
  IsAttractingPeriodicPoint f p n ∧
    ∀ (q : AddCircle (1 : ℝ)) (m : ℕ),
      IsAttractingPeriodicPoint f q m → ∃ j : ℕ, j < n ∧ q = f^[j] p

/-- `p` reaches the break point `1/2` in `AddCircle 1` under some nonnegative iterate of `f`. -/
def IsPreperiodicToHalf (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) : Prop :=
  ∃ m : ℕ, f^[m] p = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

/-- Two circle maps `f, g : AddCircle 1 -> AddCircle 1` are topologically conjugate. -/
def AreTopologicallyConjugate (f g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) : Prop :=
  ∃ h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
    ∀ p : AddCircle (1 : ℝ), h (f p) = g (h p)

/-- Any two continuous orientation-preserving degree-`2` piecewise linear circle maps with slope
greater than `1` on `[0, 1/2]` and slope in `(0, 1)` on `[1/2, 1]` whose unique attracting cycles
(not preperiodic to `1/2`) have the same minimal period `n >= 1` and the same lift displacement
`1 <= k <= 2^n - 1` are topologically conjugate. -/
theorem main :
    ∀ (f g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
      (F G : ℝ → ℝ) (xf xg : ℝ) (n k : ℕ),
      Continuous f → Continuous g →
      IsDegreeTwoPLLift F → IsDegreeTwoPLLift G →
      IsCircleLift F f → IsCircleLift G g →
      1 ≤ n → 1 ≤ k → k ≤ 2 ^ n - 1 →
      HasUniqueAttractingCycle f (xf : AddCircle (1 : ℝ)) n →
      HasUniqueAttractingCycle g (xg : AddCircle (1 : ℝ)) n →
      ¬ IsPreperiodicToHalf f (xf : AddCircle (1 : ℝ)) →
      ¬ IsPreperiodicToHalf g (xg : AddCircle (1 : ℝ)) →
      F^[n] xf = xf + (k : ℝ) →
      G^[n] xg = xg + (k : ℝ) →
      AreTopologicallyConjugate f g := by
  sorry

end OMA.S_mo_482640
