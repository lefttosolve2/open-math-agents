import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Duality

open scoped BigOperators

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

variable {m : ℕ}

/-- A function is constant away from the distinguished symbol. -/
def OneCoordinateAt (i : Fin m) (f : Fin m → ℝ) : Prop :=
  ∀ j, j ≠ i → ∀ k, k ≠ i → f j = f k

variable (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
variable [Nonempty (Fin m)]

/-- Operator norm test on inputs constant away from one fixed symbol. -/
def OneCoordinateTest (i : Fin m) (p q : ℝ) : Prop :=
  ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) → OneCoordinateAt i f →
    uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f

/-- Bilinear form of the fixed-coordinate norm test. Both factors may be
restricted to the same distinguished symbol. -/
theorem oneCoordinate_bilinear_iff (i : Fin m) (p q : ℝ) (hq : 1 < q) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      OneCoordinateAt i f → OneCoordinateAt i g →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        uniformNorm p f * uniformNorm (q / (q - 1)) g) ↔
      OneCoordinateTest hm h0 h1 i p q := by
  have hDual (f : Fin m → ℝ) (hf : OneCoordinateAt i f) :
      OneCoordinateAt i (fun y => (qscApply hm h0 h1 f y) ^ (q - 1)) := by
    intro j hj k hk
    change (qscApply hm h0 h1 f j) ^ (q - 1) = (qscApply hm h0 h1 f k) ^ (q - 1)
    rw [qscApply_eq hm h0 h1 f j, qscApply_eq hm h0 h1 f k, hf j hj k hk]
  simpa only [OneCoordinateTest, uniformNorm, qscJoint_fst, qscJoint_snd] using
    bilinear_iff hm h0 h1 p q hq (OneCoordinateAt i) (OneCoordinateAt i) hDual

/-- Self-adjoint duality preserves the fixed distinguished symbol. -/
theorem oneCoordinateTest_dual_iff (i : Fin m) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    OneCoordinateTest hm h0 h1 i p q ↔
      OneCoordinateTest hm h0 h1 i (q / (q - 1)) (p / (p - 1)) := by
  have hq := lt_of_lt_of_le hp hpq
  exact (oneCoordinate_bilinear_iff hm h0 h1 i p q hq).symm.trans
    ((restricted_test_dual_iff hm h0 h1 hp hq (OneCoordinateAt i)).trans
      (oneCoordinate_bilinear_iff hm h0 h1 i _ _ (dualExponent_gt_one hp)))

end InfoTheory.HypercontractivityRibbonDiscreteSupport
