import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Channel
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Gibbs

open scoped BigOperators

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

open InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport

variable {m : ℕ} [Nonempty (Fin m)]
variable (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)

/-- The exact catalogue KL definition is equivalent to the full nonnegative norm test. -/
theorem ribbon_iff_norm (p q : ℝ) (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint hm h0 h1) p q ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) →
        uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f := by
  rw [← fullTest_iff hm h0 h1 p q (hp.trans_le hpq)]
  exact ⟨ribbon_implies_full_test _ p q, full_test_implies_ribbon _ p q hp hpq⟩

/-- The frozen statement and the restricted-to-full operator assertion have the same truth value. -/
theorem statement_iff_operator :
    Statement ↔
      ∀ (m : ℕ) (hm : 3 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (p q : ℝ),
        1 < p → p ≤ q →
        haveI : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm⟩⟩
        let h2 : 2 ≤ m := Nat.le_trans (by decide : 2 ≤ 3) hm
        (∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) → IsTwoValued f →
          uniformNorm q (qscApply h2 h0 h1 f) ≤ uniformNorm p f) →
        ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) →
          uniformNorm q (qscApply h2 h0 h1 f) ≤ uniformNorm p f := by
  constructor
  · intro h m hm α h0 h1 p q hp hpq
    let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let h2 : 2 ≤ m := by omega
    intro _ hRestricted
    exact (ribbon_iff_norm h2 h0 h1 p q hp hpq).mp <|
      h m hm α h0 h1 p q hp hpq <|
        (twoValuedTest_iff h2 h0 h1 p q (hp.trans_le hpq)).mpr hRestricted
  · intro h m hm α h0 h1 p q hp hpq
    let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let h2 : 2 ≤ m := by omega
    intro _ _ hRestricted
    exact (ribbon_iff_norm h2 h0 h1 p q hp hpq).mpr <|
      h m hm α h0 h1 p q hp hpq <|
        (twoValuedTest_iff h2 h0 h1 p q (hp.trans_le hpq)).mp hRestricted

end InfoTheory.HypercontractivityRibbonDiscreteSupport
