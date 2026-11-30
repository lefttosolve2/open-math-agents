import Mathlib

/-!
# Lower semicontinuous and convex envelope

Source: https://mathoverflow.net/questions/325850
Credit: @marcusbuffett

For a real-valued function on all of Euclidean space, every finite convex
minorant is continuous. The extended-real supremum over convex minorants
therefore equals the supremum over lower semicontinuous convex minorants.
If a finite convex minorant exists, the supremum is itself a finite and
continuous greatest convex minorant.
-/

namespace OMA.S_mo_325850

def convexMinorants {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → ℝ) :
    Set (E → ℝ) := {h | ConvexOn ℝ Set.univ h ∧ h ≤ f}

theorem main :
    ∀ (n : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ),
      let A := convexMinorants (g s)
      (∀ x, (⨆ h : A, (h.val x : EReal)) =
        ⨆ h : {h : A // LowerSemicontinuous h.val}, (h.val.val x : EReal)) ∧
      (A.Nonempty →
        ∃ h, IsGreatest A h ∧ Continuous h ∧
          ∀ x, (h x : EReal) = ⨆ a : A, (a.val x : EReal)) := by
  sorry

end OMA.S_mo_325850
