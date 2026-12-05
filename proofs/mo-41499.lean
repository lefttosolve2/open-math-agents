import OMAStatements.S_mo_41499
import Mathlib

/-!
The circle is an abelian topological group, so pointwise product and inverse of maps to the circle
pass to homotopy classes (composition with the multiplication and inversion maps preserves
homotopy). The group axioms come from those of C(X, Circle). On the wedge the fold map equals the
product of the two projections, and precomposition with k is a monoid hom on classes.
-/

open OMA.S_mo_41499 in
theorem OMA.solution : type_of% @OMA.S_mo_41499.main := by
  let G : ∀ (X : Type _) (t : TopologicalSpace X), CommGroup (@CircleClasses X t) := fun X t =>
    { mul := Quotient.map₂ (· * ·) (by
        intro _ _ h1 _ _ h2
        exact ContinuousMap.Homotopic.comp
          (ContinuousMap.Homotopic.refl
            (⟨fun p : Circle × Circle => p.1 * p.2, continuous_mul⟩ : C(Circle × Circle, Circle)))
          (h1.prodMk h2))
      one := Quotient.mk (circleHomotopySetoid X) 1
      inv := Quotient.map (·⁻¹) (by
        intro _ _ h
        exact ContinuousMap.Homotopic.comp
          (ContinuousMap.Homotopic.refl
            (⟨fun z : Circle => z⁻¹, continuous_inv⟩ : C(Circle, Circle))) h)
      mul_assoc := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact congrArg (Quotient.mk (circleHomotopySetoid X)) (mul_assoc a b c)
      one_mul := by
        rintro ⟨a⟩
        exact congrArg (Quotient.mk (circleHomotopySetoid X)) (one_mul a)
      mul_one := by
        rintro ⟨a⟩
        exact congrArg (Quotient.mk (circleHomotopySetoid X)) (mul_one a)
      inv_mul_cancel := by
        rintro ⟨a⟩
        exact congrArg (Quotient.mk (circleHomotopySetoid X)) (inv_mul_cancel a)
      mul_comm := by
        rintro ⟨a⟩ ⟨b⟩
        exact congrArg (Quotient.mk (circleHomotopySetoid X)) (mul_comm a b) }
  refine ⟨G, ?_, ?_⟩
  · intro X t
    refine ⟨fun _ _ => rfl, rfl, fun _ => rfl, ?_⟩
    intro f g w hf hg
    have e : wedgeFold.comp w = wedgeLeft.comp w * wedgeRight.comp w := by
      refine ContinuousMap.ext fun x => ?_
      show wedgeFold (w x) = wedgeLeft (w x) * wedgeRight (w x)
      generalize w x = z
      rcases z with ⟨⟨a, b⟩, h | h⟩
      · change a = 1 at h
        subst h
        simp [wedgeFold, wedgeLeft, wedgeRight]
      · change b = 1 at h
        subst h
        by_cases h : a = 1
        · simp [wedgeFold, wedgeLeft, wedgeRight, h]
        · simp [wedgeFold, wedgeLeft, wedgeRight, h]
    rw [e]
    exact Quotient.sound (s := circleHomotopySetoid X)
      (ContinuousMap.Homotopic.comp
        (ContinuousMap.Homotopic.refl
          (⟨fun p : Circle × Circle => p.1 * p.2, continuous_mul⟩ : C(Circle × Circle, Circle)))
        (hf.prodMk hg))
  · intro X Y tX tY k
    let _ := G X tX
    let _ := G Y tY
    exact ⟨{ toFun := Quotient.map (fun f => f.comp k) (by
                intro _ _ h
                exact ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl k))
             map_one' := rfl
             map_mul' := by
               rintro ⟨a⟩ ⟨b⟩
               rfl }, fun _ => rfl⟩
