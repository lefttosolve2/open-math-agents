import OMAStatements.S_mo_41499
import Mathlib

namespace OMA.S_mo_41499

universe u

theorem homotopic_mul {X : Type u} [TopologicalSpace X] {f f' g g' : C(X, Circle)}
    (h1 : ContinuousMap.Homotopic f f') (h2 : ContinuousMap.Homotopic g g') :
    ContinuousMap.Homotopic (f * g) (f' * g') := by
  obtain ⟨F⟩ := h1
  obtain ⟨H⟩ := h2
  exact ⟨{ toFun := fun p => F p * H p
           continuous_toFun := F.continuous.mul H.continuous
           map_zero_left := fun x => by simp
           map_one_left := fun x => by simp }⟩

/-- Homotopy is a congruence on the pointwise group `C(X, Circle)`. -/
def circleCon (X : Type u) [TopologicalSpace X] : Con C(X, Circle) :=
  { circleHomotopySetoid X with mul' := fun h1 h2 => homotopic_mul h1 h2 }

theorem wedgeFold_comp {X : Type u} [TopologicalSpace X] (w : C(X, CircleWedge)) :
    wedgeFold.comp w = wedgeLeft.comp w * wedgeRight.comp w := by
  ext x
  have key : ∀ z : CircleWedge, wedgeFold z = wedgeLeft z * wedgeRight z := by
    intro z
    classical
    show (if z.val.1 = 1 then z.val.2 else z.val.1) = z.val.1 * z.val.2
    rcases z.property with h | h
    · simp [h]
    · by_cases h' : z.val.1 = 1 <;> simp [h, h']
  simp [key]

end OMA.S_mo_41499

open OMA.S_mo_41499 in
theorem OMA.solution : type_of% @OMA.S_mo_41499.main := by
  refine ⟨fun X t => @Con.commGroup _ _ (@circleCon X t), fun X t => ?_, fun X Y tX tY k => ?_⟩
  · refine ⟨fun f g => rfl, rfl, fun f => rfl, fun f g w h1 h2 => ?_⟩
    rw [wedgeFold_comp w]
    have e1 : classOf (wedgeLeft.comp w) = classOf f := Quotient.sound h1
    have e2 : classOf (wedgeRight.comp w) = classOf g := Quotient.sound h2
    rw [← e1, ← e2]
    rfl
  · letI iX : CommGroup (CircleClasses X) := @Con.commGroup _ _ (@circleCon X tX)
    letI iY : CommGroup (CircleClasses Y) := @Con.commGroup _ _ (@circleCon Y tY)
    refine ⟨{ toFun := Quotient.map (fun f : C(Y, Circle) => f.comp k)
                (fun f f' h => ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl k))
              map_one' := rfl
              map_mul' := ?_ }, fun f => rfl⟩
    intro a b
    induction a using Quotient.inductionOn with
    | _ f =>
      induction b using Quotient.inductionOn with
      | _ g => rfl
