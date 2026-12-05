import OMAStatements.S_mo_41499
import Mathlib

open OMA.S_mo_41499

universe u

noncomputable def classGroup (X : Type u) [TopologicalSpace X] : CommGroup (CircleClasses X) := by
  let s := circleHomotopySetoid X
  let Q := Quotient s
  let q : C(X, Circle) → Q := Quotient.mk s
  have hm : ∀ ⦃a b c d : C(X, Circle)⦄,
      s.r a b → s.r c d → s.r (a * c) (b * d) := by
    intro a b c d hab hcd
    obtain ⟨F⟩ := hab
    obtain ⟨H⟩ := hcd
    exact ⟨{ toContinuousMap := F.toContinuousMap * H.toContinuousMap
             map_zero_left := fun x => by
               change F (0, x) * H (0, x) = a x * c x
               rw [F.apply_zero, H.apply_zero]
             map_one_left := fun x => by
               change F (1, x) * H (1, x) = b x * d x
               rw [F.apply_one, H.apply_one] }⟩
  have hi : ∀ ⦃a b : C(X, Circle)⦄, s.r a b → s.r a⁻¹ b⁻¹ := by
    intro a b hab
    obtain ⟨F⟩ := hab
    exact ⟨{ toContinuousMap := F.toContinuousMap⁻¹
             map_zero_left := fun x => by
               change (F (0, x))⁻¹ = (a x)⁻¹
               rw [F.apply_zero]
             map_one_left := fun x => by
               change (F (1, x))⁻¹ = (b x)⁻¹
               rw [F.apply_one] }⟩
  let m : Q → Q → Q := Quotient.map₂ (· * ·) (by
    intro a b hab c d hcd
    exact hm hab hcd)
  let i : Q → Q := Quotient.map Inv.inv (fun _ _ h => hi h)
  exact
    { mul := m
      one := q 1
      inv := i
      mul_assoc := by
        intro a b c
        induction a using Quotient.inductionOn with | _ a =>
          induction b using Quotient.inductionOn with | _ b =>
            induction c using Quotient.inductionOn with | _ c =>
              exact congrArg q (mul_assoc a b c)
      one_mul := by
        intro a
        induction a using Quotient.inductionOn with | _ a =>
          exact congrArg q (one_mul a)
      mul_one := by
        intro a
        induction a using Quotient.inductionOn with | _ a =>
          exact congrArg q (mul_one a)
      inv_mul_cancel := by
        intro a
        induction a using Quotient.inductionOn with | _ a =>
          exact congrArg q (inv_mul_cancel a)
      mul_comm := by
        intro a b
        induction a using Quotient.inductionOn with | _ a =>
          induction b using Quotient.inductionOn with | _ b =>
            exact congrArg q (mul_comm a b) }

theorem OMA.solution : type_of% @OMA.S_mo_41499.main := by
  classical
  refine ⟨@classGroup, ?_, ?_⟩
  · intro X t
    letI := classGroup X
    have mulClass (f g : C(X, Circle)) : classOf (f * g) = classOf f * classOf g := rfl
    refine ⟨mulClass, rfl, fun _ => rfl, ?_⟩
    intro f g w hf hg
    have fold_eq : wedgeFold.comp w = wedgeLeft.comp w * wedgeRight.comp w := by
      apply ContinuousMap.ext
      intro x
      change (if (w x).val.1 = 1 then (w x).val.2 else (w x).val.1) =
        (w x).val.1 * (w x).val.2
      rcases (w x).property with h | h
      · simp [h]
      · by_cases h' : (w x).val.1 = 1 <;> simp [h, h']
    change classOf (wedgeFold.comp w) = classOf f * classOf g
    rw [fold_eq, mulClass, show classOf (wedgeLeft.comp w) = classOf f from Quotient.sound hf,
      show classOf (wedgeRight.comp w) = classOf g from Quotient.sound hg]
  · intro X Y tX tY k
    letI := classGroup X
    letI := classGroup Y
    let p : CircleClasses Y → CircleClasses X := Quotient.map (fun f => f.comp k)
      (fun _ _ h => ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl k))
    refine ⟨{ toFun := p, map_one' := rfl, map_mul' := ?_ }, fun _ => rfl⟩
    intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        exact congrArg classOf (by ext x; rfl : (a * b).comp k = a.comp k * b.comp k)
