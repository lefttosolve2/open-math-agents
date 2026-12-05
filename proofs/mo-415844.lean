import OMAStatements.S_mo_415844
import Mathlib

/-!
The first claim is the associativity axiom of the composition, since the Yoneda map is
composition on the left. For the second claim take one object, the integers in every degree, and
multiplication as composition: with `g = f = a = 1` the signed identity would read `1 = -1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415844.main := by
  constructor
  · intro R _ O H _ _ C X Y Z W p q r g f a
    exact C.assoc g f a
  · intro h
    have h2 := eq_of_heq (@h ℤ _ Unit (fun _ _ _ => ℤ) (fun _ _ _ => inferInstance)
      (fun _ _ _ => inferInstance)
      ⟨fun _ => (1 : ℤ), LinearMap.mul ℤ ℤ, fun h g f => heq_of_eq (mul_assoc h g f),
        fun f => heq_of_eq (one_mul f), fun f => heq_of_eq (mul_one f)⟩ () () () 0
      (1 : ℤ) (1 : ℤ) (1 : ℤ))
    change (1 : ℤ) * 1 * 1 = -(1 * (1 * 1)) at h2
    norm_num at h2
