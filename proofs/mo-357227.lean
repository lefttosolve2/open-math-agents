import OMAStatements.S_mo_357227
import Mathlib

/-!
Dual numbers: every linear map is determined by its values on 1 and on the nilpotent
generator, so the double commutators are computed explicitly and the order-two identity is
checked componentwise. The map sending x to its nilpotent part (as a scalar) has order two
but not one, since otherwise -1 = 1 in a field of characteristic zero.
-/

open OMA.S_mo_357227 in
theorem OMA.solution : type_of% @OMA.S_mo_357227.main := by
  intro K _ _
  have key : ∀ D : Dual K →ₗ[K] Dual K, Order 2 D := by
    intro D
    obtain ⟨P, Q, hD⟩ : ∃ P Q : Dual K, ∀ y : Dual K, D y = y.fst • P + y.snd • Q := by
      refine ⟨D 1, D (TrivSqZeroExt.inr 1), fun y => ?_⟩
      calc D y = D (y.fst • (1 : Dual K) + y.snd • (TrivSqZeroExt.inr 1 : Dual K)) := by
            congr 1
            ext <;> simp
        _ = _ := by rw [map_add, map_smul, map_smul]
    show ∀ a b c x, OMA.S_mo_357227.comm (OMA.S_mo_357227.comm (⇑D) a) b (c * x) =
      c * OMA.S_mo_357227.comm (OMA.S_mo_357227.comm (⇑D) a) b x
    intro a b c x
    simp only [OMA.S_mo_357227.comm, hD]
    ext <;> simp <;> ring
  obtain ⟨D0, hD0⟩ : ∃ D0 : Dual K →ₗ[K] Dual K, ∀ x, D0 x = TrivSqZeroExt.inl x.snd := by
    refine ⟨{ toFun := fun x => TrivSqZeroExt.inl x.snd, map_add' := ?_, map_smul' := ?_ },
      fun _ => rfl⟩
    · intro x y
      ext <;> simp
    · intro r x
      ext <;> simp
  refine ⟨⟨TrivSqZeroExt.inr 1, ?_, ?_⟩, key, ⟨D0, key _, ?_⟩⟩
  · intro h
    have h2 := congrArg TrivSqZeroExt.snd h
    simp at h2
  · ext <;> simp
  · intro h1
    have h := h1 (TrivSqZeroExt.inr 1) (TrivSqZeroExt.inr 1) 1
    have h2 := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_357227.comm, hD0] at h2
    have h3 : (2 : K) = 0 := by linear_combination -h2
    exact two_ne_zero h3
