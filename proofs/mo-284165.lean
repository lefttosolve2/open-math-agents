import OMAStatements.S_mo_284165
import Mathlib

/-!
Take `G = Multiplicative ℚ` acting on the chain `ℚ` by translations: the action preserves order,
has trivial stabilizers, and a chain is an ordered tree. `G` is not free: every element is a square,
so every homomorphism to `Multiplicative (ZMod 2)` is trivial; hence a basis would be empty, and
then the identity of `G` would equal the trivial homomorphism, which is absurd.
-/

open OMA.S_mo_284165 in
theorem OMA.solution : type_of% @OMA.S_mo_284165.main := by
  refine ⟨Multiplicative ℚ, ℚ, inferInstance, inferInstance,
    { smul := fun g t => g.toAdd + t
      one_smul := fun t => zero_add t
      mul_smul := fun g h t => add_assoc _ _ _ }, ⟨0⟩,
    ⟨fun _ u v _ _ => le_total u v, fun u v => ⟨min u v, min_le_left _ _, min_le_right _ _⟩⟩,
    fun g u v => (add_le_add_iff_left g.toAdd).symm, ?_, ?_⟩
  · intro g t h
    have h1 : g.toAdd + t = t := h
    have h2 : g.toAdd = 0 := by linarith
    exact toAdd_eq_zero.mp h2
  · intro hfree
    let φ : Multiplicative ℚ →* Multiplicative (ZMod 2) :=
      IsFreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ZMod 2))
    have hsq2 : ∀ h : Multiplicative (ZMod 2), h ^ 2 = 1 := fun h =>
      Multiplicative.toAdd.injective
        (by rw [toAdd_pow, two_nsmul, CharTwo.add_self_eq_zero, toAdd_one])
    have hsq : ∀ g, φ g = 1 := by
      intro g
      have hg : g = (Multiplicative.ofAdd (g.toAdd / 2)) ^ 2 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, two_nsmul, add_halves]
      rw [hg, map_pow, hsq2]
    have hgen : IsEmpty (IsFreeGroup.Generators (Multiplicative ℚ)) := by
      refine ⟨fun a => ?_⟩
      have h := IsFreeGroup.lift_of (fun _ => Multiplicative.ofAdd (1 : ZMod 2)) a
      rw [hsq] at h
      have h3 : (1 : ZMod 2) = 0 := ofAdd_eq_one.mp h.symm
      exact absurd h3 (by decide)
    have hid : MonoidHom.id (Multiplicative ℚ) = 1 :=
      IsFreeGroup.ext_hom (fun a => (hgen.false a).elim)
    have h4 := DFunLike.congr_fun hid (Multiplicative.ofAdd (1 : ℚ))
    have h5 : (1 : ℚ) = 0 := ofAdd_eq_one.mp h4
    exact one_ne_zero h5
