import OMAStatements.S_mo_377875
import Mathlib

open OMA.S_mo_377875

theorem OMA.solution : type_of% @OMA.S_mo_377875.main := by
  intro A cls hd ⟨Q, hQ⟩
  let G := ULift (Multiplicative (ZMod 2))
  let ar : MulAction G G := Monoid.toMulAction G
  let at' : MulAction G G :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let R := @MulAction.orbitRel.Quotient G G _ ar
  let T := @MulAction.orbitRel.Quotient G G _ at'
  have hr : Q (cls G) = cls R := @hQ G _ ar
  have ht : Q (cls G) = cls T := @hQ G _ at'
  have htr : ∀ x y : G, @MulAction.orbitRel G G _ at' x y → x = y := by
    rintro x y ⟨g, hg⟩
    exact hg.symm
  let et : T ≃ G :=
    Equiv.ofBijective (Quotient.lift id (fun _ _ h => htr _ _ h)) (by
      constructor
      · intro a b
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        intro h
        exact congrArg Quotient.mk'' h
      · intro x
        exact ⟨Quotient.mk'' x, rfl⟩)
  haveI : Subsingleton R := by
    constructor
    intro a b
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    apply Quotient.sound
    refine ⟨a * b⁻¹, ?_⟩
    change (a * b⁻¹) * b = a
    rw [mul_assoc, inv_mul_cancel, mul_one]
  letI : Unique R := ⟨⟨Quotient.mk'' 1⟩, fun _ => Subsingleton.elim _ _⟩
  have hz : Nat.card R = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  have hn : Nat.card T = 2 := by
    rw [Nat.card_congr et]
    simp [G]
  haveI : Finite T := Finite.of_equiv G et.symm
  exact hd R T (by rw [hz, hn]; decide) (hr.symm.trans ht)
