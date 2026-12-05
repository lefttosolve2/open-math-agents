import OMAStatements.S_mo_377875
open OMA.S_mo_377875
universe u v
namespace OMAAux_S_mo_377875

theorem main_aux : ∀ {A : Type v} (cls : Type u → A),
    (∀ X Y : Type u, [Finite X] → [Finite Y] → Nat.card X ≠ Nat.card Y →
      cls X ≠ cls Y) →
    ¬ ∃ Q : A → A, RespectsFiniteQuotients cls
      (ULift.{u} (Multiplicative (ZMod 2))) Q  := by
  intro A cls hcls ⟨Q, hQ⟩
  obtain ⟨G, hG⟩ : ∃ G : Type u, G = ULift.{u} (Multiplicative (ZMod 2)) := ⟨_, rfl⟩
  have h1 := @hQ (ULift.{u} (Multiplicative (ZMod 2))) _ (Monoid.toMulAction _)
  have h2 := @hQ (ULift.{u} (Multiplicative (ZMod 2))) _
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  refine hcls _ _ ?_ (h1.symm.trans h2)
  have e1 : Nat.card (MulAction.orbitRel.Quotient (ULift.{u} (Multiplicative (ZMod 2)))
      (ULift.{u} (Multiplicative (ZMod 2)))) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk'' 1⟩⟩
    induction a using Quotient.inductionOn' with
    | h x =>
      induction b using Quotient.inductionOn' with
      | h y =>
        refine Quotient.sound' ?_
        rw [MulAction.orbitRel_apply]
        exact ⟨x * y⁻¹, by show x * y⁻¹ * y = x; rw [inv_mul_cancel_right]⟩
  intro h
  rw [e1] at h
  have e2 : Nat.card (@MulAction.orbitRel.Quotient (ULift.{u} (Multiplicative (ZMod 2)))
      (ULift.{u} (Multiplicative (ZMod 2))) _
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }) = 1 := h.symm
  rw [Nat.card_eq_one_iff_unique] at e2
  obtain ⟨hs, _⟩ := e2
  have := hs.elim (Quotient.mk'' (ULift.up (Multiplicative.ofAdd 0))) (Quotient.mk'' (ULift.up (Multiplicative.ofAdd 1)))
  have h3 := Quotient.exact' this
  obtain ⟨g, hg⟩ := h3
  have h4 : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : ULift.{u} (Multiplicative (ZMod 2)))
      = ULift.up (Multiplicative.ofAdd 0) := hg
  exact absurd (congrArg (fun z => Multiplicative.toAdd z.down) h4) (by decide)
end OMAAux_S_mo_377875

theorem OMA.solution : type_of% @OMA.S_mo_377875.main := by exact @OMAAux_S_mo_377875.main_aux
