import OMAStatements.S_mo_513412

-- Reduction mo-513412.R1 of Bijection between left and right simple modules for noetherian rings
-- Credit: @para1lel

namespace OMA.R_mo_513412_R1

open OMA.S_mo_513412 (SameSimple)

/-- Compare the simple-module cardinalities in the semiprimitive case. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R], IsNoetherianRing R → IsNoetherianRing Rᵐᵒᵖ →
    Ring.jacobson R = ⊥ →
    Cardinal.mk (Quot (SameSimple R)) = Cardinal.mk (Quot (SameSimple Rᵐᵒᵖ))

/-- Restriction along a surjection with kernel in the Jacobson radical preserves
and reflects simple modules and their isomorphism classes. -/
def H2 : Prop :=
  ∀ (R S : Type) [Ring R] [Ring S] (f : R →+* S),
    Function.Surjective f → RingHom.ker f ≤ Ring.jacobson R →
    Cardinal.mk (Quot (SameSimple R)) = Cardinal.mk (Quot (SameSimple S))

/-- The left and right descriptions of the Jacobson radical agree. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] (x : R),
    x ∈ Ring.jacobson R → MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_513412.main := by
  intro hSemiprimitive hSurjection hRadicalOp R _ hLeft hRight
  let J := Ring.jacobson R
  let S := R ⧸ J
  let f : R →+* S := Ideal.Quotient.mk J
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hfOp : Function.Surjective f.op := by
    intro x
    obtain ⟨y, hy⟩ := hf x.unop
    exact ⟨MulOpposite.op y, congrArg MulOpposite.op hy⟩
  have hKer : RingHom.ker f = J := Ideal.mk_ker
  have hKerOp : RingHom.ker f.op ≤ Ring.jacobson Rᵐᵒᵖ := by
    intro x hx
    have hx' : x.unop ∈ RingHom.ker f := by
      change f x.unop = 0
      exact congrArg MulOpposite.unop hx
    rw [hKer] at hx'
    exact hRadicalOp R x.unop hx'
  have hSL : IsNoetherianRing S := isNoetherianRing_of_surjective R S f hf
  have hSR : IsNoetherianRing Sᵐᵒᵖ := isNoetherianRing_of_surjective Rᵐᵒᵖ Sᵐᵒᵖ f.op hfOp
  calc
    _ = Cardinal.mk (Quot (SameSimple S)) := hSurjection R S f hf hKer.le
    _ = Cardinal.mk (Quot (SameSimple Sᵐᵒᵖ)) :=
      hSemiprimitive S hSL hSR (Ring.jacobson_quotient_jacobson R)
    _ = _ := (hSurjection Rᵐᵒᵖ Sᵐᵒᵖ f.op hfOp hKerOp).symm

end OMA.R_mo_513412_R1
