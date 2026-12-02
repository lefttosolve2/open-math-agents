import OMAStatements.S_mo_471474

-- Problem: ultrapowers of transitive classes are set-like (MathOverflow 471474)
-- Upstream: formal-conjectures statements/mo-471474.lean (declaration OMA.S_mo_471474.main)
-- Fix a representative f of x. A predecessor y with representative g is sent to the function
-- i ↦ (g i if g i ∈ f i, else nothing) in Π i, Option (f i); g agrees U-almost everywhere with
-- its image, so the map is injective, and the target is small (each ZFSet is small).

namespace OMA.P471474

universe u

open Filter

theorem pred_small (M : Set ZFSet.{u}) (I : Type u) (U : Ultrafilter I)
    (x : (U : Filter I).Germ M) :
    Small.{u} {y : (U : Filter I).Germ M |
      Filter.Germ.LiftRel (fun a b : M => (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) y x} := by
  classical
  set f : I → M := Quotient.out x with hf
  have hx : ((f : I → M) : (U : Filter I).Germ M) = x := Quotient.out_eq x
  let φ : {y : (U : Filter I).Germ M |
      Filter.Germ.LiftRel (fun a b : M => (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) y x} →
      ((i : I) → Option ((f i : ZFSet.{u}))) := fun y i =>
    if h : ((Quotient.out y.1 : I → M) i : ZFSet.{u}) ∈ (f i : ZFSet.{u}) then
      some ⟨_, h⟩ else none
  haveI : ∀ i, Small.{u} (Option ((f i : ZFSet.{u}))) := fun i =>
    small_map (Equiv.optionCongr (equivShrink.{u} ((f i : ZFSet.{u}))))
  refine small_of_injective (f := φ) ?_
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ hφ
  set g : I → M := Quotient.out y with hg
  set g' : I → M := Quotient.out y' with hg'
  have ey : ((g : I → M) : (U : Filter I).Germ M) = y := Quotient.out_eq y
  have ey' : ((g' : I → M) : (U : Filter I).Germ M) = y' := Quotient.out_eq y'
  have h1 : ∀ᶠ i in (U : Filter I), (g i : ZFSet.{u}) ∈ (f i : ZFSet.{u}) := by
    have := hy
    simp only [Set.mem_setOf_eq] at this
    rw [← ey, ← hx, Filter.Germ.liftRel_coe] at this
    exact this
  have h2 : ∀ᶠ i in (U : Filter I), (g' i : ZFSet.{u}) ∈ (f i : ZFSet.{u}) := by
    have := hy'
    simp only [Set.mem_setOf_eq] at this
    rw [← ey', ← hx, Filter.Germ.liftRel_coe] at this
    exact this
  have heq : g =ᶠ[(U : Filter I)] g' := by
    filter_upwards [h1, h2] with i hi hi'
    have := congrFun hφ i
    simp only [φ] at this
    rw [dif_pos hi, dif_pos hi'] at this
    have := congrArg (fun o => Option.map Subtype.val o) this
    simp only [Option.map_some] at this
    exact Subtype.ext (Option.some_injective _ this)
  apply Subtype.ext
  show y = y'
  rw [← ey, ← ey']
  exact Filter.Germ.coe_eq.2 heq

end OMA.P471474

open OMA.P471474 in
theorem OMA.solution : type_of% @OMA.S_mo_471474.main := by
  intro M _ I U x
  exact pred_small M I U x
