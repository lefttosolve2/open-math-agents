import OMAStatements.S_mo_449731

/-! A counterexample to strict preservation of chosen Cartesian lifts.
The same fibration has two choices with different source objects. Its
identity functor preserves every Cartesian arrow. -/

open CategoryTheory OMA.S_mo_449731

namespace CleavageExample

abbrev base := Cat.of (Codiscrete Unit)

abbrev total : BasedCategory.{0, 0} base :=
  BasedCategory.ofFunctor (Codiscrete.functor (fun _ : Codiscrete Bool => ()))

def choose (s : Codiscrete Bool) : Cleavage total := by
  intro a b f
  let e : s ≅ a := Codiscrete.iso s a
  refine ⟨s, e.hom, ?_⟩
  have hb : total.p.obj s = b := by
    obtain ⟨u⟩ := b
    cases u
    rfl
  have : total.p.IsHomLift f e.hom :=
    IsHomLift.of_fac total.p f e.hom hb rfl (@Subsingleton.elim Unit inferInstance _ _)
  exact Functor.IsStronglyCartesian.of_iso total.p f e

lemma fibered : total.p.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun a b f =>
    ⟨_, _, (choose ⟨false⟩ a b f).isCartesian⟩

end CleavageExample

open CleavageExample

theorem OMA.solution : type_of% @OMA.S_mo_449731.main := by
  refine ⟨base, total, total, choose ⟨false⟩, choose ⟨true⟩,
    BasedFunctor.id total, fibered, fibered, fun _ _ _ _ _ _ h => h, ?_⟩
  refine ⟨Codiscrete.mk false, Codiscrete.mk (), 𝟙 _, ?_⟩
  intro he
  have h : false = true := congrArg (fun a : Arrow (Codiscrete Bool) => a.left.as) he
  cases h
