-- Upstream: statements/mo-150945.lean (declaration OMA.S_mo_150945.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_150945
import Mathlib

namespace OMA.S_mo_150945

/-- Szpilrajn: every partial order extends to a linear order. -/
theorem oep : OrderExtensionPrinciple := by
  intro α r hr
  haveI : IsPartialOrder α r :=
    { refl := hr.1.1, trans := hr.1.2, antisymm := hr.2 }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  refine ⟨s, ⟨⟨⟨fun x => hs.refl x, fun x y z => hs.trans x y z⟩,
    fun x y => hs.antisymm x y⟩, fun x y => hs.total x y⟩, fun x y h => hrs x y h⟩

/-- Every preorder extends strictly to a total preorder: linearly extend the
antisymmetrization and pull back. -/
theorem pep : PreorderExtensionPrinciple := by
  intro α r hr
  letI : Preorder α := { le := r, le_refl := hr.1, le_trans := hr.2 }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder
    (fun a b : Antisymmetrization α (· ≤ ·) => a ≤ b)
  let S : α → α → Prop := fun x y =>
    s (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y)
  refine ⟨S, ⟨⟨fun x => hs.refl _, fun x y z => hs.trans _ _ _⟩,
    fun x y => hs.total _ _⟩, fun x y h => hrs _ _ h, ?_⟩
  rintro x y ⟨hxy, hyx⟩
  refine ⟨hrs _ _ hxy, fun h => hyx ?_⟩
  have hlt : toAntisymmetrization (· ≤ ·) x < toAntisymmetrization (· ≤ ·) y :=
    (toAntisymmetrization_lt_toAntisymmetrization_iff).2 ⟨hxy, hyx⟩
  have he := hs.antisymm _ _ (hrs _ _ hlt.le) h
  exact absurd he hlt.ne

theorem pepo : PreorderExtensionOnPartialOrders := fun α r hr => pep α r hr.1

end OMA.S_mo_150945

open OMA.S_mo_150945 in
theorem OMA.solution : type_of% @OMA.S_mo_150945.main :=
  ⟨fun _ => pep, fun _ _ => oep, ⟨fun _ => pepo, fun _ => pep⟩,
    fun α r _ _ hr _ _ _ _ _ _ => oep α r hr⟩
