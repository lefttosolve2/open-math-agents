import Mathlib

/-!
# Abelian category containing both vector spaces and profinite vector spaces

Source: https://mathoverflow.net/questions/486689

Let `k` be a field. Let `A` be the category of finite-dimensional `k`-vector spaces, `B` the
category of all `k`-vector spaces (`ModuleCat.{0} k`), and `C` the category of profinite
`k`-vector spaces, which is equivalent to the dual `(ModuleCat.{0} k)ᵒᵖ` of `B`.

Question: Does there exist an abelian category `D` that simultaneously contains both `B` and `C`
as full subcategories and is self-dual?

We formalize the affirmative answer together with exactness of both full embeddings, compatibility
of the self-duality `dualD : Dᵒᵖ ≌ D` swapping `B` and `C`, exact intersection `B ∩ C = A`
(an object of `B` is isomorphic in `D` to an object of `C` if and only if it is
finite-dimensional), and agreement of `dualD` on `A` with `Hom_k(-, k)`.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_486689

theorem main :
    ∀ (k : Type) [Field k],
      ∃ (D : Type 1) (_ : Category.{0, 1} D) (_ : Abelian D)
        (dualD : Dᵒᵖ ≌ D)
        (iB : ModuleCat.{0} k ⥤ D)
        (iC : (ModuleCat.{0} k)ᵒᵖ ⥤ D),
        iB.Full ∧ iB.Faithful ∧ PreservesFiniteLimits iB ∧ PreservesFiniteColimits iB ∧
        iC.Full ∧ iC.Faithful ∧ PreservesFiniteLimits iC ∧ PreservesFiniteColimits iC ∧
        Nonempty (iB.op ⋙ dualD.functor ≅ iC) ∧
        Nonempty (iC ⋙ dualD.inverse ≅ iB.op) ∧
        (∀ V : ModuleCat.{0} k,
          FiniteDimensional k V ↔
            ∃ W : (ModuleCat.{0} k)ᵒᵖ, Nonempty (iB.obj V ≅ iC.obj W)) ∧
        (∀ (V : ModuleCat.{0} k) [FiniteDimensional k V],
          Nonempty (dualD.functor.obj (Opposite.op (iB.obj V)) ≅
            iB.obj (ModuleCat.of k (Module.Dual k V)))) := by
  sorry

end OMA.S_mo_486689
