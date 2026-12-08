import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Cohomology of representable abelian sheaves in the fppf and canonical topologies

Source: https://mathoverflow.net/questions/171491

For a field `k`, let `Sch_k = Over (Spec k)` be the category of `k`-schemes, equipped with a
subcanonical Grothendieck topology `tau` (such as the etale or fppf topology) and with the
canonical topology `can` (the finest Grothendieck topology on `Sch_k` for which all representable
presheaves are sheaves). Question 2 asks whether for every representable sheaf of abelian groups
`F` on `Sch_k` and every degree `i >= 0`, the sheaf cohomology `H^i_tau(k, F)` agrees with
`H^i_can(k, F)`.

We formalize this for the fppf topology `tau = Scheme.fppfTopology.over (Spec k)` (a negative
answer for `fppf` also refutes agreement for arbitrary subcanonical topologies while excluding
degenerate coarse topologies). Since `Sch_k` is a `Type (u + 1)` site with `u`-small hom-sets, a
representable presheaf `F : Sch_k^op => AddCommGrpCat.{u}` is viewed as an abelian sheaf in
`AddCommGrpCat.{u + 1}` via `AddCommGrpCat.uliftFunctor`, and `Sheaf.H` denotes its derived-functor
sheaf cohomology over `Spec k`. (Not formalized here: Question 1 on canonical quotients `G/H`,
Question 3 over general Noetherian bases, and the open-ended follow-up asking for additional
hypotheses on `F`.)
-/

namespace OMA.S_mo_171491

open AlgebraicGeometry CategoryTheory

universe u

/-- A representable presheaf of `u`-small abelian groups on a subcanonical site `(C, J)` with
`C : Type (u + 1)` and `u`-small hom-sets, viewed as an abelian sheaf in `AddCommGrpCat.{u + 1}`
via universe lifting. -/
noncomputable def representableAbSheaf {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) [J.Subcanonical]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (_ : (F ⋙ forget AddCommGrpCat.{u}).IsRepresentable) :
    Sheaf J AddCommGrpCat.{u + 1} :=
  ⟨F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u},
    (Presheaf.isSheaf_iff_isSheaf_forget J (F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
      (forget AddCommGrpCat.{u + 1})).2
      ((isSheaf_iff_isSheaf_of_type J
        ((F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) ⋙ forget AddCommGrpCat.{u + 1})).2
        (fun _ S hS x hx =>
          ExistsUnique.elim
            (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
              (J := J) (F ⋙ forget AddCommGrpCat.{u}) S hS
              (fun _ f hf => ULift.down (x f hf))
              (fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ heq => congrArg ULift.down (hx g₁ g₂ hf₁ hf₂ heq)))
            (fun t ht hu =>
              ⟨ULift.up t,
                fun _ f hf => ULift.ext _ _ (ht f hf),
                fun y hy => ULift.ext _ _ (hu (ULift.down y)
                  (fun _ f hf => congrArg ULift.down (hy f hf)))⟩)))⟩

/-- Question 2 of MO 171491 (for `tau = fppf`): does `H^i_fppf(k, F)` agree with `H^i_can(k, F)`
for every field `k`, every representable abelian sheaf `F` on `Sch_k`, and every `i : ℕ`? -/
theorem main :
    ∀ (k : Type u) [Field k]
      (F : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ AddCommGrpCat.{u})
      (hF : (F ⋙ forget AddCommGrpCat.{u}).IsRepresentable)
      (i : ℕ),
      let _ := HasExt.standard (C :=
        Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) AddCommGrpCat.{u + 1})
      let _ := HasExt.standard (C :=
        Sheaf (Sheaf.canonicalTopology (Over (Spec (CommRingCat.of k)))) AddCommGrpCat.{u + 1})
      Nonempty
        (Sheaf.H.{u + 2}
            (representableAbSheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) F hF) i ≃+
          Sheaf.H.{u + 2}
            (representableAbSheaf
              (Sheaf.canonicalTopology (Over (Spec (CommRingCat.of k)))) F hF) i) := by
  sorry

end OMA.S_mo_171491
