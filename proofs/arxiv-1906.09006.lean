import OMAStatements.S_arxiv_1906_09006

/-!
Disproof. Take the identity operad `I` in sets: one operation (the identity) in arity one and
no operation in any other arity. Every set is an `I`-algebra in exactly one way, and every map
is a morphism of `I`-algebras. The projection `(A, x) ↦ x 0` onto the first of two inputs
commutes with every map, so it is an element of `E(U_I)(2)`. But `I(2)` is empty, so the unit
map `I(2) → E(U_I)(2)` is not surjective, and reconstruction fails for `I`. This is the
observation in Section 4 of the source: the central operad of the category of sets (the
endomorphism operad of the identity functor, which is the forgetful functor of `I`) is the
operad Perm, not the identity operad.
-/

namespace OMA.Disproof_arxiv_1906_09006

open OMA.S_arxiv_1906_09006

theorem plift_eq {p : Prop} (a b : PLift p) : a = b := by
  cases a; cases b; rfl

/-- The identity operad in sets: one operation in arity one, none in any other arity. -/
def idOperad : Operad where
  ops n := PLift (n = 1)
  unit := ⟨rfl⟩
  comp {k} {j} c d := ⟨by
    obtain ⟨rfl⟩ := c
    simpa using (d 0).down⟩
  relabel {m n} e c := ⟨(Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans c.down⟩
  relabel_refl _ := plift_eq _ _
  relabel_trans _ _ _ := plift_eq _ _
  comp_relabel _ _ _ _ _ _ := plift_eq _ _
  unit_comp _ := plift_eq _ _
  comp_unit _ := plift_eq _ _
  assoc _ _ _ := plift_eq _ _

/-- The identity operad has no binary operation. -/
theorem idOperad_two_empty (c : idOperad.ops 2) : False :=
  absurd c.down (by decide)

/-- The projection onto the first of two inputs, natural on all `idOperad`-algebras. -/
def firstProj : EndOp idOperad 2 where
  app _ x := x 0
  naturality _ _ _ _ := rfl

end OMA.Disproof_arxiv_1906_09006

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  obtain ⟨c, _⟩ := (h OMA.Disproof_arxiv_1906_09006.idOperad 2).2
    OMA.Disproof_arxiv_1906_09006.firstProj
  exact OMA.Disproof_arxiv_1906_09006.idOperad_two_empty c
