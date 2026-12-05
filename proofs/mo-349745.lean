import OMAStatements.S_mo_349745

-- Problem: Protocategory generates category uniquely (up to isomorphic)?
-- Upstream: formal-conjectures statements/mo-349745.lean:0 (declaration OMA.S_mo_349745.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_349745

open CategoryTheory OMA.S_mo_349745

universe u

variable {V : Type u} [Quiver.{u} V]

/-- The generator map into the quotient of the path category. -/
def gen (r : HomRel (Paths V)) : V ⥤q CategoryTheory.Quotient r :=
  Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor

lemma lift_gen (r : HomRel (Paths V)) :
    Paths.lift (gen r) = CategoryTheory.Quotient.functor r :=
  (Paths.lift_unique (gen r) (CategoryTheory.Quotient.functor r) rfl).symm

lemma presents_gen (r : HomRel (Paths V)) : Presents r (gen r) := by
  refine ⟨?_, ?_⟩
  · intro x y a b h
    rw [lift_gen]
    exact CategoryTheory.Quotient.sound r h
  · intro D _ p hp
    have hp' : ∀ (x y : Paths V) (f₁ f₂ : x ⟶ y), r f₁ f₂ →
        (Paths.lift p).map f₁ = (Paths.lift p).map f₂ := fun x y a b h => hp x y a b h
    refine ⟨CategoryTheory.Quotient.lift r (Paths.lift p) hp', ?_, ?_⟩
    · change Paths.of V ⋙q
          (CategoryTheory.Quotient.functor r ⋙ CategoryTheory.Quotient.lift r (Paths.lift p) hp').toPrefunctor
          = p
      rw [CategoryTheory.Quotient.lift_spec]
      exact Paths.lift_spec p
    · intro F hF
      apply CategoryTheory.Quotient.lift_unique
      apply Paths.lift_unique
      exact hF

lemma comp_eq_id {r : HomRel (Paths V)} {C : Type u} [Category.{u} C] {i : V ⥤q C}
    (hi : Presents r i) (F : C ⥤ C) (hF : i ⋙q F.toPrefunctor = i) : F = 𝟭 C := by
  obtain ⟨w, -, hu⟩ := hi.2 C i hi.1
  exact (hu F hF).trans (hu (𝟭 C) rfl).symm

end OMA.P_mo_349745

open CategoryTheory OMA.S_mo_349745 OMA.P_mo_349745 in
theorem OMA.solution : type_of% @OMA.S_mo_349745.main := by
  intro V _ r
  refine ⟨⟨_, inferInstance, gen r, presents_gen r⟩, ?_⟩
  intro C D _ _ i j hi hj
  obtain ⟨F, hF, -⟩ := hi.2 D j hj.1
  obtain ⟨G, hG, -⟩ := hj.2 C i hi.1
  refine ⟨F, G, hF, hG, ?_, ?_⟩
  · apply comp_eq_id hi
    change (i ⋙q F.toPrefunctor) ⋙q G.toPrefunctor = i
    rw [hF, hG]
  · apply comp_eq_id hj
    change (j ⋙q G.toPrefunctor) ⋙q F.toPrefunctor = j
    rw [hG, hF]
