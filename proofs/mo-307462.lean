import OMAStatements.S_mo_307462

/-!
# Proof of MathOverflow 307462

Take `C = Discrete Bool ⥤ Type`, which has all small limits and colimits, and
let `F` and `G` be evaluation at `⟨false⟩` and `⟨true⟩`, respectively. Both
evaluation functors preserve all small limits and colimits. Representing objects
at each coordinate by `PUnit` and putting `Empty` at the other shows that any
endomorphism of `F` or `G` is the identity, so `End F ≃* End G` (both are
trivial monoids), whereas evaluating a putative isomorphism `F ≅ G` on the
object `(false ↦ PUnit, true ↦ Empty)` yields a map `PUnit → Empty`.
-/

namespace OMA.S_mo_307462_proof

open CategoryTheory CategoryTheory.Limits

private abbrev C : Type 1 := Discrete Bool ⥤ Type

private abbrev F : C ⥤ Type := (evaluation (Discrete Bool) Type).obj ⟨false⟩
private abbrev G : C ⥤ Type := (evaluation (Discrete Bool) Type).obj ⟨true⟩

private def testObj (b0 : Bool) : C where
  obj x := if x.as = b0 then PUnit else Empty
  map {x y} f := by
    have h : x = y := Discrete.ext (Discrete.eq_of_hom f)
    subst h
    exact 𝟙 _
  map_id _ := by simp
  map_comp {x y z} f g := by
    have h1 : x = y := Discrete.ext (Discrete.eq_of_hom f)
    have h2 : y = z := Discrete.ext (Discrete.eq_of_hom g)
    subst h1; subst h2
    simp

private def testElem (b0 : Bool) : (testObj b0).obj ⟨b0⟩ :=
  cast (by simp [testObj]) PUnit.unit

private def testHom {b0 : Bool} (X : C) (x : X.obj ⟨b0⟩) : testObj b0 ⟶ X where
  app b := TypeCat.ofHom fun t =>
    if h : b.as = b0 then (congrArg (fun u => X.obj ⟨u⟩) h.symm) ▸ x
    else False.elim (by dsimp [testObj] at t; simp only [if_neg h] at t; exact t.elim)
  naturality {x y} f := by
    have h : x = y := Discrete.ext (Discrete.eq_of_hom f)
    subst h
    have hf : f = 𝟙 x := Subsingleton.elim _ _
    subst hf
    simp

private lemma testHom_app {b0 : Bool} (X : C) (x : X.obj ⟨b0⟩)
    (t : (testObj b0).obj ⟨b0⟩) : (testHom X x).app ⟨b0⟩ t = x := by
  simp [testHom]

private lemma end_eq_one_of_eval (b0 : Bool)
    (η : End ((evaluation (Discrete Bool) Type).obj ⟨b0⟩)) : η = 1 := by
  refine NatTrans.ext (funext fun X => ?_)
  ext x
  let u : testObj b0 ⟶ X := testHom X x
  have hnat := congrArg (fun f => f (testElem b0)) (η.naturality u).symm
  dsimp [evaluation] at hnat
  rw [testHom_app, testHom_app] at hnat
  exact hnat.symm

private def endEquiv : End F ≃* End G where
  toFun _ := 1
  invFun _ := 1
  left_inv η := (end_eq_one_of_eval false η).symm
  right_inv ξ := (end_eq_one_of_eval true ξ).symm
  map_mul' _ _ := (mul_one 1).symm

private lemma not_iso : IsEmpty (F ≅ G) := by
  refine ⟨fun α => ?_⟩
  have e : G.obj (testObj false) := α.hom.app (testObj false) (testElem false)
  dsimp [G, testObj] at e
  exact e.elim

end OMA.S_mo_307462_proof

open OMA.S_mo_307462_proof in
theorem OMA.solution : type_of% @OMA.S_mo_307462.main :=
  ⟨C, inferInstance, F, G,
    inferInstance, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨endEquiv⟩, not_iso⟩
