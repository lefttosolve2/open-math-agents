import OMAStatements.S_mo_455717

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_455717

namespace OMA.P_mo_455717

universe u

variable {R : Type u} [CommRing R]

private abbrev Complex (R : Type u) [CommRing R] := ChainComplex (ModuleCat.{u} R) ℤ

private def zeroDifferential (R : Type u) [CommRing R] : GradedModules R ⥤ Complex R where
  obj A := { X := fun i => A.obj (Discrete.mk i), d := fun _ _ => 0 }
  map f := { f := fun i => f.app (Discrete.mk i) }
  map_id A := by ext i; rfl
  map_comp f g := by ext i; rfl

private instance : PreservesFiniteLimits (grading R) := by
  constructor
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
  intro i
  change PreservesLimitsOfShape J (HomologicalComplex.eval (ModuleCat R) _ i.as)
  infer_instance

private instance : PreservesFiniteColimits (grading R) := by
  constructor
  intro J _ _
  apply preservesColimitsOfShape_of_evaluation
  intro i
  change PreservesColimitsOfShape J (HomologicalComplex.eval (ModuleCat R) _ i.as)
  infer_instance

private instance : PreservesFiniteLimits (zeroDifferential R) := by
  constructor
  intro J _ _
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro i
  change PreservesLimitsOfShape J ((evaluation (Discrete ℤ) (ModuleCat R)).obj ⟨i⟩)
  infer_instance

private instance : PreservesFiniteColimits (zeroDifferential R) := by
  constructor
  intro J _ _
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i
  change PreservesColimitsOfShape J ((evaluation (Discrete ℤ) (ModuleCat R)).obj ⟨i⟩)
  infer_instance

private instance : (grading R).PreservesZeroMorphisms where
  map_zero X Y := by ext i; rfl

private instance : (zeroDifferential R).PreservesZeroMorphisms where
  map_zero X Y := by ext i; rfl

private abbrev outDifferential (X : Complex R) (i : ℤ) := X.d i (i - 1)

private noncomputable def cycles (X : Complex R) : Complex R where
  X i := kernel (outDifferential X i)
  d _ _ := 0

private noncomputable def quotientOfCycles (X : Complex R) : Complex R where
  X i := cokernel (kernel.ι (outDifferential X i))
  d _ _ := 0

private noncomputable def incl (X : Complex R) : cycles X ⟶ X where
  f i := kernel.ι (outDifferential X i)
  comm' i j hij := by
    have hj : j = i - 1 := by
      change j + 1 = i at hij
      omega
    subst j
    simp [cycles]

private noncomputable def proj (X : Complex R) : X ⟶ quotientOfCycles X where
  f i := cokernel.π (kernel.ι (outDifferential X i))
  comm' i j _ := by
    change cokernel.π _ ≫ 0 = X.d i j ≫ cokernel.π _
    rw [comp_zero]
    let l := kernel.lift (outDifferential X j) (X.d i j) (X.d_comp_d i j (j - 1))
    calc
      0 = (l ≫ kernel.ι (outDifferential X j)) ≫ cokernel.π _ := by simp
      _ = X.d i j ≫ cokernel.π _ := by rw [kernel.lift_ι]

private noncomputable def cycleSequence (X : Complex R) : ShortComplex (Complex R) :=
  ShortComplex.mk (incl X) (proj X) (by
    apply HomologicalComplex.Hom.ext
    funext i
    exact cokernel.condition (kernel.ι (outDifferential X i)))

private lemma cycleSequence_exact (X : Complex R) : (cycleSequence X).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let f := kernel.ι (outDifferential X i)
  change (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ ?_) ?_ ?_
  · exact cokernelIsCokernel f
  · dsimp [f]
    infer_instance
  · infer_instance

private theorem erased_mem_iff (P : ObjectProperty (Complex R)) [P.IsSerreClass]
    (X : Complex R) : P X ↔ P ((zeroDifferential R).obj ((grading R).obj X)) := by
  have h := cycleSequence_exact X
  have h' := h.map_of_exact (grading R ⋙ zeroDifferential R)
  exact (P.prop_iff_of_shortExact h).trans (P.prop_iff_of_shortExact h').symm

theorem classification (P : ObjectProperty (Complex R)) :
    P.IsSerreClass ↔ ∃! Q : ObjectProperty (GradedModules R),
      Q.IsSerreClass ∧ ∀ X, P X ↔ Q ((grading R).obj X) := by
  constructor
  · intro hP
    let _ := hP
    let Q := P.inverseImage (zeroDifferential R)
    refine ⟨Q, ⟨inferInstance, erased_mem_iff P⟩, ?_⟩
    intro T hT
    let _ := hT.1
    funext A
    apply propext
    let e : A ≅ (grading R).obj ((zeroDifferential R).obj A) := Discrete.natIsoFunctor
    exact (T.prop_iff_of_iso e).trans (hT.2 ((zeroDifferential R).obj A)).symm
  · rintro ⟨Q, ⟨hQ, h⟩, _⟩
    let _ := hQ
    have hEq : P = Q.inverseImage (grading R) := funext fun X => propext (h X)
    rw [hEq]
    infer_instance

end OMA.P_mo_455717

theorem OMA.solution : type_of% @OMA.S_mo_455717.main := by
  intro R _ P
  exact OMA.P_mo_455717.classification P
