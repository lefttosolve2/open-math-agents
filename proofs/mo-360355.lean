import OMAStatements.S_mo_360355

-- Crux: For every v w : Fin 2 → ℂ and t : ℂ with v = t • w, and every
-- hv : (fun i => v i ^ 2) ≠ 0 and hw : (fun i => w i ^ 2) ≠ 0,
-- Projectivization.mk ℂ (fun i => v i ^ 2) hv =
-- Projectivization.mk ℂ (fun i => w i ^ 2) hw.

open Set OMA.S_mo_360355

private theorem squareCoordinates_ne_zero (v : Coordinates 1) (hv : v ≠ 0) :
    (fun i => v i ^ 2) ≠ 0 := by
  intro h
  apply hv
  funext i
  have hi : v i ^ 2 = 0 := congrFun h i
  exact sq_eq_zero_iff.mp hi

private theorem squareCoordinates_respects_scaling (v w : Coordinates 1) (t : ℂ)
    (h : v = t • w) (hv : (fun i => v i ^ 2) ≠ 0) (hw : (fun i => w i ^ 2) ≠ 0) :
    Projectivization.mk ℂ (fun i => v i ^ 2) hv =
      Projectivization.mk ℂ (fun i => w i ^ 2) hw := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨t ^ 2, ?_⟩
  funext i
  simp [h, Pi.smul_apply, smul_eq_mul, mul_pow]

private noncomputable def squareMap : ProjectiveSpace 1 → ProjectiveSpace 1 :=
  Projectivization.lift
    (fun v => Projectivization.mk ℂ (fun i => v.val i ^ 2)
      (squareCoordinates_ne_zero v.val v.property))
    (fun v w t h => squareCoordinates_respects_scaling v.val w.val t h _ _)

private theorem squareMap_degree : IsEndomorphismOfDegree squareMap 2 := by
  refine ⟨fun i => MvPolynomial.X i ^ 2, fun i => MvPolynomial.isHomogeneous_X_pow i 2, ?_⟩
  intro v hv
  have heval : (fun i => MvPolynomial.eval v (MvPolynomial.X i ^ 2)) =
      (fun i => v i ^ 2) := by
    funext i
    simp
  have hnonzero : (fun i => MvPolynomial.eval v (MvPolynomial.X i ^ 2)) ≠ 0 :=
    heval.symm ▸ squareCoordinates_ne_zero v hv
  refine ⟨hnonzero, ?_⟩
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by rw [one_smul, heval]⟩

private noncomputable def axisVector : Coordinates 1 := ![1, 0]

private theorem axisVector_ne_zero : axisVector ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 2)
  simp [axisVector] at h0

private noncomputable def axisPoint : ProjectiveSpace 1 :=
  Projectivization.mk ℂ axisVector axisVector_ne_zero

private theorem squareMap_axisPoint : squareMap axisPoint = axisPoint := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨1, ?_⟩
  funext i
  fin_cases i <;> simp [axisVector]

private theorem singleton_axis_algebraic :
    IsProjectiveAlgebraic ({axisPoint} : Set (ProjectiveSpace 1)) := by
  refine ⟨{MvPolynomial.X 1}, ?_, ?_⟩
  · intro q hq
    rw [mem_singleton_iff] at hq
    subst q
    exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 1⟩
  · intro v hv
    simp only [mem_singleton_iff, forall_eq, MvPolynomial.eval_X]
    unfold axisPoint
    rw [Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨t, ht⟩
      rw [← congrFun ht (1 : Fin 2)]
      simp [axisVector]
    · intro h
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [axisVector, h]

private theorem singleton_axis_irreducible :
    IsIrreducibleAlgebraic ({axisPoint} : Set (ProjectiveSpace 1)) := by
  refine ⟨singleton_axis_algebraic, singleton_nonempty axisPoint, ?_⟩
  intro A B _ _ h
  exact (h (mem_singleton axisPoint)).imp singleton_subset_iff.mpr singleton_subset_iff.mpr

private theorem empty_projective_algebraic :
    IsProjectiveAlgebraic (∅ : Set (ProjectiveSpace 1)) := by
  refine ⟨{1}, ?_, ?_⟩
  · intro p hp
    rw [mem_singleton_iff] at hp
    subst p
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro v hv
    simp

private theorem empty_projective_dimension :
    algebraicDimension (∅ : Set (ProjectiveSpace 1)) = ⊥ := by
  unfold algebraicDimension
  apply Order.krullDim_eq_bot_iff.mpr
  refine ⟨fun Y => ?_⟩
  obtain ⟨y, hy⟩ := Y.property.2.2.1
  exact Y.property.1 hy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360355.main) := by
  intro h
  let X : Set (ProjectiveSpace 1) := {axisPoint}
  have hX : IsIrreducibleAlgebraic X := singleton_axis_irreducible
  have hinv : squareMap '' X = X := by
    change squareMap '' {axisPoint} = {axisPoint}
    rw [image_singleton, squareMap_axisPoint]
  let g : X → X := fun x =>
    ⟨squareMap x, by simpa only [hinv] using mem_image_of_mem squareMap x.property⟩
  have hleast : IsLeast (CoveringDeletions g) ∅ := by
    refine ⟨⟨empty_subset _, empty_projective_algebraic, ?_⟩, fun V _ => empty_subset V⟩
    letI : Subsingleton X := subsingleton_singleton.coe_sort
    exact IsCoveringMap.of_discreteTopology _
  have hdim := h (n := 1) (d := 2) (by decide) (by decide) squareMap squareMap_degree
    X hX hinv ∅ hleast
  have hpos : ⊥ < algebraicDimension X := by
    apply Order.bot_lt_krullDim_iff.mpr
    exact ⟨⟨X, Subset.rfl, hX⟩⟩
  rw [empty_projective_dimension, WithBot.bot_add] at hdim
  exact hpos.ne hdim
