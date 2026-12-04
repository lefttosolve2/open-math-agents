import OMAStatements.S_mo_506793

open scoped Manifold ContDiff

namespace Counterexample_mo_506793

structure G4 where
  val : Fin 4
  deriving DecidableEq, Fintype

instance : Group G4 where
  mul a b := ⟨a.val + b.val⟩
  mul_assoc a b c := by
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases c with ⟨c⟩
    exact congrArg G4.mk (add_assoc a b c)
  one := ⟨0⟩
  one_mul a := by
    rcases a with ⟨a⟩
    exact congrArg G4.mk (zero_add a)
  mul_one a := by
    rcases a with ⟨a⟩
    exact congrArg G4.mk (add_zero a)
  inv a := ⟨-a.val⟩
  inv_mul_cancel a := by
    rcases a with ⟨a⟩
    exact congrArg G4.mk (neg_add_cancel a)

instance : TopologicalSpace G4 := ⊥

instance : DiscreteTopology G4 := ⟨rfl⟩

instance : ContinuousMul G4 := ⟨continuous_of_discreteTopology⟩

instance : ContinuousInv G4 := ⟨continuous_of_discreteTopology⟩

instance : IsTopologicalGroup G4 := ⟨⟩

def chartG4 (x : G4) : OpenPartialHomeomorph G4 (EuclideanSpace ℝ (Fin 0)) where
  toFun _ := 0
  invFun _ := x
  source := {x}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_singleton x
  left_inv' y hy := by simp_all
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G4 where
  atlas := Set.range chartG4
  chartAt := chartG4
  mem_chart_source x := Set.mem_singleton x
  chart_mem_atlas x := ⟨x, rfl⟩

instance : HasGroupoid G4 (contDiffGroupoid ∞ (𝓡 0)) where
  compatible := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    by_cases hxy : x = y
    · subst hxy
      refine ⟨?_, ?_⟩
      · intro _ _
        exact (contDiffWithinAt_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
      · intro _ _
        exact (contDiffWithinAt_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
    · refine ⟨?_, ?_⟩
      · intro _ hz
        exfalso
        simp [chartG4] at hz
        exact hxy (by first | exact hz | exact hz.symm)
      · intro _ hz
        exfalso
        simp [chartG4] at hz
        exact hxy (by first | exact hz | exact hz.symm)

instance : IsManifold (𝓡 0) ∞ G4 := ⟨⟩

instance : ContMDiffMul (𝓡 0) ∞ G4 where
  contMDiff_mul := by
    intro p
    refine (contMDiffAt_const (c := p.1 * p.2)).congr_of_eventuallyEq ?_
    rw [Filter.EventuallyEq, nhds_discrete, Filter.eventually_pure]

instance : LieGroup (𝓡 0) ∞ G4 where
  contMDiff_inv := by
    intro x
    refine (contMDiffAt_const (c := x⁻¹)).congr_of_eventuallyEq ?_
    rw [Filter.EventuallyEq, nhds_discrete, Filter.eventually_pure]

def kleinOp (a b : Fin 4) : Fin 4 :=
  if a = 0 then b
  else if b = 0 then a
  else if a = b then 0
  else if a = 1 then (if b = 2 then 3 else 2)
  else if a = 2 then (if b = 1 then 3 else 1)
  else (if b = 1 then 2 else 1)

def kleinLaw : OMA.S_mo_506793.ContinuousFamilyOfGroupLaws (EuclideanSpace ℝ (Fin 0)) G4 where
  mul _ a b := ⟨kleinOp a.val b.val⟩
  inv _ a := a
  one _ := ⟨0⟩
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
  continuous_one := continuous_const
  mul_assoc _ a b c := by
    cases a with | mk av =>
    cases b with | mk bv =>
    cases c with | mk cv =>
    revert av bv cv
    decide
  one_mul _ a := by
    cases a with | mk av =>
    revert av
    decide
  mul_one _ a := by
    cases a with | mk av =>
    revert av
    decide
  mul_left_inv _ a := by
    cases a with | mk av =>
    revert av
    decide

end Counterexample_mo_506793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506793.main) := by
  intro hmain
  obtain ⟨_, h, _, _, hIso⟩ := hmain 0 0 Counterexample_mo_506793.G4 Counterexample_mo_506793.kleinLaw
  have h0 := (hIso 0).2.2
  have he0 : h 0 ⟨0⟩ = 1 := by
    have hmul := h0 ⟨0⟩ ⟨0⟩
    have hid : Counterexample_mo_506793.kleinLaw.mul 0 ⟨0⟩ ⟨0⟩ = ⟨0⟩ := by decide
    rw [hid] at hmul
    exact mul_left_cancel (a := h 0 ⟨0⟩) (hmul.symm.trans (mul_one _).symm)
  have hsq : ∀ y : Counterexample_mo_506793.G4, y * y = 1 := by
    intro y
    obtain ⟨x, rfl⟩ := (h 0).surjective y
    have hmul := h0 x x
    have hid : ∀ xv : Fin 4, Counterexample_mo_506793.kleinLaw.mul 0 ⟨xv⟩ ⟨xv⟩ = ⟨0⟩ := by decide
    rcases x with ⟨xv⟩
    rw [hid xv, he0] at hmul
    exact hmul.symm
  have h1 : (⟨1⟩ : Counterexample_mo_506793.G4) * ⟨1⟩ = 1 := hsq ⟨1⟩
  have hne : (⟨1⟩ : Counterexample_mo_506793.G4) * ⟨1⟩ ≠ 1 := by decide
  exact hne h1
