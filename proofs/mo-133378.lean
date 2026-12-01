import OMAStatements.S_mo_133378

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_133378
open scoped ModuleCat.Algebra

private theorem matrixExample (k A : Type u) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsSemisimpleRing A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] [Module.Finite A N] :
    FinitelyGeneratedByYoneda M N := by
  classical
  haveI : Module.Projective A M := Module.projective_of_isSemisimpleRing A M
  haveI : FiniteDimensional k M := Module.Finite.trans A M
  haveI : FiniteDimensional k N := Module.Finite.trans A N
  let restriction : (M →ₗ[A] N) →ₗ[k] (M →ₗ[k] N) := LinearMap.restrictScalarsₗ k A M N k
  haveI : FiniteDimensional k (M →ₗ[A] N) :=
    FiniteDimensional.of_injective restriction (LinearMap.restrictScalars_injective k)
  haveI : FiniteDimensional k (M ⟶ N) := Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k)).symm
  haveI : FiniteDimensional k (Ext M N 0) := Module.Finite.equiv (Ext.linearEquiv₀ (R := k)).symm
  let b := Module.finBasis k (Ext M N 0)
  refine ⟨_, fun _ => 0, b, ?_⟩
  intro U hb stable n
  apply top_unique
  intro x _
  cases n with
  | zero =>
    rw [← b.sum_repr x]
    apply (U 0).sum_mem
    intro i _
    simpa using stable 0 0 (b.repr x i • Ext.mk₀ (𝟙 M)) (b i) (hb i)
  | succ n =>
    rw [Ext.eq_zero_of_projective x]
    exact (U _).zero_mem

theorem OMA.solution : type_of% @OMA.S_mo_133378.main := by
  intro k _
  let A := Matrix (Fin 2) (Fin 2) k
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
    fun M N _ _ => matrixExample k A M N⟩
