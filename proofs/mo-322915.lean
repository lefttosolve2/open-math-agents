import OMAStatements.S_mo_322915
import Mathlib

open OMA.S_mo_322915

private theorem constantOnConnected {A B : Type} [TopologicalSpace A] [PreconnectedSpace A] [TopologicalSpace B] [DiscreteTopology B] (f : C(A,B)) (a b : A) : f a = f b := by
  exact (isPreconnected_univ.image f f.continuous.continuousOn).subsingleton ⟨a, Set.mem_univ a, rfl⟩ ⟨b, Set.mem_univ b, rfl⟩

private theorem trivialPi (n : ℕ) (B : Type) [TopologicalSpace B] [DiscreteTopology B] (b : B) : Subsingleton (HomotopyGroup (Fin (n+1)) B b) := by
  have h0 : (0 : Fin (n+1) → unitInterval) ∈ Cube.boundary (Fin (n+1)) := by
    exact ⟨0, Or.inl rfl⟩
  haveI : Subsingleton (GenLoop (Fin (n+1)) B b) := ⟨fun f g => by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    exact (constantOnConnected f.val a 0).trans ((f.property 0 h0).trans ((g.property 0 h0).symm.trans (constantOnConnected g.val 0 a)))⟩
  unfold HomotopyGroup
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_322915.main := by
  refine ⟨Unit, Bool, inferInstance, inferInstance, (), false, ?_, ?_⟩
  · intro n
    haveI := trivialPi n Unit ()
    haveI := trivialPi n Bool false
    exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1,
             left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => Subsingleton.elim _ _,
             map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
  · rintro ⟨e⟩
    haveI : Subsingleton (Classes Unit) := by unfold Classes; infer_instance
    have h : Quotient.mk (freeRel Bool) (ContinuousMap.const S3 false) = Quotient.mk (freeRel Bool) (ContinuousMap.const S3 true) := e.symm.injective (Subsingleton.elim _ _)
    obtain ⟨H⟩ := Quotient.exact h
    let a : S3 := ⟨EuclideanSpace.single (0 : Fin 4) 1, by simp⟩
    let p := H.evalAt a
    have hp := constantOnConnected p.toContinuousMap 0 1
    exact Bool.false_ne_true (p.source.symm.trans (hp.trans p.target))
