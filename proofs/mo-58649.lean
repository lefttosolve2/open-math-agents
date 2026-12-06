import OMAStatements.S_mo_58649
import Mathlib

namespace OMA.Aux58649

open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language} {M : Type*} [L.Structure M]

/-- Two tagged copies of `M`. -/
def Amalg (_A : L.Substructure M) : Type _ := M × Bool

noncomputable instance (A : L.Substructure M) : L.Structure (Amalg A) where
  funMap := fun {n} F (x : Fin n → M × Bool) =>
    ((Structure.funMap F (fun i => (x i).1) : M),
      @decide (Structure.funMap F (fun i => (x i).1) ∉ A) (Classical.propDecidable _) &&
      @decide (∃ i, (x i).2 = true) (Classical.propDecidable _))
  RelMap := fun {n} R (x : Fin n → M × Bool) => Structure.RelMap R (fun i => (x i).1)

theorem funMap_snd (A : L.Substructure M) {n : ℕ} (F : L.Functions n) (x : Fin n → Amalg A) :
    (Structure.funMap F x).2 = true ↔
      (Structure.funMap F (fun i => (x i).1) ∉ A ∧ ∃ i, (x i).2 = true) := by
  show (_ && _) = true ↔ _
  simp

noncomputable def fE (A B : L.Substructure M) : L.Embedding B (Amalg A) where
  toFun := fun b => ((b : M), false)
  inj' := fun b b' h => Subtype.ext (congrArg Prod.fst h)
  map_fun' := by
    intro n F x
    refine Prod.ext rfl (Eq.symm ?_)
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨-, i, hi⟩ := (funMap_snd A F _).mp h
    exact Bool.false_ne_true hi
  map_rel' := by
    intro n R x
    exact Iff.rfl

noncomputable def gE (A C : L.Substructure M) : L.Embedding C (Amalg A) where
  toFun := fun c => ((c : M), @decide ((c : M) ∉ A) (Classical.propDecidable _))
  inj' := fun c c' h => Subtype.ext (congrArg Prod.fst h)
  map_fun' := by
    intro n F x
    classical
    refine Prod.ext rfl ?_
    apply Bool.eq_iff_iff.mpr
    rw [funMap_snd]
    constructor
    · intro h
      have h1 : ((Structure.funMap F x : C) : M) ∉ A :=
        @of_decide_eq_true _ (Classical.propDecidable _) h
      refine ⟨h1, ?_⟩
      by_contra hne
      push_neg at hne
      apply h1
      refine A.fun_mem F (fun i => (x i : M)) (fun i => ?_)
      by_contra hni
      exact hne i (@decide_eq_true _ (Classical.propDecidable _) hni)
    · rintro ⟨h1, -⟩
      exact @decide_eq_true _ (Classical.propDecidable _) h1
  map_rel' := by
    intro n R x
    exact Iff.rfl

theorem agree (A B C : L.Substructure M) (hB : A ≤ B) (hC : A ≤ C) (x : A) :
    fE A B (A.inclusion hB x) = gE A C (A.inclusion hC x) := by
  classical
  refine Prod.ext rfl (Eq.symm ?_)
  exact @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr x.2)

end OMA.Aux58649

open FirstOrder FirstOrder.Language OMA.Aux58649 in
theorem OMA.solution : type_of% @OMA.S_mo_58649.main := by
  intro L M _ A B C hB hC
  classical
  refine ⟨Amalg A, inferInstance, fE A B, gE A C, agree A B C hB hC, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨b, rfl⟩, ⟨c, hc⟩⟩
    have h1 : (c : M) = (b : M) := congrArg Prod.fst hc
    have h2 : @decide ((c : M) ∉ A) (Classical.propDecidable _) = false := congrArg Prod.snd hc
    have h3 : (c : M) ∈ A := not_not.mp (@of_decide_eq_false _ (Classical.propDecidable _) h2)
    have hbA : (b : M) ∈ A := h1 ▸ h3
    exact ⟨⟨(b : M), hbA⟩, congrArg (fE A B) (Subtype.ext rfl)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨A.inclusion hC x, (agree A B C hB hC x).symm⟩⟩
