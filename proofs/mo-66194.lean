import OMAStatements.S_mo_66194
import Mathlib
open OMA.S_mo_66194 NumberField
variable {K : Type*} [Field K] [NumberField K]
local instance (i : Idx K) : TopologicalSpace (Res K i) := ⊥
lemma lower (s : Finset (Idx K)) : ∃ j : Idx K, ∀ i ∈ s, j.1 ≤ i.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨⊤, top_ne_bot⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Ideal.mul_le_left
    · exact Ideal.mul_le_right.trans (hb i hi)
lemma criterion (x : Hat K) (A : Set (RingOfIntegers K)ˣ) : x ∈ closure (diag K '' A) ↔ ∀ i, ∃ u ∈ A, red K u i = x.1 i := by
  classical
  rw [mem_closure_iff]
  constructor
  · intro h i
    have hc : Continuous (fun y : Hat K => y.1 i) := (continuous_apply i).comp continuous_subtype_val
    have ho : IsOpen ({x.1 i} : Set (Res K i)) := by trivial
    obtain ⟨_,he,u,hu,rfl⟩ := h _ (ho.preimage hc) (by rfl)
    exact ⟨u,hu,he⟩
  · intro h o ho hx
    obtain ⟨v,hv,rfl⟩ := isOpen_induced_iff.1 ho
    obtain ⟨s,t,ht,hs⟩ := isOpen_pi_iff.1 hv x.1 hx
    obtain ⟨j,hj⟩ := lower s
    obtain ⟨u,hu,he⟩ := h j
    refine ⟨diag K u, hs ?_, u,hu,rfl⟩
    intro i hi
    have e : red K u i = x.1 i := by
      apply Units.ext
      exact ((diag K u).2 j i (hj i hi)).symm.trans ((congrArg (fun z : Res K j => Ideal.Quotient.factor (hj i hi) z.1) he).trans (x.2 j i (hj i hi)))
    change red K u i ∈ t i
    rw [e]
    exact (ht i hi).2

theorem OMA.solution : type_of% @OMA.S_mo_66194.main := by
  intro K _ _ x
  constructor
  · simpa using criterion x Set.univ
  · exact criterion x _
