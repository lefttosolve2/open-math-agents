import OMAStatements.S_mo_492262
import Mathlib

open Set unitInterval

namespace OMA.P_mo_492262

lemma key {X : Type*} [TopologicalSpace X] (C U V : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hcov : Cᶜ = U ∪ V)
    (p : StoneCech X) (hpU : p ∈ closure (stoneCechUnit '' U))
    (hpV : p ∈ closure (stoneCechUnit '' V)) : p ∈ closure (stoneCechUnit '' C) := by
  by_contra hpC
  obtain ⟨f, hf, hf0, hf1⟩ :=
    CompletelyRegularSpace.completely_regular p _ isClosed_closure hpC
  classical
  let k : X → I := fun x => if x ∈ V then 1 else f (stoneCechUnit x)
  have hfC : ∀ c ∈ C, f (stoneCechUnit c) = 1 := by
    intro c hc
    exact hf1 (subset_closure (mem_image_of_mem _ hc))
  have hk : Continuous k := by
    apply Continuous.if
    · intro a ha
      have haC : a ∈ C := by
        rw [Set.setOf_mem_eq, hV.frontier_eq] at ha
        obtain ⟨hcl, hnV⟩ := ha
        by_contra haC
        have : a ∈ U ∪ V := by rw [← hcov]; exact haC
        rcases this with haU | haV
        · have : (U ∩ V).Nonempty := (mem_closure_iff.1 hcl) U hU haU
          exact hUV.ne_of_mem this.some_mem.1 this.some_mem.2 rfl
        · exact hnV haV
      exact (hfC a haC).symm
    · exact continuous_const
    · exact hf.comp continuous_stoneCechUnit
  let K := stoneCechExtend hk
  have hK : Continuous K := continuous_stoneCechExtend hk
  have hKU : EqOn K f (closure (stoneCechUnit '' U)) := by
    apply EqOn.closure _ hK hf
    rintro _ ⟨x, hx, rfl⟩
    have hxV : x ∉ V := fun h => hUV.ne_of_mem hx h rfl
    simp only [K, stoneCechExtend_stoneCechUnit, k, if_neg hxV]
  have hKV : EqOn K (fun _ => (1 : I)) (closure (stoneCechUnit '' V)) := by
    apply EqOn.closure _ hK continuous_const
    rintro _ ⟨x, hx, rfl⟩
    simp only [K, stoneCechExtend_stoneCechUnit, k, if_pos hx]
  have e1 := hKU hpU
  have e2 := hKV hpV
  rw [e2, hf0] at e1
  exact zero_ne_one e1.symm

lemma piece {X : Type*} [TopologicalSpace X] (C U V : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hcov : Cᶜ = U ∪ V) :
    IsOpen (closure (stoneCechUnit '' U) \ closure (stoneCechUnit '' C)) := by
  have e : closure (stoneCechUnit '' U) \ closure (stoneCechUnit '' C) =
      (closure (stoneCechUnit '' V) ∪ closure (stoneCechUnit '' C))ᶜ := by
    ext p
    constructor
    · rintro ⟨hpU, hpC⟩ hp
      rcases hp with hpV | hpC'
      · exact hpC (key C U V hC hU hV hUV hcov p hpU hpV)
      · exact hpC hpC'
    · intro hp
      simp only [mem_compl_iff, mem_union, not_or] at hp
      refine ⟨?_, hp.2⟩
      have hd : closure (range (stoneCechUnit : X → StoneCech X)) = univ :=
        denseRange_stoneCechUnit.closure_range
      have hr : range (stoneCechUnit : X → StoneCech X) ⊆
          stoneCechUnit '' U ∪ stoneCechUnit '' V ∪ stoneCechUnit '' C := by
        rintro _ ⟨x, rfl⟩
        by_cases hxC : x ∈ C
        · exact Or.inr (mem_image_of_mem _ hxC)
        · have : x ∈ U ∪ V := by rw [← hcov]; exact hxC
          rcases this with h | h
          · exact Or.inl (Or.inl (mem_image_of_mem _ h))
          · exact Or.inl (Or.inr (mem_image_of_mem _ h))
      have hp' : p ∈ closure (stoneCechUnit '' U ∪ stoneCechUnit '' V ∪ stoneCechUnit '' C) :=
        closure_mono hr (by rw [hd]; trivial)
      rw [closure_union, closure_union] at hp'
      rcases hp' with (h | h) | h
      · exact h
      · exact absurd h hp.1
      · exact absurd h hp.2
  rw [e]
  exact (isClosed_closure.union isClosed_closure).isOpen_compl

end OMA.P_mo_492262

theorem OMA.solution : type_of% @OMA.S_mo_492262.main := by
  intro X _ _ A B C U V hC hU hV hUV hcov _ _
  refine ⟨OMA.P_mo_492262.piece C U V hC hU hV hUV hcov, ?_⟩
  refine OMA.P_mo_492262.piece C V U hC hV hU hUV.symm ?_
  rw [hcov, union_comm]
