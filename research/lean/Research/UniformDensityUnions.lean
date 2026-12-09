import Research.UniformDensityNeighbors

namespace UniformBlockDensity
open Finset

theorem count_union_le (F G : Set ℕ) (b N : ℕ) : count (F ∪ G) b N ≤ count F b N + count G b N := by
  classical
  unfold count
  calc
    _ ≤ ((range N).filter (fun i => b+i∈F) ∪ (range N).filter (fun i => b+i∈G)).card := by
      apply card_le_card
      intro i hi
      simp only [mem_filter, Set.mem_union] at hi
      obtain ⟨inside,hit⟩ := hi
      exact hit.elim (fun f => mem_union_left _ (mem_filter.mpr ⟨inside,f⟩)) (fun g => mem_union_right _ (mem_filter.mpr ⟨inside,g⟩))
    _ ≤ _ := card_union_le _ _

theorem zero_union {F G : Set ℕ} (hf : ZeroDensity F)
    (hg : ZeroDensity G) : ZeroDensity (F ∪ G) := by
  classical
  intro ε ep
  obtain ⟨a,ha⟩ := hf (ε/2) (half_pos ep)
  obtain ⟨c,hc⟩ := hg (ε/2) (half_pos ep)
  refine ⟨max a c,fun b N size => ?_⟩
  have h := count_union_le F G b N
  have v : (count (F ∪ G) b N:ℝ) ≤ (count F b N:ℝ)+count G b N := by exact_mod_cast h
  linarith only [v,ha b N ((le_max_left _ _).trans size),hc b N ((le_max_right _ _).trans size)]

theorem zero_finite_union (D : Finset ℕ) (F : ℕ → Set ℕ)
    (h : ∀ d ∈ D, ZeroDensity (F d)) :
    ZeroDensity {a | ∃ d∈D, a∈F d} := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro ε ep; refine ⟨0,fun b N _ => ?_⟩
    simp [count]; positivity
  | @insert d D fresh ih =>
    have eq : {a | ∃ z∈insert d D, a∈F z} = F d ∪ {a | ∃ z∈D, a∈F z} := by ext; simp
    rw [eq]
    exact zero_union (h d (mem_insert_self _ _)) (ih (fun z hz => h z (mem_insert_of_mem hz)))

end UniformBlockDensity
