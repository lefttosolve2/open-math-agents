import OMAStatements.S_arxiv_2309_15654
import Mathlib

/-!
The cost of a tuple does not change when the tuple is moved by a permutation that preserves the
valued relations. So the cost function factors through the set of orbits of tuples, which is
finite. Its range is therefore a finite nonempty subset of a linear order and has a least
element, which is attained.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_15654.main := by
  intro S C _ _ _ arity value oligomorphic n m atoms
  classical
  have hinv : ∀ (e : Equiv.Perm C), OMA.S_arxiv_2309_15654.Preserves value e →
      ∀ (b : Fin n → C) (t : OMA.S_arxiv_2309_15654.Atom arity n),
        OMA.S_arxiv_2309_15654.atomicCost value (e ∘ b) t =
          OMA.S_arxiv_2309_15654.atomicCost value b t := by
    intro e he b t
    cases t with
    | relation r vars => exact he r (b ∘ vars)
    | equal i j =>
      by_cases h : b i = b j
      · simp [OMA.S_arxiv_2309_15654.atomicCost, h]
      · simp [OMA.S_arxiv_2309_15654.atomicCost, h]
    | empty i => rfl
  have hmain : ∀ F : (Fin n → C) → WithTop ℚ,
      (∀ b b' : Fin n → C, (OMA.S_arxiv_2309_15654.tupleOrbits value n).r b b' → F b = F b') →
      ∃ a : Fin n → C, IsLeast (Set.range F) (F a) := by
    intro F hF
    have hq : Finite (Quotient (OMA.S_arxiv_2309_15654.tupleOrbits value n)) := oligomorphic n
    have hsub : Set.range F ⊆
        Set.range (@Quotient.lift _ _ (OMA.S_arxiv_2309_15654.tupleOrbits value n) F hF) := by
      rintro _ ⟨b, rfl⟩
      exact ⟨Quotient.mk _ b, rfl⟩
    have hfin : (Set.range F).Finite := (Set.finite_range _).subset hsub
    obtain ⟨x, ⟨a, rfl⟩, hmin⟩ := Set.exists_min_image (Set.range F) id hfin
      ⟨F (fun _ => Classical.arbitrary C), ⟨_, rfl⟩⟩
    exact ⟨a, ⟨a, rfl⟩, fun y hy => hmin y hy⟩
  refine hmain _ ?_
  rintro b b' ⟨e, he, rfl⟩
  exact Finset.sum_congr rfl (fun i _ => (hinv e he b (atoms i)).symm)
