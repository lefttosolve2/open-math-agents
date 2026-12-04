import OMAStatements.S_mo_433010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ chars
  have hchar : chars = {g : A → ZMod 2 | (∀ a b, g (a + b) = g a + g b) ∧
      ∀ a b, g (a * b) = g a * g b} := by
    ext g
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨map_add f, map_mul f⟩
    · rintro ⟨hadd, hmul⟩
      have h0 : g 0 = 0 := by simpa using hadd 0 0
      exact ⟨{ toFun := g, map_mul' := hmul, map_zero' := h0, map_add' := hadd }, rfl⟩
  have hclosed : IsClosed chars := by
    rw [hchar]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter
    · apply isClosed_iInter
      intro a
      apply isClosed_iInter
      intro b
      exact isClosed_eq (continuous_apply _) (by
        show Continuous ((fun p : ZMod 2 × ZMod 2 => p.1 + p.2) ∘ fun x : A → ZMod 2 => (x a, x b))
        exact continuous_of_discreteTopology.comp ((continuous_apply a).prodMk (continuous_apply b)))
    · apply isClosed_iInter
      intro a
      apply isClosed_iInter
      intro b
      exact isClosed_eq (continuous_apply _) (by
        show Continuous ((fun p : ZMod 2 × ZMod 2 => p.1 * p.2) ∘ fun x : A → ZMod 2 => (x a, x b))
        exact continuous_of_discreteTopology.comp ((continuous_apply a).prodMk (continuous_apply b)))
  refine ⟨hclosed, hclosed.isCompact, ?_⟩
  intro f g h
  have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  ext a
  have := Set.ext_iff.mp h a
  simp only [Set.mem_ofPred_eq] at this
  rcases key (f a) with h1 | h1 <;> rcases key (g a) with h2 | h2 <;> simp_all
