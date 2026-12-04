import OMAStatements.S_arxiv_2309_15654

/-!
Full finite-orbit cost-attainment lemma.
Source: Manuel Bodirsky, Zaneta Semanisinova, and Carsten Lutz, The Complexity of Resilience Problems via Valued Constraint Satisfaction, Lemma3.3, ACM Transactions on Computational Logic27(3)(2026)15:1-15:59, https://arxiv.org/abs/2309.15654, https://doi.org/10.1145/3806207. Refereed journal article, as verified by the primary institutional record.
The finite-orbit observation is credited to the source. All Lean and quotient/image
assembly are authored here; no external target proof code or merged proof is used.
This is cost attainment, not the full resilience complexity dichotomy.
-/

namespace OwnOligomorphic
open OMA.S_arxiv_2309_15654

lemma invariant {S C : Type*} {arity : S → ℕ} {n : ℕ}
    (value : (r : S) → (Fin (arity r) → C) → WithTop ℚ)
    (e : Equiv.Perm C) (he : OMA.S_arxiv_2309_15654.Preserves value e) (a : Fin n → C)
    (atom : OMA.S_arxiv_2309_15654.Atom arity n) : OMA.S_arxiv_2309_15654.atomicCost value (e ∘ a) atom = OMA.S_arxiv_2309_15654.atomicCost value a atom := by
  classical
  cases atom with
  | relation r vars => simpa [OMA.S_arxiv_2309_15654.atomicCost,Function.comp_def] using he r (a ∘ vars)
  | equal i j => simp [OMA.S_arxiv_2309_15654.atomicCost,Function.comp_def,e.injective.eq_iff]
  | empty i => rfl

lemma own_root : type_of% @OMA.S_arxiv_2309_15654.main := by
  intro S C _ _ _ arity value ho n m atoms
  classical
  let cost (a : Fin n → C) : WithTop ℚ := ∑ i,OMA.S_arxiv_2309_15654.atomicCost value a (atoms i)
  have hinv (a b : Fin n → C) (h : (OMA.S_arxiv_2309_15654.tupleOrbits value n).r a b) : cost a=cost b := by
    obtain ⟨e,he,rfl⟩ := h
    dsimp [cost]
    apply Finset.sum_congr rfl
    intro i _
    exact (invariant value e he a (atoms i)).symm
  let F : Quotient (OMA.S_arxiv_2309_15654.tupleOrbits value n) → WithTop ℚ := Quotient.lift cost hinv
  haveI : Finite (Quotient (OMA.S_arxiv_2309_15654.tupleOrbits value n)) := ho n
  have hrange : Set.range F=Set.range cost := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      induction q using Quotient.inductionOn with
      | _ a => exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨Quotient.mk _ a,rfl⟩
  have hfin : (Set.range cost).Finite := hrange ▸ Set.finite_range F
  obtain ⟨z,hz,hmin⟩ := Set.exists_min_image (Set.range cost) id hfin (Set.range_nonempty cost)
  obtain ⟨a,rfl⟩ := hz
  exact ⟨a,⟨⟨a,rfl⟩,hmin⟩⟩

end OwnOligomorphic

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_15654.main := OwnOligomorphic.own_root
