import OMAStatements.S_mo_294987

open CategoryTheory

open OMA.S_mo_294987 in
theorem OMA.solution : type_of% @OMA.S_mo_294987.main := by
  refine ⟨?_, ?_⟩
  · intro C _ J Q A
    constructor
    · rintro ⟨S, hS, hQ⟩
      choose T hT hT' using hQ
      refine ⟨Sieve.bind S.arrows T, J.bind_covering hS hT, ?_⟩
      rintro B h ⟨Y, g, f, H, hg, rfl⟩
      exact hT' f H g hg
    · rintro ⟨S, hS, hQ⟩
      exact ⟨S, hS, fun B f hf => ⟨⊤, J.top_mem B, fun B' g _ => hQ (g ≫ f) (S.downward_closed hf g)⟩⟩
  · refine ⟨Discrete PUnit, inferInstance, ⊥, ⟨⟨PUnit.unit⟩⟩,
      fun A => ⟨⊤, GrothendieckTopology.top_mem _ A, fun _ _ _ => trivial⟩, ?_⟩
    rintro hP
    obtain ⟨B, -, X, t, e, -, he⟩ := hP ⟨PUnit.unit⟩
    have hsieve : ∀ S : Sieve B, S = ⊥ ∨ S = ⊤ := by
      intro S
      by_cases h : S (𝟙 B)
      · exact Or.inr ((Sieve.id_mem_iff_eq_top).mp h)
      · left
        ext Y f
        obtain ⟨⟨⟩⟩ := Y
        obtain ⟨⟨⟩⟩ := B
        have : f = 𝟙 _ := Subsingleton.elim _ _
        subst this
        simp only [Sieve.bot_apply, iff_false]
        exact h
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · have hb := (he ⊥).2 fun y => isEmptyElim y
      rw [GrothendieckTopology.bot_covering] at hb
      exact (show (⊥ : Sieve B) (𝟙 B) from hb.symm ▸ (show (⊤ : Sieve B) (𝟙 B) from trivial))
    · let s0 : @OpenSieve X t := ⟨∅, fun _ _ _ h => h⟩
      let s1 : @OpenSieve X t := ⟨{⊥}, fun U V hUV hV => by
        simp only [Set.mem_singleton_iff] at hV ⊢
        subst hV; exact le_bot_iff.mp hUV⟩
      let s2 : @OpenSieve X t := ⟨Set.univ, fun _ _ _ _ => trivial⟩
      have test (a b : @OpenSieve X t) (U : TopologicalSpace.Opens X)
          (ha : U ∉ a.val) (hb : U ∈ b.val) : a ≠ b := fun h => ha (h ▸ hb)
      have h01 := test s0 s1 ⊥ (fun h => h) rfl
      have h02 := test s0 s2 ⊥ (fun h => h) trivial
      have h12 := test s1 s2 ⊤ (fun (h : (⊤ : TopologicalSpace.Opens X) = ⊥) =>
        show False from (show x ∈ (⊥ : TopologicalSpace.Opens X) from
          h ▸ (show x ∈ (⊤ : TopologicalSpace.Opens X) from trivial))) trivial
      have inj := e.symm.injective
      rcases hsieve (e.symm s0) with a | a <;> rcases hsieve (e.symm s1) with b | b <;>
        rcases hsieve (e.symm s2) with c | c
      all_goals first
        | exact h01 (inj (a.trans b.symm))
        | exact h02 (inj (a.trans c.symm))
        | exact h12 (inj (b.trans c.symm))
