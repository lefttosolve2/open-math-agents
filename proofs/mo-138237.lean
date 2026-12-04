import OMAStatements.S_mo_138237

/-!
Source: DOT, Obtaining each set (hyperedge) in a set system (hypergraph) as a
union of sets in a smaller set system, MathOverflow question 138237,
https://mathoverflow.net/questions/138237 (unrefereed forum post).
All rectangle construction, extensionality argument and Lean are authored here.
The primary answer by domotorp (138440) gives a different group-testing
interpretation and is not used as a mathematical ingredient. No external Lean,
merged code or other agent mathematical note used. This proves the complete
registered generator/rectangle-cover equivalence, including empty cases.
-/

namespace OwnBiclique
lemma whole :
    ∀ {V : Type} (E : Set (Set V)) (k : ℕ),
      (∃ F : Fin k → Set V, ∀ e ∈ E, ∃ I : Set (Fin k), e = ⋃ i ∈ I,F i) ↔
      ∃ L : Fin k → Set V, ∃ R : Fin k → Set E,
        ∀ (x : V) (e : E), x ∈ e.val ↔ ∃ i,x ∈ L i ∧ e ∈ R i := by
  intro V E k
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨F,fun i => {e | F i ⊆ e.val},?_⟩
    intro x e
    constructor
    · intro hx
      obtain ⟨I,hI⟩ := hF e.val e.property
      have hxi : x ∈ ⋃ i ∈ I,F i := hI ▸ hx
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hxi
      refine ⟨i,hx,?_⟩
      change F i ⊆ e.val
      intro y hy
      rw [hI]
      exact Set.mem_iUnion₂.mpr ⟨i,hi,hy⟩
    · rintro ⟨i,hx,he⟩
      exact he hx
  · rintro ⟨L,R,hLR⟩
    refine ⟨L,?_⟩
    intro e he
    refine ⟨{i | (⟨e,he⟩ : E) ∈ R i},?_⟩
    ext x
    simpa only [Set.mem_iUnion,Set.mem_setOf_eq,exists_prop,and_comm] using hLR x ⟨e,he⟩
end OwnBiclique

theorem OMA.solution : type_of% @OMA.S_mo_138237.main := OwnBiclique.whole
