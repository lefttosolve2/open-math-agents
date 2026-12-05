import OMAStatements.S_mo_294987
import Mathlib

/-!
Part 1: a covering sieve of covering sieves binds to a covering sieve (`bind_covering`), and
conversely the maximal sieve shows that a locally true property is locally locally true.
Part 2: on the one-object discrete category with the trivial topology there are only two sieves,
while any space carries either a vacuous covering (empty space, forcing the empty sieve to be
covering) or at least three distinct open sieves, so no order isomorphism can exist.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_294987.main := by
  refine ⟨fun C _ J Q A => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨S, hS, hL⟩
    have hL' : ∀ ⦃B⦄ (f : B ⟶ A), S f →
        ∃ R : Sieve B, R ∈ J B ∧ ∀ ⦃B'⦄ (g : B' ⟶ B), R g → Q B' := hL
    choose R hR hRQ using hL'
    refine ⟨Sieve.bind S.arrows (fun _ f hf => R f hf),
      J.bind_covering hS (fun _ f hf => hR f hf), ?_⟩
    rintro B _ ⟨Y, g, f, hf, hg, rfl⟩
    exact hRQ f hf g hg
  · rintro ⟨S, hS, hQ⟩
    exact ⟨S, hS, fun B f hf =>
      ⟨⊤, J.top_mem B, fun _ g _ => hQ (g ≫ f) (S.downward_closed hf g)⟩⟩
  · refine ⟨Discrete PUnit.{1}, inferInstance, GrothendieckTopology.trivial _,
      ⟨⟨PUnit.unit⟩⟩, fun A => ⟨⊤, GrothendieckTopology.top_mem _ A, fun _ _ _ => trivial⟩, ?_⟩
    intro hP
    obtain ⟨⟨⟨⟩⟩, -, X, t, e, -, hcov⟩ := hP ⟨PUnit.unit⟩
    have F : ∀ S : Sieve (⟨PUnit.unit⟩ : Discrete PUnit.{1}), S = ⊥ ∨ S = ⊤ := by
      intro S
      by_cases h1 : S (𝟙 _)
      · exact Or.inr (Sieve.id_mem_iff_eq_top.mp h1)
      · refine Or.inl (bot_unique fun Y g hg => (h1 ?_).elim)
        obtain ⟨⟨⟩⟩ := Y
        rwa [Subsingleton.elim g (𝟙 _)] at hg
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      obtain ⟨s₁, hs₁⟩ : ∃ s : OMA.S_mo_294987.OpenSieve X, s.val = ∅ :=
        ⟨⟨∅, fun _ _ _ h => (Set.notMem_empty _ h).elim⟩, rfl⟩
      obtain ⟨s₂, hs₂⟩ : ∃ s : OMA.S_mo_294987.OpenSieve X, s.val = {⊥} :=
        ⟨⟨{⊥}, fun U V hUV hV => by
          rw [Set.mem_singleton_iff] at hV ⊢
          rw [hV] at hUV
          exact le_bot_iff.mp hUV⟩, rfl⟩
      obtain ⟨s₃, hs₃⟩ : ∃ s : OMA.S_mo_294987.OpenSieve X, s.val = Set.univ :=
        ⟨⟨Set.univ, fun _ _ _ _ => Set.mem_univ _⟩, rfl⟩
      have hne : (⊤ : TopologicalSpace.Opens X) ≠ ⊥ := by
        intro h
        have hx : x₀ ∈ ((⊤ : TopologicalSpace.Opens X) : Set X) := by
          rw [TopologicalSpace.Opens.coe_top]
          exact Set.mem_univ _
        rw [h, TopologicalSpace.Opens.coe_bot] at hx
        exact Set.notMem_empty _ hx
      have h12 : s₁ ≠ s₂ := by
        intro h
        have hm : (⊥ : TopologicalSpace.Opens X) ∈ s₂.val := by
          rw [hs₂]
          exact Set.mem_singleton _
        rw [← h, hs₁] at hm
        exact Set.notMem_empty _ hm
      have h13 : s₁ ≠ s₃ := by
        intro h
        have hm : (⊤ : TopologicalSpace.Opens X) ∈ s₃.val := by
          rw [hs₃]
          exact Set.mem_univ _
        rw [← h, hs₁] at hm
        exact Set.notMem_empty _ hm
      have h23 : s₂ ≠ s₃ := by
        intro h
        have hm : (⊤ : TopologicalSpace.Opens X) ∈ s₃.val := by
          rw [hs₃]
          exact Set.mem_univ _
        rw [← h, hs₂] at hm
        exact hne (Set.mem_singleton_iff.mp hm)
      rcases F (e.symm s₁) with h1 | h1 <;> rcases F (e.symm s₂) with h2 | h2 <;>
        rcases F (e.symm s₃) with h3 | h3 <;>
        first
        | exact h12 (e.symm.injective (h1.trans h2.symm))
        | exact h23 (e.symm.injective (h2.trans h3.symm))
        | exact h13 (e.symm.injective (h1.trans h3.symm))
    · have hb := (hcov ⊥).mpr (by
        intro x
        exact (hX ⟨x⟩).elim)
      rw [GrothendieckTopology.trivial_covering] at hb
      exact (Sieve.bot_apply _).mp (Sieve.id_mem_iff_eq_top.mpr hb)
