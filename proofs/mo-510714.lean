import OMAStatements.S_mo_510714
import Mathlib.Tactic

open CategoryTheory OMA.S_mo_510714

variable {C : Type*} [Category C] [Fintype C] [DecidableEq C]
  [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)]

theorem memWitnessSources (G : C) (p : ParallelPair C) :
    G ∈ witnessSources p ↔ ∃ h : G ⟶ p.1, h ≫ p.2.2.1 ≠ h ≫ p.2.2.2 := by
  unfold witnessSources
  rw [Finset.mem_image]
  exact ⟨fun ⟨⟨_, f⟩, hf, rfl⟩ => ⟨f, (Finset.mem_filter.mp hf).2⟩,
    fun ⟨f, hf⟩ => ⟨⟨G, f⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩⟩

theorem memWitnessTargets (G : C) (p : ParallelPair C) :
    G ∈ witnessTargets p ↔ ∃ h : p.2.1 ⟶ G, p.2.2.1 ≫ h ≠ p.2.2.2 ≫ h := by
  unfold witnessTargets
  rw [Finset.mem_image]
  exact ⟨fun ⟨⟨_, f⟩, hf, rfl⟩ => ⟨f, (Finset.mem_filter.mp hf).2⟩,
    fun ⟨f, hf⟩ => ⟨⟨G, f⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_510714.main := by
  intro C _ _ _ _ _ G
  constructor
  · rw [generators, Finset.mem_inf, isSeparator_def]
    constructor
    · intro h X Y f g hfg
      by_contra hne
      obtain ⟨u, hu⟩ := (memWitnessSources G ⟨X, Y, f, g⟩).1 (h _ (by simp [distinctPairs, hne]))
      exact hu (hfg u)
    · intro h p hp
      apply (memWitnessSources G p).2
      by_contra! hne
      exact (by simpa [distinctPairs] using hp : p.2.2.1 ≠ p.2.2.2) (h _ _ hne)
  · rw [cogenerators, Finset.mem_inf, isCoseparator_def]
    constructor
    · intro h X Y f g hfg
      by_contra hne
      obtain ⟨u, hu⟩ := (memWitnessTargets G ⟨X, Y, f, g⟩).1 (h _ (by simp [distinctPairs, hne]))
      exact hu (hfg u)
    · intro h p hp
      apply (memWitnessTargets G p).2
      by_contra! hne
      exact (by simpa [distinctPairs] using hp : p.2.2.1 ≠ p.2.2.2) (h _ _ hne)
