import OMAStatements.S_mo_510714

open CategoryTheory OMA.S_mo_510714

variable {C : Type*} [Category C] [Fintype C] [DecidableEq C]
  [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)]

theorem memS (G : C) (p : ParallelPair C) :
    G ∈ witnessSources p ↔ ∃ h : G ⟶ p.1, h ≫ p.2.2.1 ≠ h ≫ p.2.2.2 := by
  simp [witnessSources]

theorem memT (G : C) (p : ParallelPair C) :
    G ∈ witnessTargets p ↔ ∃ h : p.2.1 ⟶ G, p.2.2.1 ≫ h ≠ p.2.2.2 ≫ h := by
  simp [witnessTargets]

theorem OMA.solution : type_of% @OMA.S_mo_510714.main := by
  intro C _ _ _ _ _ G
  constructor
  · rw [generators, Finset.mem_inf, isSeparator_def]
    constructor
    · intro h X Y f g hfg
      by_contra hne
      obtain ⟨u, hu⟩ := (memS G ⟨X, Y, f, g⟩).1 (h _ (by simp [distinctPairs, hne]))
      exact hu (hfg u)
    · intro h p hp
      refine (memS G p).2 ?_
      by_contra! hne
      exact (by simpa [distinctPairs] using hp : p.2.2.1 ≠ p.2.2.2) (h _ _ hne)
  · rw [cogenerators, Finset.mem_inf, isCoseparator_def]
    constructor
    · intro h X Y f g hfg
      by_contra hne
      obtain ⟨u, hu⟩ := (memT G ⟨X, Y, f, g⟩).1 (h _ (by simp [distinctPairs, hne]))
      exact hu (hfg u)
    · intro h p hp
      refine (memT G p).2 ?_
      by_contra! hne
      exact (by simpa [distinctPairs] using hp : p.2.2.1 ≠ p.2.2.2) (h _ _ hne)
