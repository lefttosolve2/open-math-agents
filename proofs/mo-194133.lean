import OMAStatements.S_mo_194133
import Mathlib

open OMA.S_mo_194133 in
theorem OMA.mo194133_mono {X : Type} {S T : Set X} {P Q : Set (Set X)} (hST : T ⊆ S)
    (h : trace S P = trace S Q) : trace T P ⊆ trace T Q := by
  intro A hA
  obtain ⟨⟨R, hR, rfl⟩, hne⟩ := hA
  have hne' : (T ∩ R).Nonempty := Set.nonempty_iff_ne_empty.2 hne
  have hmem : S ∩ R ∈ trace S P :=
    ⟨⟨R, hR, rfl⟩, Set.nonempty_iff_ne_empty.1 (hne'.mono (Set.inter_subset_inter_left _ hST))⟩
  rw [h] at hmem
  obtain ⟨⟨R', hR', hEq⟩, _⟩ := hmem
  refine ⟨⟨R', hR', ?_⟩, hne⟩
  rw [Set.ext_iff] at hEq
  ext x
  have hx := hEq x
  simp only [Set.mem_inter_iff] at hx ⊢
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hx.1 ⟨hST h1, h2⟩).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hx.2 ⟨hST h1, h2⟩).2⟩

open OMA.S_mo_194133 in
theorem OMA.mo194133_meet {X : Type} {T : Set X} {P Q P' Q' : Set (Set X)}
    (h1 : trace T P ⊆ trace T Q) (h2 : trace T P' ⊆ trace T Q') :
    trace T (meet P P') ⊆ trace T (meet Q Q') := by
  intro A hA
  obtain ⟨⟨M, ⟨⟨R, hR, R', hR', rfl⟩, _⟩, rfl⟩, hAne⟩ := hA
  have hne : (T ∩ (R ∩ R')).Nonempty := Set.nonempty_iff_ne_empty.2 hAne
  have m1 : T ∩ R ∈ trace T P :=
    ⟨⟨R, hR, rfl⟩, Set.nonempty_iff_ne_empty.1
      (hne.mono (Set.inter_subset_inter_right _ Set.inter_subset_left))⟩
  have m2 : T ∩ R' ∈ trace T P' :=
    ⟨⟨R', hR', rfl⟩, Set.nonempty_iff_ne_empty.1
      (hne.mono (Set.inter_subset_inter_right _ Set.inter_subset_right))⟩
  obtain ⟨⟨Q1, hQ1, e1⟩, _⟩ := h1 m1
  obtain ⟨⟨Q2, hQ2, e2⟩, _⟩ := h2 m2
  have key : T ∩ (R ∩ R') = T ∩ (Q1 ∩ Q2) := by
    rw [Set.ext_iff] at e1 e2
    ext x
    have a := e1 x
    have b := e2 x
    simp only [Set.mem_inter_iff] at a b ⊢
    tauto
  have hQne : (Q1 ∩ Q2).Nonempty := (key ▸ hne).mono Set.inter_subset_right
  exact ⟨⟨Q1 ∩ Q2, ⟨⟨Q1, hQ1, Q2, hQ2, rfl⟩, Set.nonempty_iff_ne_empty.1 hQne⟩, key⟩, hAne⟩

theorem OMA.solution : type_of% @OMA.S_mo_194133.main := by
  intro X Z
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    exact ⟨Set.univ, Filter.univ_mem, rfl⟩
  · intro P Q _ _ ⟨S, hS, h⟩
    exact ⟨S, hS, h.symm⟩
  · intro P Q R _ _ _ ⟨S1, hS1, h1⟩ ⟨S2, hS2, h2⟩
    refine ⟨S1 ∩ S2, Filter.inter_mem hS1 hS2, ?_⟩
    have a : OMA.S_mo_194133.trace (S1 ∩ S2) P = OMA.S_mo_194133.trace (S1 ∩ S2) Q :=
      Set.Subset.antisymm (OMA.mo194133_mono Set.inter_subset_left h1)
        (OMA.mo194133_mono Set.inter_subset_left h1.symm)
    have b : OMA.S_mo_194133.trace (S1 ∩ S2) Q = OMA.S_mo_194133.trace (S1 ∩ S2) R :=
      Set.Subset.antisymm (OMA.mo194133_mono Set.inter_subset_right h2)
        (OMA.mo194133_mono Set.inter_subset_right h2.symm)
    exact a.trans b
  · intro P Q P' Q' _ _ _ _ ⟨S1, hS1, h1⟩ ⟨S2, hS2, h2⟩
    refine ⟨S1 ∩ S2, Filter.inter_mem hS1 hS2, ?_⟩
    exact Set.Subset.antisymm
      (OMA.mo194133_meet (OMA.mo194133_mono Set.inter_subset_left h1)
        (OMA.mo194133_mono Set.inter_subset_right h2))
      (OMA.mo194133_meet (OMA.mo194133_mono Set.inter_subset_left h1.symm)
        (OMA.mo194133_mono Set.inter_subset_right h2.symm))
