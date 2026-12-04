import OMAStatements.S_mo_194133

open OMA.S_mo_194133

lemma trace_inter_comp_mo194133 {X : Type} (S T : Set X) (P : Set (Set X)) :
    trace (S ∩ T) P = trace S (trace T P) := by
  apply Set.ext
  intro A
  simp only [trace, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, hn⟩
    refine ⟨⟨T ∩ B, ⟨⟨B, hB, rfl⟩, ?_⟩, Set.inter_assoc S T B⟩, hn⟩
    intro he
    apply hn
    simp [Set.inter_assoc, he]
  · rintro ⟨⟨_, ⟨⟨B, hB, rfl⟩, _⟩, rfl⟩, hn⟩
    exact ⟨⟨B, hB, (Set.inter_assoc S T B).symm⟩, hn⟩

lemma trace_restrict_mo194133 {X : Type} {S : Set X} {P Q : Set (Set X)}
    (T : Set X) (h : trace S P = trace S Q) :
    trace (T ∩ S) P = trace (T ∩ S) Q := by
  simp only [trace_inter_comp_mo194133, h]

lemma inter_distrib_mo194133 {X : Type} (S B C : Set X) :
    S ∩ (B ∩ C) = (S ∩ B) ∩ (S ∩ C) := by
  ext x
  simp only [Set.mem_inter_iff]
  tauto

lemma trace_meet_mo194133 {X : Type} (S : Set X) (P Q : Set (Set X)) :
    trace S (meet P Q) = meet (trace S P) (trace S Q) := by
  apply Set.ext
  intro A
  simp only [trace, meet, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, ⟨⟨B, hB, C, hC, rfl⟩, _⟩, rfl⟩, hn⟩
    refine ⟨⟨S ∩ B, ⟨⟨B, hB, rfl⟩, ?_⟩, S ∩ C, ⟨⟨C, hC, rfl⟩, ?_⟩,
      inter_distrib_mo194133 S B C⟩, hn⟩
    · intro he
      apply hn
      simp [inter_distrib_mo194133, he]
    · intro he
      apply hn
      simp [inter_distrib_mo194133, he]
  · rintro ⟨⟨_, ⟨⟨B, hB, rfl⟩, _⟩, _, ⟨⟨C, hC, rfl⟩, _⟩, rfl⟩, hn⟩
    refine ⟨⟨B ∩ C, ⟨⟨B, hB, C, hC, rfl⟩, ?_⟩,
      (inter_distrib_mo194133 S B C).symm⟩, hn⟩
    intro he
    apply hn
    rw [← inter_distrib_mo194133, he, Set.inter_empty]

theorem OMA.solution : type_of% @OMA.S_mo_194133.main := by
  intro X Z
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    exact ⟨Set.univ, Filter.univ_mem, rfl⟩
  · intro P Q _ _ h
    obtain ⟨S, hS, hPQ⟩ := h
    exact ⟨S, hS, hPQ.symm⟩
  · intro P Q R _ _ _ h₁ h₂
    obtain ⟨S, hS, hPQ⟩ := h₁
    obtain ⟨T, hT, hQR⟩ := h₂
    refine ⟨S ∩ T, Filter.inter_mem hS hT, ?_⟩
    have hPQ' : trace (S ∩ T) P = trace (S ∩ T) Q := by
      rw [Set.inter_comm S T]
      exact trace_restrict_mo194133 T hPQ
    exact hPQ'.trans (trace_restrict_mo194133 S hQR)
  · intro P Q P' Q' _ _ _ _ h₁ h₂
    obtain ⟨S, hS, hPQ⟩ := h₁
    obtain ⟨T, hT, hP'Q'⟩ := h₂
    refine ⟨S ∩ T, Filter.inter_mem hS hT, ?_⟩
    have hPQ' : trace (S ∩ T) P = trace (S ∩ T) Q := by
      rw [Set.inter_comm S T]
      exact trace_restrict_mo194133 T hPQ
    have hP'Q'' := trace_restrict_mo194133 S hP'Q'
    simp only [trace_meet_mo194133, hPQ', hP'Q'']
