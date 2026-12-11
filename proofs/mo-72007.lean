import OMAStatements.S_mo_72007

open OMA.S_mo_72007

theorem OMA.solution : type_of% @OMA.S_mo_72007.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS _ f hf heq
    obtain ⟨U0, hU0⟩ := hS
    refine ⟨f U0, ⟨?_, fun U hU => heq U0 hU0 U hU⟩, ?_⟩
    · show ∀ p : Fin 3, some p ∈ ⋃₀ S → f U0 = 0
      intro p hp
      obtain ⟨U, hU, hpU⟩ := Set.mem_sUnion.mp hp
      rw [heq U0 hU0 U hU]
      exact (hf U hU : ∀ q : Fin 3, some q ∈ U → f U = 0) p hpU
    · rintro v ⟨_, hv⟩
      exact hv U0 hU0
  · intro s v
    exact Iff.rfl
  · intro i
    show A i = ∅ ∨ none ∈ A i
    exact Or.inr (by simp [A])
  · intro i
    show B i = ∅ ∨ none ∈ B i
    exact Or.inr (by simp [B, A])
  · apply Set.eq_univ_of_forall
    intro x
    simp only [Set.mem_iUnion]
    cases x with
    | none => exact ⟨0, by simp [A]⟩
    | some j =>
      refine ⟨j + 1, ?_⟩
      simp only [A, Set.mem_setOf_eq, ne_eq, Option.some.injEq]
      fin_cases j <;> decide
  · apply Set.eq_univ_of_forall
    intro x
    simp only [Set.mem_iUnion]
    cases x with
    | none => exact ⟨0, by simp [B, A]⟩
    | some j =>
      fin_cases j
      · exact ⟨1, by simp only [B, A, t, Set.mem_setOf_eq]; decide⟩
      · exact ⟨0, by simp only [B, A, t, Set.mem_setOf_eq]; decide⟩
      · exact ⟨0, by simp only [B, A, t, Set.mem_setOf_eq]; decide⟩
  · intro i x hx
    exact hx
  · refine ⟨fun _ _ _ => 1, ?_, ?_, ?_, ?_⟩
    · intro i j k hij hjk p hp
      have h1 := hp i (by simp)
      have h2 := hp j (by simp)
      have h3 := hp k (by simp)
      simp only [A, Set.mem_setOf_eq, ne_eq, Option.some.injEq, Fin.ext_iff] at h1 h2 h3
      rw [Fin.lt_def] at hij hjk
      have := p.isLt
      omega
    · intro i j k l hij hjk hkl
      exfalso
      rw [Fin.lt_def] at hij hjk hkl
      have := l.isLt
      omega
    · rintro ⟨b, hb, hz⟩
      have e01 : b 0 1 = 0 := hb 0 1 (by decide) 2 (by simp [A])
      have e02 : b 0 2 = 0 := hb 0 2 (by decide) 1 (by simp [A])
      have e12 : b 1 2 = 0 := hb 1 2 (by decide) 0 (by simp [A])
      have := hz 0 1 2 (by decide) (by decide)
      rw [e01, e02, e12] at this
      norm_num at this
    · intro i j k hij hjk
      exfalso
      rw [Fin.lt_def] at hij hjk
      have := k.isLt
      omega
