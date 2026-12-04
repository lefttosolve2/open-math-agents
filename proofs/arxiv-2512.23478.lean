import OMAStatements.S_arxiv_2512_23478

open OMA.S_arxiv_2512_23478

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478.main := by
  classical
  intro V _ _ _ roots S hN α _ hα0 hex
  have hchain : IsChain (· ≤ ·) {P : Submodule ℂ V | P ∈ S ∧ α ∈ P} := by
    rintro P ⟨hPS, hPα⟩ Q ⟨hQS, hQα⟩ hPQ
    by_contra hcon
    push Not at hcon
    have hT : ({P, Q} : Finset (Submodule ℂ V)) ⊆ S := by
      intro R hR; simp at hR; rcases hR with rfl | rfl <;> assumption
    have hanti : ∀ A ∈ ({P, Q} : Finset (Submodule ℂ V)), ∀ B ∈ ({P, Q} : Finset (Submodule ℂ V)),
        A ≠ B → ¬ A ≤ B ∧ ¬ B ≤ A := by
      intro A hA B hB hAB
      simp at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hAB
      · exact ⟨hcon.1, hcon.2⟩
      · exact ⟨hcon.2, hcon.1⟩
      · exact absurd rfl hAB
    have hind := (hN {P, Q} hT hanti).1
    have hdisj : Disjoint P Q := by
      have := hind.pairwiseDisjoint (Finset.mem_coe.2 (Finset.mem_insert_self P {Q}))
        (Finset.mem_coe.2 (by simp)) hPQ
      exact this
    have : α ∈ P ⊓ Q := ⟨hPα, hQα⟩
    rw [hdisj.eq_bot] at this
    exact hα0 ((Submodule.mem_bot ℂ).1 this)
  refine ⟨hchain, ?_⟩
  set F := S.filter (fun P => α ∈ P) with hF
  have hFne : F.Nonempty := by
    obtain ⟨P, hP, hPα⟩ := hex; exact ⟨P, Finset.mem_filter.2 ⟨hP, hPα⟩⟩
  obtain ⟨P, hP⟩ := F.exists_minimal hFne
  have hPF' := Finset.mem_filter.1 hP.1
  have hleast : IsLeast {Q : Submodule ℂ V | Q ∈ S ∧ α ∈ Q} P := by
    refine ⟨hPF', fun Q hQ => ?_⟩
    by_cases hPQ : P = Q
    · exact hPQ ▸ le_rfl
    rcases hchain hPF' hQ hPQ with h | h
    · exact h
    · have hQF : Q ∈ F := Finset.mem_filter.2 hQ
      exact le_of_eq (le_antisymm (hP.2 hQF h) h)
  exact ⟨P, hleast, fun Q hQ => hQ.unique hleast⟩
