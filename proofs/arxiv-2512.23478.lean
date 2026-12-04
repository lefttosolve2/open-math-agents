import OMAStatements.S_arxiv_2512_23478

namespace OMA.P_arxiv_2512_23478

open OMA.S_arxiv_2512_23478

private lemma exists_least_of_finset_chain {α : Type*} [PartialOrder α]
    (F : Finset α) (hF : F.Nonempty) (hc : IsChain (· ≤ ·) (F : Set α)) :
    ∃ P ∈ F, ∀ Q ∈ F, P ≤ Q := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hF).elim
  | @insert A F' hA ih =>
    rcases F'.eq_empty_or_nonempty with rfl | hF'_ne
    · exact ⟨A, Finset.mem_singleton_self A, fun Q hQ => by rw [Finset.mem_singleton.mp hQ]⟩
    · have hc' : IsChain (· ≤ ·) (F' : Set α) :=
        hc.mono fun _ hx => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))
      obtain ⟨P, hPF', hPmin⟩ := ih hF'_ne hc'
      have hne : A ≠ P := fun h => hA (h ▸ hPF')
      have hcomp := hc (Finset.mem_coe.mpr (Finset.mem_insert_self A F'))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hPF')) hne
      rcases hcomp with hAP | hPA
      · refine ⟨A, Finset.mem_insert_self A F', fun Q hQ => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQF'
        · exact le_rfl
        · exact hAP.trans (hPmin Q hQF')
      · refine ⟨P, Finset.mem_insert_of_mem hPF', fun Q hQ => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQF'
        · exact hPA
        · exact hPmin Q hQF'

theorem solution : type_of% @OMA.S_arxiv_2512_23478.main := by
  classical
  intro V _ _ _ roots S hNest α hα_roots hα_ne hcov
  have hchain : IsChain (· ≤ ·) {P : Submodule ℂ V | P ∈ S ∧ α ∈ P} := by
    intro P hP Q hQ hne
    by_contra hnot
    push Not at hnot
    obtain ⟨hPQ, hQP⟩ := hnot
    let T : Finset (Submodule ℂ V) := {P, Q}
    have hT_sub : T ⊆ S := by
      intro X hX
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact hP.1
      · exact hQ.1
    have hT_anti : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ¬ A ≤ B ∧ ¬ B ≤ A := by
      intro A hA B hB hAB
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hAB rfl).elim
      · exact ⟨hPQ, hQP⟩
      · exact ⟨hQP, hPQ⟩
      · exact (hAB rfl).elim
    have hsup := (hNest T hT_sub hT_anti).1
    have hdisj : Disjoint P Q := by
      have h1 := hsup (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self Q)))
        (Finset.mem_insert_self P {Q}) (Finset.notMem_singleton.mpr hne)
      simpa only [id_eq, Finset.sup_singleton] using h1
    have hmem : α ∈ P ⊓ Q := ⟨hP.2, hQ.2⟩
    rw [disjoint_iff.mp hdisj] at hmem
    exact hα_ne hmem
  refine ⟨hchain, ?_⟩
  let F : Finset (Submodule ℂ V) := S.filter fun P => α ∈ P
  have hF_ne : F.Nonempty := by
    obtain ⟨P, hPS, hPα⟩ := hcov
    exact ⟨P, Finset.mem_filter.mpr ⟨hPS, hPα⟩⟩
  have hF_eq : (F : Set (Submodule ℂ V)) = {P : Submodule ℂ V | P ∈ S ∧ α ∈ P} := by
    ext P; simp [F]
  obtain ⟨P, hPF, hPmin⟩ := exists_least_of_finset_chain F hF_ne (by rwa [hF_eq])
  have hP_least : IsLeast {Q : Submodule ℂ V | Q ∈ S ∧ α ∈ Q} P := by
    rw [← hF_eq]
    exact ⟨hPF, fun Q hQ => hPmin Q hQ⟩
  exact ⟨P, hP_least, fun P' hP' => hP'.unique hP_least⟩

end OMA.P_arxiv_2512_23478

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478.main :=
  OMA.P_arxiv_2512_23478.solution
