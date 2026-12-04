import OMAStatements.S_arxiv_2512_23478
import Mathlib

open OMA.S_arxiv_2512_23478

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478.main := by
  intro V _ _ _ roots S hN α hα hα0 hex
  have chain : IsChain (· ≤ ·) {P : Submodule ℂ V | P ∈ S ∧ α ∈ P} := by
    intro P hP Q hQ hPQ
    by_contra hc
    push_neg at hc
    have hsub : ({P, Q} : Finset (Submodule ℂ V)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hP.1
      · exact hQ.1
    have hanti : ∀ X ∈ ({P, Q} : Finset (Submodule ℂ V)), ∀ Y ∈ ({P, Q} : Finset (Submodule ℂ V)),
        X ≠ Y → ¬ X ≤ Y ∧ ¬ Y ≤ X := by
      intro X hX Y hY hXY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact absurd rfl hXY
      · exact hc
      · exact ⟨hc.2, hc.1⟩
      · exact absurd rfl hXY
    have hT := (hN {P, Q} hsub hanti).1
    have hd : Disjoint (id P) (id Q) :=
      hT.pairwiseDisjoint (by simp) (by simp) hPQ
    have hm : α ∈ P ⊓ Q := ⟨hP.2, hQ.2⟩
    rw [(show Disjoint P Q from hd).eq_bot] at hm
    exact hα0 ((Submodule.mem_bot ℂ).mp hm)
  refine ⟨chain, ?_⟩
  have hfin : {Q : Submodule ℂ V | Q ∈ S ∧ α ∈ Q}.Finite :=
    S.finite_toSet.subset (fun Q hQ => hQ.1)
  obtain ⟨P, hPS, hPα⟩ := hex
  obtain ⟨m, hm⟩ := hfin.exists_minimal ⟨P, hPS, hPα⟩
  have hleast : IsLeast {Q : Submodule ℂ V | Q ∈ S ∧ α ∈ Q} m := by
    refine ⟨hm.1, ?_⟩
    intro y hy
    by_cases hmy : m = y
    · rw [hmy]
    · rcases chain hm.1 hy hmy with h | h
      · exact h
      · exact hm.2 hy h
  exact ⟨m, hleast, fun y hy => hy.unique hleast⟩