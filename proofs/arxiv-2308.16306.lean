import OMAStatements.S_arxiv_2308_16306
import Mathlib

open OMA.S_arxiv_2308_16306

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16306.main := by
  intro ι _ B p m hB hpp hmm
  obtain ⟨hs, hd, ho⟩ := hB
  obtain ⟨np, hnp, hnpe⟩ := hd p
  have hmp : B m p = B p m := hs m p
  have hnone : contracted B p m none none = B p p := by
    simp only [contracted]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [contracted]
      rw [hs p, hs m]
    · simp only [contracted]
      rw [hs i.1 p, hs i.1 m]
    · simp only [contracted]
      exact hs _ _
  · intro i
    rcases i with _ | i
    · exact ⟨np, hnp, by rw [hnone]; exact hnpe⟩
    · exact hd i.1
  · intro i j hij
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · obtain ⟨a, ha⟩ := ho p j.1 (Ne.symm j.2.1)
      obtain ⟨b, hb⟩ := ho m j.1 (Ne.symm j.2.2)
      refine ⟨a + b, ?_⟩
      rw [hnone]
      simp only [contracted]
      rw [hmm] at hb
      push_cast
      linear_combination ha + hb
    · obtain ⟨a, ha⟩ := ho i.1 p i.2.1
      obtain ⟨b, hb⟩ := ho i.1 m i.2.2
      refine ⟨a + b, ?_⟩
      simp only [contracted]
      push_cast
      linear_combination ha + hb
    · have hne : i.1 ≠ j.1 := fun h => hij (by rw [Subtype.ext h])
      obtain ⟨a, ha⟩ := ho i.1 j.1 hne
      exact ⟨a, by simp only [contracted]; exact ha⟩
