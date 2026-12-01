import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1_H1_R1.H2 := by
  classical
  intro k m n b hb s ⟨j, hj⟩ w
  obtain ⟨i, hi⟩ := hb j
  refine ⟨Finset.univ.filter (fun i => (b i).elim (fun _ => False) (fun j => j ∈ s)), ?_,
    fun i => (b i).elim id w, ?_⟩
  · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi, hj]⟩⟩
  · intro a i
    cases h : b i with
    | inl x => simp [h]
    | inr j => by_cases hj : j ∈ s <;> simp [h, hj]
