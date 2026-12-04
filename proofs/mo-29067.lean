import OMAStatements.S_mo_29067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  obtain ⟨a, ha⟩ := hsurj 0
  obtain ⟨b, hb⟩ := hsurj 1
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    exact one_ne_zero ha
  have key : ∀ lo hi : X, lo < hi → False := by
    intro lo hi hlt
    have hopen : IsOpen (f ⁻¹' {f lo}) := (isOpen_discrete {f lo}).preimage hf
    have hmem : f ⁻¹' {f lo} ∈ nhds lo := hopen.mem_nhds (Set.mem_singleton (f lo))
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hmem ⟨hi, hlt⟩
    obtain ⟨c, hc1, hc2⟩ := exists_between hu
    have hfc : f c = f lo := hsub ⟨hc1.le, hc2⟩
    exact hc1.ne' (hinj hfc)
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · exact key b a h
