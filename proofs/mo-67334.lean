import OMAStatements.S_mo_67334
import Mathlib

open OMA.S_mo_67334 in
theorem OMA.solution : type_of% @OMA.S_mo_67334.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold CoversPairs V
    decide
  · intro F hF hC
    have key : ∀ x ∈ V, 2 ≤ (F.filter (fun b => x ∈ b)).card := by
      intro x hx
      by_contra hlt
      replace hlt := Nat.lt_of_not_le hlt
      have hsub : V ⊆ (F.filter (fun b => x ∈ b)).biUnion id := by
        intro y hy
        by_cases hxy : x = y
        · subst hxy
          obtain ⟨z, hz, hzx⟩ : ∃ z ∈ V, z ≠ x := by
            by_cases h1 : x = 1
            · exact ⟨2, by simp [V], by omega⟩
            · exact ⟨1, by simp [V], fun h => h1 h.symm⟩
          obtain ⟨b, hb, h1, -⟩ := hC x hx z hz hzx.symm
          exact Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨hb, h1⟩, h1⟩
        · obtain ⟨b, hb, h1, h2⟩ := hC x hx y hy hxy
          exact Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨hb, h1⟩, h2⟩
      have hcard := Finset.card_le_card hsub
      have hb := Finset.card_biUnion_le (s := F.filter (fun b => x ∈ b)) (t := id)
      have hV : V.card = 8 := by decide
      have hle : ∑ b ∈ F.filter (fun b => x ∈ b), (id b).card ≤
          (F.filter (fun b => x ∈ b)).card * 5 := by
        have := Finset.sum_le_card_nsmul (F.filter (fun b => x ∈ b)) (fun b => (id b).card) 5
          (fun b hb => le_of_eq (hF b (Finset.mem_filter.1 hb).1).1)
        simpa [smul_eq_mul] using this
      omega
    have hdc : ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card = ∑ b ∈ F, (V.filter (fun x => x ∈ b)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h1 : ∑ b ∈ F, (V.filter (fun x => x ∈ b)).card = F.card * 5 := by
      rw [Finset.sum_const_nat]
      intro b hb
      have : V.filter (fun x => x ∈ b) = b := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(hF b hb).2 h, h⟩⟩
      rw [this, (hF b hb).1]
    have h2 : V.card * 2 ≤ ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card := by
      have := Finset.card_nsmul_le_sum V (fun x => (F.filter (fun b => x ∈ b)).card) 2 key
      simpa [smul_eq_mul] using this
    have hV : V.card = 8 := by decide
    omega
  · unfold CoversPairs V
    decide
