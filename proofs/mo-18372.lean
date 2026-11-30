import OMAStatements.S_mo_18372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_18372.main := by
  intro k d _ A B hA hB hdisj hne hcol
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    apply hne
    rw [Finset.card_eq_zero.mp hA, Finset.card_eq_zero.mp hB]
  · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    unfold OMA.S_mo_18372.col at hcol
    rw [dif_pos hAne, dif_pos hBne] at hcol
    have ha := Finset.min'_mem A hAne
    have hb := Finset.min'_mem B hBne
    split_ifs at hcol with h1 h2 h2
    · have e : A.min' hAne = B.min' hBne := Fin.ext (by omega)
      rw [e] at ha
      exact Finset.disjoint_left.mp hdisj ha hb
    · omega
    · omega
    · have hsub : (A ∪ B).map Fin.valEmbedding ⊆ Finset.Ioo d (2 * k + d) := by
        intro x hx
        rw [Finset.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [Finset.mem_Ioo, Fin.valEmbedding_apply]
        refine ⟨?_, y.isLt⟩
        rcases Finset.mem_union.mp hy with hy | hy
        · have hle : A.min' hAne ≤ y := Finset.min'_le A y hy
          have : (A.min' hAne).val ≤ y.val := hle
          omega
        · have hle : B.min' hBne ≤ y := Finset.min'_le B y hy
          have : (B.min' hBne).val ≤ y.val := hle
          omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_union_of_disjoint hdisj, hA, hB, Nat.card_Ioo] at hc
      omega
