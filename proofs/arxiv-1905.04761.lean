import OMAStatements.S_arxiv_1905_04761
import Mathlib

/-!
(⇒) If s is a dual face, t = sᶜ is a nonempty non-face. Were card t ≤ j, t would lie in a
j-set, a face, so t would be a face by down-closure. Hence card t ≥ j + 1 and card s ≤ n - j - 1.
(⇐) If a j-set s were not a face, sᶜ would be a dual face of size n - j, contradicting the bound.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_04761.main := by
  intro V _ _ L _ j hj hjn
  constructor
  · intro h s hs
    obtain ⟨hne, hnot⟩ := hs
    have hcard : j + 1 ≤ sᶜ.card := by
      by_contra hlt
      have hle : sᶜ.card ≤ j := by omega
      obtain ⟨u, htu, -, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ sᶜ) hle
        (by rw [Finset.card_univ]; exact hjn)
      exact hnot (L.isRelLowerSet_faces.mem_of_le (h u hu) htu
        (Finset.nonempty_iff_ne_empty.mpr hne))
    have := Finset.card_compl s
    have := Finset.card_le_univ s
    omega
  · intro h s hs
    by_contra hns
    have hmem : sᶜ ∈ OMA.S_arxiv_1905_04761.dualFaces L :=
      ⟨by rw [compl_compl]; exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)),
        by rw [compl_compl]; exact hns⟩
    have h1 := h _ hmem
    have := Finset.card_compl s
    omega
