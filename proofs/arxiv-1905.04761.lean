import OMAStatements.S_arxiv_1905_04761
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_04761.main := by
  intro V _ _ L _ j hj hjn
  constructor
  · intro h s hs
    rcases hs with ⟨hne, hmiss⟩
    have hc : s.card + sᶜ.card = Fintype.card V := by simp
    by_contra hn
    have hle : sᶜ.card ≤ j := by omega
    obtain ⟨u, hsu, hu⟩ := Finset.exists_superset_card_eq hle hjn
    exact hmiss ((L.isRelLowerSet_faces (h u hu)).2 hsu (Finset.nonempty_iff_ne_empty.mpr hne))
  · intro h s hs
    by_contra hnot
    have hne : s ≠ ∅ := by
      intro he
      simp [he] at hs
      omega
    have hd : sᶜ ∈ OMA.S_arxiv_1905_04761.dualFaces L := ⟨by simpa using hne, by simpa using hnot⟩
    have hi := h sᶜ hd
    have hc : s.card + sᶜ.card = Fintype.card V := by simp
    omega
