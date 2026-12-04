import OMAStatements.S_arxiv_2404_11393
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11393.main := by
  intro V G Ω hconv T hne hpair
  classical
  by_cases hsub : (↑T : Set V) ⊆ Ω
  · exact ⟨hne, Or.inl hsub⟩
  · have hex : ∃ y ∈ T, y ∉ Ω := by
      by_contra hn
      apply hsub
      intro y hy
      by_contra hyΩ
      apply hn
      exact ⟨y, hy, hyΩ⟩
    obtain ⟨y, hyT, hyΩ⟩ := hex
    have hcl : G.IsClique (↑T : Set V) := by
      intro x hx z hz hxz
      by_cases hxy : x = y
      · subst x
        have hr := hpair hyT hz hxz
        rcases hr with h | h
        · exact h
        · exact False.elim (hyΩ h.1)
      by_cases hyz : y = z
      · subst z
        have hr := hpair hx hyT hxz
        rcases hr with h | h
        · exact h
        · exact False.elim (hyΩ h.2)
      have hxyrel := hpair hx hyT hxy
      have hyzrel := hpair hyT hz hyz
      have hxy' : G.Adj x y := by
        rcases hxyrel with h | h
        · exact h
        · exact False.elim (hyΩ h.2)
      have hyz' : G.Adj y z := by
        rcases hyzrel with h | h
        · exact h
        · exact False.elim (hyΩ h.1)
      by_contra hnot
      have hxzrel := hpair hx hz hxz
      rcases hxzrel with h | h
      · exact hnot h
      · exact hyΩ (hconv h.1 h.2 hxz hxy' hyz' hnot)
    exact ⟨hne, Or.inr hcl⟩
