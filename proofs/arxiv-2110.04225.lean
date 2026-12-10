import OMAStatements.S_arxiv_2110_04225
import Mathlib

open OMA.S_arxiv_2110_04225 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_04225.main := by
  intro r hr g hg a b c ha hb hc
  unfold IsColor at ha hb hc
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    unfold Admissible at h1 h2 h3 h4 h5 h6 h7
    have hbe : b % 2 = 0 := by have := h6 0 (by omega); omega
    have hae : a % 2 = 0 := by omega
    have hpar : ∀ i ≤ g, c i % 2 = c 0 % 2 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have := h7 i (by omega)
        have := ih (by omega)
        omega
    have hy : ∀ i ≤ g, b ≤ 2 * c i ∧ 2 * c i ≤ 2 * (r - 2) - b := by
      intro i hi
      rcases lt_or_eq_of_le hi with h | h
      · have := h6 i h
        omega
      · subst h
        omega
    refine ⟨hae, hbe, ?_, by omega, ?_, ?_⟩
    · rcases Int.emod_two_eq_zero_or_one (c 0) with h0 | h0
      · left
        intro i hi
        rw [hpar i hi, h0]
      · right
        intro i hi
        rw [hpar i hi, h0]
    · intro i hi
      have := h5 i hi
      have := h7 i hi
      have := hy (i + 1) (by omega)
      unfold ColorBounds
      omega
    · have := hy 0 (by omega)
      unfold ColorBounds
      omega
  · rintro ⟨hae, hbe, hcp, hab, hcb, hcg⟩
    unfold ColorBounds at hcb hcg
    have hpar : ∀ i ≤ g, c i % 2 = c 0 % 2 := by
      rcases hcp with h | h
      · intro i hi
        rw [h i hi, h 0 (by omega)]
      · intro i hi
        rw [h i hi, h 0 (by omega)]
    have hy : ∀ i ≤ g, b ≤ 2 * c i ∧ 2 * c i ≤ 2 * (r - 2) - b := by
      intro i hi
      rcases i with _ | i
      · omega
      · have := hcb i (by omega)
        omega
    unfold Admissible
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hpar g le_rfl
      omega
    · have := hy g le_rfl
      omega
    · have := hy g le_rfl
      have := hy 0 (by omega)
      have := hpar g le_rfl
      omega
    · intro i hi
      have := hcb i hi
      have := hpar i (by omega)
      have := hpar (i + 1) (by omega)
      omega
    · intro i hi
      have := hy i (by omega)
      omega
    · intro i hi
      have := hcb i hi
      have := hy i (by omega)
      have := hy (i + 1) (by omega)
      have := hpar i (by omega)
      have := hpar (i + 1) (by omega)
      omega
