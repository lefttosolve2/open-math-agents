import OMAStatements.S_arxiv_2111_01770
import Mathlib

open OMA

lemma odd_coeff (j : ℕ) (hj : ¬ Even j) :
    OMA.S_arxiv_2111_01770.rightSquare (2 * j + 1) j = 0 := by
  simp [OMA.S_arxiv_2111_01770.rightSquare, hj]
  intro h
  grind

lemma even_coeff (j : ℕ) (hj : Even j) :
    OMA.S_arxiv_2111_01770.rightSquare (2 * j + 1) j = 1 := by
  rcases hj with ⟨k, rfl⟩
  have ha : 2 * (k + k) + 1 - (k + k) = (k + k) + 1 := by omega
  have hi : k + k ≤ 2 * (k + k) + 1 := by omega
  simp [OMA.S_arxiv_2111_01770.rightSquare, ha, hi]
  have htwo : (1 + 1 : ZMod 2) = 0 := by decide
  rw [show (k : ZMod 2) + k = (1 + 1) * k by ring, htwo]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main := by
  constructor
  · intro j
    simp [OMA.S_arxiv_2111_01770.rightSquare]
  · intro j hj
    constructor
    · intro c hc
      constructor
      · intro _; rfl
      · by_cases he : Even j
        · have hc0 := hc he
          rw [hc0]
          simp [OMA.S_arxiv_2111_01770.towerDifferential, he, even_coeff j he]
        · simp [OMA.S_arxiv_2111_01770.towerDifferential, he, odd_coeff j he]
    · intro z hz hdz
      by_cases he : Even j
      · have hz1 : z.1 = 0 := by
          have hh := congrArg Prod.snd hdz
          simpa [OMA.S_arxiv_2111_01770.towerDifferential, he, even_coeff j he] using hh
        refine ⟨0, ⟨fun _ => rfl, ?_⟩, ?_⟩
        · refine ⟨z.2, ?_⟩
          rw [OMA.S_arxiv_2111_01770.towerDifferential]
          ext <;> simp [he, even_coeff j he, hz1]
        · intro c hc; exact hc.1 he
      · have hz2 : z.2 = 0 := hz he
        refine ⟨z.1, ⟨fun hje => (he hje).elim, ?_⟩, ?_⟩
        · refine ⟨0, ?_⟩
          rw [OMA.S_arxiv_2111_01770.towerDifferential]
          simp [he, hz2]
          grind
        · intro c hc
          have hh := congrArg Prod.fst hc.2.choose_spec
          simpa [OMA.S_arxiv_2111_01770.towerDifferential, he] using hh.symm
