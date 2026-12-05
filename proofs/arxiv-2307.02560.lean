import OMAStatements.S_arxiv_2307_02560

open OMA.S_arxiv_2307_02560

namespace OMA.P_arxiv_2307_02560

end OMA.P_arxiv_2307_02560

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_02560.main) := by
  intro h
  obtain ⟨gamma, -, hl⟩ := h ℂ 1 3 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨he, hle⟩ := hl.1
  simp only [Nat.sub_eq_zero_of_le (show 1 ≤ 3 by norm_num), Finset.range_zero, Finset.sum_empty] at hle
  have h2 : hilbertRing 1 ((3 : ℕ) + (gamma : ℤ)) = 4 + gamma := by
    have : (0 : ℤ) ≤ (3 : ℕ) + (gamma : ℤ) := by positivity
    simp only [hilbertRing, if_pos this, Nat.choose_one_right]
    omega
  rw [h2] at hle
  push_cast at hle
  omega
