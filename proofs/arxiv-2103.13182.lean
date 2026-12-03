import OMAStatements.S_arxiv_2103_13182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_13182.main := by
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have heven : Even ((d + k) * (d - k + 1)) := by
      rcases Int.even_or_odd (d + k) with h | h
      · exact h.mul_right _
      · refine Even.mul_left ?_ _
        rcases h with ⟨m, hm⟩
        refine ⟨m - k + 1, ?_⟩
        omega
    rcases heven with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    unfold OMA.S_arxiv_2103_13182.bound
    have hq : ((d : ℚ) + k) * ((d : ℚ) - k + 1) = (z : ℚ) + (z : ℚ) := by
      exact_mod_cast hz
    linarith
  · intro a ha b hb hab
    unfold OMA.S_arxiv_2103_13182.bound
    have ha1 : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha.1
    have hb1 : (a : ℚ) < (b : ℚ) := by exact_mod_cast hab
    nlinarith
  · intro k hk1 hk2
    unfold OMA.S_arxiv_2103_13182.bound
    have hdq : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hk1q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
    have hk2q : (k : ℚ) ≤ (d : ℚ) - 2 := by exact_mod_cast hk2
    have hpos : (0 : ℚ) < (d : ℚ) + (k : ℚ) - 2 := by linarith
    rw [div_le_iff₀ hpos]
    push_cast
    nlinarith
