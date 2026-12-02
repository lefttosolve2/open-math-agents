import OMAStatements.S_arxiv_2103_13182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_13182.main := by
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h : (2 : ℤ) ∣ d + k ∨ (2 : ℤ) ∣ d - k + 1 := by omega
    rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m * (d - k + 1), ?_⟩
      have hq : ((d : ℚ) + k) = 2 * m := by exact_mod_cast hm
      unfold OMA.S_arxiv_2103_13182.bound
      push_cast
      rw [hq]; ring
    · refine ⟨(d + k) * m, ?_⟩
      have hq : ((d : ℚ) - k + 1) = 2 * m := by exact_mod_cast hm
      unfold OMA.S_arxiv_2103_13182.bound
      push_cast
      rw [hq]; ring
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    unfold OMA.S_arxiv_2103_13182.bound
    have h1 : (a : ℚ) < b := by exact_mod_cast hab
    have h2 : (1 : ℚ) ≤ a := by exact_mod_cast ha.1
    nlinarith
  · intro k h2 h3
    have hk : (2 : ℚ) ≤ k := by exact_mod_cast h2
    have hk' : (k : ℚ) ≤ d - 2 := by exact_mod_cast h3
    have hd4 : (4 : ℚ) ≤ d := by exact_mod_cast hd
    have hp : (0 : ℚ) < (d : ℚ) + k - 2 := by linarith
    unfold OMA.S_arxiv_2103_13182.bound
    push_cast
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 (show (1:ℚ) ≤ k by linarith))]
