import OMAStatements.S_arxiv_2103_13182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_13182.main := by
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rcases Int.even_or_odd (d + k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m * (d - k + 1), ?_⟩
      have h : (d : ℚ) + k = m + m := by exact_mod_cast hm
      unfold OMA.S_arxiv_2103_13182.bound
      push_cast
      rw [h]
      ring
    · refine ⟨(d + k) * (d - m), ?_⟩
      have h : (d : ℚ) + k = 2 * m + 1 := by exact_mod_cast hm
      unfold OMA.S_arxiv_2103_13182.bound
      push_cast
      have h2 : (d : ℚ) - k + 1 = 2 * ((d : ℚ) - m) := by linarith
      rw [h2]
      ring
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    unfold OMA.S_arxiv_2103_13182.bound
    have h1 : (1 : ℚ) ≤ a := by exact_mod_cast ha.1
    have h2 : (a : ℚ) < b := by exact_mod_cast hab
    have h3 : (1 : ℚ) ≤ b := by exact_mod_cast hb.1
    have key : ((d : ℚ) + b) * ((d : ℚ) - b + 1) < ((d : ℚ) + a) * ((d : ℚ) - a + 1) := by
      nlinarith [mul_pos (sub_pos.mpr h2) (show (0:ℚ) < a + b - 1 by linarith)]
    linarith
  · intro k hk1 hk2
    unfold OMA.S_arxiv_2103_13182.bound
    push_cast
    have hk1' : (2 : ℚ) ≤ k := by exact_mod_cast hk1
    have hk2' : (k : ℚ) ≤ d - 2 := by exact_mod_cast hk2
    have hpos : (0 : ℚ) < (d : ℚ) + k - 2 := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg (show (0:ℚ) ≤ k - 1 by linarith) hpos.le]
