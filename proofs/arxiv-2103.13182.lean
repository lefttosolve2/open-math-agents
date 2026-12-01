import OMAStatements.S_arxiv_2103_13182

open OMA.S_arxiv_2103_13182

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_13182.main := by
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · intro k
    obtain ⟨a, ha⟩ := Int.even_mul_succ_self d
    obtain ⟨b, hb⟩ := Int.even_mul_pred_self k
    refine ⟨a - b, ?_⟩
    have ha' : (d : ℚ) * ((d : ℚ) + 1) = (a : ℚ) + a := by exact_mod_cast ha
    have hb' : (k : ℚ) * ((k : ℚ) - 1) = (b : ℚ) + b := by exact_mod_cast hb
    push_cast
    unfold bound
    nlinarith only [ha', hb']
  · intro i hi j hj hij
    have h₁ : (0 : ℚ) < (j : ℚ) - i := by exact sub_pos.mpr (by exact_mod_cast hij)
    have hi' : (1 : ℚ) ≤ i := by exact_mod_cast hi.1
    have h := mul_pos h₁ (show 0 < (j : ℚ) + i - 1 by linarith)
    unfold bound
    nlinarith only [h]
  · intro k hk hkd
    have hd' : (4 : ℚ) ≤ d := by exact_mod_cast hd
    have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
    have hden : 0 < (d : ℚ) + k - 2 := by linarith
    apply (div_le_iff₀ hden).2
    have h := mul_nonneg hden.le (show 0 ≤ (k : ℚ) - 1 by linarith)
    unfold bound
    push_cast
    nlinarith only [h]
