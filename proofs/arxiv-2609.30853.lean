import OMAStatements.S_arxiv_2609_30853
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hnon h0 hrec n
  have hpow : (2 : ℝ)^(-20 : ℤ) = (1 / 2 : ℝ)^20 := by
    rw [zpow_neg]
    norm_num
  have he0 : e 0 ≤ (1 / 2 : ℝ)^20 := by
    simpa [hpow] using h0
  have hsmall : ∀ k, e k ≤ (1 / 8 : ℝ) := by
    intro k
    induction k with
    | zero =>
        have ht : (1 / 2 : ℝ)^20 ≤ (1 / 8 : ℝ) := by norm_num
        exact le_trans he0 ht
    | succ k ih =>
        have hr := hrec k
        have hn := hnon k
        have hs : e k ≤ (1 / 8 : ℝ) := ih
        have hsq : e k ^ 2 ≤ (1 / 8 : ℝ) * e k := by
          nlinarith
        have hhalf : (1 / 2 : ℝ) * e k ≤ (1 / 16 : ℝ) := by
          nlinarith
        nlinarith
  have hbound : ∀ k, e k ≤ e 0 * (1 / 2 : ℝ)^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hr := hrec k
        have hs := hsmall k
        have hn := hnon k
        have hstep : e (k + 1) ≤ (1 / 2 : ℝ) * e k := by
          have hsq : e k ^ 2 ≤ (1 / 8 : ℝ) * e k := by nlinarith
          nlinarith
        have hmul : (1 / 2 : ℝ) * e k ≤ (1 / 2 : ℝ) * (e 0 * (1 / 2 : ℝ)^k) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        have hpowstep : (1 / 2 : ℝ) * (e 0 * (1 / 2 : ℝ)^k) =
            e 0 * (1 / 2 : ℝ)^(k + 1) := by ring
        rw [hpowstep] at hmul
        exact le_trans hstep hmul
  simpa [mul_comm] using hbound n
