import OMAStatements.S_arxiv_2408_09589
import Mathlib

open OMA.S_arxiv_2408_09589

private lemma sum_weights {n k : ℕ} (hk : 2 ≤ k) {E : Finset (Finset (Fin n))}
    (hE : ∀ e ∈ E, e.card = k) {w : Finset (Fin n) → ℝ} (hw : FractionalPerfect E w) :
    ∑ e ∈ E, w e = (n : ℝ) / (k : ℝ) := by
  have hdouble : (k : ℝ) * ∑ e ∈ E, w e = (n : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ e ∈ E, (k : ℝ) * w e
        = ∑ e ∈ E, ∑ v : Fin n, (if v ∈ e then w e else 0) := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hE e he]
      _ = ∑ v : Fin n, ∑ e ∈ E, (if v ∈ e then w e else 0) := Finset.sum_comm
      _ = ∑ _v : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun v _ => hw.2 v
      _ = (n : ℝ) := by simp
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eq_div_of_mul_eq hk0 (by linarith)

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09589.main := by
  intro n k hn hk E hE w hw C hC hbounds
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ e ∈ E, w e = (n : ℝ) / (k : ℝ) := sum_weights hk hE hw
  have hw_pos : ∀ e ∈ E, 0 < w e := fun e he => lt_of_lt_of_le (by positivity) (hbounds e he).1
  have hlow : ((k - 1 : ℕ) * Real.log n - Real.log C) * ((n : ℝ) / (k : ℝ)) ≤ entropy E w := by
    rw [← hsum_w, Finset.mul_sum, entropy]
    refine Finset.sum_le_sum fun e he => ?_
    have hlog_le : Real.log (w e) ≤ Real.log C - (k - 1 : ℕ) * Real.log n := by
      have h1 := Real.log_le_log (hw_pos e he) (hbounds e he).2
      rw [Real.log_div hC.ne' (by positivity), Real.log_pow] at h1
      exact h1
    have hwnn : 0 ≤ w e := (hw_pos e he).le
    nlinarith
  have hup : ∀ w' : Finset (Fin n) → ℝ, FractionalPerfect E w' →
      entropy E w' ≤ ((k - 1 : ℕ) * Real.log n + Real.log C) * ((n : ℝ) / (k : ℝ)) := by
    intro w' hw'
    have hsum_w' : ∑ e ∈ E, w' e = (n : ℝ) / (k : ℝ) := sum_weights hk hE hw'
    have hgibbs : entropy E w' ≤ ∑ e ∈ E, -(w' e * Real.log (w e)) := by
      have hpt : ∀ e ∈ E, -(w' e * Real.log (w' e)) ≤ -(w' e * Real.log (w e)) + (w e - w' e) := by
        intro e he
        by_cases h0 : w' e = 0
        · simp [h0, (hw_pos e he).le]
        · have hpos' : 0 < w' e := lt_of_le_of_ne (hw'.1 e he) (Ne.symm h0)
          have hlog := Real.log_le_sub_one_of_pos (div_pos (hw_pos e he) hpos')
          rw [Real.log_div (hw_pos e he).ne' hpos'.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hpos'.le
          have hsimp : w' e * (w e / w' e - 1) = w e - w' e := by field_simp
          linarith
      have hsum_le := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_w, hsum_w', sub_self, add_zero] at hsum_le
      exact hsum_le
    refine hgibbs.trans ?_
    rw [← hsum_w', Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have hlog_ge : -(Real.log C + (k - 1 : ℕ) * Real.log n) ≤ Real.log (w e) := by
      have h1 := Real.log_le_log (by positivity) (hbounds e he).1
      rw [Real.log_inv, Real.log_mul hC.ne' (by positivity), Real.log_pow] at h1
      linarith
    have hwnn' : 0 ≤ w' e := hw'.1 e he
    nlinarith
  have hsup_le : hypergraphEntropy E ≤
      ((k - 1 : ℕ) * Real.log n + Real.log C) * ((n : ℝ) / (k : ℝ)) := by
    unfold hypergraphEntropy
    apply csSup_le
    · exact ⟨entropy E w, ⟨⟨w, hw⟩, rfl⟩⟩
    · rintro _ ⟨w', rfl⟩
      exact hup w'.1 w'.2
  have hdiff : hypergraphEntropy E - entropy E w ≤
      (2 * Real.log C) * ((n : ℝ) / (k : ℝ)) := by linarith
  linarith [show (2 * Real.log C) * ((n : ℝ) / (k : ℝ)) = (2 * Real.log C / (k : ℝ)) * (n : ℝ) by ring]
