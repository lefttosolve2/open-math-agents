import OMAStatements.S_arxiv_2408_09589

open scoped BigOperators
open OMA.S_arxiv_2408_09589

private theorem total_weight {n k : ℕ} (hk : 0 < k) (E : Finset (Finset (Fin n)))
    (hu : ∀ e ∈ E, e.card = k) {w : Finset (Fin n) → ℝ} (hw : FractionalPerfect E w) :
    ∑ e ∈ E, w e = (n : ℝ) / k := by
  have hcount (e : Finset (Fin n)) (he : e ∈ E) :
      (∑ v : Fin n, if v ∈ e then w e else 0) = (k : ℝ) * w e := by
    have hs : Finset.univ.filter (fun v => v ∈ e) = e := by ext; simp
    rw [← Finset.sum_filter, hs, Finset.sum_const, nsmul_eq_mul, hu e he]
  have h : (n : ℝ) = (k : ℝ) * ∑ e ∈ E, w e := by
    calc
      (n : ℝ) = ∑ v : Fin n, ∑ e ∈ E, if v ∈ e then w e else 0 := by
        simp [hw.2]
      _ = ∑ e ∈ E, ∑ v : Fin n, if v ∈ e then w e else 0 := Finset.sum_comm
      _ = (k : ℝ) * ∑ e ∈ E, w e := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hcount
  exact (eq_div_iff (by positivity : (k : ℝ) ≠ 0)).2 (by simpa [mul_comm] using h.symm)

private theorem log_comparison {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    -(a * Real.log a) ≤ -(a * Real.log b) + (b - a) := by
  rcases ha.eq_or_lt with he | hp
  · simp [← he, hb.le]
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hp)) ha
    have hs : a * (b / a - 1) = b - a := by
      field_simp
    rw [Real.log_div hb.ne' hp.ne', hs] at h
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09589.main := by
  intro n k hn hk E hu w hw C hC hd
  have hk' : 0 < k := by omega
  let N : ℝ := (n : ℝ) ^ (k - 1)
  have hN : 0 < N := by dsimp [N]; positivity
  let L := (C * N)⁻¹
  let U := C / N
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hwpos (e) (he : e ∈ E) : 0 < w e := hL.trans_le (hd e he).1
  have hmass := total_weight hk' E hu hw
  have hmax : hypergraphEntropy E ≤ -(Real.log L * ((n : ℝ) / k)) := by
    apply csSup_le
    · exact ⟨entropy E w, ⟨⟨w, hw⟩, rfl⟩⟩
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      have hm := total_weight hk' E hu hz
      calc
        entropy E z ≤ ∑ e ∈ E, (-(z e * Real.log (w e)) + (w e - z e)) :=
          Finset.sum_le_sum fun e he => log_comparison (hz.1 e he) (hwpos e he)
        _ = ∑ e ∈ E, -(z e * Real.log (w e)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hmass, hm, sub_self, add_zero]
        _ ≤ ∑ e ∈ E, -(z e * Real.log L) := by
          exact Finset.sum_le_sum fun e he => neg_le_neg
            (mul_le_mul_of_nonneg_left (Real.log_le_log hL (hd e he).1) (hz.1 e he))
        _ = -(Real.log L * ((n : ℝ) / k)) := by
          simp_rw [mul_comm (z _) (Real.log L)]
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hm]
  have hlower : -(Real.log U * ((n : ℝ) / k)) ≤ entropy E w := by
    calc
      _ = ∑ e ∈ E, -(w e * Real.log U) := by
        simp_rw [mul_comm (w _) (Real.log U)]
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hmass]
      _ ≤ _ := Finset.sum_le_sum fun e he => neg_le_neg
        (mul_le_mul_of_nonneg_left (Real.log_le_log (hwpos e he) (hd e he).2) (hw.1 e he))
  have hlog : Real.log U - Real.log L = 2 * Real.log C := by
    dsimp [L, U]
    rw [Real.log_div hC.ne' hN.ne', Real.log_inv, Real.log_mul hC.ne' hN.ne']
    ring
  calc
    _ ≤ -(Real.log L * ((n : ℝ) / k)) - -(Real.log U * ((n : ℝ) / k)) :=
      sub_le_sub hmax hlower
    _ = (2 * Real.log C / k) * n := by
      rw [show -(Real.log L * ((n : ℝ) / k)) - -(Real.log U * ((n : ℝ) / k)) =
        (Real.log U - Real.log L) * ((n : ℝ) / k) by ring, hlog]
      ring
