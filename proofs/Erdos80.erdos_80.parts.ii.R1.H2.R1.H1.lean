import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1_H2_R1

open Erdos80 Filter SimpleGraph Asymptotics

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1.H1 := by
  classical
  intro h c hc hquarter
  obtain ⟨M,hM,h⟩ := h c hc hquarter
  apply Asymptotics.IsBigO.of_bound (M : ℝ)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  obtain ⟨⟨G,dG,hG⟩,hupper⟩ := hn
  let S : Set ℕ := {m | ∃ H : SimpleGraph (Fin n), Admissible c H ∧ bookNumber H = m}
  have hG' : @Admissible c n G (fun a b => Classical.propDecidable (G.Adj a b)) := by
    have he : dG = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
    exact Eq.mp (congrArg (fun D => @Admissible c n G D) he) hG
  have hne : S.Nonempty := ⟨_, G, hG', rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  change ∃ H : SimpleGraph (Fin n), Admissible c H ∧ bookNumber H = sInf S at hmem
  obtain ⟨H,hH,heq⟩ := hmem
  have hf : f c n = sInf S := rfl
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp : (n : ℝ) < (2 : ℝ) ^ (M * f c n) := by
    rw [hf, ← heq]
    exact_mod_cast hupper H hH
  have hl := Real.log_le_log hnpos hp.le
  rw [Real.log_pow, Nat.cast_mul] at hl
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  change ‖Real.log (n : ℝ)‖ ≤ (M : ℝ) * ‖(f c n : ℝ)‖
  rw [Real.norm_of_nonneg (Real.log_nonneg hn1'), Real.norm_of_nonneg (show (0 : ℝ) ≤ (f c n : ℝ) by positivity)]
  exact hl.trans (by simpa using mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ (M : ℝ) * (f c n : ℝ) by positivity))
