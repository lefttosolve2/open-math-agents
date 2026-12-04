import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

open OMA.S_wpc_entropy_influence_conjecture

private lemma extreme_layer {n : ℕ} (S : Finset (Fin n))
    (h : S.card = 0 ∨ S.card = n) :
    Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
  classical
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hTS
    rcases h with hS | hS
    · exact (Finset.card_eq_zero.mp (hTS.trans hS)).trans (Finset.card_eq_zero.mp hS).symm
    · have hT := T.eq_univ_of_card (by simpa using hTS.trans hS)
      have hU := S.eq_univ_of_card (by simpa using hS)
      exact hT.trans hU.symm
  · rintro rfl
    rfl

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 := by
  classical
  rintro ⟨K, hK⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / Real.log 2, ?_⟩
  intro n f
  let w (S : Finset (Fin n)) : ℝ := fourier f S ^ 2
  let W (k : ℕ) : ℝ := ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = k), w T
  let E (S : Finset (Fin n)) : ℝ := w S * Real.log (W S.card / w S)
  let interior := Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n)
  -- The extreme levels each have one atom and hence zero conditional entropy.
  have hlevels : (∑ S ∈ interior, E S) = ∑ S : Finset (Fin n), E S := by
    apply Finset.sum_subset (Finset.subset_univ interior)
    intro S _ hnot
    have hcard : S.card ≤ n := by simpa using S.card_le_univ
    have hnot' : ¬ (1 ≤ S.card ∧ S.card < n) := by simpa [interior] using hnot
    have hext : S.card = 0 ∨ S.card = n := by omega
    have hW : W S.card = w S := by
      change (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card), w T) = w S
      rw [extreme_layer S hext, Finset.sum_singleton]
    change w S * Real.log (W S.card / w S) = 0
    rw [hW]
    by_cases hz : w S = 0 <;> simp [hz]
  have hbound : (∑ S ∈ interior, E S) ≤ (K : ℝ) * totalInfluence f := by
    by_cases hn : 2 ≤ n
    · exact hK n hn f
    · have hempty : interior = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hS
        have h : 1 ≤ S.card ∧ S.card < n := (Finset.mem_filter.mp hS).2
        omega
      have hI : 0 ≤ totalInfluence f := by
        unfold totalInfluence
        exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      simpa [hempty] using (mul_nonneg (Nat.cast_nonneg K) hI)
  change (∑ S : Finset (Fin n), w S * Real.logb 2 (W S.card / w S)) ≤ _
  calc
    _ = (∑ S : Finset (Fin n), E S) / Real.log 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by simp only [E, Real.logb, mul_div_assoc]
    _ = (∑ S ∈ interior, E S) / Real.log 2 := by rw [hlevels]
    _ ≤ ((K : ℝ) * totalInfluence f) / Real.log 2 := div_le_div_of_nonneg_right hbound hlog.le
    _ = ((K : ℝ) / Real.log 2) * totalInfluence f := by ring
