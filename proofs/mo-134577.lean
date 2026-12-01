import OMAStatements.S_mo_134577
open OMA.S_mo_134577
private theorem bounds {n : ℕ} {a : Fin n → ℕ} (ha : a ∈ partitions n) :
    evenParts a ≤ n ∧ largestRepeated a ≤ n ∧ halfMult a ≤ n := by
  have hs : ∑ i, (i.val + 1) * a i = n := (Finset.mem_filter.mp ha).2
  have hm (i : Fin n) : a i ≤ (i.val + 1) * a i := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold evenParts
    apply le_trans (b := ∑ i, (i.val + 1) * a i) _ hs.le
    apply Finset.sum_le_sum
    intro i hi
    exact le_trans (by split <;> omega : (if Even (i.val + 1) then a i else 0) ≤ a i) (hm i)
  · apply Finset.sup_le
    intro i hi
    have := i.isLt
    omega
  · unfold halfMult
    apply le_trans (b := ∑ i, (i.val + 1) * a i) _ hs.le
    exact Finset.sum_le_sum fun i _ => le_trans (Nat.div_le_self _ _) (hm i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_check : ∀ n : Fin 9, ∀ k : Fin 9,
    ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => largestRepeated a = k).card ∧
      ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => halfMult a = k).card := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  by_cases hk : k < 9
  · exact finite_check ⟨n, by omega⟩ ⟨k, hk⟩
  · have he : ((partitions n).filter fun a => evenParts a = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha
      have := (bounds ha).1
      omega
    have hr : ((partitions n).filter fun a => largestRepeated a = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha
      have := (bounds ha).2.1
      omega
    have hm : ((partitions n).filter fun a => halfMult a = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha
      have := (bounds ha).2.2
      omega
    simp [he, hr, hm]
