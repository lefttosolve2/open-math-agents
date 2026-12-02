import OMAStatements.S_mo_435151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu, hS⟩
    have hex : ∃ j, u j ≠ 0 := by
      by_contra hne
      have h0 : ∀ j, u j = 0 := fun j => by_contra fun hj => hne ⟨j, hj⟩
      simp [h0] at hu
    obtain ⟨j, hj⟩ := hex
    have hpos : 0 < |u j| := abs_pos.mpr hj
    refine ⟨j, fun l => u l / |u j|, ?_, ?_⟩
    · show u j / |u j| = 1 ∨ u j / |u j| = -1
      rcases abs_cases (u j) with ⟨h1, _⟩ | ⟨h1, _⟩
      · left
        rw [h1]
        exact div_self hj
      · right
        rw [h1, div_neg, div_self hj]
    · intro i hi
      have h2 := hS i hi
      have e : ∑ l, u l / |u j| * x i l = (∑ l, u l * x i l) / |u j| := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [e]
      exact div_nonneg h2 hpos.le
  · rintro ⟨j, v, hv, hS⟩
    have hN1 : 1 ≤ ∑ l, v l ^ 2 := by
      have h1 : v j ^ 2 = 1 := by rcases hv with h | h <;> rw [h] <;> norm_num
      calc (1 : ℝ) = v j ^ 2 := h1.symm
        _ ≤ ∑ l, v l ^ 2 :=
          Finset.single_le_sum (f := fun l => v l ^ 2) (fun l _ => sq_nonneg (v l)) (Finset.mem_univ j)
    have hN : 0 < ∑ l, v l ^ 2 := lt_of_lt_of_le one_pos hN1
    have hs : 0 < Real.sqrt (∑ l, v l ^ 2) := Real.sqrt_pos.mpr hN
    refine ⟨fun l => v l / Real.sqrt (∑ l, v l ^ 2), ?_, ?_⟩
    · have e : ∑ l, (v l / Real.sqrt (∑ l, v l ^ 2)) ^ 2
          = (∑ l, v l ^ 2) / (Real.sqrt (∑ l, v l ^ 2)) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        rw [div_pow]
      rw [e, Real.sq_sqrt hN.le, div_self (ne_of_gt hN)]
    · intro i hi
      have e : ∑ l, v l / Real.sqrt (∑ l, v l ^ 2) * x i l
          = (∑ l, v l * x i l) / Real.sqrt (∑ l, v l ^ 2) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [e]
      exact div_nonneg (hS i hi) hs.le
