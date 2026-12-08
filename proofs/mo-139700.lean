import OMAStatements.S_mo_139700

open OMA.S_mo_139700

theorem OMA.solution : type_of% @OMA.S_mo_139700.main := by
  intro n θ c
  have equality (x : ℝ) : (1 + Real.cos x) ^ 2 = 4 ↔ ∃ k : ℤ, x = 2 * Real.pi * k := by
    have h : (1 + Real.cos x) ^ 2 = 4 ↔ Real.cos x = 1 := by
      constructor
      · intro h
        nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x]
      · grind
    rw [h, Real.cos_eq_one_iff]
    grind
  have bound (p : Fin n × Fin n) : (1 + Real.cos (θ p.1 - θ p.2)) ^ 2 ≤ 4 := by
    nlinarith [Real.cos_le_one (θ p.1 - θ p.2), Real.neg_one_le_cos (θ p.1 - θ p.2)]
  unfold P
  simp only [sub_self, Real.cos_zero, show (1 + 1 : ℝ) ^ 2 = 4 by norm_num]
  refine ⟨Finset.sum_le_sum (fun p _ => bound p),
    (Finset.sum_eq_sum_iff_of_le (fun p _ => bound p)).trans ⟨?_, ?_⟩⟩
  · intro h i j
    apply (equality _).mp
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h (i, j) (by simp [hij])
    · norm_num
    · rw [← neg_sub, Real.cos_neg]
      exact h (j, i) (by simp [hij])
  · simp_all
