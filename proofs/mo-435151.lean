import OMAStatements.S_mo_435151

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  have scale (u : Fin (k + 1) → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (h : ∀ i ∈ S, 0 ≤ ∑ j, u j * x i j) :
      ∀ i ∈ S, 0 ≤ ∑ j, (c * u j) * x i j := by
    intro i hi
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_nonneg hc (h i hi)
  constructor
  · rintro ⟨u, hu, hs⟩
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra! h
      simp [h] at hu
    let c := |u j|⁻¹
    have hc : 0 < c := inv_pos.mpr (abs_pos.mpr hj)
    refine ⟨j, fun l => c * u l, ?_, scale u c hc.le hs⟩
    rcases lt_or_gt_of_ne hj with h | h
    · right
      dsimp [c]
      rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hj]
    · left
      simp [c, abs_of_pos h, hj]
  · rintro ⟨j, v, hj, hs⟩
    let L := ∑ l, v l ^ 2
    have hL : 0 < L := by
      have h := Finset.single_le_sum (f := fun l => v l ^ 2)
        (fun l _ => sq_nonneg (v l)) (Finset.mem_univ j)
      rcases hj with h₁ | h₁ <;> norm_num [h₁] at h <;> linarith
    let c := (Real.sqrt L)⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 hL)
    refine ⟨fun l => c * v l, ?_, scale v c hc.le hs⟩
    simp only [mul_pow, ← Finset.mul_sum]
    change c ^ 2 * L = 1
    rw [show c ^ 2 = L⁻¹ by simp [c, inv_pow, Real.sq_sqrt hL.le]]
    exact inv_mul_cancel₀ hL.ne'
