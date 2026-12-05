import OMAStatements.S_mo_310754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 hX1 hrec ⟨k, hk⟩
  have hk1 : k ≠ 0 := by
    rintro rfl
    rw [hX0] at hk
    norm_num at hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ α = s ^ 2 :=
    ⟨Real.sqrt α, Real.sqrt_nonneg α, (Real.sq_sqrt hα0.le).symm⟩
  have hs1 : s < 1 := by
    by_contra h
    push_neg at h
    nlinarith
  have key : ∀ j, X (m + 1 + j) = 2 * s ^ j ∧ X (m + 1 + j + 1) = 2 * s ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hk, ?_⟩
      have h := hrec m
      rw [show m + 1 + 0 + 1 = m + 2 from rfl, h, hk]
      have e : s ^ 2 * (2 : ℝ) ^ 2 + ((2 : ℝ) ^ 2 - s ^ 2 * X m ^ 2) * (2 - 2) ^ 2 / 2 ^ 2
          = (2 * s ^ (0 + 1)) ^ 2 := by ring
      rw [e, Real.sqrt_sq (by positivity)]
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have h := hrec (m + 1 + j)
      rw [show m + 1 + (j + 1) + 1 = m + 1 + j + 2 from rfl, h, h2, h1]
      have e : s ^ 2 * (2 * s ^ (j + 1)) ^ 2 + ((2 * s ^ (j + 1)) ^ 2 - s ^ 2 * (2 * s ^ j) ^ 2)
          * (2 - 2 * s ^ (j + 1)) ^ 2 / (2 * s ^ (j + 1)) ^ 2 = (2 * s ^ (j + 1 + 1)) ^ 2 := by
        ring
      rw [e, Real.sqrt_sq (by positivity)]
  have hlim : Filter.Tendsto (fun j => X (j + (m + 1))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j : ℕ => 2 * s ^ j) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).const_mul 2
    refine h1.congr fun j => ?_
    rw [add_comm]
    exact ((key j).1).symm
  exact (Filter.tendsto_add_atTop_iff_nat (m + 1)).mp hlim
