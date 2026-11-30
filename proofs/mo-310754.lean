import OMAStatements.S_mo_310754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 _ hrec ⟨k, hk⟩
  set s := Real.sqrt α with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg α
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]; simpa using hα1
  have hαs : α = s ^ 2 := (Real.sq_sqrt hα0.le).symm
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; rw [hX0] at hk; norm_num at hk
    · exact h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsq : ∀ y : ℝ, 0 ≤ y → Real.sqrt (y ^ 2) = y := fun y hy => Real.sqrt_sq hy
  have key : ∀ j, X (m + 1 + j) = 2 * s ^ j ∧ X (m + 1 + j + 1) = 2 * s ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hk, ?_⟩
      have := hrec m
      rw [show m + 2 = m + 1 + 0 + 1 by ring, show m + 1 = m + 1 + 0 by ring] at this
      rw [this]
      simp only [add_zero] at hk ⊢
      rw [hk, hαs]
      rw [show s ^ 2 * 2 ^ 2 + (2 ^ 2 - s ^ 2 * X m ^ 2) * (2 - 2) ^ 2 / 2 ^ 2 = (2 * s ^ 1) ^ 2 by
        ring]
      exact hsq _ (by positivity)
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨by rw [← h2]; ring_nf, ?_⟩
      have := hrec (m + 1 + j)
      rw [show m + 1 + (j + 1) + 1 = m + 1 + j + 2 by ring, this,
        show m + 1 + j + 1 = m + 1 + (j + 1) by ring] at *
      rw [h2, h1, hαs]
      rw [show s ^ 2 * (2 * s ^ (j + 1)) ^ 2 +
          ((2 * s ^ (j + 1)) ^ 2 - s ^ 2 * (2 * s ^ j) ^ 2) * (2 - 2 * s ^ (j + 1)) ^ 2 /
            (2 * s ^ (j + 1)) ^ 2 = (2 * s ^ (j + 1 + 1)) ^ 2 by
        have : (2 * s ^ (j + 1)) ^ 2 - s ^ 2 * (2 * s ^ j) ^ 2 = 0 := by ring
        rw [this, zero_mul, zero_div, add_zero]; ring]
      exact hsq _ (by positivity)
  have ht : Filter.Tendsto (fun j => X (j + (m + 1))) Filter.atTop (nhds 0) := by
    have e : (fun j => X (j + (m + 1))) = fun j => 2 * s ^ j := by
      funext j; rw [add_comm]; exact (key j).1
    rw [e]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).const_mul 2
  exact (Filter.tendsto_add_atTop_iff_nat (m + 1)).1 ht
