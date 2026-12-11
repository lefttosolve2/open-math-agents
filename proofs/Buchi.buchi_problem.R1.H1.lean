import OMAReductions.R_Buchi_buchi_problem_R1

-- Step Buchi.buchi_problem.R1.H1: hypothesis H1 of reduction Buchi.buchi_problem.R1
-- Credit: @theopavlove
-- H1 := ∃ M : ℕ, 2 ≤ M ∧ ∀ x a : ℤ, 0 < x → 0 < a →
--     ¬ (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a))

/-- With `M = 2` the shift `a` cannot be positive: two square roots of `x ^ 2 + a` and
`(x + 1) ^ 2 + a` would differ by at most one, since their squares differ by `2 * x + 1`,
and the gap of consecutive squares is already `2 * |p| + 1 > 2 * x + 1`. -/
private lemma buchi_no_two (x a p q : ℤ) (hx : 0 < x) (ha : 0 < a)
    (hp : p * p = x ^ 2 + a) (hq : q * q = (x + 1) ^ 2 + a) : False := by
  have hdiff : q * q = p * p + (2 * x + 1) := by
    rw [hq, hp]; ring
  have hpgt : x ^ 2 < p * p := by
    rw [hp]; linarith
  have hqgt : p * p < q * q := by
    rw [hdiff]; linarith
  have hlt : |p| < |q| := by
    rw [← sq_lt_sq]
    simpa [sq] using hqgt
  have hge : |p| + 1 ≤ |q| := by omega
  have hsq : (|p| + 1) ^ 2 ≤ q * q := by
    have h2 : (|p| + 1) ^ 2 ≤ |q| ^ 2 := by
      nlinarith [hge, abs_nonneg q, abs_nonneg p]
    calc (|p| + 1) ^ 2 ≤ |q| ^ 2 := h2
      _ = q * q := by rw [sq_abs]; ring
  have hple : |p| ≤ x := by
    nlinarith [hsq, hdiff, sq_abs p]
  have hxlt : x < |p| := by
    have h2 : x ^ 2 < |p| ^ 2 := by nlinarith [hp, ha, sq_abs p]
    have h3 : |x| < |(|p|)| := sq_lt_sq.mp h2
    rw [abs_of_pos hx, abs_abs] at h3
    exact h3
  omega

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R1.H1 := by
  refine ⟨2, by norm_num, ?_⟩
  intro x a hx ha hs
  have h0 : IsSquare (x ^ 2 + a) := by simpa using hs 0 (by norm_num)
  have h1 : IsSquare ((x + 1) ^ 2 + a) := by simpa using hs 1 (by norm_num)
  obtain ⟨p, hp⟩ := h0
  obtain ⟨q, hq⟩ := h1
  exact buchi_no_two x a p q hx ha hp.symm hq.symm
