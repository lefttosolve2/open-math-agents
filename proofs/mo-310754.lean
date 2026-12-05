import OMAStatements.S_mo_310754

/-!
# Proof of OMA.S_mo_310754.main

If `X k = 2` for some `k`, then `k ≥ 1` because `X 0 = 0`. Evaluating the recurrence at
`t = k - 1` cancels the second term and yields `X (k + 1) = 2 * √α`. Then by induction on `j`,
`X (k + j) = 2 * (√α) ^ j` for all `j : ℕ`, since at every step
`X (k + j + 1)² - α * X (k + j)² = 0`. Because `0 ≤ √α < 1`, `X (k + j) → 0` as `j → ∞`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 _ hrec ⟨k, hk2⟩
  have hk_ne : k ≠ 0 := by
    intro h0
    subst h0
    linarith
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne)).symm
  have hstep1 : X (k + 1) = 2 * Real.sqrt α := by
    have h := hrec (k - 1)
    have hk_add : (k - 1) + 1 = k := hk_eq.symm
    have hk_add2 : (k - 1) + 2 = k + 1 := by omega
    rw [hk_add2, hk_add, hk2] at h
    rw [h]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, add_zero]
    rw [Real.sqrt_mul hα0.le, Real.sqrt_sq (by norm_num), mul_comm]
  have hpow : ∀ j : ℕ, X (k + j) = 2 * Real.sqrt α ^ j ∧ X (k + j + 1) = 2 * Real.sqrt α ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      exact ⟨by simpa using hk2, by simpa using hstep1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec (k + j)
      have hadd2 : k + (j + 1) + 1 = k + j + 2 := by omega
      rw [hadd2, h, ih.1, ih.2]
      have hcancel : (2 * Real.sqrt α ^ (j + 1)) ^ 2 - α * (2 * Real.sqrt α ^ j) ^ 2 = 0 := by
        have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
        calc
          (2 * Real.sqrt α ^ (j + 1)) ^ 2 - α * (2 * Real.sqrt α ^ j) ^ 2
              = 4 * (Real.sqrt α ^ j) ^ 2 * (Real.sqrt α ^ 2 - α) := by
                rw [pow_succ']
                ring
          _ = 0 := by rw [hsq, sub_self, mul_zero]
      rw [hcancel, zero_mul, zero_div, add_zero]
      have harg : α * (2 * Real.sqrt α ^ (j + 1)) ^ 2 = (2 * Real.sqrt α ^ (j + 2)) ^ 2 := by
        calc
          α * (2 * Real.sqrt α ^ (j + 1)) ^ 2
              = Real.sqrt α ^ 2 * (2 * Real.sqrt α ^ (j + 1)) ^ 2 := by
                rw [Real.sq_sqrt hα0.le]
          _ = (2 * (Real.sqrt α ^ (j + 1) * Real.sqrt α)) ^ 2 := by ring
          _ = (2 * Real.sqrt α ^ (j + 2)) ^ 2 := by
                rw [← pow_succ]
      rw [harg, Real.sqrt_sq (by positivity)]
  rw [← Filter.tendsto_add_atTop_iff_nat k]
  have hfun : (fun j : ℕ => X (j + k)) = fun j : ℕ => 2 * Real.sqrt α ^ j :=
    funext fun j => by rw [add_comm]; exact (hpow j).1
  rw [hfun]
  have hsqrt_nonneg : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hsqrt_lt : Real.sqrt α < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hα0.le hα1
  have htend : Filter.Tendsto (fun j : ℕ => Real.sqrt α ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hsqrt_nonneg hsqrt_lt
  simpa only [mul_zero] using htend.const_mul 2
