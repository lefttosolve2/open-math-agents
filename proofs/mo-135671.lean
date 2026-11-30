import OMAStatements.S_mo_135671

open Filter OMA.S_mo_135671

theorem OMA.solution : type_of% @OMA.S_mo_135671.main := by
  intro q hq hq₁ t
  have hnorm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq₁
  have hsucc (j : ℕ) : (q : ℂ) * (q : ℂ) ^ j = (q : ℂ) ^ (j + 1) :=
    (pow_succ' _ _).symm
  have hfactor (j : ℕ) : (1 : ℂ) - (q : ℂ) ^ (j + 1) ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have hlt : ‖(q : ℂ) ^ (j + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hnorm (Nat.succ_ne_zero _)
    rw [← heq, norm_one] at hlt
    exact (lt_irrefl 1) hlt
  have hpoch (n : ℕ) : poch q q n ≠ 0 := by
    unfold poch
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => by simpa only [hsucc] using hfactor j)
  have hzero (n : ℕ) : poch 0 q n = 1 := by simp [poch]
  have hseries : phi21 q q 0 q (t * (q : ℂ)) =
      ∑' n : ℕ, (t * (q : ℂ)) ^ n * poch q q n := by
    unfold phi21
    apply tsum_congr
    intro n
    rw [hzero, one_mul, mul_div_cancel_right₀ _ (hpoch n), mul_comm]
  rw [hseries]
  have hbound (n : ℕ) : ‖poch q q n‖ ≤ 1 := by
    rw [poch, norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => ?_)
    have hqj : q ^ (j + 1) ≤ 1 :=
      pow_le_one₀ hq.le hq₁.le
    rw [hsucc, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hqj)]
    linarith [pow_nonneg hq.le (j + 1)]
  constructor
  · intro hsum
    let f (j : ℕ) : ℂ := -(q : ℂ) ^ (j + 1)
    have hsmall : Summable fun j => ‖f j‖ := by
      simpa [f, norm_pow] using
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg (q : ℂ)) hnorm)
    have hne : (∏' j, (1 + f j)) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable
        (fun j => by simpa [f, sub_eq_add_neg] using hfactor j) hsmall
    have hlim : Tendsto (fun n => poch q q n) atTop (nhds (∏' j, (1 + f j))) := by
      simpa only [poch, f, hsucc, sub_eq_add_neg] using
        (multipliable_one_add_of_summable hsmall).hasProd.tendsto_prod_nat
    have hpow : Tendsto (fun n : ℕ => (t * (q : ℂ)) ^ n) atTop (nhds 0) := by
      have hdiv := hsum.summable.tendsto_atTop_zero.div hlim hne
      have hcancel :
          ((fun n : ℕ => (t * (q : ℂ)) ^ n * poch q q n) / (fun n => poch q q n)) =
            (fun n => (t * (q : ℂ)) ^ n) := by
        funext n
        exact mul_div_cancel_right₀ _ (hpoch n)
      simpa only [hcancel, zero_div] using hdiv
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hpow
  · intro hz
    apply Summable.hasSum
    apply Summable.of_norm_bounded (g := fun n => ‖t * (q : ℂ)‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg _) hz)
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hbound n)
