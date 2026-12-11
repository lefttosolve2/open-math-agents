import OMAStatements.S_mo_410600

open Filter Topology Finset

private theorem gammaSeq_linear (y : ℂ) (hy : y ≠ 0) (N : ℕ) :
    y * Complex.GammaSeq y N =
      (N : ℂ) ^ y / ∏ j ∈ Icc 1 N, (1 + y / (j : ℂ)) := by
  have hr : range (N + 1) = insert 0 (Icc 1 N) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hf : (∏ j ∈ Icc 1 N, (j : ℂ)) = (N.factorial : ℂ) := by
    rw [← Nat.cast_prod, ← Ico_add_one_right_eq_Icc, prod_Ico_id_eq_factorial]
  have hd : (∏ j ∈ Icc 1 N, (y + (j : ℂ))) =
      (N.factorial : ℂ) * ∏ j ∈ Icc 1 N, (1 + y / (j : ℂ)) := by
    rw [← hf, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have hj' : (j : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hj).1)
    field_simp
    ring
  have hf' : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  rw [Complex.GammaSeq, hr, prod_insert (by simp), Nat.cast_zero, add_zero, hd, mul_div_assoc']
  rw [mul_comm y, mul_assoc, ← mul_assoc y, mul_comm (N.factorial : ℂ) y,
    mul_comm (y * (N.factorial : ℂ)) (∏ j ∈ Icc 1 N, (1 + y / (j : ℂ))),
    mul_div_mul_right _ _ (mul_ne_zero hy hf')]

private theorem cubic_factor (w x : ℂ) (hw : w ^ 3 = 1) (hs : w ^ 2 + w + 1 = 0)
    (j : ℕ) :
    (1 + x / (j : ℂ)) * (1 + w * x / (j : ℂ)) * (1 + w ^ 2 * x / (j : ℂ)) =
      1 + x ^ 3 / (j : ℂ) ^ 3 := by
  rw [← div_pow, mul_div_assoc, mul_div_assoc]
  let t := x / (j : ℂ)
  change (1 + t) * (1 + w * t) * (1 + w ^ 2 * t) = 1 + t ^ 3
  linear_combination (t + t ^ 2) * hs + (t ^ 2 + t ^ 3) * hw

private theorem gamma_pole_factor (y : ℂ) (hy : Complex.Gamma (1 + y) = 0) :
    ∃ j : ℕ, 1 ≤ j ∧ 1 + y / (j : ℂ) = 0 := by
  obtain ⟨k, hk⟩ := (Complex.Gamma_eq_zero_iff _).mp hy
  refine ⟨k + 1, by omega, ?_⟩
  have hj : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hy' : y = -((k + 1 : ℕ) : ℂ) := by push_cast; linear_combination hk
  rw [hy', neg_div, div_self hj, add_neg_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_410600.main := by
  intro x
  let w := Complex.exp (2 * Real.pi * Complex.I / 3)
  change Tendsto (fun N : ℕ => ∏ n ∈ Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3)) atTop
    (𝓝 (Complex.Gamma (1 + x) * Complex.Gamma (1 + w * x) *
      Complex.Gamma (1 + w ^ 2 * x))⁻¹)
  by_cases hx : x = 0
  · subst x
    simp [Complex.Gamma_one]
  have hw : IsPrimitiveRoot w 3 := by
    simpa [w] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hw3 : w ^ 3 = 1 := hw.pow_eq_one
  have hw1 : w ≠ 1 := by
    intro h
    have hd := hw.dvd_of_pow_eq_one 1 (by simp [h])
    omega
  have hw0 : w ≠ 0 := by simp [w, Complex.exp_ne_zero]
  have hs : w ^ 2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w - 1) * (w ^ 2 + w + 1) = 0 by
      linear_combination hw3)).resolve_left
    exact sub_ne_zero.mpr hw1
  let G := Complex.Gamma (1 + x) * Complex.Gamma (1 + w * x) *
    Complex.Gamma (1 + w ^ 2 * x)
  let P := fun N : ℕ => ∏ n ∈ Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3)
  change Tendsto P atTop (𝓝 G⁻¹)
  by_cases hG : G = 0
  · have hpole : Complex.Gamma (1 + x) = 0 ∨ Complex.Gamma (1 + w * x) = 0 ∨
        Complex.Gamma (1 + w ^ 2 * x) = 0 := by
      simpa [G, mul_eq_zero, or_assoc] using hG
    have hf : ∃ j : ℕ, 1 ≤ j ∧ 1 + x ^ 3 / (j : ℂ) ^ 3 = 0 := by
      rcases hpole with h | h | h
      · obtain ⟨j, hj, hz⟩ := gamma_pole_factor _ h
        exact ⟨j, hj, by rw [← cubic_factor w x hw3 hs, hz, zero_mul, zero_mul]⟩
      · obtain ⟨j, hj, hz⟩ := gamma_pole_factor _ h
        exact ⟨j, hj, by rw [← cubic_factor w x hw3 hs, hz, mul_zero, zero_mul]⟩
      · obtain ⟨j, hj, hz⟩ := gamma_pole_factor _ h
        exact ⟨j, hj, by rw [← cubic_factor w x hw3 hs, hz, mul_zero]⟩
    obtain ⟨j, hj, hz⟩ := hf
    rw [hG, inv_zero]
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [eventually_ge_atTop j] with N hN
    exact (Finset.prod_eq_zero (mem_Icc.mpr ⟨hj, hN⟩) hz).symm
  · have hlimit (y : ℂ) (hy : y ≠ 0) :
        Tendsto (fun N : ℕ => y * Complex.GammaSeq y N) atTop (𝓝 (Complex.Gamma (1 + y))) := by
      rw [add_comm, Complex.Gamma_add_one y hy]
      exact (Complex.GammaSeq_tendsto_Gamma y).const_mul y
    have ht := ((hlimit x hx).mul (hlimit (w * x) (mul_ne_zero hw0 hx))).mul
      (hlimit (w ^ 2 * x) (mul_ne_zero (pow_ne_zero _ hw0) hx))
    have hinv : Tendsto (fun N => (P N)⁻¹) atTop (𝓝 G) := by
      refine ht.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      have he : x + w * x + w ^ 2 * x = 0 := by linear_combination x * hs
      simp only [gammaSeq_linear x hx, gammaSeq_linear (w * x) (mul_ne_zero hw0 hx),
        gammaSeq_linear (w ^ 2 * x) (mul_ne_zero (pow_ne_zero _ hw0) hx), ← mul_div_mul_comm,
        ← Complex.cpow_add _ _ hN', he, Complex.cpow_zero, ← Finset.prod_mul_distrib,
        cubic_factor w x hw3 hs, P, one_div]
    simpa only [Function.comp_apply, inv_inv] using hinv.inv₀ hG
