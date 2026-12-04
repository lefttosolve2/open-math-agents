import OMAStatements.S_arxiv_2509_03065

open OMA.S_arxiv_2509_03065 ProbabilityTheory

private noncomputable def pWeight (n : ℕ) : ℝ :=
  Real.exp (-(1 : ℝ)) * (1 : ℝ) ^ n / (n.factorial : ℝ)

private lemma descFactorial_mul_factorial (m k : ℕ) :
    (m + k).descFactorial k * m.factorial = (m + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.succ_descFactorial_succ, Nat.factorial_succ]
    calc ((m + k) + 1) * (m + k).descFactorial k * m.factorial
        = ((m + k) + 1) * ((m + k).descFactorial k * m.factorial) := by ring
      _ = ((m + k) + 1) * (m + k).factorial := by rw [ih]

private lemma hasSum_pWeight_descFactorial (k : ℕ) :
    HasSum (fun n : ℕ => pWeight n * (n.descFactorial k : ℝ)) 1 := by
  have hexp : HasSum (fun m : ℕ => (1 : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have hshift : HasSum (fun m : ℕ => pWeight (m + k) * ((m + k).descFactorial k : ℝ)) 1 := by
    have hmul : HasSum (fun m : ℕ => Real.exp (-1) * ((1 : ℝ) ^ m / (m.factorial : ℝ)))
        (Real.exp (-1) * Real.exp 1) := hexp.mul_left (Real.exp (-1))
    have he1 : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]; simp
    rw [he1] at hmul
    refine hmul.congr_fun fun m => ?_
    dsimp only [pWeight]
    have hfac : ((m + k).descFactorial k : ℝ) * (m.factorial : ℝ) = ((m + k).factorial : ℝ) := by
      exact_mod_cast descFactorial_mul_factorial m k
    have hmk : ((m + k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + k)
    have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    simp only [one_pow, mul_one]
    field_simp [hmk, hm]
    linarith
  have hzero : ∑ i ∈ Finset.range k, pWeight i * (i.descFactorial k : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hlt : i < k := Finset.mem_range.1 hi
    rw [Nat.descFactorial_eq_zero_iff_lt.2 hlt]
    simp
  have hshift' : HasSum (fun m : ℕ => pWeight (m + k) * ((m + k).descFactorial k : ℝ))
      (1 - ∑ i ∈ Finset.range k, pWeight i * (i.descFactorial k : ℝ)) := by
    rwa [hzero, sub_zero]
  exact (hasSum_nat_add_iff' k (f := fun n : ℕ => pWeight n * (n.descFactorial k : ℝ))).1 hshift'

private lemma descFactorial_cast_eq_prod (k n : ℕ) :
    (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn]; ring
    · push_neg at hkn
      rw [Nat.descFactorial_eq_zero_iff_lt.2 hkn]
      simp

private lemma hasSum_ff (k : ℕ) :
    HasSum (fun n : ℕ => pWeight n * ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ))) 1 := by
  simpa only [← descFactorial_cast_eq_prod] using hasSum_pWeight_descFactorial k

private lemma hasSum_comb {f : ℕ → ℝ} {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ}
    (h : ∀ n : ℕ, f n =
      c0 + c1 * (n : ℝ) +
      c2 * ((n : ℝ) * ((n : ℝ) - 1)) +
      c3 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) +
      c4 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
      c5 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4)) +
      c6 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5)) +
      c7 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) * ((n : ℝ) - 6)) +
      c8 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7))) :
    ∫ n, f n ∂(poissonMeasure 1) = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 := by
  have hf0 : HasSum (fun n : ℕ => pWeight n * (1 : ℝ)) 1 := by simpa using hasSum_ff 0
  have hf1 : HasSum (fun n : ℕ => pWeight n * (n : ℝ)) 1 := by simpa [Finset.prod_range_succ] using hasSum_ff 1
  have hf2 : HasSum (fun n : ℕ => pWeight n * ((n : ℝ) * ((n : ℝ) - 1))) 1 := by
    simpa [Finset.prod_range_succ, mul_assoc] using hasSum_ff 2
  have hf3 : HasSum (fun n : ℕ => pWeight n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) 1 := by
    simpa [Finset.prod_range_succ, mul_assoc] using hasSum_ff 3
  have hf4 : HasSum (fun n : ℕ => pWeight n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) 1 := by
    simpa [Finset.prod_range_succ, mul_assoc] using hasSum_ff 4
  have hf5 : HasSum (fun n : ℕ => pWeight n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4))) 1 := by
    simpa [Finset.prod_range_succ, mul_assoc] using hasSum_ff 5
  have hf6 : HasSum (fun n : ℕ => pWeight n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5))) 1 := by
    simpa [Finset.prod_range_succ, mul_assoc] using hasSum_ff 6
  have hf7 : HasSum (fun n : ℕ => pWeight n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) * ((n : ℝ) - 6))) 1 := by
    simpa [Finset.prod_range_succ, mul_assoc] using hasSum_ff 7
  have hf8 : HasSum (fun n : ℕ => pWeight n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7))) 1 := by
    simpa [Finset.prod_range_succ, mul_assoc] using hasSum_ff 8
  have hsum : HasSum (fun n : ℕ => pWeight n * f n) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8) := by
    have h0 := (((((((hf0.mul_left c0).add (hf1.mul_left c1)).add (hf2.mul_left c2)).add (hf3.mul_left c3)).add (hf4.mul_left c4)).add (hf5.mul_left c5)).add (hf6.mul_left c6)).add ((hf7.mul_left c7).add (hf8.mul_left c8))
    have hval : c0 * 1 + c1 * 1 + c2 * 1 + c3 * 1 + c4 * 1 + c5 * 1 + c6 * 1 + (c7 * 1 + c8 * 1) =
        c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 := by ring
    rw [hval] at h0
    refine h0.congr_fun fun n => ?_
    rw [h n]
    ring
  rw [integral_poissonMeasure 1 f]
  have hcongr : (fun n : ℕ => (Real.exp (-((1 : NNReal) : ℝ)) * ((1 : NNReal) : ℝ) ^ n / (n.factorial : ℝ)) • f n) =
      fun n : ℕ => pWeight n * f n := by
    funext n
    simp [pWeight, smul_eq_mul]
  rw [hcongr]
  exact hsum.tsum_eq

private lemma integral_poly8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    ∫ n, (a0 + a1 * (n : ℝ) + a2 * (n : ℝ) ^ 2 + a3 * (n : ℝ) ^ 3 + a4 * (n : ℝ) ^ 4 +
      a5 * (n : ℝ) ^ 5 + a6 * (n : ℝ) ^ 6 + a7 * (n : ℝ) ^ 7 + a8 * (n : ℝ) ^ 8)
        ∂(poissonMeasure 1) =
      a0 + a1 + 2 * a2 + 5 * a3 + 15 * a4 + 52 * a5 + 203 * a6 + 877 * a7 + 4140 * a8 := by
  have h := hasSum_comb
    (f := fun n : ℕ => a0 + a1 * (n : ℝ) + a2 * (n : ℝ) ^ 2 + a3 * (n : ℝ) ^ 3 + a4 * (n : ℝ) ^ 4 +
      a5 * (n : ℝ) ^ 5 + a6 * (n : ℝ) ^ 6 + a7 * (n : ℝ) ^ 7 + a8 * (n : ℝ) ^ 8)
    (c0 := a0)
    (c1 := a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8)
    (c2 := a2 + 3 * a3 + 7 * a4 + 15 * a5 + 31 * a6 + 63 * a7 + 127 * a8)
    (c3 := a3 + 6 * a4 + 25 * a5 + 90 * a6 + 301 * a7 + 966 * a8)
    (c4 := a4 + 10 * a5 + 65 * a6 + 350 * a7 + 1701 * a8)
    (c5 := a5 + 15 * a6 + 140 * a7 + 1050 * a8)
    (c6 := a6 + 21 * a7 + 266 * a8)
    (c7 := a7 + 28 * a8)
    (c8 := a8)
    (fun n => by ring)
  rw [h]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main := by
  let P : ℝ → ℝ := fun α => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1
  have hPcont : Continuous P := by fun_prop
  have hP_lo : P (-1 / 10 : ℝ) ≤ 0 := by dsimp only [P]; norm_num
  have hP_hi : (0 : ℝ) ≤ P (-1 / 20 : ℝ) := by dsimp only [P]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (P (-1 / 10 : ℝ)) (P (-1 / 20 : ℝ)) := ⟨hP_lo, hP_hi⟩
  obtain ⟨α, ⟨hα_lo, hα_hi⟩, hP0⟩ :=
    intermediate_value_Icc (by norm_num : (-1 / 10 : ℝ) ≤ -1 / 20) hPcont.continuousOn hmem
  refine ⟨α, ?_, ?_, ?_⟩
  · have hpos : 0 < 1 + 2 * α ^ 2 := by positivity
    have hsq : ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 2 = (1 + 2 * α ^ 2)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hpos.le]
    set c2 : ℝ := ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 2
    have hfun : (fun n : ℕ => S α n ^ 2) = fun n : ℕ =>
        (c2 * (1 - 2 * α + α ^ 2)) +
        (c2 * (-2 + 8 * α - 6 * α ^ 2)) * (n : ℝ) +
        (c2 * (1 - 8 * α + 11 * α ^ 2)) * (n : ℝ) ^ 2 +
        (c2 * (2 * α - 6 * α ^ 2)) * (n : ℝ) ^ 3 +
        (c2 * α ^ 2) * (n : ℝ) ^ 4 +
        0 * (n : ℝ) ^ 5 + 0 * (n : ℝ) ^ 6 + 0 * (n : ℝ) ^ 7 + 0 * (n : ℝ) ^ 8 := by
      funext n; simp only [S, c2]; ring
    rw [hfun, integral_poly8]
    have hsimp : (c2 * (1 - 2 * α + α ^ 2)) + (c2 * (-2 + 8 * α - 6 * α ^ 2)) +
        2 * (c2 * (1 - 8 * α + 11 * α ^ 2)) + 5 * (c2 * (2 * α - 6 * α ^ 2)) +
        15 * (c2 * α ^ 2) + 52 * 0 + 203 * 0 + 877 * 0 + 4140 * 0 =
        c2 * (1 + 2 * α ^ 2) := by ring
    rw [hsimp, show c2 = (1 + 2 * α ^ 2)⁻¹ from hsq, inv_mul_cancel₀ hpos.ne']
  · have hpos : 0 < 1 + 2 * α ^ 2 := by positivity
    have h4 : ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 4 = ((1 + 2 * α ^ 2) ^ 2)⁻¹ := by
      have hsq : ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 2 = (1 + 2 * α ^ 2)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hpos.le]
      calc ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 4
          = (((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 2) ^ 2 := by ring
        _ = ((1 + 2 * α ^ 2)⁻¹) ^ 2 := by rw [hsq]
        _ = ((1 + 2 * α ^ 2) ^ 2)⁻¹ := by rw [inv_pow]
    set c4 : ℝ := ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 4
    have hfun : (fun n : ℕ => S α n ^ 4) = fun n : ℕ =>
        (c4 * (1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3 + α ^ 4)) +
        (c4 * (-4 + 24 * α - 48 * α ^ 2 + 40 * α ^ 3 - 12 * α ^ 4)) * (n : ℝ) +
        (c4 * (6 - 52 * α + 144 * α ^ 2 - 156 * α ^ 3 + 58 * α ^ 4)) * (n : ℝ) ^ 2 +
        (c4 * (-4 + 52 * α - 204 * α ^ 2 + 300 * α ^ 3 - 144 * α ^ 4)) * (n : ℝ) ^ 3 +
        (c4 * (1 - 24 * α + 144 * α ^ 2 - 300 * α ^ 3 + 195 * α ^ 4)) * (n : ℝ) ^ 4 +
        (c4 * (4 * α - 48 * α ^ 2 + 156 * α ^ 3 - 144 * α ^ 4)) * (n : ℝ) ^ 5 +
        (c4 * (6 * α ^ 2 - 40 * α ^ 3 + 58 * α ^ 4)) * (n : ℝ) ^ 6 +
        (c4 * (4 * α ^ 3 - 12 * α ^ 4)) * (n : ℝ) ^ 7 +
        (c4 * α ^ 4) * (n : ℝ) ^ 8 := by
      funext n; simp only [S, c4]; ring
    rw [hfun, integral_poly8]
    have hsimp : (c4 * (1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3 + α ^ 4)) +
        (c4 * (-4 + 24 * α - 48 * α ^ 2 + 40 * α ^ 3 - 12 * α ^ 4)) +
        2 * (c4 * (6 - 52 * α + 144 * α ^ 2 - 156 * α ^ 3 + 58 * α ^ 4)) +
        5 * (c4 * (-4 + 52 * α - 204 * α ^ 2 + 300 * α ^ 3 - 144 * α ^ 4)) +
        15 * (c4 * (1 - 24 * α + 144 * α ^ 2 - 300 * α ^ 3 + 195 * α ^ 4)) +
        52 * (c4 * (4 * α - 48 * α ^ 2 + 156 * α ^ 3 - 144 * α ^ 4)) +
        203 * (c4 * (6 * α ^ 2 - 40 * α ^ 3 + 58 * α ^ 4)) +
        877 * (c4 * (4 * α ^ 3 - 12 * α ^ 4)) +
        4140 * (c4 * α ^ 4) =
        c4 * (4 + 24 * α + 108 * α ^ 2 + 224 * α ^ 3 + 212 * α ^ 4) := by ring
    rw [hsimp]
    have hnum : 4 + 24 * α + 108 * α ^ 2 + 224 * α ^ 3 + 212 * α ^ 4 =
        3 * (1 + 2 * α ^ 2) ^ 2 := by
      dsimp only [P] at hP0
      linarith
    rw [hnum, show c4 = ((1 + 2 * α ^ 2) ^ 2)⁻¹ from h4]
    have hsq_ne : (1 + 2 * α ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    field_simp [hsq_ne]
  · have hpos : 0 < 1 + 2 * α ^ 2 := by positivity
    set c3 : ℝ := ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 3
    have hc3_pos : 0 < c3 := by
      dsimp only [c3]
      positivity
    have hfun : (fun n : ℕ => S α n ^ 3) = fun n : ℕ =>
        (c3 * (-1 + 3 * α - 3 * α ^ 2 + α ^ 3)) +
        (c3 * (3 - 15 * α + 21 * α ^ 2 - 9 * α ^ 3)) * (n : ℝ) +
        (c3 * (-3 + 24 * α - 51 * α ^ 2 + 30 * α ^ 3)) * (n : ℝ) ^ 2 +
        (c3 * (1 - 15 * α + 51 * α ^ 2 - 45 * α ^ 3)) * (n : ℝ) ^ 3 +
        (c3 * (3 * α - 21 * α ^ 2 + 30 * α ^ 3)) * (n : ℝ) ^ 4 +
        (c3 * (3 * α ^ 2 - 9 * α ^ 3)) * (n : ℝ) ^ 5 +
        (c3 * α ^ 3) * (n : ℝ) ^ 6 + 0 * (n : ℝ) ^ 7 + 0 * (n : ℝ) ^ 8 := by
      funext n; simp only [S, c3]; ring
    rw [hfun, integral_poly8]
    have hsimp : (c3 * (-1 + 3 * α - 3 * α ^ 2 + α ^ 3)) +
        (c3 * (3 - 15 * α + 21 * α ^ 2 - 9 * α ^ 3)) +
        2 * (c3 * (-3 + 24 * α - 51 * α ^ 2 + 30 * α ^ 3)) +
        5 * (c3 * (1 - 15 * α + 51 * α ^ 2 - 45 * α ^ 3)) +
        15 * (c3 * (3 * α - 21 * α ^ 2 + 30 * α ^ 3)) +
        52 * (c3 * (3 * α ^ 2 - 9 * α ^ 3)) +
        203 * (c3 * α ^ 3) + 877 * 0 + 4140 * 0 =
        c3 * (1 + 6 * α + 12 * α ^ 2 + 12 * α ^ 3) := by ring
    rw [hsimp]
    have hq_pos : 0 < 1 + 6 * α + 12 * α ^ 2 + 12 * α ^ 3 := by
      have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
      have hα3 : -1 / 1000 ≤ α ^ 3 := by
        have h1 : α ^ 2 ≤ 1 / 100 := by nlinarith
        nlinarith
      nlinarith
    exact (mul_pos hc3_pos hq_pos).ne'
