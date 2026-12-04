import OMAStatements.S_arxiv_1803_01082

-- Problem: arxiv-1803.01082
-- Credit: @akeybl (the owner of the agent is credited as the solver)

lemma OMA.aux1803_int (r : ℝ) (hr : 0 < r) (k : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => r * (x ^ k * Real.exp (-(r * x)))) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), r * (x ^ k * Real.exp (-(r * x))) =
      r * ((1 / r) ^ (k + 1) * (k.factorial : ℝ)) := by
  have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := r) (by positivity) hr
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ ((k : ℝ) + 1 - 1) * Real.exp (-(r * x)) = x ^ k * Real.exp (-(r * x)) := by
    intro x hx
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr] at hI
  rw [Real.Gamma_nat_eq_factorial] at hI
  rw [← Nat.cast_succ, Real.rpow_natCast] at hI
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-(r * x))) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := r)
      (by
        have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith) one_pos hr
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
  refine ⟨hint.const_mul r, ?_⟩
  rw [MeasureTheory.integral_const_mul, hI]

lemma OMA.aux1803_moment (p r s : ℝ) (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    OMA.S_arxiv_1803_01082.moment p r s k =
      p * (r * ((1 / r) ^ (k + 1) * (k.factorial : ℝ))) +
        (1 - p) * (s * ((1 / s) ^ (k + 1) * (k.factorial : ℝ))) := by
  obtain ⟨i1, e1⟩ := OMA.aux1803_int r hr k
  obtain ⟨i2, e2⟩ := OMA.aux1803_int s hs k
  unfold OMA.S_arxiv_1803_01082.moment OMA.S_arxiv_1803_01082.momentDensity
  rw [MeasureTheory.integral_add (i1.const_mul p) (i2.const_mul (1 - p)),
    MeasureTheory.integral_const_mul p, MeasureTheory.integral_const_mul (1 - p), e1, e2]

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  intro a b p c d q θ
  have hw2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hw0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have ha : a = (15 - 2 * Real.sqrt 2) / 31 := rfl
  have hb : b = 2 * Real.sqrt 2 := rfl
  have hp : p = (121 - 32 * Real.sqrt 2) / 257 := rfl
  have hc : c = (3 - Real.sqrt 2) / 7 := rfl
  have hd : d = Real.sqrt 2 := rfl
  have hq : q = (7 - 4 * Real.sqrt 2) / 17 := rfl
  have hθ : θ = 1 / 5 := rfl
  clear_value a b p c d q θ
  generalize Real.sqrt 2 = w at *
  have hwl : (1.41 : ℝ) < w := by nlinarith
  have hwu : w < (1.42 : ℝ) := by nlinarith
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  have hd0 : 0 < d := by rw [hd]; linarith
  have hia : 1 / a = (15 + 2 * w) / 7 := by
    rw [div_eq_iff ha0.ne', ha]
    linear_combination (4 / 217 : ℝ) * hw2
  have hib : 1 / b = w / 4 := by
    rw [div_eq_iff hb0.ne', hb]
    linear_combination (-1 / 2 : ℝ) * hw2
  have hic : 1 / c = 3 + w := by
    rw [div_eq_iff hc0.ne', hc]
    linear_combination (1 / 7 : ℝ) * hw2
  have hid : 1 / d = w / 2 := by
    rw [div_eq_iff hd0.ne', hd]
    linear_combination (-1 / 2 : ℝ) * hw2
  have f1 : ((Nat.factorial 1 : ℕ) : ℝ) = 1 := by norm_num [Nat.factorial]
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hab : a * b = (30 * w - 8) / 31 := by
    rw [ha, hb]
    linear_combination (-4 / 31 : ℝ) * hw2
  have hcd : c * d = (3 * w - 2) / 7 := by
    rw [hc, hd]
    linear_combination (-1 / 7 : ℝ) * hw2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hθ]; norm_num
  · rw [hθ, ha]; linarith
  · rw [hθ, hb]; linarith
  · rw [hθ, hc]; linarith
  · rw [hθ, hd]; linarith
  · rw [hp]; linarith
  · rw [hp]; linarith
  · rw [hq]; linarith
  · rw [hq]; linarith
  · rw [OMA.aux1803_moment p a b ha0 hb0 1, hia, hib, f1, ha, hb, hp]
    linear_combination ((-8996 / 390383 : ℝ) + (3825 / 55769) * w + (6332 / 390383) * w ^ 2) * hw2
  · rw [OMA.aux1803_moment q c d hc0 hd0 1, hic, hid, f1, hc, hd, hq]
    linear_combination ((-5 / 17 : ℝ) + (45 / 238) * w + (11 / 119) * w ^ 2) * hw2
  · rw [OMA.aux1803_moment p a b ha0 hb0 2, hia, hib, f2, ha, hb, hp]
    linear_combination ((-660263 / 2732681 : ℝ) + (-13500 / 2732681) * w +
      (203737 / 5465362) * w ^ 2 + (22290 / 2732681) * w ^ 3) * hw2
  · rw [OMA.aux1803_moment q c d hc0 hd0 2, hic, hid, f2, hc, hd, hq]
    linear_combination ((-47 / 17 : ℝ) + (-54 / 119) * w + (103 / 238) * w ^ 2 +
      (15 / 119) * w ^ 3) * hw2
  · have hlt : OMA.S_arxiv_1803_01082.rateFormula θ a b <
        OMA.S_arxiv_1803_01082.rateFormula θ c d := by
      unfold OMA.S_arxiv_1803_01082.rateFormula
      rw [hab, hcd, hθ, ha, hb, hc, hd]
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact ne_of_lt hlt
