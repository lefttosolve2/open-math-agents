import OMAStatements.S_mo_358353

open OMA.S_mo_358353 ProbabilityTheory Real
open scoped NNReal

private lemma mass_sum (r : ℝ≥0) : HasSum (mass r) 1 := by
  change HasSum (fun n => mass r n) 1
  simpa only [mass, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

private lemma mixed_moment (A B r : ℝ≥0) (hr : 0 < r) :
    HasSum (fun n => mass A n * mass B n / mass r n) (exp ((A:ℝ)*B/r - A - B + r)) := by
  have hh := (mass_sum (A * B / r)).mul_left (exp ((A:ℝ)*B/r - A - B + r))
  rw [mul_one] at hh
  refine hh.congr_fun fun n => ?_
  simp only [mass, poissonMeasure_real_singleton, NNReal.coe_div, NNReal.coe_mul, div_pow, mul_pow]
  have he : exp ((A:ℝ)*B/r - A - B + r) * exp (-((A:ℝ)*B/r)) * exp (-(r:ℝ)) =
      exp (-(A:ℝ)) * exp (-(B:ℝ)) := by simp only [← exp_add]; congr 1; ring
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  generalize exp ((A:ℝ)*B/r - A - B + r) = k at he ⊢
  field_simp [ne_of_gt (exp_pos _), hr', hf]
  linear_combination -((A:ℝ)^n * (B:ℝ)^n) * he

theorem OMA.solution : type_of% @OMA.S_mo_358353.main := by
  refine ⟨1, by norm_num, fun r a hr ha => ?_⟩
  let A := (1 + a) * r; let B := (1 - a) * r; let x : ℝ := (a:ℝ)^2 * r
  let d : ℕ → ℝ := fun n => (sqrt (mass r n) - sqrt (mixture r a n))^2
  have hp (n : ℕ) : 0 < mass r n := poissonMeasure_real_singleton_pos n hr
  have hq (n : ℕ) : 0 ≤ mixture r a n := by unfold mixture mass; positivity
  have hmaj (n : ℕ) : d n ≤ mass r n + mixture r a n := by
    dsimp [d]; nlinarith [sq_sqrt (hp n).le, sq_sqrt (hq n),
      mul_nonneg (sqrt_nonneg (mass r n)) (sqrt_nonneg (mixture r a n))]
  have hmix : HasSum (mixture r a) 1 := by
    change HasSum (fun n => mixture r a n) 1
    simpa [mixture, A, B] using ((mass_sum A).add (mass_sum B)).div_const 2
  have hsum := (mass_sum r).add hmix
  have hds : Summable d := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hmaj hsum.summable
  have hx : 0 ≤ x := by positivity
  simp only [one_mul]; change sqrt ((∑' n, d n) / 2) ≤ x; rw [sqrt_le_iff]
  refine ⟨hx, ?_⟩
  by_cases h1 : x ≤ 1
  · have hA : (A:ℝ) = (1 + a) * r := by simp [A]
    have hB : (B:ℝ) = (1 - a) * r := by simp [B, NNReal.coe_sub ha]
    have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have m1 := mixed_moment A A r hr
    have m2 := mixed_moment B B r hr
    have m3 := mixed_moment A B r hr
    rw [show (A:ℝ)*A/r - A - A + r = x by rw [hA]; dsimp [x]; field_simp; ring] at m1
    rw [show (B:ℝ)*B/r - B - B + r = x by rw [hB]; dsimp [x]; field_simp; ring] at m2
    rw [show (A:ℝ)*B/r - A - B + r = -x by rw [hA, hB]; dsimp [x]; field_simp; ring] at m3
    have hc : HasSum (fun n => (mixture r a n - mass r n)^2 / mass r n) (cosh x - 1) := by
      have h := ((((m1.add m2).add (m3.mul_left 2)).div_const 4).sub (hmix.mul_left 2)).add (mass_sum r)
      convert! h using 1
      · funext n
        simp only [mixture, A, B]; field_simp [(hp n).ne']; ring
      · rw [cosh_eq]; ring
    have he := hds.tsum_le_tsum (fun n => by
      rw [le_div_iff₀ (hp n)]
      have := sq_sqrt (hp n).le; have := sq_sqrt (hq n)
      nlinarith [mul_nonneg (sq_nonneg (sqrt (mass r n) - sqrt (mixture r a n)))
        (add_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * sqrt (mass r n)) (sqrt_nonneg (mixture r a n))) (hq n))]) hc.summable
    rw [hc.tsum_eq, cosh_eq] at he
    have k1 := norm_exp_sub_one_sub_id_le (x := x) (by simpa [abs_of_nonneg hx] using h1)
    have k2 := norm_exp_sub_one_sub_id_le (x := -x) (by simpa [abs_of_nonneg hx] using h1)
    simp only [norm_eq_abs, sq_abs, neg_sq] at k1 k2
    nlinarith [le_abs_self (exp x - 1 - x), le_abs_self (exp (-x) - 1 - (-x)), sq_nonneg x]
  · have he := hds.tsum_le_tsum hmaj hsum.summable
    rw [hsum.tsum_eq] at he; nlinarith [sq_nonneg (x - 1)]
