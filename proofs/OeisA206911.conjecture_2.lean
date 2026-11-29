import FormalConjectures.OEIS.«206911»

open Filter Topology OeisA206911 Real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma h800 : (7.2624 : ℚ) < harmonic 800 ∧ harmonic 800 < (7.2625 : ℚ) := by
  decide +kernel

private lemma eg :
    (16 : ℝ) / 9 < exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant < (41 : ℝ) / 23 := by
  have hl := exp_lt_exp.mpr (eulerMascheroniSeq_lt_eulerMascheroniConstant 800)
  have hr := exp_lt_exp.mpr (eulerMascheroniConstant_lt_eulerMascheroniSeq' 800)
  simp only [eulerMascheroniSeq, eulerMascheroniSeq', OfNat.ofNat_ne_zero, if_false, exp_sub] at hl hr
  rw [exp_log (by positivity)] at hl hr
  change exp (harmonic 800 : ℝ) / ((800 : ℝ) + 1) < _ at hl
  change _ < exp (harmonic 800 : ℝ) / (800 : ℝ) at hr
  rw [show (800 : ℝ) + 1 = 801 by norm_num] at hl
  have hlo : (7.2624 : ℝ) < (harmonic 800 : ℝ) := by
    rw [← show ((7.2624 : ℚ) : ℝ) = 7.2624 by norm_num]; exact Rat.cast_lt.mpr h800.1
  have hhi : (harmonic 800 : ℝ) < (7.2625 : ℝ) := by
    rw [← show ((7.2625 : ℚ) : ℝ) = 7.2625 by norm_num]; exact Rat.cast_lt.mpr h800.2
  have h7 : exp 7 = (exp 1) ^ 7 := by rw [← exp_nat_mul]; norm_num
  refine ⟨lt_trans ((lt_div_iff₀ (by norm_num)).mpr ?_) hl,
    hr.trans ((div_lt_iff₀ (by norm_num)).mpr ?_)⟩
  · rw [show (16 : ℝ) / 9 * 801 = 1424 by norm_num]
    refine lt_trans ?_ (exp_lt_exp.mpr hlo)
    have hsum := sum_le_exp_of_nonneg (x := (0.2624 : ℝ)) (by norm_num) 8
    rw [show (7.2624 : ℝ) = 7 + 0.2624 by norm_num, exp_add, h7]
    calc (1424 : ℝ) < 2.7182818283 ^ 7 * ∑ k ∈ Finset.range 8, (0.2624 : ℝ) ^ k / k.factorial := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
      _ ≤ _ := by gcongr; exact exp_one_gt_d9.le
  · rw [mul_comm]
    refine (exp_lt_exp.mpr hhi).trans ?_
    have hsum := exp_bound' (x := (0.2625 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by decide)
    rw [show (7.2625 : ℝ) = 7 + 0.2625 by norm_num, exp_add, h7]
    calc _ ≤ (2.7182818286 : ℝ) ^ 7 * ((∑ k ∈ Finset.range 8, (0.2625 : ℝ) ^ k / k.factorial) +
          (0.2625 : ℝ) ^ 8 * (8 + 1) / ((8 : ℕ).factorial * 8)) := by
          gcongr; exact exp_one_lt_d9.le; exact hsum
      _ < _ := by norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma gap (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  by_cases hs : n < 5
  · interval_cases n <;> norm_num [diff, a_1, a_2, a_3, a_4, a_5]
  have hn5 : 5 ≤ n := by omega
  let E (k : ℕ) : ℝ := exp (harmonic k : ℝ)
  have step (k : ℕ) : E (k + 1) = E k * exp (((k : ℝ) + 1)⁻¹) := by
    simp only [E, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Rat.cast_one,
      Nat.cast_add, Nat.cast_one, exp_add]
  have eu (k : ℕ) (hk : 0 < k) : exp (((k : ℝ) + 1)⁻¹) ≤ 1 + (k : ℝ)⁻¹ := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    calc exp (((k : ℝ) + 1)⁻¹) ≤ 1 / (1 - ((k : ℝ) + 1)⁻¹) :=
          exp_bound_div_one_sub_of_interval (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
      _ = 1 + (k : ℝ)⁻¹ := by field_simp <;> simp [ne_of_gt hk']
  have hEu (k : ℕ) (hk : 5 ≤ k) : E k ≤ 2 * (k : ℝ) := by
    induction k, hk using Nat.le_induction with
    | base =>
      dsimp [E]
      rw [show (harmonic 5 : ℝ) = 137 / 60 by norm_num [harmonic, Finset.sum_range_succ]]
      have hlt : (exp (137 / 60)) ^ 60 < (10 : ℝ) ^ 60 := by
        rw [show (exp (137 / 60)) ^ 60 = (exp 1) ^ 137 by
          rw [← exp_nat_mul, ← exp_nat_mul]; ring_nf]
        calc _ < 2.7182818286 ^ 137 := by gcongr; exact exp_one_lt_d9
          _ < (10 : ℝ) ^ 60 := by norm_num
      exact (lt_of_pow_lt_pow_left₀ 60 (by norm_num) hlt).le.trans (by norm_num)
    | succ k hk ih =>
      have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      calc E (k + 1) = E k * exp (((k : ℝ) + 1)⁻¹) := step k
        _ ≤ (2 * (k : ℝ)) * (1 + (k : ℝ)⁻¹) :=
          mul_le_mul ih (eu k (by omega)) (exp_nonneg _) (by positivity)
        _ = 2 * (↑(k + 1) : ℝ) := by push_cast; field_simp
  have hEl (k : ℕ) : (k : ℝ) + 1 ≤ E k := by
    rw [← exp_log (by positivity : 0 < (k : ℝ) + 1)]
    exact exp_le_exp.mpr (by simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic k)
  have hlo : E n + 1 ≤ E (n + 1) := by
    rw [step]
    have : 1 ≤ E n * (exp (((n : ℝ) + 1)⁻¹) - 1) := by
      rw [show (1 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ by field_simp]
      exact mul_le_mul (hEl n) (by linarith [add_one_le_exp (((n : ℝ) + 1)⁻¹)])
        (by positivity) (exp_nonneg _)
    linarith
  have hhi : E (n + 1) ≤ E n + 2 := by
    rw [step]
    have hmul : E n * (n : ℝ)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv]; exact (div_le_iff₀ (by exact_mod_cast hn)).mpr (hEu n hn5)
    calc E n * exp (((n : ℝ) + 1)⁻¹) ≤ E n * (1 + (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (eu n hn) (exp_nonneg _)
      _ ≤ E n + 2 := by linarith
  let u : ℝ := E n - 1
  let v : ℝ := E (n + 1) - 1
  have hfl : ⌊u⌋ + 1 ≤ ⌊v⌋ := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le u])
  have hfu : ⌊v⌋ ≤ ⌊u⌋ + 2 := Int.floor_le_iff.mpr (by push_cast; linarith [Int.lt_floor_add_one u])
  have fn (k : ℕ) : 0 ≤ ⌊E k - 1⌋ :=
    Int.floor_nonneg.mpr (by linarith [hEl k, Nat.cast_nonneg (α := ℝ) k])
  unfold diff a; push_cast
  change (n : ℤ) + 1 + (↑⌊v⌋.toNat : ℤ) - ((n : ℤ) + (↑⌊u⌋.toNat : ℤ)) = 2 ∨
    (n : ℤ) + 1 + (↑⌊v⌋.toNat : ℤ) - ((n : ℤ) + (↑⌊u⌋.toNat : ℤ)) = 3
  rw [Int.toNat_of_nonneg (fn (n + 1)), Int.toNat_of_nonneg (fn n)]
  dsimp only [u, v] at hfl hfu; omega

private lemma bal (N : ℕ) :
    (count3 N : ℤ) + count2 N = N ∧ (count3 N : ℤ) + 2 * (N : ℤ) + a 1 = a (N + 1) := by
  induction N with
  | zero => simp [count2, count3]
  | succ N ih =>
    rw [show count2 (N + 1) = count2 N + if diff (N + 1) = 2 then 1 else 0 by
        simp only [count2, Finset.sum_range_succ],
      show count3 (N + 1) = count3 N + if diff (N + 1) = 3 then 1 else 0 by
        simp only [count3, Finset.sum_range_succ]]
    rcases gap (N + 1) (by omega) with h | h <;>
      norm_num [h] <;> constructor <;> push_cast <;> omega

theorem OMA.solution : type_of% @OeisA206911.conjecture_2 := by
  let c := exp eulerMascheroniConstant
  let den (N : ℕ) : ℝ := (N : ℝ) + 1
  let Y (N : ℕ) : ℝ := exp (harmonic (N + 1) : ℝ)
  let err (N : ℕ) : ℝ := (⌊Y N - 1⌋ : ℝ) - Y N
  have hden (N : ℕ) : 0 < den N := by dsimp [den]; positivity
  have hinv : Tendsto (fun N : ℕ => (den N)⁻¹) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, den] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
        (tendsto_add_atTop_nat 1) : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0))
  have hsmall (b : ℝ) : Tendsto (fun N : ℕ => b / den N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b)).mul hinv)
  have hY : Tendsto (fun N : ℕ => Y N / den N) atTop (𝓝 c) :=
    (((continuous_exp.tendsto _).comp tendsto_harmonic_sub_log).comp
      (tendsto_add_atTop_nat 1)).congr fun N => by
        dsimp [Y, den]; rw [exp_sub, exp_log (by positivity), Nat.cast_add, Nat.cast_one]
  have herr : Tendsto (fun N : ℕ => err N / den N) atTop (𝓝 0) :=
    (hsmall (-2)).squeeze (hsmall (-1))
      (fun N => div_le_div_of_nonneg_right (by dsimp [err]; linarith [Int.lt_floor_add_one (Y N - 1)]) (hden N).le)
      (fun N => div_le_div_of_nonneg_right (by dsimp [err]; linarith [Int.floor_le (Y N - 1)]) (hden N).le)
  have hA : Tendsto (fun N : ℕ => (a (N + 1) : ℝ) / den N) atTop (𝓝 (1 + c)) := by
    rw [← add_zero (1 + c)]
    refine (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hY).add herr).congr fun N => ?_
    have hf : 0 ≤ ⌊Y N - 1⌋ := Int.floor_nonneg.mpr
      (sub_nonneg.mpr (one_le_exp (Rat.cast_nonneg.mpr (Finset.sum_nonneg fun _ _ => by positivity))))
    have ha : (a (N + 1) : ℝ) = den N + (⌊Y N - 1⌋ : ℝ) := by
      simp only [a, Nat.cast_add, Nat.cast_one, den]
      rw [show ((⌊Y N - 1⌋.toNat : ℕ) : ℝ) = (⌊Y N - 1⌋ : ℝ) by exact_mod_cast Int.toNat_of_nonneg hf]
    dsimp only [err]; rw [ha]; field_simp [ne_of_gt (hden N)] <;> ring
  have h3 : Tendsto (fun N : ℕ => (count3 N : ℝ) / den N) atTop (𝓝 (c - 1)) := by
    rw [show c - 1 = (1 + c) - 2 by ring]
    refine (hA.sub tendsto_const_nhds).congr fun N => ?_
    have heq : (count3 N : ℝ) + 2 * (N : ℝ) + (a 1 : ℝ) = a (N + 1) := by exact_mod_cast (bal N).2
    rw [a_1] at heq; field_simp [ne_of_gt (hden N)]; dsimp [den]; push_cast at heq; linarith
  have h2 : Tendsto (fun N : ℕ => (count2 N : ℝ) / den N) atTop (𝓝 (2 - c)) := by
    rw [show 2 - c = 1 - 0 - (c - 1) by ring]
    refine ((tendsto_const_nhds.sub (hsmall 1)).sub h3).congr fun N => ?_
    have heq : (count3 N : ℝ) + (count2 N : ℝ) = N := by exact_mod_cast (bal N).1
    field_simp [ne_of_gt (hden N)]; dsimp [den]; linarith
  have hc := eg
  have hp : 0 < 2 - c := by linarith [hc.2]
  exact ⟨(c - 1) / (2 - c), (lt_div_iff₀ hp).mpr (by linarith [hc.1]),
    (div_lt_iff₀ hp).mpr (by linarith [hc.2]),
    (h3.div h2 hp.ne').congr (fun N => div_div_div_cancel_right₀ (ne_of_gt (hden N)) _ _)⟩
