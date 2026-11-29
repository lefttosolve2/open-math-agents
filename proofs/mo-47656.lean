import OMAStatements.S_mo_47656


namespace OMA.P_mo_47656

open Polynomial Real MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Nat

lemma iter_bound : ∀ n : ℕ, ∀ y : ℝ, |iteratedDeriv n cos y| ≤ 1 ∧ |iteratedDeriv n sin y| ≤ 1 := by
  intro n
  induction n with
  | zero => intro y; simp [abs_cos_le_one, abs_sin_le_one]
  | succ k ih =>
    intro y
    rw [iteratedDeriv_add_one_cos, iteratedDeriv_add_one_sin]
    simp only [Pi.neg_apply, abs_neg]
    exact ⟨(ih y).2, (ih y).1⟩

lemma cos_taylor (n : ℕ) :
    ∃ Q : ℝ[X], ∀ y : ℝ, |cos y - Q.eval y| ≤ |y| ^ (n + 1) / (n + 1)! := by
  refine ⟨∑ k ∈ Finset.range (n + 1), C (iteratedDeriv k cos 0 / k !) * X ^ k, ?_⟩
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · simp [eval_finset_sum, Finset.sum_range_succ']
  obtain ⟨x', _, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := cos) (x₀ := 0)
    (x := y) (n := n) (Ne.symm hy) contDiff_cos.contDiffOn
  have htay : taylorWithinEval cos n (uIcc 0 y) 0 y =
      (∑ k ∈ Finset.range (n + 1), C (iteratedDeriv k cos 0 / k !) * X ^ k).eval y := by
    rw [taylor_within_apply, eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hy))
      contDiff_cos.contDiffAt left_mem_uIcc]
    simp only [sub_zero, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [← htay, h, sub_zero, abs_div, abs_mul, abs_pow]
  have hb := (iter_bound (n + 1) x').1
  have hf : (0 : ℝ) < ((n + 1)! : ℝ) := by positivity
  rw [abs_of_pos hf, div_le_div_iff_of_pos_right hf]
  calc |iteratedDeriv (n + 1) cos x'| * |y| ^ (n + 1) ≤ 1 * |y| ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ = |y| ^ (n + 1) := one_mul _

/-- Functions with a uniform Taylor-type polynomial approximation. -/
def Good (f : ℝ → ℝ) : Prop :=
  ∃ K W : ℝ, 0 ≤ K ∧ 0 ≤ W ∧ ∀ n : ℕ, ∃ Q : ℝ[X], ∀ y : ℝ,
    |f y - Q.eval y| ≤ K * (W * |y|) ^ (n + 1) / (n + 1)!

lemma good_cos_mul (ω : ℝ) : Good (fun y => cos (ω * y)) := by
  refine ⟨1, |ω|, zero_le_one, abs_nonneg _, fun n => ?_⟩
  obtain ⟨Q, hQ⟩ := cos_taylor n
  refine ⟨Q.comp (C ω * X), fun y => ?_⟩
  have := hQ (ω * y)
  rw [eval_comp, eval_mul, eval_C, eval_X, one_mul, ← abs_mul]
  exact this

lemma good_add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun y => f y + g y) := by
  obtain ⟨K1, W1, hK1, hW1, h1⟩ := hf
  obtain ⟨K2, W2, hK2, hW2, h2⟩ := hg
  refine ⟨K1 + K2, max W1 W2, by positivity, le_max_of_le_left hW1, fun n => ?_⟩
  obtain ⟨Q1, hQ1⟩ := h1 n
  obtain ⟨Q2, hQ2⟩ := h2 n
  refine ⟨Q1 + Q2, fun y => ?_⟩
  rw [eval_add]
  have e1 : (W1 * |y|) ^ (n + 1) ≤ (max W1 W2 * |y|) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) _
  have e2 : (W2 * |y|) ^ (n + 1) ≤ (max W1 W2 * |y|) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) _
  have hf : (0 : ℝ) < ((n + 1)! : ℝ) := by positivity
  calc |f y + g y - (Q1.eval y + Q2.eval y)| ≤ |f y - Q1.eval y| + |g y - Q2.eval y| := by
        rw [show f y + g y - (Q1.eval y + Q2.eval y) = (f y - Q1.eval y) + (g y - Q2.eval y)
          by ring]
        exact abs_add_le _ _
    _ ≤ K1 * (W1 * |y|) ^ (n + 1) / (n + 1)! + K2 * (W2 * |y|) ^ (n + 1) / (n + 1)! :=
        add_le_add (hQ1 y) (hQ2 y)
    _ ≤ K1 * (max W1 W2 * |y|) ^ (n + 1) / (n + 1)! +
          K2 * (max W1 W2 * |y|) ^ (n + 1) / (n + 1)! := by
        gcongr
    _ = (K1 + K2) * (max W1 W2 * |y|) ^ (n + 1) / (n + 1)! := by ring

lemma good_smul (c : ℝ) {f : ℝ → ℝ} (hf : Good f) : Good (fun y => c * f y) := by
  obtain ⟨K, W, hK, hW, h⟩ := hf
  refine ⟨|c| * K, W, by positivity, hW, fun n => ?_⟩
  obtain ⟨Q, hQ⟩ := h n
  refine ⟨C c * Q, fun y => ?_⟩
  rw [eval_mul, eval_C, ← mul_sub, abs_mul, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hQ y) (abs_nonneg c)

lemma good_zero : Good (fun _ => 0) :=
  ⟨0, 0, le_rfl, le_rfl, fun n => ⟨0, fun y => by simp⟩⟩

lemma good_congr {f g : ℝ → ℝ} (h : ∀ y, f y = g y) (hf : Good f) : Good g := by
  have : f = g := funext h
  rwa [← this]

/-- Finite cosine sums. -/
noncomputable def trigEval (L : List (ℝ × ℝ)) (θ : ℝ) : ℝ := (L.map fun q => q.1 * cos (q.2 * θ)).sum

lemma good_trig (L : List (ℝ × ℝ)) : Good (trigEval L) := by
  induction L with
  | nil => exact good_congr (fun y => by simp [trigEval]) good_zero
  | cons q L ih =>
    refine good_congr (fun y => ?_) (good_add (good_smul q.1 (good_cos_mul q.2)) ih)
    simp [trigEval]

lemma trigEval_append (L1 L2 : List (ℝ × ℝ)) (θ : ℝ) :
    trigEval (L1 ++ L2) θ = trigEval L1 θ + trigEval L2 θ := by
  simp [trigEval]

lemma trigEval_shift (L : List (ℝ × ℝ)) (θ : ℝ) :
    trigEval (L.flatMap fun q => [(q.1 / 2, q.2 + 1), (q.1 / 2, q.2 - 1)]) θ =
      trigEval L θ * cos θ := by
  induction L with
  | nil => simp [trigEval]
  | cons q L ih =>
    have e : trigEval (q :: L) θ = q.1 * cos (q.2 * θ) + trigEval L θ := by simp [trigEval]
    rw [List.flatMap_cons, trigEval_append, ih, e]
    have h1 : trigEval [(q.1 / 2, q.2 + 1), (q.1 / 2, q.2 - 1)] θ =
        q.1 / 2 * cos ((q.2 + 1) * θ) + q.1 / 2 * cos ((q.2 - 1) * θ) := by
      simp [trigEval]
    rw [h1, add_mul, sub_mul, one_mul, cos_add, cos_sub]
    ring

lemma poly_cos_trig (p : ℝ[X]) : ∃ L : List (ℝ × ℝ), ∀ θ, p.eval (cos θ) = trigEval L θ := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨[(a, 0)], fun θ => by simp [trigEval]⟩
  | add p q hp hq =>
    obtain ⟨L1, h1⟩ := hp
    obtain ⟨L2, h2⟩ := hq
    exact ⟨L1 ++ L2, fun θ => by rw [eval_add, h1, h2, trigEval_append]⟩
  | monomial n a h =>
    obtain ⟨L, hL⟩ := h
    refine ⟨L.flatMap fun q => [(q.1 / 2, q.2 + 1), (q.1 / 2, q.2 - 1)], fun θ => ?_⟩
    rw [trigEval_shift, ← hL]
    simp only [eval_mul, eval_C, eval_pow, eval_X, pow_succ]
    ring

lemma good_poly_cos (p : ℝ[X]) : Good (fun θ => p.eval (cos θ)) := by
  obtain ⟨L, hL⟩ := poly_cos_trig p
  exact good_congr (fun θ => (hL θ).symm) (good_trig L)


/-! ### Gaussian integrals -/

lemma integrable_pow_g (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hm := memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ENNReal) (ENNReal.natCast_ne_top n)
    have := hm.integrable_norm_pow hn.ne'
    refine this.mono' (continuous_pow n).aestronglyMeasurable ?_
    filter_upwards with x
    simp [norm_pow]

lemma integrable_poly (p : ℝ[X]) : Integrable (fun x => p.eval x) (gaussianReal 0 1) := by
  have h : (fun x => p.eval x) =
      fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
    funext fun x => eval_eq_sum_range x
  rw [h]
  exact integrable_finset_sum _ fun i _ => (integrable_pow_g i).const_mul _

lemma integrable_exp_shift (t c : ℝ) :
    Integrable (fun x => exp (t * (x - c))) (gaussianReal 0 1) := by
  have h : (fun x => exp (t * (x - c))) = fun x => exp (-(t * c)) * exp (t * x) := by
    funext x
    rw [← exp_add]
    ring_nf
  rw [h]
  exact (integrable_exp_mul_gaussianReal t).const_mul _

lemma moment_pt (τ c : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (x : ℝ) :
    (τ * |x - c|) ^ n / n ! ≤
      (1 / 2) ^ n * (exp (2 * τ * (x - c)) + exp (-(2 * τ) * (x - c))) := by
  have h := Real.pow_div_factorial_le_exp (x := 2 * τ * |x - c|) (by positivity) n
  have h2 : exp (2 * τ * |x - c|) ≤ exp (2 * τ * (x - c)) + exp (-(2 * τ) * (x - c)) := by
    rcases abs_cases (x - c) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
      linarith [exp_pos (-(2 * τ) * (x - c))]
    · rw [h1]
      have : 2 * τ * -(x - c) = -(2 * τ) * (x - c) := by ring
      rw [this]
      linarith [exp_pos (2 * τ * (x - c))]
  have e : (τ * |x - c|) ^ n / n ! = (1 / 2) ^ n * ((2 * τ * |x - c|) ^ n / n !) := by
    have h2 : (2 * τ * |x - c|) ^ n = 2 ^ n * (τ * |x - c|) ^ n := by
      rw [← mul_pow]
      ring_nf
    rw [h2, mul_div_assoc, ← mul_assoc,
      show ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 by rw [← mul_pow]; norm_num, one_mul]
  rw [e]
  apply mul_le_mul_of_nonneg_left (h.trans h2) (by positivity)

/-! ### Main approximation -/

theorem approx (a η : ℝ) (hη : 0 < η) : ∃ P : ℝ[X],
    (∀ x, OMA.S_mo_47656.halfLineInd a x ≤ P.eval x) ∧
    ∫ x, P.eval x ∂(gaussianReal 0 1) ≤
      ∫ x, OMA.S_mo_47656.halfLineInd a x ∂(gaussianReal 0 1) + η := by
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  have hT : ∫ x, OMA.S_mo_47656.halfLineInd a x ∂γ = γ.real (Ici a) := by
    unfold OMA.S_mo_47656.halfLineInd
    exact integral_indicator_one measurableSet_Ici
  rw [hT]
  set V := ∫ x, x ^ 2 ∂γ with hV
  let B : ℕ → Set ℝ := fun k => Ici (a - 1 / ((k : ℝ) + 1)) ∪ {x | (k : ℝ) + 1 < |x|}
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    measurableSet_Ici.union (measurableSet_lt measurable_const continuous_abs.measurable)
  have hBanti : Antitone B := by
    intro k l hkl x hx
    have hkl' : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    have hd : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hkl'
    rcases hx with hx | hx
    · left
      simp only [mem_Ici] at hx ⊢
      linarith
    · right
      simp only [mem_setOf_eq] at hx ⊢
      linarith
  have hBint : ⋂ k, B k = Ici a := by
    ext x
    simp only [mem_iInter, mem_union, mem_Ici, mem_setOf_eq, B]
    constructor
    · intro h
      by_contra hx
      push_neg at hx
      obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / (a - x)) |x|)
      have hax : 0 < a - x := by linarith
      have hk1 : 1 / (a - x) < (k : ℝ) + 1 := by linarith [le_max_left (1 / (a - x)) |x|]
      have hk2 : |x| < (k : ℝ) + 1 := by linarith [le_max_right (1 / (a - x)) |x|]
      rcases h k with h1 | h1
      · have : 1 / ((k : ℝ) + 1) < a - x := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hax] at hk1
          linarith
        linarith
      · linarith
    · intro hx k
      left
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hlim : Tendsto (fun k => γ.real (B k)) atTop (𝓝 (γ.real (Ici a))) := by
    have h := tendsto_measure_iInter_atTop (μ := γ) (fun k => (hBm k).nullMeasurableSet) hBanti
      ⟨0, measure_ne_top _ _⟩
    rw [hBint] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have hlim2 : Tendsto (fun k : ℕ => V / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2) atTop atTop := by
      have : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp this
    exact tendsto_const_nhds.div_atTop h1
  obtain ⟨k, hk1, hk2⟩ := ((hlim.eventually (gt_mem_nhds (show γ.real (Ici a) <
      γ.real (Ici a) + η / 4 by linarith))).and
    (hlim2.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by linarith)))).exists
  set R : ℝ := (k : ℝ) + 1 with hR
  have hR0 : 0 < R := by positivity
  set δ : ℝ := 1 / R with hδ
  have hδ0 : 0 < δ := by positivity
  set ε : ℝ := η / 8 with hε
  have hε0 : 0 < ε := by positivity
  let phi : ℝ → ℝ := fun x => max 0 (min 1 ((x - (a - δ)) / δ))
  have hphic : Continuous phi := by fun_prop
  have hphi01 : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hphige : ∀ x, OMA.S_mo_47656.halfLineInd a x ≤ phi x := by
    intro x
    unfold OMA.S_mo_47656.halfLineInd
    by_cases hx : x ∈ Ici a
    · rw [indicator_of_mem hx]
      have : 1 ≤ (x - (a - δ)) / δ := by
        rw [le_div_iff₀ hδ0]
        simp only [mem_Ici] at hx
        linarith
      simp only [phi]
      rw [min_eq_left this]
      exact le_max_right _ _
    · rw [indicator_of_notMem hx]
      exact (hphi01 x).1
  have hphile : ∀ x, phi x ≤ (B k).indicator 1 x := by
    intro x
    by_cases hx : x ∈ B k
    · rw [indicator_of_mem hx]
      exact (hphi01 x).2
    · rw [indicator_of_notMem hx]
      have hx' : x < a - δ := by
        by_contra h
        push_neg at h
        exact hx (Or.inl h)
      have : (x - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp only [phi, Pi.one_apply]
      exact max_le le_rfl ((min_le_right _ _).trans this)
  set lam : ℝ := π / (2 * R + 2) with hlam
  have hlam0 : 0 < lam := by positivity
  set c : ℝ := R + 1 with hc
  let h : ℝ → ℝ := fun s => phi (c - arccos s / lam)
  have hhc : Continuous h := by
    simp only [h]
    fun_prop
  have hh01 : ∀ s, 0 ≤ h s ∧ h s ≤ 1 := fun s => hphi01 _
  have hhphi : ∀ x, |x| ≤ R → h (cos (lam * (x - c))) = phi x := by
    intro x hx
    have hx' := abs_le.mp hx
    have h1 : 0 ≤ -(lam * (x - c)) := by
      have : x - c ≤ 0 := by rw [hc]; linarith
      nlinarith
    have h2 : -(lam * (x - c)) ≤ π := by
      have e : lam * (2 * R + 2) = π := by
        rw [hlam]
        field_simp
      have : -(x - c) ≤ 2 * R + 2 := by rw [hc]; linarith
      nlinarith
    simp only [h]
    rw [← cos_neg, arccos_cos h1 h2]
    congr 1
    field_simp
    ring
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 h hhc.continuousOn ε hε0
  obtain ⟨K, W, hK, hW, hgood⟩ := good_poly_cos p
  have hpc : ∀ x, |p.eval (cos (lam * (x - c))) - h (cos (lam * (x - c)))| < ε := fun x =>
    hp _ ⟨neg_one_le_cos _, cos_le_one _⟩
  set τ : ℝ := W * lam with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set I : ℝ := ∫ x, (exp (2 * τ * (x - c)) + exp (-(2 * τ) * (x - c))) ∂γ with hI
  have hIint : Integrable (fun x => exp (2 * τ * (x - c)) + exp (-(2 * τ) * (x - c))) γ :=
    (integrable_exp_shift _ _).add (integrable_exp_shift _ _)
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * K * (1 / 2) ^ (2 * m + 2) * I < η / 4 := by
    have ht : Tendsto (fun m : ℕ => 2 * K * (1 / 2 : ℝ) ^ (2 * m + 2) * I) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (2 * m + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_atTop_mono (fun m => by show m ≤ 2 * m + 2; omega) tendsto_id)
      have := (h1.const_mul (2 * K)).mul_const I
      simpa using this
    exact (ht.eventually (gt_mem_nhds (by linarith))).exists
  set N : ℕ := 2 * m + 2 with hN
  have hNeven : Even N := ⟨m + 1, by omega⟩
  obtain ⟨Q, hQ⟩ := hgood (2 * m + 1)
  set Kc : ℝ := K * τ ^ N / N ! with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let e : ℝ → ℝ := fun x => Kc * (x - c) ^ N
  have he0 : ∀ x, 0 ≤ e x := fun x => mul_nonneg hKc0 (hNeven.pow_nonneg _)
  have herr : ∀ x, |p.eval (cos (lam * (x - c))) - Q.eval (lam * (x - c))| ≤ e x := by
    intro x
    have := hQ (lam * (x - c))
    have e1 : K * (W * |lam * (x - c)|) ^ (2 * m + 1 + 1) / (2 * m + 1 + 1)! = e x := by
      simp only [e, hKc, hτ, hN]
      rw [abs_mul, abs_of_pos hlam0, show 2 * m + 1 + 1 = 2 * m + 2 by ring]
      rw [show (W * (lam * |x - c|)) ^ (2 * m + 2) = (W * lam) ^ (2 * m + 2) * |x - c| ^ (2 * m + 2)
        by ring, ← hN, hNeven.pow_abs]
      ring
    rw [← e1]
    exact this
  let P : ℝ[X] := Q.comp (C lam * (X - C c)) + C ε + C Kc * (X - C c) ^ N + C (1 / R ^ 2) * X ^ 2
  have hPeval : ∀ x, P.eval x = Q.eval (lam * (x - c)) + ε + e x + x ^ 2 / R ^ 2 := by
    intro x
    simp only [P, e, eval_add, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_pow]
    ring
  refine ⟨P, ?_, ?_⟩
  · intro x
    rw [hPeval]
    have h1 := (abs_le.mp (herr x)).2
    have h2 := (abs_lt.mp (hpc x)).1
    by_cases hx : |x| ≤ R
    · rw [hhphi x hx] at h2
      have := hphige x
      have : 0 ≤ x ^ 2 / R ^ 2 := by positivity
      linarith
    · push_neg at hx
      have hx2 : 1 < x ^ 2 / R ^ 2 := by
        rw [one_lt_div (by positivity)]
        have := sq_lt_sq' (by linarith [abs_nonneg x, neg_abs_le x]) hx
        rwa [sq_abs] at this
      have hind : OMA.S_mo_47656.halfLineInd a x ≤ 1 := by
        unfold OMA.S_mo_47656.halfLineInd
        by_cases h' : x ∈ Ici a
        · rw [indicator_of_mem h']
        · rw [indicator_of_notMem h']; norm_num
      have := (hh01 (cos (lam * (x - c)))).1
      linarith
  · have hup : ∀ x, P.eval x ≤ (B k).indicator 1 x + 2 * ε + 2 * e x + x ^ 2 / R ^ 2 := by
      intro x
      rw [hPeval]
      have h1 := (abs_le.mp (herr x)).1
      have h2 := (abs_lt.mp (hpc x)).2
      have h3 : h (cos (lam * (x - c))) ≤ (B k).indicator 1 x := by
        by_cases hx : |x| ≤ R
        · rw [hhphi x hx]
          exact hphile x
        · push_neg at hx
          have hxB : x ∈ B k := Or.inr hx
          rw [indicator_of_mem hxB]
          exact (hh01 _).2
      linarith
    have hint_e : Integrable e γ := by
      have : e = fun x => (C Kc * (X - C c) ^ N).eval x := by
        funext x
        simp [e]
      rw [this]
      exact integrable_poly _
    have hint_sq : Integrable (fun x : ℝ => x ^ 2 / R ^ 2) γ :=
      (integrable_pow_g 2).div_const _
    have hint_ind : Integrable ((B k).indicator (1 : ℝ → ℝ)) γ :=
      (integrable_const (1 : ℝ)).indicator (hBm k)
    have hrhs : Integrable (fun x => (B k).indicator 1 x + 2 * ε + 2 * e x + x ^ 2 / R ^ 2) γ :=
      ((hint_ind.add (integrable_const _)).add (hint_e.const_mul 2)).add hint_sq
    have hmono := integral_mono (integrable_poly P) hrhs hup
    have iA : Integrable (fun x => (B k).indicator 1 x + 2 * ε + 2 * e x) γ :=
      (hint_ind.add (integrable_const _)).add (hint_e.const_mul 2)
    have iA' : Integrable (fun x => (B k).indicator 1 x + 2 * ε) γ :=
      hint_ind.add (integrable_const _)
    have iE : Integrable (fun x => 2 * e x) γ := hint_e.const_mul 2
    have iI : Integrable (fun x => (B k).indicator (1 : ℝ → ℝ) x) γ := hint_ind
    have hsplit : ∫ x, ((B k).indicator 1 x + 2 * ε + 2 * e x + x ^ 2 / R ^ 2) ∂γ =
        γ.real (B k) + 2 * ε + 2 * ∫ x, e x ∂γ + V / R ^ 2 := by
      rw [integral_add iA hint_sq, integral_add iA' iE, integral_add iI (integrable_const _),
        integral_indicator_one (hBm k), integral_const, integral_const_mul, integral_div]
      simp [hV]
    have he_int : ∫ x, e x ∂γ ≤ K * (1 / 2) ^ N * I := by
      have hpt : ∀ x, e x ≤ K * ((1 / 2) ^ N *
          (exp (2 * τ * (x - c)) + exp (-(2 * τ) * (x - c)))) := by
        intro x
        have hmp := moment_pt τ c hτ0 N x
        have e2 : e x = K * ((τ * |x - c|) ^ N / N !) := by
          show Kc * (x - c) ^ N = _
          rw [show (τ * |x - c|) ^ N = τ ^ N * |x - c| ^ N from mul_pow _ _ _, hNeven.pow_abs,
            hKc]
          ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left hmp hK
      have h1 := integral_mono hint_e ((hIint.const_mul _).const_mul K) hpt
      have h2 : ∫ x, K * ((1 / 2) ^ N * (exp (2 * τ * (x - c)) + exp (-(2 * τ) * (x - c)))) ∂γ =
          K * (1 / 2) ^ N * I := by
        rw [integral_const_mul, integral_const_mul, hI]
        ring
      linarith
    have hm' : 2 * K * (1 / 2) ^ N * I < η / 4 := hm
    linarith

theorem key : ∀ a : ℝ, ∃ P : ℕ → Polynomial ℝ,
    (∀ n x, OMA.S_mo_47656.halfLineInd a x ≤ (P n).eval x) ∧
    Tendsto (fun n => ∫ x, (P n).eval x ∂(gaussianReal 0 1)) atTop
      (𝓝 (∫ x, OMA.S_mo_47656.halfLineInd a x ∂(gaussianReal 0 1))) := by
  intro a
  choose P hP1 hP2 using fun n : ℕ => approx a (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨P, hP1, ?_⟩
  have hind : Integrable (OMA.S_mo_47656.halfLineInd a) (gaussianReal 0 1) := by
    unfold OMA.S_mo_47656.halfLineInd
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => integral_mono hind (integrable_poly _) (hP1 n)) (fun n => hP2 n)
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (tendsto_const_nhds (x := ∫ x, OMA.S_mo_47656.halfLineInd a x ∂(gaussianReal 0 1))).add h0
  rw [add_zero] at h1
  exact h1

end OMA.P_mo_47656

theorem OMA.solution : type_of% @OMA.S_mo_47656.main := OMA.P_mo_47656.key
