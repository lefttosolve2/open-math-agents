import OMAStatements.S_mo_458991
namespace OMA.X_mo_458991

open Filter Set Polynomial Complex
open scoped Topology BigOperators

noncomputable section

def h (n : ℕ) : ℝ :=
  (harmonic (n + 1) : ℝ) - Real.log (n + 1) - Real.eulerMascheroniConstant

def x (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma x_pos (n : ℕ) : 0 < x n := by unfold x; positivity

lemma q0 (n : ℕ) : x n ≤ 1 := by
  unfold x
  rw [inv_le_one₀ (by positivity : 0 < (n : ℝ) + 1)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

lemma x_lim : Tendsto x atTop (𝓝 0) := by
  unfold x
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma h_lim : Tendsto h atTop (𝓝 0) := by
  have ht := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  unfold h
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, sub_self] using
    (ht.sub_const Real.eulerMascheroniConstant)

def delta (u : ℝ) : ℝ := -Real.log (1 - u) - u

lemma q1 : AnalyticAt ℝ delta 0 := by
  unfold delta
  apply AnalyticAt.fun_sub _ analyticAt_id
  apply AnalyticAt.fun_neg
  exact (show AnalyticAt ℝ (fun u : ℝ => 1 - u) 0 by fun_prop).log (by norm_num)

lemma q2 : deriv delta 0 = 0 := by
  have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hlog := (Real.hasDerivAt_log (x := (1 : ℝ) - 0) (by norm_num)).comp 0 hsub
  have hh := (hlog.neg.sub (hasDerivAt_id (0 : ℝ))).deriv
  change deriv delta 0 = _ at hh
  simpa only [Function.comp_def, sub_zero, inv_one, one_mul, neg_neg, sub_self] using hh

lemma q3 :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ u in 𝓝 0, delta u = u ^ 2 * R u := by
  obtain ⟨R, hR, he⟩ := q1.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨R, hR, ?_⟩
  filter_upwards [he] with u hu
  simpa [Finset.sum_range_succ, iteratedDeriv_one, q2, delta, smul_eq_mul] using hu

lemma q4 (n : ℕ) : h n - h (n + 1) = delta (x (n + 1)) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hn' : 0 < (n : ℝ) + 1 + 1 := by positivity
  have he : 1 - ((n : ℝ) + 1 + 1)⁻¹ = ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) := by
    field_simp
    ring
  unfold h delta x
  rw [harmonic_succ (n + 1)]
  push_cast
  rw [he, Real.log_div hn.ne' hn'.ne']
  ring

lemma q5 (n : ℕ) : x (n + 1) / (1 - x (n + 1)) = x n := by
  unfold x
  push_cast
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hn' : 0 < (n : ℝ) + 1 + 1 := by positivity
  field_simp
  ring

def q6 (N : ℕ) (u : ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, (1 - u) ^ k) / (1 - u) ^ N

lemma q7 (N : ℕ) : AnalyticAt ℝ (q6 N) 0 := by
  unfold q6
  refine AnalyticAt.fun_div (Finset.analyticAt_fun_sum _ (fun i _ => by fun_prop)) ?_ ?_
  · fun_prop
  · simp

lemma q8 (N : ℕ) : q6 N 0 = N := by
  simp [q6]

lemma q9 (N : ℕ) {u : ℝ} (hu : 1 - u ≠ 0) :
    (u / (1 - u)) ^ N - u ^ N = u ^ (N + 1) * q6 N u := by
  have hsum : (∑ i ∈ Finset.range N, (1 - u) ^ i) * u = 1 - (1 - u) ^ N := by
    have h := geom_sum_mul (1 - u) N
    linear_combination -h
  unfold q6
  rw [div_pow, pow_succ, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ hu)).2
  calc
    _ = u ^ N * (1 - (1 - u) ^ N) := by
      rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hu)]
      ring
    _ = _ := by rw [← hsum]; ring

lemma qa {F : ℝ → ℝ} (ha : AnalyticAt ℝ F 0) (h0 : F 0 = 0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ u in 𝓝 0, F u = u * R u := by
  obtain ⟨R, hR, he⟩ := ha.exists_eventuallyEq_sum_add_pow_mul 1
  exact ⟨R, hR, by simpa [h0, smul_eq_mul] using he⟩

lemma qb (N : ℕ) (hN : 1 ≤ N) :
    ∃ P : ℝ[X], P.eval 0 = 0 ∧ ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ u in 𝓝 0,
        delta u - (P.eval (u / (1 - u)) - P.eval u) = u ^ (N + 1) * R u := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hn : N = 0
    · subst N
      obtain ⟨R, hR, he⟩ := q3
      exact ⟨0, by simp, R, hR, by simpa using he⟩
    · obtain ⟨P, hP, R, hR, hdiff⟩ := ih (by omega)
      let c := R 0 / (N : ℝ)
      let F (u : ℝ) := R u - c * q6 N u
      have hFa : AnalyticAt ℝ F 0 :=
        hR.fun_sub (analyticAt_const.fun_mul (q7 N))
      have hF0 : F 0 = 0 := by
        have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
        simp [F, c, q8, div_mul_cancel₀ _ hn']
      obtain ⟨S, hS, hS'⟩ := qa hFa hF0
      refine ⟨P + C c * X ^ N, by simp [hP, zero_pow hn], S, hS, ?_⟩
      have hnear : ∀ᶠ u : ℝ in 𝓝 0, 1 - u ≠ 0 :=
        ((continuous_const.sub continuous_id).continuousAt (x := (0 : ℝ))).eventually_ne
          (by norm_num)
      filter_upwards [hdiff, hS', hnear] with u hu hs hne
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      calc
        _ = delta u - (P.eval (u / (1 - u)) - P.eval u) -
            c * ((u / (1 - u)) ^ N - u ^ N) := by ring
        _ = u ^ (N + 1) * F u := by rw [hu, q9 N hne]; unfold F; ring
        _ = _ := by rw [hs, pow_succ]; ring

lemma qc (N n : ℕ) (hN : 1 ≤ N) :
    x (n + 1) ^ (N + 1) ≤ x n ^ N - x (n + 1) ^ N := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hn' : 0 < (n : ℝ) + 1 + 1 := by positivity
  have he : x n = x (n + 1) + x n * x (n + 1) := by
    unfold x
    push_cast
    field_simp
  have hmono : x (n + 1) ≤ x n := by
    rw [he]
    have hp := x_pos n
    have hp' := x_pos (n + 1)
    nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have hpk : x (n + 1) ^ k ≤ x n ^ k := pow_le_pow_left₀ (x_pos _).le hmono _
  have h₁ := mul_le_mul_of_nonneg_right hpk (x_pos n).le
  have h₂ := mul_le_mul_of_nonneg_left hmono (pow_nonneg (x_pos (n + 1)).le k)
  have h₃ := mul_le_mul_of_nonneg_right (h₂.trans h₁) (x_pos (n + 1)).le
  rw [pow_succ, pow_succ, pow_succ]
  conv_rhs => rw [show x n ^ k * x n =
      x n ^ k * (x (n + 1) + x n * x (n + 1)) from congrArg (fun t => x n ^ k * t) he]
  have h₄ := mul_le_mul_of_nonneg_right hpk (x_pos (n + 1)).le
  nlinarith

lemma qd (N : ℕ) (hN : 1 ≤ N) :
    ∃ P : ℝ[X], P.eval 0 = 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ‖h n - P.eval (x n)‖ ≤ C * x n ^ N := by
  obtain ⟨P, hP, R, hRa, hR⟩ := qb N hN
  let E (n : ℕ) := h n - P.eval (x n)
  have hE : Tendsto E atTop (𝓝 0) := by
    have hp := (P.continuous.continuousAt (x := (0 : ℝ))).tendsto.comp x_lim
    simpa [E, hP, Function.comp_def] using h_lim.sub hp
  have hx' := x_lim.comp (tendsto_add_atTop_nat 1)
  have hb : ∀ᶠ n in atTop, ‖R (x (n + 1))‖ < ‖R 0‖ + 1 :=
    ((hRa.continuousAt.tendsto.comp hx').norm).eventually_lt_const (by linarith)
  have hEq : ∀ᶠ n in atTop, E n - E (n + 1) = x (n + 1) ^ (N + 1) * R (x (n + 1)) := by
    filter_upwards [hx'.eventually hR] with n hn
    change delta (x (n + 1)) -
      (P.eval (x (n + 1) / (1 - x (n + 1))) - P.eval (x (n + 1))) = _ at hn
    rw [q5] at hn
    rw [show E n - E (n + 1) = (h n - h (n + 1)) -
      (P.eval (x n) - P.eval (x (n + 1))) by unfold E; ring, q4]
    exact hn
  let C := ‖R 0‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hh : ∀ᶠ n in atTop,
      ‖E n - E (n + 1)‖ ≤ C * (x n ^ N - x (n + 1) ^ N) := by
    filter_upwards [hEq, hb] with n hn hbₙ
    rw [hn, norm_mul, Real.norm_of_nonneg (pow_nonneg (x_pos _).le _)]
    calc
      _ ≤ x (n + 1) ^ (N + 1) * C := mul_le_mul_of_nonneg_left hbₙ.le
        (pow_nonneg (x_pos _).le _)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (qc N n hN) hC
  obtain ⟨m, hm⟩ := eventually_atTop.mp hh
  refine ⟨P, hP, C, hC, eventually_atTop.mpr ⟨m, ?_⟩⟩
  intro n hn
  have hk : ∀ k : ℕ, ‖E n - E (n + k)‖ ≤ C * (x n ^ N - x (n + k) ^ N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hm (n + k) (by omega)
      rw [← Nat.add_assoc]
      calc
        _ ≤ ‖E n - E (n + k)‖ + ‖E (n + k) - E (n + k + 1)‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ _ := by linarith
  have hshift : Tendsto (fun k : ℕ => n + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat n
  have he' := hE.comp hshift
  have hx₀ := x_lim.comp hshift
  have hxpow : Tendsto (fun k : ℕ => x (n + k) ^ N) atTop (𝓝 0) := by
    simpa [zero_pow (Nat.ne_of_gt hN), Function.comp_def] using hx₀.pow N
  have ht₁ : Tendsto (fun k : ℕ => ‖E n - E (n + k)‖) atTop (𝓝 ‖E n‖) := by
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := E n)).sub he').norm
  have ht₂ : Tendsto (fun k : ℕ => C * (x n ^ N - x (n + k) ^ N)) atTop (𝓝 (C * x n ^ N)) := by
    simpa using ((tendsto_const_nhds (x := x n ^ N)).sub hxpow).const_mul C
  exact le_of_tendsto_of_tendsto' ht₁ ht₂ hk

lemma qe (P : ℝ[X]) (hP : P.eval 0 = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖P.eval t‖ ≤ A * t := by
  obtain ⟨Q, hQ⟩ := (X_dvd_iff (f := P)).mpr ((coeff_zero_eq_eval_zero P).trans hP)
  let A := ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖
  refine ⟨A, Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro t ht
  rw [hQ, eval_mul, eval_X, norm_mul, Real.norm_of_nonneg ht.1, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ ht.1
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)

def qf (N : ℕ) (P : ℝ[X]) (t : ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, ((-z) * ((P.eval t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)

def qg (N : ℕ) (P : ℝ[X]) (j : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, ((-z) ^ k / (k.factorial : ℂ)) * ((P ^ k).coeff j : ℂ)

lemma qh (N : ℕ) (P : ℝ[X]) (j : ℕ) :
    Differentiable ℂ (qg N P j) := by
  unfold qg
  fun_prop

def qi (N : ℕ) (P : ℝ[X]) := (N - 1) * P.natDegree + 1

lemma qj (N : ℕ) (P : ℝ[X]) (t : ℝ) (z : ℂ) :
    qf N P t z = ∑ j ∈ Finset.range (qi N P), qg N P j z * (t : ℂ) ^ j := by
  unfold qf qg
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hd : (P ^ k).natDegree < qi N P := by
    have h₁ : k ≤ N - 1 := by have := Finset.mem_range.mp hk; omega
    unfold qi
    exact Nat.lt_succ_of_le (natDegree_pow_le.trans (Nat.mul_le_mul_right _ h₁))
  simp_rw [mul_pow, mul_div_right_comm, mul_assoc, ← Finset.mul_sum,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Polynomial.eval_eq_sum_range' hd, eval_pow]

lemma qk (u v : ℂ) :
    ‖Complex.exp u - Complex.exp v‖ ≤
      Real.exp ‖v‖ * (‖u - v‖ * Real.exp ‖u - v‖) := by
  have he : Complex.exp u - Complex.exp v =
      Complex.exp v * (Complex.exp (u - v) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, show v + (u - v) = u by ring]
  rw [he, norm_mul]
  apply mul_le_mul (Complex.norm_exp_le_exp_norm _) _ (norm_nonneg _) (Real.exp_pos _).le
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (u - v) 1

lemma ql {N : ℕ} {P : ℝ[X]} (hP : P.eval 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (happrox : ∀ᶠ n in atTop, ‖h n - P.eval (x n)‖ ≤ C * x n ^ N) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ M →
      ‖Complex.exp (-z * (h n : ℂ)) - qf N P (x n) z‖ ≤ B * x n ^ N := by
  obtain ⟨A, hA, hbound⟩ := qe P hP
  let B₁ := Real.exp (M * A) * (M * C * Real.exp (M * C))
  let B₂ := (M * A) ^ N * Real.exp (M * A)
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, ?_⟩
  filter_upwards [happrox] with n hn z hz
  let u : ℂ := (-z) * (h n : ℂ)
  let v : ℂ := (-z) * ((P.eval (x n) : ℝ) : ℂ)
  have hx₁ := q0 n
  have hx₀ := (x_pos n).le
  have hpow₁ := pow_le_one₀ hx₀ hx₁ (n := N)
  have hv : ‖v‖ ≤ M * A * x n := by
    dsimp [v]
    rw [norm_mul, norm_neg, Complex.norm_real, mul_assoc]
    exact mul_le_mul hz (hbound _ ⟨hx₀, hx₁⟩) (norm_nonneg _) hM
  have hv' : ‖v‖ ≤ M * A := hv.trans (mul_le_of_le_one_right (mul_nonneg hM hA) hx₁)
  have huv : ‖u - v‖ ≤ M * C * x n ^ N := by
    change ‖(-z) * (h n : ℂ) - (-z) * ((P.eval (x n) : ℝ) : ℂ)‖ ≤ _
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_neg, Complex.norm_real, mul_assoc]
    exact mul_le_mul hz hn (norm_nonneg _) hM
  have huv' : ‖u - v‖ ≤ M * C := huv.trans (mul_le_of_le_one_right (mul_nonneg hM hC) hpow₁)
  have h₁ : ‖Complex.exp u - Complex.exp v‖ ≤ B₁ * x n ^ N := by
    refine (qk u v).trans ?_
    have he := mul_le_mul huv (Real.exp_le_exp.mpr huv') (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hM hC) (pow_nonneg hx₀ _))
    calc
      _ ≤ Real.exp (M * A) * ((M * C * x n ^ N) * Real.exp (M * C)) :=
        mul_le_mul (Real.exp_le_exp.mpr hv') he (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = _ := by unfold B₁; ring
  have h₂ : ‖Complex.exp v - qf N P (x n) z‖ ≤ B₂ * x n ^ N := by
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp v N).trans ?_
    calc
      _ ≤ (M * A * x n) ^ N * Real.exp (M * A) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv _) (Real.exp_le_exp.mpr hv')
          (Real.exp_pos _).le (pow_nonneg (mul_nonneg (mul_nonneg hM hA) hx₀) _)
      _ = _ := by unfold B₂; rw [mul_pow]; ring
  exact (norm_sub_le_norm_sub_add_norm_sub (Complex.exp u) (Complex.exp v) _).trans
    (by rw [add_mul]; exact add_le_add h₁ h₂)

def qm (z : ℂ) : ℂ := Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))

def qn (n : ℕ) (z : ℂ) : ℂ := Complex.exp (-z * (Real.log ((n : ℝ) + 1) : ℂ))

def qo (n : ℕ) (z : ℂ) : ℂ := Complex.exp (-z * ((harmonic (n + 1) : ℚ) : ℂ))

lemma qp (n : ℕ) (z : ℂ) :
    qo n z = qm z * (qn n z * Complex.exp (-z * (h n : ℂ))) := by
  unfold qo qm qn h
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma qq (n : ℕ) (z : ℂ) : qn n z = 1 / ((n : ℂ) + 1) ^ z := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hn.ne'
  rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn']
  unfold qn
  congr 1
  have hlog : Complex.log ((n : ℂ) + 1) = (Real.log ((n : ℝ) + 1) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
      (Complex.ofReal_log hn.le).symm
  rw [hlog, mul_comm]

lemma qr (n : ℕ) (z : ℂ) : ‖qn n z‖ = ((n : ℝ) + 1) ^ (-z.re) := by
  unfold qn
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.neg_re, Real.rpow_def_of_pos (by positivity)]
  congr 1
  ring

lemma qs (n j : ℕ) (z : ℂ) :
    qn n z * (x n : ℂ) ^ j = qn n (z + j) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
  simp only [qq, one_div, Complex.cpow_add _ _ hn, Complex.cpow_natCast, mul_inv,
    x, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, inv_pow]

def qt (N : ℕ) (P : ℝ[X]) (n : ℕ) (z : ℂ) : ℂ :=
  qn n z * (Complex.exp (-z * (h n : ℂ)) - qf N P (x n) z)

lemma qu (N : ℕ) (P : ℝ[X]) (n : ℕ) :
    Differentiable ℂ (qt N P n) := by
  unfold qt qn qf
  fun_prop

def qv (N : ℕ) : Set ℂ := {z | (1 : ℝ) - N < z.re}

lemma qw (N : ℕ) : IsOpen (qv N) := isOpen_lt continuous_const Complex.continuous_re

lemma qx (N : ℕ) : Convex ℝ (qv N) := by
  change Convex ℝ (Complex.reCLM ⁻¹' Ioi ((1 : ℝ) - N))
  exact (convex_Ioi _).linear_preimage Complex.reCLM.toLinearMap

lemma qy {N : ℕ} {P : ℝ[X]} (hP : P.eval 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (happrox : ∀ᶠ n in atTop, ‖h n - P.eval (x n)‖ ≤ C * x n ^ N)
    {a M : ℝ} (ha : (1 : ℝ) - N < a) (hM : 0 ≤ M) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ n in atTop,
      ∀ z : ℂ, a ≤ z.re → ‖z‖ ≤ M → ‖qt N P n z‖ ≤ u n := by
  obtain ⟨B, hB, hBound⟩ := ql hP hC happrox hM
  let u (n : ℕ) := B * ((n : ℝ) + 1) ^ (-a - N : ℝ)
  have hs : Summable u := by
    apply Summable.mul_left
    have hg := (Real.summable_nat_rpow (p := -a - N)).mpr (by linarith)
    have hs' := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (-a - N) : ℝ)) 1).mpr hg
    simpa only [Nat.cast_add, Nat.cast_one] using hs'
  refine ⟨u, hs, ?_⟩
  filter_upwards [hBound] with n hn z hz hzm
  have hn₀ : 0 < (n : ℝ) + 1 := by positivity
  have hh : ‖qn n z‖ ≤ ((n : ℝ) + 1) ^ (-a) := by
    rw [qr]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  rw [qt, norm_mul]
  calc
    _ ≤ ((n : ℝ) + 1) ^ (-a) * (B * x n ^ N) :=
      mul_le_mul hh (hn z hzm) (norm_nonneg _) (Real.rpow_nonneg hn₀.le _)
    _ = u n := by
      rw [x, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hn₀.le]
      unfold u
      rw [show -a - (N : ℝ) = -a + -N by ring, Real.rpow_add hn₀]
      ring

def remainder (N : ℕ) (P : ℝ[X]) (z : ℂ) : ℂ := ∑' n : ℕ, qt N P n z

lemma qz {N : ℕ} {P : ℝ[X]} (hP : P.eval 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (happrox : ∀ᶠ n in atTop, ‖h n - P.eval (x n)‖ ≤ C * x n ^ N) :
    DifferentiableOn ℂ (remainder N P) (qv N) ∧
      ∀ z ∈ qv N, Summable (fun n : ℕ => qt N P n z) := by
  have hloc (z : ℂ) (hz : z ∈ qv N) :
      ∃ U ∈ 𝓝 z, IsOpen U ∧ HasSumUniformlyOn (qt N P) (remainder N P) U := by
    let a := ((1 : ℝ) - N + z.re) / 2
    let M := ‖z‖ + 1
    have hr : (1 : ℝ) - N < z.re := hz
    have ha : (1 : ℝ) - N < a := by dsimp [a]; linarith
    have ha' : a < z.re := by dsimp [a]; linarith
    have hM : 0 ≤ M := by dsimp [M]; positivity
    let U : Set ℂ := {w | a < w.re ∧ ‖w‖ < M}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
    have hzU : z ∈ U := ⟨ha', by dsimp [M]; linarith⟩
    obtain ⟨u, hu, hBound⟩ := qy hP hC happrox ha hM
    refine ⟨U, hU.mem_nhds hzU, hU, HasSumUniformlyOn.of_norm_le_summable_eventually hu ?_⟩
    rw [Nat.cofinite_eq_atTop]
    exact hBound.mono fun n hn w hw => hn w hw.1.le hw.2.le
  constructor
  · intro z hz
    obtain ⟨U, hUz, hU, hsum⟩ := hloc z hz
    have hdiff : DifferentiableOn ℂ (remainder N P) U :=
      ((hasSumUniformlyOn_iff_tendstoUniformlyOn.mp hsum).tendstoLocallyUniformlyOn).differentiableOn
        (Eventually.of_forall fun s => DifferentiableOn.fun_sum fun n _ =>
          (qu N P n).differentiableOn) hU
    exact (hdiff.differentiableAt hUz).differentiableWithinAt
  · intro z hz
    obtain ⟨U, hUz, _, hsum⟩ := hloc z hz
    exact (hsum.hasSum (mem_of_mem_nhds hUz)).summable

def poles : Set ℂ := {z | ∃ j : ℕ, z = 1 - (j : ℂ)}

def qA (j : ℕ) (z : ℂ) : ℂ := z + (j : ℂ) - 1

def qB (d : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range d, qA j z

def qC (N : ℕ) (P : ℝ[X]) (z : ℂ) : ℂ :=
  qm z *
    (remainder N P z * qB (qi N P) z +
      ∑ j ∈ Finset.range (qi N P), qg N P j z * riemannZeta₁ (z + j) *
        (∏ k ∈ (Finset.range (qi N P)).erase j, qA k z))

def qD (N : ℕ) (P : ℝ[X]) (z : ℂ) : ℂ :=
  qC N P z / qB (qi N P) z

lemma qE (d : ℕ) : Differentiable ℂ (qB d) := by
  unfold qB qA
  fun_prop

lemma qF {z : ℂ} (hz : z ∉ poles) (j : ℕ) : qA j z ≠ 0 := by
  intro he
  apply hz
  refine ⟨j, ?_⟩
  unfold qA at he
  linear_combination he

lemma qG (d : ℕ) {z : ℂ} (hz : z ∉ poles) : qB d z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => qF hz j

lemma qH {z : ℂ} (hz : 1 < z.re) : z ∉ poles := by
  rintro ⟨j, he⟩
  rw [he, Complex.sub_re, Complex.one_re, Complex.natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) j]

lemma qI {N : ℕ} {P : ℝ[X]} (hr : DifferentiableOn ℂ (remainder N P) (qv N)) :
    DifferentiableOn ℂ (qC N P) (qv N) := by
  unfold qC
  have hg : Differentiable ℂ qm := by unfold qm; fun_prop
  have hp (s : Finset ℕ) : Differentiable ℂ (fun z : ℂ => ∏ k ∈ s, qA k z) := by
    unfold qA
    fun_prop
  have hζ (j : ℕ) : Differentiable ℂ (fun z : ℂ => riemannZeta₁ (z + j)) :=
    differentiable_riemannZeta₁.comp (by fun_prop)
  refine hg.differentiableOn.mul ((hr.mul (qE _).differentiableOn).add ?_)
  exact DifferentiableOn.fun_sum fun j _ =>
    (((qh N P j).mul (hζ j)).mul (hp _)).differentiableOn

lemma qJ (N : ℕ) (P : ℝ[X]) {z : ℂ} (hz : z ∉ poles) :
    qD N P z = qm z *
      (remainder N P z + ∑ j ∈ Finset.range (qi N P),
        qg N P j z * riemannZeta (z + j)) := by
  let d := qi N P
  let D := qB d z
  have hD : D ≠ 0 := qG d hz
  have hcross (j : ℕ) (hj : j ∈ Finset.range d) :
      riemannZeta₁ (z + j) * (∏ k ∈ (Finset.range d).erase j, qA k z) =
        riemannZeta (z + j) * D := by
    have hjz : z + (j : ℂ) ≠ 1 := sub_ne_zero.mp (qF hz j)
    rw [riemannZeta_eq_inv_sub_mul hjz]
    unfold D qB
    rw [← Finset.mul_prod_erase (Finset.range d) (fun k => qA k z) hj]
    change _ = ((qA j z)⁻¹ * _) * (qA j z * _)
    field_simp [qF hz j]
  unfold qD qC
  change _ / D = _
  apply (div_eq_iff hD).2
  rw [mul_assoc, add_mul, Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc, hcross j hj]
  ring

lemma qK {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => qn n s) := by
  have h := (Complex.summable_one_div_nat_cpow (p := s)).mpr hs
  simpa only [qq, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℂ) ^ s) 1).mpr h

lemma qL {N : ℕ} {P : ℝ[X]}
    (hr : ∀ z ∈ qv N, Summable (fun n : ℕ => qt N P n z))
    {z : ℂ} (hz : 1 < z.re) :
    qD N P z = ∑' n : ℕ, qo n z := by
  have hhalf : z ∈ qv N := by
    change (1 : ℝ) - N < z.re
    linarith [Nat.cast_nonneg (α := ℝ) N]
  let d := qi N P
  let f (j n : ℕ) := qg N P j z * qn n (z + j)
  have hz' (j : ℕ) : 1 < (z + (j : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsum (j : ℕ) : Summable (f j) := (qK (hz' j)).mul_left _
  have ht (j : ℕ) : qg N P j z * riemannZeta (z + j) = ∑' n : ℕ, f j n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (hz' j), ← tsum_mul_left]
    simp [f, qq]
  rw [qJ N P (qH hz)]
  change qm z * ((∑' n : ℕ, qt N P n z) +
    ∑ j ∈ Finset.range d, qg N P j z * riemannZeta (z + j)) = _
  simp_rw [ht]
  rw [← Summable.tsum_finsetSum (fun j _ => hsum j),
    ← (hr z hhalf).tsum_add (summable_sum (s := Finset.range d) (fun j _ => hsum j)), ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [qp, qt, qj, mul_sub, Finset.mul_sum]
  have he : ∑ j ∈ Finset.range d, qn n z * (qg N P j z * (x n : ℂ) ^ j) =
      ∑ j ∈ Finset.range d, f j n := by
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [← qs]
    ring
  change qm z * (qn n z * Complex.exp (-z * (h n : ℂ)) -
    (∑ j ∈ Finset.range d, qn n z * (qg N P j z * (x n : ℂ) ^ j)) +
      (∑ j ∈ Finset.range d, f j n)) = _
  rw [he, sub_add_cancel]

lemma qM {N M : ℕ} (h : N ≤ M) : qv N ⊆ qv M := by
  intro z hz
  change (1 : ℝ) - M < z.re
  have hz' : (1 : ℝ) - N < z.re := hz
  have h' : (N : ℝ) ≤ M := by exact_mod_cast h
  linarith

lemma qN {N M : ℕ} {P Q : ℝ[X]}
    (hp : DifferentiableOn ℂ (qC N P) (qv N))
    (hq : DifferentiableOn ℂ (qC M Q) (qv M))
    (hp' : ∀ z : ℂ, 1 < z.re → qD N P z = ∑' n : ℕ, qo n z)
    (hq' : ∀ z : ℂ, 1 < z.re → qD M Q z = ∑' n : ℕ, qo n z)
    {z : ℂ} (hz₁ : z ∈ qv N) (hz₂ : z ∈ qv M) (hz : z ∉ poles) :
    qD N P z = qD M Q z := by
  let K := min N M
  let f (w : ℂ) := qC N P w * qB (qi M Q) w
  let g (w : ℂ) := qC M Q w * qB (qi N P) w
  have hK (w : ℂ) (h₁ : w ∈ qv N) (h₂ : w ∈ qv M) : w ∈ qv K := by
    rcases Nat.le_total N M with h | h <;> simpa only [K, min_eq_left h, min_eq_right h]
      using ‹w ∈ qv _›
  have hf : AnalyticOnNhd ℂ f (qv K) :=
    ((hp.mono (qM (min_le_left _ _))).mul (qE _).differentiableOn).analyticOnNhd
      (qw _)
  have hg : AnalyticOnNhd ℂ g (qv K) :=
    ((hq.mono (qM (min_le_right _ _))).mul (qE _).differentiableOn).analyticOnNhd
      (qw _)
  have hn : ∀ᶠ w : ℂ in 𝓝 (2 : ℂ), 1 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re)
  have he : f =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [hn] with w hw
    have he := (hp' w hw).trans (hq' w hw).symm
    exact (div_eq_div_iff (qG _ (qH hw))
      (qG _ (qH hw))).mp he
  have h₂ : (2 : ℂ) ∈ qv K := by
    change (1 : ℝ) - K < (2 : ℂ).re
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq hg (qx _).isPreconnected h₂ he
  exact (div_eq_div_iff (qG _ hz) (qG _ hz)).2 (hall (hK z hz₁ hz₂))

lemma qO (N : ℕ) : (poles ∩ qv N).Finite := by
  apply (Set.finite_range (fun j : Fin N => (1 : ℂ) - (j.val : ℂ))).subset
  rintro z ⟨⟨j, rfl⟩, hz⟩
  change (1 : ℝ) - N < ((1 : ℂ) - (j : ℂ)).re at hz
  rw [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hz
  have hj : j < N := by exact_mod_cast (show (j : ℝ) < N by linarith)
  exact ⟨⟨j, hj⟩, rfl⟩

lemma qP (z : ℂ) : ∃ n : ℕ, z ∈ qv (n + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-z.re)
  refine ⟨n, ?_⟩
  change (1 : ℝ) - ((n + 1 : ℕ) : ℝ) < z.re
  push_cast
  linarith

lemma qQ {N : ℕ} {z : ℂ} (hz : z ∈ qv N) :
    ∀ᶠ w in 𝓝[≠] z, w ∈ qv N ∧ w ∉ poles := by
  let A : Set ℂ := SDiff.sdiff (poles ∩ qv N) ({z} : Set ℂ)
  have hA : IsClosed A := ((qO N).subset (sdiff_subset : A ⊆ _)).isClosed
  have hzA : z ∈ Aᶜ := by simp [A]
  have h₁ : ∀ᶠ w in 𝓝[≠] z, w ∈ Aᶜ :=
    nhdsWithin_le_nhds (hA.isOpen_compl.mem_nhds hzA)
  have h₂ : ∀ᶠ w in 𝓝[≠] z, w ∈ qv N :=
    nhdsWithin_le_nhds ((qw N).mem_nhds hz)
  filter_upwards [h₁, h₂, (self_mem_nhdsWithin (a := z) (s := ({z} : Set ℂ)ᶜ))] with w hw hwh hwz
  exact ⟨hwh, fun hwp => hw ⟨⟨hwp, hwh⟩, hwz⟩⟩

lemma qR {N : ℕ} {z : ℂ} (hz : z ∈ qv N) (hzn : z ∉ poles) :
    ∀ᶠ w in 𝓝 z, w ∈ qv N ∧ w ∉ poles := by
  have hA : IsClosed (poles ∩ qv N) := (qO N).isClosed
  have hzA : z ∈ (poles ∩ qv N)ᶜ := fun h => hzn h.1
  filter_upwards [hA.isOpen_compl.mem_nhds hzA, (qw N).mem_nhds hz] with w hw hwh
  exact ⟨hwh, fun hwp => hw ⟨hwp, hwh⟩⟩

lemma qS (P : ℝ[X]) :
    qC 1 P 1 = Complex.exp (-(Real.eulerMascheroniConstant : ℂ)) := by
  simp [qC, qm, qB, qA, qi, qg]

lemma qT (P : ℝ[X]) (z : ℂ) : qB (qi 1 P) z = z - 1 := by
  simp [qB, qA, qi]

end

end OMA.X_mo_458991

open Filter Set
open scoped Topology

open OMA.X_mo_458991 in
theorem OMA.solution : type_of% @OMA.S_mo_458991.main := by
  classical
  have hdata (n : ℕ) := qd (n + 1) (Nat.succ_pos _)
  choose P hP C hC happrox using hdata
  have hn (n : ℕ) : DifferentiableOn ℂ (qC (n + 1) (P n)) (qv (n + 1)) :=
    qI (qz (hP n) (hC n) (happrox n)).1
  have ha (n : ℕ) (z : ℂ) (hz : 1 < z.re) :
      qD (n + 1) (P n) z = ∑' i : ℕ, qo i z :=
    qL (qz (hP n) (hC n) (happrox n)).2 hz
  choose k hk using qP
  let F (z : ℂ) := qD (k z + 1) (P (k z)) z
  have heg (n : ℕ) (z : ℂ) (hz : z ∈ qv (n + 1)) (hzn : z ∉ poles) :
      F z = qD (n + 1) (P n) z :=
    qN (hn (k z)) (hn n) (ha (k z)) (ha n) (hk z) hz hzn
  have hweak {n : ℕ} {z : ℂ} (hz : z ∈ qv (n + 1)) :
      F =ᶠ[𝓝[≠] z] qD (n + 1) (P n) :=
    (qQ hz).mono fun w hw => heg n w hw.1 hw.2
  have hstrong {n : ℕ} {z : ℂ} (hz : z ∈ qv (n + 1)) (hzn : z ∉ poles) :
      F =ᶠ[𝓝 z] qD (n + 1) (P n) :=
    (qR hz hzn).mono fun w hw => heg n w hw.1 hw.2
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro z _
    have hna := (hn (k z)).analyticOnNhd (qw _) z (hk z)
    have hda := (qE (qi (k z + 1) (P (k z)))).analyticAt z
    exact (hna.meromorphicAt.div hda.meromorphicAt).congr (hweak (hk z)).symm
  · intro z hz
    have hz' : z ∉ poles := hz.2
    have hna := (hn (k z)).differentiableAt ((qw _).mem_nhds (hk z))
    have hda := (qE (qi (k z + 1) (P (k z)))).differentiableAt (x := z)
    have hdiv := hna.div hda (qG _ hz')
    exact ((hstrong (hk z) hz').differentiableAt_iff.mpr hdiv).differentiableWithinAt
  · intro z hz
    exact ha (k z) z hz
  · have h1 : (1 : ℂ) ∈ qv (0 + 1) := by norm_num [qv]
    have ht := ((hn 0).continuousOn.continuousAt ((qw _).mem_nhds h1)).tendsto
    have hh := ht.mono_left (nhdsWithin_le_nhds (s := ({(1 : ℂ)} : Set ℂ)ᶜ))
    rw [qS] at hh
    apply hh.congr'
    filter_upwards [hweak h1, (self_mem_nhdsWithin (a := (1 : ℂ)) (s := ({(1 : ℂ)} : Set ℂ)ᶜ))]
      with z hz hz₀
    have hz₁ : z ≠ 1 := hz₀
    rw [hz, qD, qT, ← mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz₁)]
