import OMAStatements.S_mo_326000

open Polynomial MeasureTheory Set
open OMA.S_mo_326000

lemma mo326_choose (k j : ℕ) : (k.choose (j+1) : ℝ) * (j+1) = (k.choose j : ℝ) * ((k:ℝ)-j) := by
  by_cases h : j ≤ k
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq k j
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < j), Nat.choose_eq_zero_of_lt (by omega : k < j+1)]
    simp

lemma mo326_rec (σ : ℝ) (k j : ℕ) :
    amplitude σ k (j+1) * ((j:ℝ)+1) * ((j:ℝ)+1/2) =
      - amplitude σ k j * ((k:ℝ)-j) * ((k:ℝ)+j+σ+1/2) := by
  have hn := (ascPochhammer_pos j (1/2 : ℝ) (by norm_num)).ne'
  unfold amplitude
  simp only [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, pow_succ]
  set P := (ascPochhammer ℝ j).eval ((k:ℝ)+σ+1/2)
  set Q := (ascPochhammer ℝ j).eval (1/2)
  field_simp
  have he := mo326_choose k j
  linear_combination -(P * ((k:ℝ)+σ+1/2+j) * (2*(j:ℝ)+1) * 2) * he

lemma mo326_coeff (σ : ℝ) (k n : ℕ) : (phi σ k).coeff n = if 2*(n/2) = n then amplitude σ k (n/2) else 0 := by
  classical
  unfold phi
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  split_ifs with h
  · calc
      _ = (if 2*(n/2) = n then amplitude σ k (n/2) else 0) := by
        apply Finset.sum_eq_single (n/2)
        · intro j hj hne
          rw [if_neg]
          omega
        · intro hj
          rw [if_pos h]
          have hh : k < n/2 := by simp only [Finset.mem_range] at hj; omega
          simp [amplitude, Nat.choose_eq_zero_of_lt hh]
      _ = _ := if_pos h
  · apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    omega

lemma mo326_Xd (p : Polynomial ℝ) (n : ℕ) : (X * p.derivative).coeff n = p.coeff n * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

lemma mo326_Xdd (p : Polynomial ℝ) (n : ℕ) : (X^2 * p.derivative.derivative).coeff n = p.coeff n * n * ((n:ℝ)-1) := by
  rw [pow_two, mul_assoc]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul, mo326_Xd, coeff_derivative, Nat.cast_succ]
    ring

lemma mo326_ode (σ : ℝ) (k : ℕ) (x : ℝ) :
    (1-x^2) * (phi σ k).derivative.derivative.eval x =
      (2*σ+2)*x*(phi σ k).derivative.eval x - (2*(k:ℝ)*(2*(k:ℝ)+2*σ+1))*(phi σ k).eval x := by
  let p := phi σ k
  have hp : p.derivative.derivative - X^2 * p.derivative.derivative - C (2*σ+2) * (X*p.derivative) + C (2*(k:ℝ)*(2*(k:ℝ)+2*σ+1)) * p = 0 := by
    ext n
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, mo326_Xd, mo326_Xdd, coeff_derivative]
    have hn : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    generalize n/2 = j at hn
    rcases hn with h | h <;> subst n
    · rw [show 2*j+1+1 = 2*(j+1) by omega]
      simp only [p, mo326_coeff, show 2*j/2 = j by omega, show 2*(j+1)/2 = j+1 by omega, if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linear_combination 4 * (mo326_rec σ k j)
    · simp [p, mo326_coeff, show ¬2*((2*j+1)/2) = 2*j+1 by omega,
        show ¬2*((2*j+1+1+1)/2) = 2*j+1+1+1 by omega]
  have h := congrArg (eval x) hp
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_zero] at h
  change _ = (2*σ+2)*x*p.derivative.eval x - _
  linear_combination h

lemma mo326_atzero (σ : ℝ) (k : ℕ) : (phi σ k).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, mo326_coeff]
  simp [amplitude]

lemma mo326_kzero (σ a b : ℝ) : (∫ x in a..b, |(phi σ 0).eval x|^2) = b-a := by
  simp [phi, amplitude, intervalIntegral.integral_const]

lemma mo326_energy (p : Polynomial ℝ) (d L : ℝ) (hd : 1 ≤ d) (hp0 : p.eval 0 = 1)
    (hp : ∀ x : ℝ, (1-x^2)*p.derivative.derivative.eval x = d*x*p.derivative.eval x - L*p.eval x)
    (x : ℝ) : L ≤ L*p.eval x^2 + (1-x^2)*p.derivative.eval x^2 := by
  let E : Polynomial ℝ := C L * p^2 + (1-X^2)*p.derivative^2
  have hE (t : ℝ) : E.derivative.eval t = 2*(d-1)*t*p.derivative.eval t^2 := by
    simp [E, derivative_add, derivative_mul, derivative_sub, derivative_pow, eval_add, eval_mul, eval_sub, eval_pow]
    linear_combination 2 * p.derivative.eval t * (hp t)
  have h0 : L ≤ E.eval 0 := by
    simp [E, eval_add, eval_mul, eval_sub, eval_pow, hp0, sq_nonneg]
  suffices h : L ≤ E.eval x by simpa [E, eval_add, eval_mul, eval_sub, eval_pow] using h
  by_cases hx : 0 ≤ x
  · have hm : MonotoneOn (fun t => E.eval t) (Ici (0:ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) E.continuous.continuousOn
      · exact fun t _ => (E.hasDerivAt t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [Polynomial.deriv, hE]
        have ht' : 0 ≤ t := interior_subset ht
        have hd' := sub_nonneg.mpr hd
        positivity
    exact h0.trans (hm (show 0 ∈ Ici (0:ℝ) by simp) hx hx)
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hm : AntitoneOn (fun t => E.eval t) (Iic (0:ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) E.continuous.continuousOn
      · exact fun t _ => (E.hasDerivAt t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [Polynomial.deriv, hE]
        have ht' : t ∈ Iic (0:ℝ) := interior_subset ht
        have hd' := sub_nonneg.mpr hd
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht') (sq_nonneg _)
    exact h0.trans (hm hx' (show 0 ∈ Iic (0:ℝ) by simp) hx')

lemma mo326_bound (a b d : ℝ) (hab : a < b) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : Polynomial ℝ) (L : ℝ), 1 ≤ L → p.eval 0 = 1 →
    (∀ x : ℝ, (1-x^2)*p.derivative.derivative.eval x = d*x*p.derivative.eval x - L*p.eval x) →
    c ≤ ∫ x in a..b, p.eval x^2 := by
  let G : Polynomial ℝ := (X - C a)^2 * (X - C b)^2
  let Q : Polynomial ℝ := G * (1-X^2)
  let T : Polynomial ℝ := C (-(1/2)) * (Q.derivative + C d * G * X)
  have hG (x : ℝ) : G.eval x = (x-a)^2*(x-b)^2 := by simp [G, eval_mul, eval_pow, eval_sub]
  have hQ (x : ℝ) : Q.eval x = G.eval x * (1-x^2) := by simp [Q, eval_mul, eval_sub, eval_pow]
  have hT (x : ℝ) : T.eval x = -(Q.derivative.eval x + d*G.eval x*x)/2 := by
    simp [T, eval_mul, eval_add]
    ring
  let I := ∫ x in a..b, G.eval x
  have hI : 0 < I := by
    apply intervalIntegral.integral_pos hab G.continuous.continuousOn
    · intro x hx
      rw [hG]
      positivity
    · refine ⟨(a+b)/2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hG]
      exact mul_pos (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero (by linarith))
  let S : ℝ → ℝ := fun x => 2*G.eval x + |T.derivative.eval x|
  have hS : Continuous S := (continuous_const.mul G.continuous).add T.derivative.continuous.abs
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hS.continuousOn
  let M := 1 + S z
  have hM : 0 < M := by
    have h : 0 ≤ G.eval z := by rw [hG]; positivity
    dsimp [M, S]
    positivity
  refine ⟨I/M, div_pos hI hM, ?_⟩
  intro p L hL hp0 hp
  let H := Q*p*p.derivative + T*p^2
  have hH (x : ℝ) : H.derivative.eval x =
      G.eval x * (1-x^2)*p.derivative.eval x^2 - L*G.eval x*p.eval x^2 + T.derivative.eval x * p.eval x^2 := by
    simp [H, derivative_add, derivative_mul, derivative_pow, eval_add, eval_mul, eval_pow, hT, hQ]
    linear_combination G.eval x * p.eval x * (hp x)
  have hH0 (x : ℝ) (hx : x = a ∨ x = b) : H.eval x = 0 := by
    have hG0 : G.eval x = 0 := by rcases hx with rfl | rfl <;> simp [hG]
    have hGd0 : G.derivative.eval x = 0 := by
      rcases hx with rfl | rfl <;>
        simp [G, derivative_mul, derivative_pow, derivative_sub, eval_mul, eval_pow, eval_add, eval_sub]
    have hQd0 : Q.derivative.eval x = 0 := by
      simp [Q, derivative_mul, eval_add, eval_mul, hG0, hGd0]
    simp [H, eval_add, eval_mul, hT, hQ, hG0, hQd0]
  have iF : IntervalIntegrable (fun x => H.derivative.eval x) volume a b :=
    H.derivative.continuous.intervalIntegrable a b
  have hF : (∫ x in a..b, H.derivative.eval x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H.hasDerivAt x) iF,
      hH0 b (Or.inr rfl), hH0 a (Or.inl rfl), sub_zero]
  have hP : Continuous (fun x : ℝ => p.eval x^2) := p.continuous.pow 2
  have iP : IntervalIntegrable (fun x => (L*M)*p.eval x^2) volume a b :=
    (continuous_const.mul hP).intervalIntegrable a b
  have iG : IntervalIntegrable (fun x => L*G.eval x) volume a b :=
    (continuous_const.mul G.continuous).intervalIntegrable a b
  have hi : (∫ x in a..b, L*G.eval x) ≤ ∫ x in a..b, (L*M)*p.eval x^2 + H.derivative.eval x := by
    apply intervalIntegral.integral_mono_on hab.le iG (iP.add iF)
    intro x hx
    have hg : 0 ≤ G.eval x := by rw [hG]; positivity
    have hh : 2*G.eval x + |T.derivative.eval x| ≤ S z := isMaxOn_iff.mp hzmax x hx
    have hK : 2*L*G.eval x - T.derivative.eval x ≤ L*M := by
      have hj := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ L)
      have hk : -T.derivative.eval x ≤ L*|T.derivative.eval x| :=
        (neg_le_abs _).trans (le_mul_of_one_le_left (abs_nonneg _) hL)
      dsimp [M]
      nlinarith only [hj, hk, hL]
    have he := mul_le_mul_of_nonneg_left (mo326_energy p d L hd hp0 hp x) hg
    have hk := mul_le_mul_of_nonneg_right hK (sq_nonneg (p.eval x))
    rw [hH]
    nlinarith only [he, hk]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iP iF,
    intervalIntegral.integral_const_mul, hF, add_zero] at hi
  change L*I ≤ L*M*(∫ x in a..b, p.eval x^2) at hi
  rw [mul_assoc] at hi
  apply (div_le_iff₀ hM).mpr
  rw [mul_comm]
  exact le_of_mul_le_mul_left hi (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_326000.main := by
  intro σ hs a b ha hab hb
  obtain ⟨c, hc, hbound⟩ := mo326_bound a b (2*σ+2) hab (by linarith)
  refine ⟨min c (b-a), lt_min hc (sub_pos.mpr hab), ?_⟩
  intro k hkEven
  by_cases hk : k = 0
  · subst k
    rw [mo326_kzero]
    exact min_le_right _ _
  · have hkR : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hL : 1 ≤ 2*(k:ℝ)*(2*(k:ℝ)+2*σ+1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    simp only [sq_abs]
    exact (min_le_left _ _).trans (hbound (phi σ k) _ hL (mo326_atzero σ k) (mo326_ode σ k))