import OMAStatements.S_mo_466096

open Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval

namespace OMA.S_mo_466096

noncomputable def graphVel (m : ℝ) : Vel 2 :=
  fun t i => if i = 0 then 1 else m * Real.cos (m ^ 3 * t)

lemma graphVel_cont (m : ℝ) : Continuous (graphVel m) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [graphVel] <;> fun_prop

lemma graph_speed_cont (v : Vel 2) (hv : Continuous v) : Continuous (fun t => speed (v t)) := by
  unfold speed
  simp only [Fin.sum_univ_two]
  exact ((((continuous_apply 0).comp hv).pow 2).add (((continuous_apply 1).comp hv).pow 2)).sqrt

lemma graph_coord_le (u : Fin 2 → ℝ) (i : Fin 2) : |u i| ≤ speed u := by
  unfold speed
  rw [Fin.sum_univ_two]
  have aux (x : ℝ) (hx : x ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2) : |x| ≤ Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
    simpa [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt hx)
  fin_cases i
  · exact aux _ (by change u 0 ^ 2 ≤ _; linarith [sq_nonneg (u 1)])
  · exact aux _ (by change u 1 ^ 2 ≤ _; linarith [sq_nonneg (u 0)])

lemma graph_speed_le (u : Fin 2 → ℝ) : speed u ≤ |u 0| + |u 1| := by
  unfold speed
  rw [Fin.sum_univ_two]
  have h : u 0 ^ 2 + u 1 ^ 2 ≤ (|u 0| + |u 1|)^2 := by
    nlinarith [sq_abs (u 0), sq_abs (u 1), mul_nonneg (abs_nonneg (u 0)) (abs_nonneg (u 1))]
  simpa [Real.sqrt_sq (show 0 ≤ |u 0| + |u 1| by positivity)] using Real.sqrt_le_sqrt h

lemma graph_floor : ⌊((2 / 3 : ℝ)⁻¹)⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (by norm_num : 0 ≤ (2 / 3 : ℝ)⁻¹)]
  norm_num

lemma graph_inc (m : ℝ) (hm : 1 ≤ m) (s t : ℝ) :
    (∫ r in s..t, graphVel m r 1) =
      (Real.sin (m ^ 3 * t) - Real.sin (m ^ 3 * s)) / m ^ 2 := by
  have hm0 : m ≠ 0 := by linarith
  have hd (r : ℝ) : HasDerivAt (fun x => Real.sin (m ^ 3 * x) / m ^ 2)
      (graphVel m r 1) r := by
    convert (((Real.hasDerivAt_sin (m ^ 3 * r)).comp r ((hasDerivAt_id r).const_mul (m ^ 3))).div_const (m ^ 2)) using 1 <;> try rfl
    simp [graphVel]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun r _ => hd r) ((continuous_apply 1).comp (graphVel_cont m) |>.intervalIntegrable s t)]
  ring

lemma graph_holder_one (m : ℝ) (hm : 1 ≤ m) :
    HolderBound 1 (2 / 3) 3 (signature (graphVel m)) := by
  intro s t hs hst ht ε hε
  let x := t - s
  have hx : 0 ≤ x := sub_nonneg.mpr hst
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  let y := (Real.sin (m ^ 3 * t) - Real.sin (m ^ 3 * s)) / m ^ 2
  let z := x ^ (2 / 3 : ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg hx _
  have hz3 : z ^ 3 = x ^ 2 := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hxz : x ≤ z := by
    by_contra! h
    have := pow_lt_pow_left₀ h hz (by decide : (3 : ℕ) ≠ 0)
    rw [hz3] at this
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]
  have hyl : |y| ≤ m * x := by
    dsimp [y]
    rw [abs_div, abs_of_nonneg (sq_nonneg m), div_le_iff₀ (by positivity : 0 < m ^ 2)]
    calc
      _ ≤ |m ^ 3 * t - m ^ 3 * s| := Real.abs_sin_sub_sin_le _ _
      _ = m * x * m ^ 2 := by rw [← mul_sub, abs_of_nonneg (mul_nonneg (by positivity) hx)]; dsimp [x]; ring
  have hyb : |y| ≤ 2 / m ^ 2 := by
    dsimp [y]
    rw [abs_div, abs_of_nonneg (sq_nonneg m)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg m)
    apply abs_le.mpr
    constructor <;> linarith [Real.sin_le_one (m^3*t), Real.sin_le_one (m^3*s), Real.neg_one_le_sin (m^3*t), Real.neg_one_le_sin (m^3*s)]
  have hyz : |y| ≤ 2 * z := by
    by_cases hmx : m ^ 3 * x ≤ 1
    · have hh : m * x ≤ z := by
        by_contra! hc
        have hh := pow_lt_pow_left₀ hc hz (by decide : (3 : ℕ) ≠ 0)
        rw [hz3] at hh
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hmx)]
      linarith
    · have hh : 1 / m ^ 2 ≤ z := by
        by_contra! hc
        have hh := pow_lt_pow_left₀ hc hz (by decide : (3 : ℕ) ≠ 0)
        rw [hz3, div_pow, one_pow, lt_div_iff₀ (by positivity : 0 < (m ^ 2) ^ 3)] at hh
        have hpos : 0 ≤ m ^ 3 * x := by positivity
        nlinarith [mul_nonneg (show 0 ≤ m ^ 3 * x - 1 by linarith) hpos]
      calc
        |y| ≤ 2 / m ^ 2 := hyb
        _ = 2 * (1 / m^2) := by ring
        _ ≤ 2 * z := by linarith
  let u : Fin 2 → ℝ := fun i => if i = 0 then x else y
  refine ⟨fun _ => u, continuous_const, ?_, ?_⟩
  · rw [intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    have hh := graph_speed_le u
    simp [u, abs_of_nonneg hx] at hh
    change speed u ≤ 3 * z + ε
    linarith
  · intro w hw
    cases w with
    | nil => rfl
    | cons i w =>
      have hw' : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
      subst w
      simp only [signature, one_mul, intervalIntegral.integral_const, sub_zero, one_smul]
      fin_cases i
      · change x = (∫ r in s..t, graphVel m r 0)
        simp [graphVel, x]
      · exact (graph_inc m hm s t).symm

noncomputable def graphX (v : Vel 2) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, v r 0

lemma graphX_deriv {v : Vel 2} (hv : Continuous v) (t : ℝ) :
    HasDerivAt (graphX v) (v t 0) t := by
  have hc := (continuous_apply (0 : Fin 2)).comp hv
  exact (integral_hasStrictDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

lemma graphX_cont {v : Vel 2} (hv : Continuous v) : Continuous (graphX v) :=
  continuous_iff_continuousAt.mpr fun t => (graphX_deriv hv t).continuousAt

@[local simp] lemma graphX_zero (v : Vel 2) : graphX v 0 = 0 := by simp [graphX]

lemma graph_power {v : Vel 2} (hv : Continuous v) (n : ℕ) (t : ℝ) :
    signature v 0 t (List.replicate n 0) = (graphX v t) ^ n / (n.factorial : ℝ) := by
  induction n generalizing t with
  | zero => simp [signature]
  | succ n ih =>
    rw [List.replicate_succ, signature]
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hns : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd (r : ℝ) : HasDerivAt (fun r => (graphX v r) ^ (n+1) / ((n+1).factorial : ℝ))
        ((graphX v r) ^ n / (n.factorial : ℝ) * v r 0) r := by
      convert (((graphX_deriv hv r).pow (n+1)).div_const ((n+1).factorial : ℝ)) using 1 <;> try rfl
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_one_sub_one]
      field_simp
    simp_rw [ih]
    have hc : Continuous (fun r => (graphX v r) ^ n / (n.factorial : ℝ) * v r 0) :=
      (((graphX_cont hv).pow n).div_const _).mul ((continuous_apply 0).comp hv)
    rw [integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable 0 t)]
    simp

lemma graph_moment {v : Vel 2} (hv : Continuous v) (n : ℕ) :
    (∫ r in (0 : ℝ)..1, (graphX v r) ^ n * v r 1) =
       (n.factorial : ℝ) * signature v 0 1 (1 :: List.replicate n 0) := by
  rw [signature]
  simp_rw [graph_power hv]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext r
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma graph_poly {u v : Vel 2} (hu : Continuous u) (hv : Continuous v) (p : Polynomial ℝ)
    (he : ∀ w, w.length ≤ p.natDegree + 1 → signature u 0 1 w = signature v 0 1 w) :
    (∫ r in (0 : ℝ)..1, p.eval (graphX u r) * u r 1) =
    (∫ r in (0 : ℝ)..1, p.eval (graphX v r) * v r 1) := by
  have hsum (a : Vel 2) (ha : Continuous a) :
      (∫ r in (0 : ℝ)..1, p.eval (graphX a r) * a r 1) =
      ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * (∫ r in (0 : ℝ)..1, (graphX a r)^n * a r 1) := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro n hn
      exact (continuous_const.mul (((graphX_cont ha).pow n).mul ((continuous_apply 1).comp ha))).intervalIntegrable 0 1
  rw [hsum u hu, hsum v hv]
  apply Finset.sum_congr rfl
  intro n hn
  rw [graph_moment hu, graph_moment hv, he]
  simpa using (Finset.mem_range.mp hn)

lemma graphX_graph (m r : ℝ) : graphX (graphVel m) r = r := by
  simp [graphX, graphVel]

lemma graph_cos_integral (a : ℝ) (ha : 1 ≤ a) :
    1 / 4 ≤ ∫ r in (0 : ℝ)..1, Real.cos (a * r) ^ 2 := by
  have ha0 : a ≠ 0 := by linarith
  have hd (r : ℝ) : HasDerivAt (fun r => r / 2 + Real.sin (2 * a * r) / (4*a))
      (Real.cos (a * r) ^ 2) r := by
    convert (((hasDerivAt_id r).div_const 2).add (((Real.hasDerivAt_sin (2*a*r)).comp r
      ((hasDerivAt_id r).const_mul (2*a))).div_const (4*a))) using 1 <;> try rfl
    change Real.cos (a * r)^2 = 1 / 2 + Real.cos (2*a*r) * (2*a*1) / (4*a)
    rw [show 2*a*r = 2*(a*r) by ring, Real.cos_two_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (a*r)]
  have hc : Continuous (fun r => Real.cos (a * r) ^ 2) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  have hs := Real.neg_one_le_sin (2 * a)
  have hd : -(1/4) ≤ Real.sin (2*a) / (4*a) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
    nlinarith
  linarith

lemma graphX_bound {u : Vel 2} (hu : Continuous u) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    |graphX u r| ≤ ∫ t in (0 : ℝ)..1, speed (u t) := by
  have hc := graph_speed_cont u hu
  calc
    _ ≤ (∫ t in (0 : ℝ)..r, |u t 0|) := abs_integral_le_integral_abs hr.1
    _ ≤ (∫ t in (0 : ℝ)..r, speed (u t)) :=
      intervalIntegral.integral_mono hr.1 (((continuous_apply 0).comp hu).abs.intervalIntegrable 0 r)
        (hc.intervalIntegrable 0 r) fun t => graph_coord_le (u t) 0
    _ ≤ _ := integral_mono_interval le_rfl hr.1 hr.2
      (Eventually.of_forall fun t => Real.sqrt_nonneg _) (hc.intervalIntegrable 0 1)

lemma graph_obstruction (L m : ℝ) (hL : 1 ≤ L) (hm : 32 * (L + 1) ≤ m) :
    ∃ N, ¬ CCLe N (signature (graphVel m) 0 1) (L - 1) := by
  let c : ℝ → ℝ := fun r => Real.cos (m ^ 3 * r)
  have hc : Continuous c := by dsimp [c]; fun_prop
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-L) L c hc.continuousOn (1/8) (by norm_num)
  refine ⟨p.natDegree + 1, ?_⟩
  intro h
  obtain ⟨u, hu, hlen, he⟩ := h 1 (by norm_num)
  have hlen' : (∫ r in (0 : ℝ)..1, speed (u r)) ≤ L := by linarith
  have hpabs (x : ℝ) (hx : x ∈ Icc (-L) L) : |p.eval x| ≤ 2 := by
    have h := (abs_sub_abs_le_abs_sub (p.eval x) (c x)).trans (le_of_lt (hp x hx))
    have hc1 : |c x| ≤ 1 := Real.abs_cos_le_one _
    linarith
  have hupper : (∫ r in (0 : ℝ)..1, p.eval (graphX u r) * u r 1) ≤ 2 * L := by
    have hf := (p.continuous.comp (graphX_cont hu)).mul ((continuous_apply 1).comp hu)
    have hg := (graph_speed_cont u hu).const_mul (2 : ℝ)
    calc
      _ ≤ (∫ r in (0 : ℝ)..1, 2 * speed (u r)) := by
        refine integral_mono_on zero_le_one (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) ?_
        intro r hr
        have hxr : graphX u r ∈ Icc (-L) L := abs_le.mp ((graphX_bound hu r hr).trans hlen')
        calc
          _ ≤ |p.eval (graphX u r) * u r 1| := le_abs_self _
          _ = |p.eval (graphX u r)| * |u r 1| := abs_mul _ _
          _ ≤ 2 * speed (u r) := mul_le_mul (hpabs _ hxr) (graph_coord_le (u r) 1) (abs_nonneg _) (by norm_num)
      _ ≤ 2 * L := by rw [intervalIntegral.integral_const_mul]; linarith
  have hm1 : 1 ≤ m := by linarith
  have hlower : m / 8 ≤ (∫ r in (0 : ℝ)..1, p.eval (graphX (graphVel m) r) * graphVel m r 1) := by
    simp only [graphX_graph, graphVel, show (1 : Fin 2) ≠ 0 by decide, if_false]
    change m / 8 ≤ ∫ r in (0 : ℝ)..1, p.eval r * (m * c r)
    have hf : Continuous (fun r => m * c r ^ 2 - m / 8) := ((hc.pow 2).const_mul m).sub continuous_const
    have hg := p.continuous.mul (hc.const_mul m)
    calc
      m / 8 ≤ (∫ r in (0 : ℝ)..1, m * c r ^ 2 - m / 8) := by
        rw [intervalIntegral.integral_sub (f := fun r => m * c r ^ 2) (g := fun _ => m / 8)
          (((hc.pow 2).const_mul m).intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, one_smul]
        have hi := graph_cos_integral (m^3) (show 1 ≤ m ^ 3 by exact one_le_pow₀ hm1)
        change 1 / 4 ≤ ∫ r in (0 : ℝ)..1, c r ^ 2 at hi
        nlinarith [mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hi)]
      _ ≤ _ := by
        refine integral_mono_on zero_le_one (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) ?_
        intro r hr
        have hpr : |p.eval r - c r| ≤ 1 / 8 := le_of_lt (hp r ⟨by linarith [hr.1], hr.2.trans hL⟩)
        have hcr : |c r| ≤ 1 := Real.abs_cos_le_one _
        have he' : |(p.eval r - c r) * c r| ≤ 1 / 8 := by
          rw [abs_mul]
          simpa using mul_le_mul hpr hcr (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/8)
        have hd := (abs_le.mp he').1
        nlinarith [mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hd)]
  rw [graph_poly hu (graphVel_cont m) p he] at hupper
  linarith

end OMA.S_mo_466096

open OMA.S_mo_466096

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466096.main) := by
  intro h
  obtain ⟨C, hC, h⟩ := h 2 (2 / 3) (by norm_num) (by norm_num)
  let L : ℝ := C * 3 + 1
  let m : ℝ := 32 * (L + 1)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hm : 1 ≤ m := by dsimp [m]; linarith
  have hb := graph_holder_one m hm
  have hl : IsLift (2 / 3) (signature (graphVel m)) := by
    refine ⟨fun _ => graphVel m, 3, fun _ => graphVel_cont m, fun _ => ?_, ?_⟩
    · simpa only [graph_floor] using hb
    · intros
      exact tendsto_const_nhds
  obtain ⟨N, hN⟩ := graph_obstruction L m hL (by rfl)
  apply hN
  have h' := h (signature (graphVel m)) 3 (by norm_num) hl (by simpa only [graph_floor] using hb)
     N 0 1 (by norm_num) (by norm_num) (by norm_num)
  convert h' using 1
  simp [L]
