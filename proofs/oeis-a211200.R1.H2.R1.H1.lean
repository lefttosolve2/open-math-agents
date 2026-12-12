import OMAReductions.R_oeis_a211200_R1_H2_R1

-- Step oeis-a211200.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a211200.R1.H2.R1
-- Credit: @ksepehr

/-!
## Five explicit thresholds involving Euler's constant
Use the corrected harmonic-sum enclosure at 32. Bound the two nested
exponentials by degree-13 Taylor polynomials with a certified remainder,
first scaling the argument down by 4 and then by 32. The proposed decimal
endpoints are rationals. Every comparison is checked in the kernel.
-/

namespace Thresholds
open Real Filter Topology

-- Corrected harmonic bounds from the proof of OEIS A227581.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L13-L14 (via LTS Wiki)
private noncomputable def lo (z : ℝ) := z/2 - z^2/12
private noncomputable def hi (z : ℝ) := lo z + z^4/120

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L18-L32 (via LTS Wiki)
private lemma positive_from_deriv {f : ℝ → ℝ} (hf : f 0 = 0) {s : ℝ}
    (hs : 0 ≤ s) (hd : ∀ x ∈ Set.Icc 0 s,
      ∃ v : ℝ, HasDerivAt f v x ∧ 0 ≤ v) : 0 ≤ f s := by
  have H : MonotoneOn f (Set.Icc 0 s) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).choose_spec.1.continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun x hx => by
        obtain ⟨v,hv,hp⟩ := hd x (interior_subset hx)
        simpa only [hv.deriv] using hp)
  simpa only [hf] using H (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs

private lemma d_lo (z : ℝ) : HasDerivAt lo (1/2 - 2*z/12) z := by
  have h := hasDerivAt_id' z
  convert ((h.div_const 2).fun_sub ((h.pow 2).div_const 12)) using 1 <;> first | rfl | ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L38-L40 (via LTS Wiki)
private lemma d_hi (z : ℝ) : HasDerivAt hi (1/2 - 2*z/12 + 4*z^3/120) z := by
  have h := hasDerivAt_id' z
  convert (((h.div_const 2).fun_sub ((h.pow 2).div_const 12))).fun_add ((h.pow 4).div_const 120) using 1 <;> first | rfl | ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L46-L86 (via LTS Wiki)
private lemma step_lo (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    lo (s) - lo (s/(1+s)) ≤ log (1+s) - s/(1+s) := by
  apply sub_nonneg.mp
  apply positive_from_deriv (f := fun s => (log (1+s) - s/(1+s)) - (lo (s) - lo (s/(1+s)))) (by norm_num [lo,hi]) hs
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hp : 0 < 1+x := by linarith [hx.1]
  have hm : 0 < 1-x := by linarith [hx.2]
  have h := hasDerivAt_id' x
  have dp := h.const_add 1
  have dm := h.const_sub 1
  have hd1 := h.fun_div dp hp.ne'
  have de := (dp.log hp.ne').fun_sub hd1
  have dc := (d_lo x).fun_sub ((d_lo _).comp x hd1)
  refine ⟨x^4/(6*(1+x)^3), ?_, ?_⟩
  · convert de.fun_sub dc using 1
    all_goals try rfl
    all_goals field_simp [hp.ne',hm.ne']
    all_goals ring
  · positivity

private lemma step_hi (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    log (1+s) - s/(1+s) ≤ hi (s) - hi (s/(1+s)) := by
  apply sub_nonneg.mp
  apply positive_from_deriv (f := fun s => (hi (s) - hi (s/(1+s))) - (log (1+s) - s/(1+s))) (by norm_num [lo,hi]) hs
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hp : 0 < 1+x := by linarith [hx.1]
  have hm : 0 < 1-x := by linarith [hx.2]
  have h := hasDerivAt_id' x
  have dp := h.const_add 1
  have dm := h.const_sub 1
  have hd1 := h.fun_div dp hp.ne'
  have de := (dp.log hp.ne').fun_sub hd1
  have dc := (d_hi x).fun_sub ((d_hi _).comp x hd1)
  refine ⟨x^6*(5+5*x+x^2)/(30*(1+x)^5), ?_, ?_⟩
  · convert dc.fun_sub de using 1
    all_goals try rfl
    all_goals field_simp [hp.ne',hm.ne']
    all_goals ring
  · positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L135-L135 (via LTS Wiki)
private noncomputable def ordE (n : ℕ) : ℝ := (harmonic n : ℝ) - log n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L138-L138 (via LTS Wiki)
private noncomputable def z (n : ℕ) : ℝ := 1/(n:ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L141-L157 (via LTS Wiki)
private lemma ord_step (n : ℕ) (hn : 2 ≤ n) :
    lo (z n) - lo (z (n+1)) ≤ ordE n - ordE (n+1) ∧
    ordE n - ordE (n+1) ≤ hi (z n) - hi (z (n+1)) := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hz : 0 ≤ z n := by unfold z; positivity
  have hz' : z n < 1 := by unfold z; rw [div_lt_one (by linarith)]; linarith
  have ha : z n / (1+z n) = z (n+1) := by
    unfold z
    push_cast
    field_simp
  have hb : 1+z n = ((n:ℝ)+1)/n := by unfold z; field_simp
  have he : log (1+z n) - z n/(1+z n) = ordE n - ordE (n+1) := by
    rw [ha,hb,Real.log_div (by positivity) (by positivity)]
    simp [ordE,z,harmonic_succ]
    ring
  rw [ha] at he
  simpa only [ha,he] using And.intro (step_lo (z n) hz hz') (step_hi (z n) hz hz')

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L177-L178 (via LTS Wiki)
private lemma z_lim : Tendsto z atTop (𝓝 0) := by
  exact tendsto_one_div_atTop_nhds_zero_nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a227581.lean#L200-L224 (via LTS Wiki)
private lemma enclose {e a b : ℕ → ℝ} (he : Tendsto e atTop (𝓝 eulerMascheroniConstant))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n, 2 ≤ n → a n - a (n+1) ≤ e n - e (n+1) ∧
        e n - e (n+1) ≤ b n - b (n+1)) (n : ℕ) (hn : 2 ≤ n) :
    a n ≤ e n - eulerMascheroniConstant ∧ e n - eulerMascheroniConstant ≤ b n := by
  have H (j : ℕ) : e (n+j) - a (n+j) ≤ e n - a n ∧ e n - b n ≤ e (n+j) - b (n+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h1,h2⟩ := h (n+j) (by omega)
      rw [← Nat.add_assoc]
      exact ⟨by linarith [ih.1],by linarith [ih.2]⟩
  have hlim (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto (fun j => e (n+j) - g (n+j)) atTop (𝓝 eulerMascheroniConstant) := by
    simpa [Function.comp_def,Nat.add_comm] using (he.sub hg).comp (tendsto_add_atTop_nat n)
  have h1 := le_of_tendsto (hlim a ha) (Eventually.of_forall (fun j => (H j).1))
  have h2 := ge_of_tendsto (hlim b hb) (Eventually.of_forall (fun j => (H j).2))
  exact ⟨by linarith,by linarith⟩

private lemma ord_bounds (n : ℕ) (hn : 2 ≤ n) :
    lo (z n) ≤ ordE n - eulerMascheroniConstant ∧ ordE n - eulerMascheroniConstant ≤ hi (z n) := by
  apply enclose Real.tendsto_harmonic_sub_log _ _ ord_step n hn
  · simpa [lo] using (z_lim.div_const 2).sub ((z_lim.pow 2).div_const 12)
  · simpa [hi,lo] using ((z_lim.div_const 2).sub ((z_lim.pow 2).div_const 12)).add
      ((z_lim.pow 4).div_const 120)

/-- Enclose γ by using log 32 = 5 log 2 and the fourth-order remainder. -/
theorem gamma_bounds :
    (0.57721565 : ℝ) ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 0.57721568 := by
  have h := ord_bounds 32 (by decide)
  have h32 : harmonic 32 = 586061125622639/144403552893600 := by decide +kernel
  have l32 : log 32 = 5 * log 2 := by
    have h := Real.log_pow (2:ℝ) 5
    norm_num at h
    exact h
  norm_num [ordE, z, hi, lo, h32, l32] at h
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

end Thresholds

namespace Thresholds
open Real

-- Rational Taylor estimates from the proof of MO 347741.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-347741.lean#L1615-L1658 (via LTS Wiki)
def expSum (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ i / i.factorial

/-- Rational Lagrange remainder bound, matching `Real.exp_bound`. -/
def expRem (n : ℕ) (q : ℚ) : ℚ :=
  |q| ^ n * ((n + 1) / (n.factorial * n))

private lemma expSum_cast (n : ℕ) (q : ℚ) :
    ((expSum n q : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (q : ℝ) ^ i / i.factorial := by
  unfold expSum
  push_cast
  rfl

private lemma expRem_cast (n : ℕ) (q : ℚ) :
    ((expRem n q : ℚ) : ℝ) = |(q : ℝ)| ^ n * ((n + 1) / (n.factorial * n)) := by
  unfold expRem
  push_cast
  rfl

/-- Taylor lower bound for `exp` at a rational point. -/
theorem exp_lower {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : |q| ≤ 1) :
    ((expSum n q - expRem n q : ℚ) : ℝ) ≤ Real.exp q := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have h1 := (abs_sub_le_iff.mp h).1
  have h2 := (abs_sub_le_iff.mp h).2
  push_cast
  rw [expSum_cast, expRem_cast]
  have hsucc : (n.succ : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at h1 h2
  linarith

/-- Taylor upper bound for `exp` at a rational point. -/
theorem exp_upper {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : |q| ≤ 1) :
    Real.exp q ≤ ((expSum n q + expRem n q : ℚ) : ℝ) := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have h1 := (abs_sub_le_iff.mp h).1
  have h2 := (abs_sub_le_iff.mp h).2
  push_cast
  rw [expSum_cast, expRem_cast]
  have hsucc : (n.succ : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at h1 h2
  linarith

end Thresholds

namespace Thresholds
open Real

/-- Raise a certified Taylor bound at x/s to the integral power s. -/
def window (s : ℕ) (a b l u : ℚ) : Prop :=
  let p := a / s
  let q := b / s
  let t := expSum 14 p - expRem 14 p
  let v := expSum 14 q + expRem 14 q
  0 < s ∧ |p| ≤ 1 ∧ |q| ≤ 1 ∧ 0 ≤ t ∧ l ≤ t^s ∧ v^s ≤ u

instance windowDec (s : ℕ) (a b l u : ℚ) : Decidable (window s a b l u) := by
  unfold window
  infer_instance

lemma exp_window {s : ℕ} {a b l u : ℚ} {x : ℝ}
    (h : window s a b l u) (hx : (a:ℝ) ≤ x ∧ x ≤ (b:ℝ)) :
    (l:ℝ) ≤ exp x ∧ exp x ≤ (u:ℝ) := by
  obtain ⟨hs,hp,hq,ht,hl,hu⟩ := h
  have hs' : (0:ℝ) < s := by positivity
  have lo := exp_lower (by decide : 0 < 14) hp
  have hi := exp_upper (by decide : 0 < 14) hq
  have link (z : ℚ) : exp ((z / s : ℚ):ℝ) ^ s = exp (z:ℝ) := by
    rw [← Real.exp_nat_mul, Rat.cast_div,Rat.cast_natCast,mul_div_cancel₀ _ hs'.ne']
  have low := pow_le_pow_left₀ (by exact_mod_cast ht) lo s
  have high := pow_le_pow_left₀ (Real.exp_pos _).le hi s
  rw [link] at low high
  constructor
  · apply le_trans _ (low.trans (Real.exp_le_exp.mpr hx.1))
    exact_mod_cast hl
  · apply le_trans ((Real.exp_le_exp.mpr hx.2).trans high)
    exact_mod_cast hu

end Thresholds

namespace Thresholds
open Real

private lemma exp_gamma :
    (1.781072390 : ℝ) ≤ exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant ≤ 1.781072446 := by
  have h : window 1 0.57721565 0.57721568 1.781072390 1.781072446 := by decide +kernel
  have hx := exp_window h (x:=eulerMascheroniConstant)
  push_cast at hx
  exact hx gamma_bounds

/-- The intermediate pair x,y is a rational enclosure of exp(m/exp γ).
    Two Taylor certificates suffice, at scales 4 and 32. -/
theorem composed (m l u : ℕ) (x y : ℚ)
    (h₁ : window 4 (m/1.781072446) (m/1.781072390) x y)
    (h₂ : window 32 (x-0.57721568) (y-0.57721565) l u) :
    exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
      Set.Icc (l:ℝ) (u:ℝ) := by
  have h : ((x:ℝ) ≤ exp ((m:ℝ)/exp eulerMascheroniConstant)) ∧
      exp ((m:ℝ)/exp eulerMascheroniConstant) ≤ (y:ℝ) := by
    apply exp_window h₁
    push_cast
    exact ⟨div_le_div_of_nonneg_left (by positivity) (exp_pos _) exp_gamma.2,
      div_le_div_of_nonneg_left (by positivity) (by norm_num) exp_gamma.1⟩
  have hs := exp_window h₂ (x:=exp ((m:ℝ)/exp eulerMascheroniConstant)-eulerMascheroniConstant)
    (by
      push_cast
      exact ⟨sub_le_sub h.1 gamma_bounds.2, sub_le_sub h.2 gamma_bounds.1⟩)
  push_cast at hs
  exact hs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem case2 : exp (exp ((2:ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
    Set.Icc 12 13 := by
  simpa only [Nat.cast_ofNat] using
    composed 2 12 13 3.073813425 3.073813538 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem case3 : exp (exp ((3:ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
    Set.Icc 120 130 := by
  simpa only [Nat.cast_ofNat] using
    composed 3 120 130 5.389100154 5.389100445 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem case4 : exp (exp ((4:ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
    Set.Icc 7000 7500 := by
  simpa only [Nat.cast_ofNat] using
    composed 4 7000 7500 9.448328983 9.448329655 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem case5 : exp (exp ((5:ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
    Set.Icc 8760000 8810000 := by
  simpa only [Nat.cast_ofNat] using
    composed 5 8760000 8810000 16.565088421 16.565089888 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem case6 : exp (exp ((6:ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
    Set.Icc 2302880000000 2302910000000 := by
  simpa only [Nat.cast_ofNat] using
    composed 6 2302880000000 2302910000000 29.042400499 29.042403580 (by decide +kernel) (by decide +kernel)

end Thresholds

open Thresholds in
theorem OMA.solution : OMA.R_oeis_a211200_R1_H2_R1.H1 := by
  exact ⟨case2, case3, case4, case5, case6⟩
