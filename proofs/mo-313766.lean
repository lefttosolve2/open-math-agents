import OMAStatements.S_mo_313766

open OMA.S_mo_313766
open Filter Topology

private theorem bernoulli_formula (f : Potential) (p : ℝ) (h : Gibbs f p) :
    p = Real.exp (f (fun _ => true) - f (fun _ => false)) /
      (1 + Real.exp (f (fun _ => true) - f (fun _ => false))) := by
  obtain ⟨hp, hp', C, P, hC, hG⟩ := h
  have hc (b : Bool) :
      0 < (if b then p else 1-p) ∧
      Real.log (if b then p else 1-p) + P = f (fun _ => b) := by
    let a : ℝ := if b then p else 1-p
    let v : ℝ := f (fun _ => b)
    have hr (n : ℕ) :
        C⁻¹ ≤ a ^ n / Real.exp (-(n:ℝ)*P + (n:ℝ)*v) ∧
        a ^ n / Real.exp (-(n:ℝ)*P + (n:ℝ)*v) ≤ C := by
      have hh := hG (fun _ => b) n
      change C⁻¹ ≤ (∏ i ∈ Finset.range n, a) /
        Real.exp (-(n:ℝ)*P + ∑ i ∈ Finset.range n, v) ∧
        (∏ i ∈ Finset.range n, a) /
        Real.exp (-(n:ℝ)*P + ∑ i ∈ Finset.range n, v) ≤ C at hh
      simpa only [Finset.prod_const, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] using hh
    have ha : 0 < a := by
      have hh := lt_of_lt_of_le (inv_pos.mpr hC) (hr 1).1
      simpa only [pow_one] using (div_pos_iff.mp (by simpa only [pow_one] using hh)).resolve_right
        (fun h => (Real.exp_pos _).not_gt h.2) |>.1
    change 0 < a ∧ Real.log a + P = v
    refine ⟨ha, ?_⟩
    have hb (n : ℕ) :
        -Real.log C ≤ (n:ℝ)*(Real.log a + P - v) ∧
        (n:ℝ)*(Real.log a + P - v) ≤ Real.log C := by
      have hl := Real.log_le_log (inv_pos.mpr hC) (hr n).1
      have hu := Real.log_le_log (div_pos (pow_pos ha n) (Real.exp_pos _)) (hr n).2
      rw [Real.log_inv, Real.log_div (pow_ne_zero n ha.ne') (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at hl
      rw [Real.log_div (pow_ne_zero n ha.ne') (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at hu
      constructor <;> nlinarith
    by_contra hn
    have hd : Real.log a + P - v ≠ 0 := sub_ne_zero.mpr hn
    rcases lt_or_gt_of_ne hd with hl | hh
    · obtain ⟨n, hn⟩ := exists_nat_gt (Real.log C / -(Real.log a + P - v))
      have hmul := (div_lt_iff₀ (neg_pos.mpr hl)).mp hn
      linarith [(hb n).1]
    · obtain ⟨n, hn⟩ := exists_nat_gt (Real.log C / (Real.log a + P - v))
      have hmul := (div_lt_iff₀ hh).mp hn
      linarith [(hb n).2]
  have ht : 0 < p ∧ Real.log p + P = f (fun _ => true) := by simpa using hc true
  have hf : 0 < 1-p ∧ Real.log (1-p) + P = f (fun _ => false) := by simpa using hc false
  have he : Real.exp (f (fun _ => true) - f (fun _ => false)) = p / (1-p) := by
    rw [← ht.2, ← hf.2]
    rw [show Real.log p + P - (Real.log (1-p) + P) =
      Real.log (p / (1-p)) by rw [Real.log_div ht.1.ne' hf.1.ne']; ring,
      Real.exp_log (div_pos ht.1 hf.1)]
  rw [he]
  have hne : 1 + p / (1-p) ≠ 0 := by positivity
  apply (eq_div_iff hne).2
  field_simp [hf.1.ne']
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_313766.main := by
  intro f g p q hp hq hfg
  have hcont (b : Bool) : Continuous (fun u : Potential => u (fun _ => b)) :=
    (BoundedContinuousFunction.lipschitz_eval_const _).continuous
  let F : Potential → ℝ := fun u =>
    Real.exp (u (fun _ => true) - u (fun _ => false)) /
      (1 + Real.exp (u (fun _ => true) - u (fun _ => false)))
  have hF : Continuous F := by
    dsimp [F]
    exact (Real.continuous_exp.comp ((hcont true).sub (hcont false))).div
      (continuous_const.add (Real.continuous_exp.comp ((hcont true).sub (hcont false))))
      (fun u => by positivity)
  have hpq : Tendsto p atTop (𝓝 q) := by
    have h := (hF.tendsto g).comp hfg
    rw [bernoulli_formula g q hq]
    exact h.congr (fun n => (bernoulli_formula (f n) (p n) (hp n)).symm)
  have hE : Continuous entropy :=
    Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  exact (hE.tendsto q).comp hpq
