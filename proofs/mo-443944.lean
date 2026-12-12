import OMAStatements.S_mo_443944

/-!
Lozio
A harmonic Fourier series on the annulus. Each mode contributes a
fixed lower bound to the second derivative energy, although the Robin
data are even absolutely summable with subcritical exponential weights.
-/

open OMA.S_mo_443944 MeasureTheory Set

namespace Lozio

lemma dge (k : ℕ) : 1 ≤ freq k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)

lemma dpos (k : ℕ) : 0 < freq k := lt_of_lt_of_le zero_lt_one (dge k)

lemma dsq (k : ℕ) : ((2:ℝ)^k)^2 = freq k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num [freq]

noncomputable def v (k : ℕ) (s : ℝ) : ℝ :=
  (Real.exp (freq k * (s-1)) - Real.exp (-freq k * (s+1))) / (freq k * 2^k)

noncomputable def w (k : ℕ) (s : ℝ) : ℝ :=
  (Real.exp (freq k * (s-1)) + Real.exp (-freq k * (s+1))) / 2^k

lemma smooth (k : ℕ) : ContDiff ℝ 2 (v k) := by
  unfold v
  fun_prop

lemma vzero (k : ℕ) : v k 0 = 0 := by simp [v]

lemma dv (k : ℕ) : deriv (v k) = w k := by
  funext s
  have ha := (((hasDerivAt_id' s).sub_const 1).const_mul (freq k)).exp
  have hb := (((hasDerivAt_id' s).add_const 1).const_mul (-freq k)).exp
  have hd := dpos k
  unfold v w
  refine ((ha.sub hb).div_const (freq k * 2^k)).deriv.trans ?_
  field_simp
  ring

lemma dw (k : ℕ) (s : ℝ) : HasDerivAt (w k) (freq k ^ 2 * v k s) s := by
  have ha := (((hasDerivAt_id' s).sub_const 1).const_mul (freq k)).exp
  have hb := (((hasDerivAt_id' s).add_const 1).const_mul (-freq k)).exp
  have hd := dpos k
  convert (ha.add hb).div_const ((2:ℝ)^k) using 1 <;> try rfl
  unfold v
  field_simp
  ring

lemma parts (k : ℕ) (φ : ℝ → ℝ) (h : ContDiff ℝ 1 φ) (h0 : φ 0 = 0) :
    (∫ s in (0:ℝ)..1, deriv (v k) s * deriv φ s + freq k ^ 2 * v k s * φ s) =
      w k 1 * φ 1 := by
  rw [dv]
  have hw : Continuous (w k) := by unfold w; fun_prop
  have hc := (hw.mul (h.continuous_deriv le_rfl)).add
    (((continuous_const (y := freq k ^ 2)).mul (smooth k).continuous).mul h.continuous)
  have he (s : ℝ) : HasDerivAt (fun x => w k x * φ x)
      (w k s * deriv φ s + freq k ^ 2 * v k s * φ s) s := by
    rw [add_comm]
    exact (dw k s).mul (h.differentiable (by norm_num) s).hasDerivAt
  rw [intervalIntegral.integral_deriv_eq_sub' (fun x => w k x * φ x)
    (funext fun s => (he s).deriv) (fun s _ => (he s).differentiableAt) hc.continuousOn]
  simp [h0]

lemma energy_id (k : ℕ) : energy k (v k) = w k 1 * v k 1 := by
  unfold energy
  convert parts k (v k) ((smooth k).of_le (by norm_num)) (vzero k) using 1
  simp only [pow_two, mul_assoc]

noncomputable def decay (k : ℕ) := Real.exp (-(freq k * 2))

lemma boundary (k : ℕ) :
    w k 1 = (1 + decay k) / 2^k ∧ v k 1 = (1 - decay k) / (freq k * 2^k) := by
  norm_num [v, w, decay, neg_mul]

lemma decays (k : ℕ) : 0 ≤ decay k ∧ decay k ≤ 1/2 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [decay, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith [Real.add_one_le_exp (freq k * 2), dge k])

lemma scale (k : ℕ) :
    freq k ^ 2 * energy k (v k) = 1 - decay k ^ 2 := by
  have hd := dpos k
  rw [energy_id, (boundary k).1, (boundary k).2, div_mul_div_comm,
    show (2:ℝ)^k * (freq k * 2^k) = freq k ^ 2 by
      calc
        _ = freq k * ((2:ℝ)^k)^2 := by ring
        _ = _ := by rw [dsq]; ring]
  field_simp
  ring

lemma bound (k : ℕ) :
    0 ≤ w k 1 + v k 1 ∧ w k 1 + v k 1 ≤ 3 / 2^k := by
  have hd := dpos k
  obtain ⟨hl,hu⟩ := decays k
  rw [(boundary k).1, (boundary k).2, div_mul_eq_div_div]
  have h : 0 ≤ 1 - decay k := by linarith
  constructor
  · positivity
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [div_le_self h (dge k)]) (by positivity)

lemma energy_bounds (k : ℕ) :
    0 ≤ mass (v k) ∧ mass (v k) ≤ energy k (v k) ∧
    energy k (v k) ≤ (1/4:ℝ)^k ∧ 1/2 ≤ second k (v k) := by
  have hd := dpos k
  have hm : 0 ≤ mass (v k) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have he : mass (v k) ≤ energy k (v k) := by
    unfold mass energy
    rw [dv]
    have hv := (smooth k).continuous
    have hw : Continuous (w k) := by unfold w; fun_prop
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hv.pow 2).intervalIntegrable _ _)
      (((hw.pow 2).add (continuous_const.mul (hv.pow 2))).intervalIntegrable _ _)
    intro x _
    exact le_add_of_nonneg_of_le (sq_nonneg _)
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (dge k)))
  refine ⟨hm,he,?_,?_⟩
  · rw [div_pow,one_pow,← show freq k = (4:ℝ)^k from rfl,le_div_iff₀ hd]
    have h := mul_le_mul_of_nonneg_right (show freq k ≤ freq k ^ 2 by
      nlinarith [dge k]) (hm.trans he)
    nlinarith [scale k, sq_nonneg (decay k)]
  · have hl : 1/2 ≤ freq k ^ 2 * energy k (v k) := by
      rw [scale]
      nlinarith [(decays k).1, (decays k).2]
    apply hl.trans
    have hv := (smooth k).continuous
    have hw : Continuous (w k) := by unfold w; fun_prop
    unfold second energy
    rw [dv, show deriv (w k) = fun s => freq k ^ 2 * v k s from
      funext fun s => (dw k s).deriv, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable
      fun_prop
    · apply Continuous.intervalIntegrable
      fun_prop
    · intro s _
      nlinarith only [sq_nonneg (freq k ^ 2 * v k s)]

end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_443944.main := by
  have hs : Summable (fun k : ℕ => (1/4:ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨v,fun k => w k 1 + v k 1,?_,?_,?_,?_,?_,?_⟩
  · intro k
    refine ⟨smooth k,vzero k,fun s => ?_,by rw [dv],?_⟩
    · rw [dv, (dw k s).deriv]
    · intro φ h h0
      rw [parts k φ h h0, add_mul]
  · exact Summable.of_nonneg_of_le (fun k => (energy_bounds k).1)
      (fun k => (energy_bounds k).2.1.trans (energy_bounds k).2.2.1) hs
  · exact Summable.of_nonneg_of_le (fun k => (energy_bounds k).1.trans (energy_bounds k).2.1)
      (fun k => (energy_bounds k).2.2.1) hs
  · refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_ (hs.mul_left 9)
    intro k
    apply (pow_le_pow_left₀ (bound k).1 (bound k).2 2).trans
    rw [div_pow,dsq,div_pow,one_pow]
    unfold freq
    norm_num [div_eq_mul_inv]
  · intro q hq hq'
    have h := summable_geometric_of_lt_one (show 0 ≤ q/2 by positivity) (by linarith)
    refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (h.mul_left 3)
    intro k
    rw [abs_of_nonneg (bound k).1,div_pow]
    apply (mul_le_mul_of_nonneg_left (bound k).2 (pow_nonneg hq k)).trans
    exact le_of_eq (by ring)
  · intro h
    have h' : (1/2:ℝ) ≤ 0 := ge_of_tendsto h.tendsto_atTop_zero
      (Filter.Eventually.of_forall fun k => (energy_bounds k).2.2.2)
    norm_num at h'
