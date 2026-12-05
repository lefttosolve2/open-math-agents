import OMAReductions.R_oeis_a053182_R1

namespace LogSqAsymptotic

open Filter Asymptotics intervalIntegral
open scoped Topology

theorem cont (k : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ k) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  have h : ∀ t ∈ Set.uIcc a b, (2 : ℝ) ≤ t := fun t ht => le_trans (le_min ha hb) ht.1
  refine continuousOn_const.div ((Real.continuousOn_log.mono ?_).pow k) ?_
  · intro t ht
    have := h t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  · intro t ht
    have := h t ht
    exact pow_ne_zero _ (Real.log_pos (by linarith)).ne'

theorem parts {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2)
      = x / (Real.log x) ^ 2 - 2 / (Real.log 2) ^ 2
        + 2 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3 := by
  have hd : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt (fun u : ℝ => u / (Real.log u) ^ 2)
      (1 / (Real.log t) ^ 2 - 2 * (1 / (Real.log t) ^ 3)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have t0 : 0 < t := by linarith [ht.1]
    have l0 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have h1 := (Real.hasDerivAt_log t0.ne').fun_pow 2
    have h2 := (hasDerivAt_id' t).fun_div h1 (pow_ne_zero 2 l0.ne')
    refine h2.congr_deriv ?_
    have l1 := l0.ne'
    have t1 := t0.ne'
    field_simp
    push_cast
    ring
  have h := integral_eq_sub_of_hasDerivAt hd
    ((cont 2 le_rfl hx).sub ((cont 3 le_rfl hx).const_mul 2))
  rw [integral_sub (cont 2 le_rfl hx) ((cont 3 le_rfl hx).const_mul 2),
    intervalIntegral.integral_const_mul] at h
  linarith

theorem nonneg (k : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, 1 / (Real.log t) ^ k := by
  apply integral_nonneg hab
  intro t ht
  have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  positivity

theorem g_top : Tendsto (fun x : ℝ => x / (Real.log x) ^ 2) atTop atTop := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h.congr fun x => by rw [one_mul, add_zero], ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have : 0 < Real.log x := Real.log_pos hx
    have : 0 < x := by linarith
    exact Set.mem_Ioi.mpr (by positivity)
  refine h2.inv_tendsto_nhdsGT_zero.congr fun x => ?_
  rw [Pi.inv_apply, inv_div]

theorem I_top : Tendsto (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-(2 / (Real.log 2) ^ 2)) g_top)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [parts hx]
  have := nonneg 3 le_rfl hx
  linarith

theorem J_small : (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3) =o[atTop]
    (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) := by
  rw [isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ t : ℝ in atTop, 2 / ε ≤ Real.log t :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 h1
  obtain ⟨N, hN2, hN⟩ : ∃ N : ℝ, 2 ≤ N ∧ ∀ t, N ≤ t → 2 / ε ≤ Real.log t :=
    ⟨max 2 N0, le_max_left _ _, fun t ht => hN0 t (le_trans (le_max_right _ _) ht)⟩
  filter_upwards [eventually_ge_atTop N,
    I_top.eventually_ge_atTop ((∫ t in (2 : ℝ)..N, 1 / (Real.log t) ^ 3) * (2 / ε))] with x hx hI
  have hx2 : 2 ≤ x := le_trans hN2 hx
  rw [Real.norm_of_nonneg (nonneg 3 le_rfl hx2), Real.norm_of_nonneg (nonneg 2 le_rfl hx2)]
  have s3 := integral_add_adjacent_intervals (cont 3 le_rfl hN2) (cont 3 hN2 hx2)
  have s2 := integral_add_adjacent_intervals (cont 2 le_rfl hN2) (cont 2 hN2 hx2)
  have p2 := nonneg 2 le_rfl hN2
  have m : (∫ t in N..x, 1 / (Real.log t) ^ 3)
      ≤ ∫ t in N..x, (ε / 2) * (1 / (Real.log t) ^ 2) := by
    apply integral_mono_on hx (cont 3 hN2 hx2) ((cont 2 hN2 hx2).const_mul _)
    intro t ht
    have l0 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have l1 := hN t ht.1
    have l2 : 1 / Real.log t ≤ ε / 2 := by
      rw [div_le_iff₀ l0]
      rw [div_le_iff₀ hε] at l1
      linarith
    have e : 1 / (Real.log t) ^ 3 = (1 / Real.log t) * (1 / (Real.log t) ^ 2) := by
      have := l0.ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right l2 (by positivity)
  rw [intervalIntegral.integral_const_mul] at m
  have hI' : (∫ t in (2 : ℝ)..N, 1 / (Real.log t) ^ 3)
      ≤ (ε / 2) * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hI (show 0 ≤ ε / 2 by positivity)
    have e : ε / 2 * ((∫ t in (2 : ℝ)..N, 1 / (Real.log t) ^ 3) * (2 / ε))
        = ∫ t in (2 : ℝ)..N, 1 / (Real.log t) ^ 3 := by
      have := hε.ne'
      field_simp
    linarith
  have m2 : ε / 2 * (∫ t in N..x, 1 / (Real.log t) ^ 2)
      ≤ ε / 2 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end LogSqAsymptotic

theorem OMA.solution : OMA.R_oeis_a053182_R1.H3 := by
  unfold OMA.R_oeis_a053182_R1.H3
  open Filter Asymptotics in
  have hO : (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) =O[atTop]
      (fun x : ℝ => x / (Real.log x) ^ 2) := Chebyshev.integral_one_div_log_sq_isBigO
  have hJ := (LogSqAsymptotic.J_small.trans_isBigO hO).const_mul_left 2
  have hc : (fun _ : ℝ => -(2 / (Real.log 2) ^ 2)) =o[Filter.atTop]
      (fun x : ℝ => x / (Real.log x) ^ 2) :=
    Asymptotics.isLittleO_const_left.2 (Or.inr (Filter.tendsto_abs_atTop_atTop.comp LogSqAsymptotic.g_top))
  refine Asymptotics.IsLittleO.isEquivalent ((hc.add hJ).congr' ?_ Filter.EventuallyEq.rfl)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Pi.sub_apply, LogSqAsymptotic.parts hx]
  ring
