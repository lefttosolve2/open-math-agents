import OMAStatements.S_mo_511021

open Filter OMA.S_mo_511021
open scoped Topology

private lemma ps_succ (r n : ℕ) : partialSum r (n+1) = partialSum r n + (M r n)⁻¹ := by
  exact Finset.sum_range_succ _ _

private lemma m_next (r n : ℕ) : M (r+1) n = M r n * partialSum r (n+1) := rfl

private lemma m_pos (r n : ℕ) : 0 < M r n := by
  induction r generalizing n with
  | zero => rw [M]; positivity
  | succ r ih =>
    rw [m_next]
    apply mul_pos (ih n)
    apply Finset.sum_pos (fun i _ => inv_pos.mpr (ih i))
    exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩

private lemma ps_mono (r : ℕ) : Monotone (partialSum r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ps_succ]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (m_pos r n).le)

private lemma ps_pos (r n : ℕ) : 0 < partialSum r (n+1) := by
  apply Finset.sum_pos (fun i _ => inv_pos.mpr (m_pos r i))
  exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩

private lemma m_mono (r : ℕ) : Monotone (M r) := by
  induction r with
  | zero => intro a b hab; simp only [M]; exact add_le_add_left (Nat.cast_le.mpr hab) _
  | succ r ih =>
    intro a b hab
    rw [m_next, m_next]
    exact mul_le_mul (ih hab) (ps_mono r (Nat.succ_le_succ hab)) (ps_pos r a).le (m_pos r b).le

private lemma m_zero (r : ℕ) : M r 0 = 1 := by
  induction r with
  | zero => norm_num [M]
  | succ r ih => simp [m_next, partialSum, Finset.sum_range_one, ih]

private lemma ps_one (r : ℕ) : partialSum r 1 = 1 := by
  simp [partialSum, Finset.sum_range_one, m_zero]

private lemma m_one (r : ℕ) : M r 1 = (r : ℝ) + 2 := by
  induction r with
  | zero => norm_num [M]
  | succ r ih =>
    rw [m_next, ps_succ, ps_one, mul_add, mul_one, mul_inv_cancel₀ (m_pos r 1).ne', ih, Nat.cast_succ]
    ring

private lemma increment (r n : ℕ) :
    partialSum (r+1) (n+1) = partialSum (r+1) n + (M r n)⁻¹ / partialSum r (n+1) := by
  rw [ps_succ, m_next, mul_inv, div_eq_mul_inv]

private lemma log_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b-a)/a := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    rw [sub_div, div_self hb.ne']
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    rwa [sub_div, div_self ha.ne']

private noncomputable def err (r n : ℕ) : ℝ :=
  partialSum (r+1) (n+1) - Real.log (partialSum r (n+1))

private lemma ps_diff (r n : ℕ) : partialSum r (n+1) - partialSum r n = (M r n)⁻¹ := by rw [ps_succ]; ring

private lemma err_anti (r : ℕ) : Antitone (err r) := by
  apply antitone_nat_of_succ_le
  intro n
  have hh := (log_bounds (ps_pos r n) (ps_pos r (n+1))).1
  rw [ps_diff] at hh
  simp only [err]
  rw [increment]
  linarith

private lemma err_lower (r n : ℕ) : 1 - Real.log (partialSum r 2) ≤ err r n := by
  suffices h : 1 - Real.log (partialSum r 2) ≤
      partialSum (r+1) (n+1) - Real.log (partialSum r (n+1+1)) by
    have hm := Real.log_le_log (ps_pos r n) (ps_mono r (Nat.le_succ (n+1)))
    unfold err
    linarith
  induction n with
  | zero => rw [ps_one]
  | succ n ih =>
    have h := (log_bounds (ps_pos r (n+1)) (ps_pos r (n+1+1))).2
    rw [ps_diff] at h
    have hm : (M r (n+1+1))⁻¹ ≤ (M r (n+1))⁻¹ :=
      (inv_le_inv₀ (m_pos r _) (m_pos r _)).mpr (m_mono r (Nat.le_succ (n+1)))
    have hh := le_trans h (div_le_div_of_nonneg_right hm (ps_pos r (n+1)).le)
    rw [increment]
    linarith

private lemma err_bdd (r : ℕ) : BddBelow (Set.range (err r)) := by
  refine ⟨1 - Real.log (partialSum r 2), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact err_lower r n

private noncomputable def constants : ℕ → ℝ
  | 0 => Real.eulerMascheroniConstant
  | r+1 => ⨅ n, err r n

private lemma err_lim (r : ℕ) :
    Tendsto (fun n => partialSum (r+1) n - Real.log (partialSum r n)) atTop (𝓝 (constants (r+1))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_atTop_ciInf (err_anti r) (err_bdd r)

private lemma log_iter_top (r : ℕ) : Tendsto (fun n : ℕ => iterLog r n) atTop atTop := by
  induction r with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ r ih => exact Real.tendsto_log_atTop.comp ih

private lemma log_difference {u v : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => u n - v n) atTop (𝓝 c))
    (hv : Tendsto v atTop atTop) (hu : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n => Real.log (u n) - Real.log (v n)) atTop (𝓝 0) := by
  have ht := (h.div_atTop hv).add_const 1
  rw [zero_add] at ht
  have hl := ht.log one_ne_zero
  rw [Real.log_one] at hl
  apply hl.congr'
  filter_upwards [hv.eventually_gt_atTop 0, hu] with n hn hnu
  have he : (u n - v n) / v n + 1 = u n / v n := by
    rw [sub_div, div_self hn.ne']; ring
  change Real.log ((u n - v n) / v n + 1) = _
  rw [he, Real.log_div hnu.ne' hn.ne']

private lemma all_limits (r : ℕ) :
    Tendsto (fun n : ℕ => partialSum r n - iterLog (r+1) n) atTop (𝓝 (constants r)) := by
  induction r with
  | zero =>
    have he (n : ℕ) : partialSum 0 n = (harmonic n : ℝ) := by
      simp [partialSum, harmonic, M, Rat.cast_sum, Rat.cast_inv, Nat.cast_succ]
    simpa only [constants, he, iterLog] using Real.tendsto_harmonic_sub_log
  | succ r ih =>
    have hp : ∀ᶠ n : ℕ in atTop, 0 < partialSum r n := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact lt_of_lt_of_le (ps_pos r 0) (ps_mono r hn)
    have h := log_difference ih (log_iter_top (r+1)) hp
    have h' := (err_lim r).add h
    rw [add_zero] at h'
    apply h'.congr
    intro n
    change partialSum (r+1) n - _ + (Real.log (partialSum r n) - _) = partialSum (r+1) n - Real.log (iterLog (r+1) n)
    ring

private lemma constants_lim : Tendsto constants atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hl : Tendsto (fun r : ℕ => 1 - Real.log (1 + ((r : ℝ) + 2)⁻¹)) atTop (𝓝 1) := by
    have ht : Tendsto (fun r : ℕ => ((r : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
        (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht' := (tendsto_const_nhds (x := (1 : ℝ))).add ht
    rw [add_zero] at ht'
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht'.log one_ne_zero)
    simpa only [Real.log_one, sub_zero] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun r => ?_) (fun r => ?_)
  · change _ ≤ ⨅ n, err r n
    apply le_ciInf
    intro n
    have he : partialSum r 2 = 1 + ((r : ℝ)+2)⁻¹ := by rw [show (2 : ℕ) = 1+1 by decide, ps_succ, ps_one, m_one]
    simpa only [he] using err_lower r n
  · change (⨅ n, err r n) ≤ 1
    exact (ciInf_le (err_bdd r) 0).trans (by simp [err, ps_one])

theorem OMA.solution : type_of% @OMA.S_mo_511021.main := by
  exact ⟨constants, fun r _ => all_limits r, constants_lim⟩
