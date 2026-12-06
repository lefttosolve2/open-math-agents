import OMAStatements.S_mo_311533

open Real Filter Topology

private lemma log_stirlingSeq_sdiff_lt (m : ℕ) :
    log (Stirling.stirlingSeq (m + 1)) - log (Stirling.stirlingSeq (m + 2)) <
      1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 2 : ℕ) : ℝ)) := by
  set r : ℝ := (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hr
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    rw [hr, one_div, inv_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by push_cast; linarith) two_ne_zero)
  have hgeo_val : (1 / 3 : ℝ) * (r * (1 - r)⁻¹) =
      1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 2 : ℕ) : ℝ)) := by
    have h1mr : 1 - r = 4 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) /
        (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      rw [hr]
      have hne1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      push_cast at hne1 ⊢
      field_simp
      ring
    rw [h1mr, hr]
    have hne1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne1 hne2 hne3 ⊢
    field_simp
    ring
  have hgeo : HasSum (fun k : ℕ => (1 / 3 : ℝ) * r ^ (k + 1))
      (1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 2 : ℕ) : ℝ))) := by
    rw [← hgeo_val]
    simpa only [pow_succ'] using
      ((hasSum_geometric_of_lt_one hr_pos.le hr_lt).mul_left r).mul_left (1 / 3 : ℝ)
  refine hasSum_lt (i := 1) (fun k => ?_) ?_ (Stirling.log_stirlingSeq_sdiff_hasSum m) hgeo
  · gcongr
    have hk : (3 : ℝ) ≤ 2 * ↑(k + 1) + 1 := by push_cast; linarith
    exact hk
  · change (1 : ℝ) / (2 * ↑(1 + 1 : ℕ) + 1) * r ^ (1 + 1) < (1 / 3 : ℝ) * r ^ (1 + 1)
    have hr2 : 0 < r ^ (1 + 1) := pow_pos hr_pos 2
    have hcoeff : (1 : ℝ) / (2 * ↑(1 + 1 : ℕ) + 1) < 1 / 3 := by norm_num
    exact mul_lt_mul_of_pos_right hcoeff hr2

private lemma log_stirlingSeq_sdiff_gt (m : ℕ) :
    1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 2 : ℕ) : ℝ) + 1) <
      log (Stirling.stirlingSeq (m + 1)) - log (Stirling.stirlingSeq (m + 2)) := by
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum m
  have h0 := le_hasSum hsum 0 fun k _ => by positivity
  refine lt_of_lt_of_le ?_ h0
  have h1 : (0 : ℝ) < 12 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 12 * ((m + 2 : ℕ) : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  rw [show (0 + 1 : ℕ) = 1 by rfl, pow_one]
  push_cast at h1 h2 h3 ⊢
  rw [div_sub_div _ _ h1.ne' h2.ne']
  rw [div_lt_iff₀ (mul_pos h1 h2)]
  have hsq : (0 : ℝ) < (2 * ((m : ℝ) + 1) + 1) ^ 2 := by positivity
  field_simp
  nlinarith

private lemma tendsto_log_stirlingSeq_shift (a : ℕ) :
    Tendsto (fun k : ℕ => log (Stirling.stirlingSeq (a + k))) atTop (𝓝 (log (√π))) := by
  have h1 : Tendsto (fun k : ℕ => Stirling.stirlingSeq (a + k)) atTop (𝓝 (√π)) := by
    have h := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat a)
    exact h.congr fun k => by simp [add_comm]
  exact (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp h1

private lemma log_stirlingSeq_bounds (m : ℕ) :
    1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) < log (Stirling.stirlingSeq (m + 1)) - log (√π) ∧
      log (Stirling.stirlingSeq (m + 1)) - log (√π) < 1 / (12 * ((m + 1 : ℕ) : ℝ)) := by
  have hnat : Tendsto (fun K : ℕ => ((m + 2 + K : ℕ) : ℝ)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat (m + 2))
    exact h.congr fun K => by simp [add_comm]
  have h_upper_tail :
      log (Stirling.stirlingSeq (m + 2)) - log (√π) ≤ 1 / (12 * ((m + 2 : ℕ) : ℝ)) := by
    have hstep : ∀ K : ℕ,
        log (Stirling.stirlingSeq (m + 2)) - log (Stirling.stirlingSeq (m + 2 + K)) ≤
          1 / (12 * ((m + 2 : ℕ) : ℝ)) - 1 / (12 * ((m + 2 + K : ℕ) : ℝ)) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        have hs := (log_stirlingSeq_sdiff_lt (m + 1 + K)).le
        have heq1 : m + 1 + K + 1 = m + 2 + K := by omega
        have heq2 : m + 1 + K + 2 = m + 2 + (K + 1) := by omega
        rw [heq1, heq2] at hs
        linarith
    have hL : Tendsto (fun K : ℕ =>
        log (Stirling.stirlingSeq (m + 2)) - log (Stirling.stirlingSeq (m + 2 + K)))
        atTop (𝓝 (log (Stirling.stirlingSeq (m + 2)) - log (√π))) :=
      tendsto_const_nhds.sub (tendsto_log_stirlingSeq_shift (m + 2))
    have hR : Tendsto (fun K : ℕ =>
        1 / (12 * ((m + 2 : ℕ) : ℝ)) - 1 / (12 * ((m + 2 + K : ℕ) : ℝ)))
        atTop (𝓝 (1 / (12 * ((m + 2 : ℕ) : ℝ)) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have ht : Tendsto (fun K : ℕ => 12 * ((m + 2 + K : ℕ) : ℝ)) atTop atTop :=
        hnat.const_mul_atTop (by norm_num)
      exact (tendsto_inv_atTop_zero.comp ht).congr fun K => by simp [one_div]
    simpa only [sub_zero] using le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hstep)
  have h_lower_tail :
      1 / (12 * ((m + 2 : ℕ) : ℝ) + 1) ≤ log (Stirling.stirlingSeq (m + 2)) - log (√π) := by
    have hstep : ∀ K : ℕ,
        1 / (12 * ((m + 2 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 2 + K : ℕ) : ℝ) + 1) ≤
          log (Stirling.stirlingSeq (m + 2)) - log (Stirling.stirlingSeq (m + 2 + K)) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        have hs := (log_stirlingSeq_sdiff_gt (m + 1 + K)).le
        have heq1 : m + 1 + K + 1 = m + 2 + K := by omega
        have heq2 : m + 1 + K + 2 = m + 2 + (K + 1) := by omega
        rw [heq1, heq2] at hs
        linarith
    have hR : Tendsto (fun K : ℕ =>
        log (Stirling.stirlingSeq (m + 2)) - log (Stirling.stirlingSeq (m + 2 + K)))
        atTop (𝓝 (log (Stirling.stirlingSeq (m + 2)) - log (√π))) :=
      tendsto_const_nhds.sub (tendsto_log_stirlingSeq_shift (m + 2))
    have hL : Tendsto (fun K : ℕ =>
        1 / (12 * ((m + 2 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 2 + K : ℕ) : ℝ) + 1))
        atTop (𝓝 (1 / (12 * ((m + 2 : ℕ) : ℝ) + 1) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have ht : Tendsto (fun K : ℕ => 12 * ((m + 2 + K : ℕ) : ℝ) + 1) atTop atTop :=
        (hnat.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp ht).congr fun K => by simp [one_div]
    simpa only [sub_zero] using le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hstep)
  exact ⟨by linarith [log_stirlingSeq_sdiff_gt m], by linarith [log_stirlingSeq_sdiff_lt m]⟩

theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨hlow, hhigh⟩ := log_stirlingSeq_bounds m
  set B : ℝ := √(2 * π) * ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) *
    exp (-((m + 1 : ℕ) : ℝ))
  have hB_pos : 0 < B := by positivity
  have hst_pos : 0 < Stirling.stirlingSeq (m + 1) := Stirling.stirlingSeq'_pos m
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hB_eq : B * (Stirling.stirlingSeq (m + 1) / √π) = ((m + 1).factorial : ℝ) := by
    have hbase : B = √π * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) := by
      dsimp only [B]
      have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [Real.rpow_add hn_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hbase, Stirling.stirlingSeq]
    have hdenom : √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) ≠ 0 := by
      positivity
    field_simp
  have hexp_ratio : exp (log (Stirling.stirlingSeq (m + 1)) - log (√π)) =
      Stirling.stirlingSeq (m + 1) / √π := by
    rw [Real.exp_sub, Real.exp_log hst_pos, Real.exp_log hpi_pos]
  constructor
  · have h1 := Real.exp_strictMono hlow
    rw [hexp_ratio] at h1
    calc √(2 * π) * ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) *
            exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1))
        = B * exp (1 / (12 * ((m + 1 : ℕ) : ℝ) + 1)) := by
          rw [Real.exp_add]; dsimp only [B]; ring
      _ < B * (Stirling.stirlingSeq (m + 1) / √π) := mul_lt_mul_of_pos_left h1 hB_pos
      _ = ((m + 1).factorial : ℝ) := hB_eq
  · have h1 := Real.exp_strictMono hhigh
    rw [hexp_ratio] at h1
    calc ((m + 1).factorial : ℝ)
        = B * (Stirling.stirlingSeq (m + 1) / √π) := hB_eq.symm
      _ < B * exp (1 / (12 * ((m + 1 : ℕ) : ℝ))) := mul_lt_mul_of_pos_left h1 hB_pos
      _ = √(2 * π) * ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) *
            exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ))) := by
          rw [Real.exp_add]; dsimp only [B]; ring
