import OMAStatements.S_oeis_a309420

open Filter Topology
open OMA.S_oeis_a309420

namespace OMA_oeis_a309420_Proof

private def df : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * (n : ℝ) + 3) * df n

private lemma df_pos : ∀ n, 0 < df n
  | 0 => by simp [df]
  | n + 1 => by
    simp only [df]
    have := df_pos n
    positivity

private lemma s_get? (n : ℕ) :
    ramanujanCF.s.get? n =
      some ⟨-(((n : ℝ) + 1) * (2 * (n : ℝ) + 1)), 3 * ((n : ℝ) + 2)⟩ := by
  rfl

private lemma nums_one : ramanujanCF.nums 1 = 17 := by
  have h := ramanujanCF.contsAux_recurrence (n := 0) (s_get? 0) rfl rfl
  have h1 : ramanujanCF.nums 1 = (ramanujanCF.contsAux 2).a := rfl
  rw [h1, h]
  simp [GenContFract.contsAux, ramanujanCF]
  norm_num

private lemma dens_one : ramanujanCF.dens 1 = 6 := by
  have h := ramanujanCF.contsAux_recurrence (n := 0) (s_get? 0) rfl rfl
  have h1 : ramanujanCF.dens 1 = (ramanujanCF.contsAux 2).b := rfl
  rw [h1, h]
  simp [GenContFract.contsAux, ramanujanCF]
  norm_num

private lemma nums_rec (n : ℕ) :
    ramanujanCF.nums (n + 2) =
      3 * ((n : ℝ) + 3) * ramanujanCF.nums (n + 1) -
        ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * ramanujanCF.nums n := by
  have h := ramanujanCF.contsAux_recurrence (n := n + 1) (s_get? (n + 1)) rfl rfl
  have h1 : ramanujanCF.nums (n + 2) = (ramanujanCF.contsAux (n + 3)).a := rfl
  rw [h1, h]
  simp only [Nat.cast_add, Nat.cast_one]
  change (3 * ((n : ℝ) + 1 + 2)) * ramanujanCF.nums (n + 1) +
    (-(((n : ℝ) + 1 + 1) * (2 * ((n : ℝ) + 1) + 1))) * ramanujanCF.nums n = _
  ring

private lemma dens_rec (n : ℕ) :
    ramanujanCF.dens (n + 2) =
      3 * ((n : ℝ) + 3) * ramanujanCF.dens (n + 1) -
        ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * ramanujanCF.dens n := by
  have h := ramanujanCF.contsAux_recurrence (n := n + 1) (s_get? (n + 1)) rfl rfl
  have h1 : ramanujanCF.dens (n + 2) = (ramanujanCF.contsAux (n + 3)).b := rfl
  rw [h1, h]
  simp only [Nat.cast_add, Nat.cast_one]
  change (3 * ((n : ℝ) + 1 + 2)) * ramanujanCF.dens (n + 1) +
    (-(((n : ℝ) + 1 + 1) * (2 * ((n : ℝ) + 1) + 1))) * ramanujanCF.dens n = _
  ring

private lemma nums_closed (n : ℕ) :
    3 * ramanujanCF.nums n = ((n : ℝ) ^ 2 + 7 * n + 9) * df n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [ramanujanCF, df]; norm_num
    | 1 => simp [nums_one, df]; norm_num
    | k + 2 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [nums_rec k]
      have hmul : 3 * (3 * ((k : ℝ) + 3) * ramanujanCF.nums (k + 1) -
          ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ramanujanCF.nums k) =
          3 * ((k : ℝ) + 3) * (3 * ramanujanCF.nums (k + 1)) -
          ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * (3 * ramanujanCF.nums k) := by ring
      rw [hmul, h1, h0]
      simp only [df, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring

private lemma nums_pos (n : ℕ) : 0 < ramanujanCF.nums n := by
  have h := nums_closed n
  have hdf := df_pos n
  have hpoly : 0 < (n : ℝ) ^ 2 + 7 * n + 9 := by positivity
  linarith [mul_pos hpoly hdf]

private lemma casoratian (n : ℕ) :
    ramanujanCF.nums n * ramanujanCF.dens (n + 1) -
      ramanujanCF.nums (n + 1) * ramanujanCF.dens n =
      (Nat.factorial (n + 1) : ℝ) * df n := by
  induction n with
  | zero =>
    rw [nums_one, dens_one]
    simp [ramanujanCF, df]
    norm_num
  | succ k ih =>
    rw [nums_rec k, dens_rec k]
    have hstep :
        ramanujanCF.nums (k + 1) *
            (3 * ((k : ℝ) + 3) * ramanujanCF.dens (k + 1) -
              ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ramanujanCF.dens k) -
          (3 * ((k : ℝ) + 3) * ramanujanCF.nums (k + 1) -
            ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ramanujanCF.nums k) *
            ramanujanCF.dens (k + 1) =
          ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) *
            (ramanujanCF.nums k * ramanujanCF.dens (k + 1) -
              ramanujanCF.nums (k + 1) * ramanujanCF.dens k) := by ring
    rw [hstep, ih]
    simp only [df, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private noncomputable def S (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ) / df k

private lemma dens_div_nums_eq (n : ℕ) :
    ramanujanCF.dens n / ramanujanCF.nums n =
      (3 / 2) * S n - 2 +
        (3 * ((n : ℝ) + 1) * ((n : ℝ) + 5) * (Nat.factorial n : ℝ)) /
          (2 * ((n : ℝ) ^ 2 + 7 * n + 9) * df n) := by
  induction n with
  | zero =>
    simp [ramanujanCF, S, df]
    norm_num
  | succ k ih =>
    have hdiff :
        ramanujanCF.dens (k + 1) / ramanujanCF.nums (k + 1) -
          ramanujanCF.dens k / ramanujanCF.nums k =
        (ramanujanCF.nums k * ramanujanCF.dens (k + 1) -
          ramanujanCF.nums (k + 1) * ramanujanCF.dens k) /
          (ramanujanCF.nums k * ramanujanCF.nums (k + 1)) := by
      have hk : ramanujanCF.nums k ≠ 0 := ne_of_gt (nums_pos k)
      have hk1 : ramanujanCF.nums (k + 1) ≠ 0 := ne_of_gt (nums_pos (k + 1))
      field_simp
    have hnum_k : ramanujanCF.nums k = ((k : ℝ) ^ 2 + 7 * k + 9) * df k / 3 := by
      linarith [nums_closed k]
    have hnum_k1 : ramanujanCF.nums (k + 1) =
        (((k + 1 : ℕ) : ℝ) ^ 2 + 7 * (k + 1 : ℕ) + 9) * df (k + 1) / 3 := by
      linarith [nums_closed (k + 1)]
    have hS : S (k + 1) = S k + (Nat.factorial (k + 1) : ℝ) / df (k + 1) := by
      simp [S, Finset.sum_range_succ]
    have hgoal :
        ramanujanCF.dens (k + 1) / ramanujanCF.nums (k + 1) =
          ramanujanCF.dens k / ramanujanCF.nums k +
            (ramanujanCF.nums k * ramanujanCF.dens (k + 1) -
              ramanujanCF.nums (k + 1) * ramanujanCF.dens k) /
              (ramanujanCF.nums k * ramanujanCF.nums (k + 1)) := by
      linarith [hdiff]
    rw [hgoal, ih, casoratian k, hnum_k, hnum_k1, hS]
    have hdfk : df k ≠ 0 := ne_of_gt (df_pos k)
    have h2k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have hp0 : ((k : ℝ) ^ 2 + 7 * k + 9) ≠ 0 := by positivity
    have hp1 : (((k : ℝ) + 1) ^ 2 + 7 * ((k : ℝ) + 1) + 9) ≠ 0 := by positivity
    simp only [df, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

private lemma integral_one_sub_sq_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ k = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) / df k := by
  induction k with
  | zero =>
    simp [df]
  | succ k ih =>
    have hderiv_u : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (k + 1))
          ((k + 1 : ℝ) * (1 - t ^ 2) ^ k * (-2 * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
        have heq : (0 : ℝ) - (2 : ℕ) * t ^ (2 - 1) = -2 * t := by norm_num
        rwa [heq] at h
      have h2 := h1.fun_pow (k + 1)
      have heq2 : ((k + 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ (k + 1 - 1) * (-2 * t) =
          ((k : ℝ) + 1) * (1 - t ^ 2) ^ k * (-2 * t) := by
        simp [Nat.cast_add, Nat.cast_one]
      rwa [heq2] at h2
    have hderiv_v : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t) 1 t := fun t _ => hasDerivAt_id t
    have hcu : IntervalIntegrable
        (fun t : ℝ => (k + 1 : ℝ) * (1 - t ^ 2) ^ k * (-2 * t)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hcv : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v hcu hcv
    simp only [mul_one, one_pow, sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero] at hibp
    have hsplit :
        ∫ t in (0 : ℝ)..1, (k + 1 : ℝ) * (1 - t ^ 2) ^ k * (-2 * t) * t =
          -(2 * ((k : ℝ) + 1)) *
            ((∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ k) -
              ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1)) := by
      have hci1 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ k) MeasureTheory.volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hci2 :
          IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (k + 1)) MeasureTheory.volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub hci1 hci2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [hsplit] at hibp
    have hstep :
        (2 * (k : ℝ) + 3) * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1) =
          2 * ((k : ℝ) + 1) * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ k := by
      linarith
    rw [ih] at hstep
    have h2k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have hdfk : df k ≠ 0 := ne_of_gt (df_pos k)
    apply mul_left_cancel₀ h2k3
    rw [hstep]
    simp only [df, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

private lemma S_eq_integral (n : ℕ) :
    S n =
      Real.pi / 2 -
        ∫ t in (0 : ℝ)..1, (2 / (1 + t ^ 2)) * ((1 - t ^ 2) / 2) ^ (n + 1) := by
  have hterm : ∀ k : ℕ,
      (Nat.factorial k : ℝ) / df k = ∫ t in (0 : ℝ)..1, ((1 - t ^ 2) / 2) ^ k := by
    intro k
    calc
      (Nat.factorial k : ℝ) / df k
          = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) / df k) := by
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
      _ = ((2 : ℝ) ^ k)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ k := by
            rw [integral_one_sub_sq_pow]
      _ = ∫ t in (0 : ℝ)..1, ((2 : ℝ) ^ k)⁻¹ * (1 - t ^ 2) ^ k := by
            rw [intervalIntegral.integral_const_mul]
      _ = ∫ t in (0 : ℝ)..1, ((1 - t ^ 2) / 2) ^ k := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            rw [div_pow, div_eq_inv_mul]
  have hS : S n = ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1), ((1 - t ^ 2) / 2) ^ k := by
    simp only [S, hterm]
    rw [intervalIntegral.integral_finsetSum]
    intro k _
    exact (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hgeom : ∀ t : ℝ,
      ∑ k ∈ Finset.range (n + 1), ((1 - t ^ 2) / 2) ^ k =
        2 / (1 + t ^ 2) - (2 / (1 + t ^ 2)) * ((1 - t ^ 2) / 2) ^ (n + 1) := by
    intro t
    have hne : (1 - t ^ 2) / 2 ≠ 1 := by
      intro h
      have : t ^ 2 = -1 := by linarith
      nlinarith [sq_nonneg t]
    have h1 : (1 - t ^ 2) / 2 - 1 = -(1 + t ^ 2) / 2 := by ring
    rw [geom_sum_eq hne, h1]
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hci1 : IntervalIntegrable (fun t : ℝ => 2 / (1 + t ^ 2)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun t _ => by positivity
  have hci2 :
      IntervalIntegrable
        (fun t : ℝ => (2 / (1 + t ^ 2)) * ((1 - t ^ 2) / 2) ^ (n + 1))
        MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_const.div (by fun_prop) fun t _ => by positivity).mul (by fun_prop)
  have harctan : ∫ t in (0 : ℝ)..1, (2 : ℝ) / (1 + t ^ 2) = Real.pi / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => 2 * Real.arctan t) (2 / (1 + t ^ 2)) t := by
      intro t _
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_arctan t).const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci1]
    simp [Real.arctan_one, Real.arctan_zero]
    ring
  rw [hS]
  rw [intervalIntegral.integral_congr fun t _ => hgeom t]
  rw [intervalIntegral.integral_sub hci1 hci2, harctan]

private lemma tendsto_S : Tendsto S atTop (nhds (Real.pi / 2)) := by
  have hrem :
      Tendsto
        (fun n => ∫ t in (0 : ℝ)..1, (2 / (1 + t ^ 2)) * ((1 - t ^ 2) / 2) ^ (n + 1))
        atTop (nhds 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    · refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
      have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h2 : 0 ≤ 2 / (1 + t ^ 2) := by positivity
      positivity
    · calc
        ∫ t in (0 : ℝ)..1, (2 / (1 + t ^ 2)) * ((1 - t ^ 2) / 2) ^ (n + 1)
            ≤ ∫ _t in (0 : ℝ)..1, ((1 / 2 : ℝ) ^ n) := by
              refine intervalIntegral.integral_mono_on (by norm_num) ?_
                (continuous_const.intervalIntegrable 0 1) fun t ht => ?_
              · refine ContinuousOn.intervalIntegrable ?_
                exact (continuousOn_const.div (by fun_prop) fun t _ => by positivity).mul
                  (by fun_prop)
              · have h1 : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith [ht.1, ht.2]
                have h2 : (1 - t ^ 2) / 2 ≤ 1 / 2 := by nlinarith [ht.1, ht.2]
                have h3 : 2 / (1 + t ^ 2) ≤ 2 := by
                  rw [div_le_iff₀ (by positivity)]
                  nlinarith [sq_nonneg t]
                have h4 : ((1 - t ^ 2) / 2) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
                  pow_le_pow_left₀ h1 h2 (n + 1)
                calc
                  (2 / (1 + t ^ 2)) * ((1 - t ^ 2) / 2) ^ (n + 1)
                      ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) := by
                        exact mul_le_mul h3 h4 (by positivity) (by norm_num)
                  _ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
        _ = (1 / 2 : ℝ) ^ n := by simp
  have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub hrem
  have hsub' :
      Tendsto
        (fun n => Real.pi / 2 -
          ∫ t in (0 : ℝ)..1, (2 / (1 + t ^ 2)) * ((1 - t ^ 2) / 2) ^ (n + 1))
        atTop (nhds (Real.pi / 2)) := by
    simpa using hsub
  exact hsub'.congr fun n => (S_eq_integral n).symm

private lemma two_pow_mul_fact_le_df :
    ∀ n, (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ≤ df n
  | 0 => by simp [df]
  | n + 1 => by
    have ih := two_pow_mul_fact_le_df n
    simp only [df, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hle : (2 * (n : ℝ) + 2) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) ≤
        (2 * (n : ℝ) + 3) * df n :=
      mul_le_mul (by linarith) ih (by positivity) (by positivity)
    linarith

private lemma tendsto_tail :
    Tendsto
      (fun n : ℕ =>
        (3 * ((n : ℝ) + 1) * ((n : ℝ) + 5) * (Nat.factorial n : ℝ)) /
          (2 * ((n : ℝ) ^ 2 + 7 * n + 9) * df n))
      atTop (nhds 0) := by
  have hzero : Tendsto (fun n : ℕ => (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (3 / 2 : ℝ)
  refine squeeze_zero (fun n => by have := df_pos n; positivity) (fun n => ?_) hzero
  have hdf : (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ≤ df n := two_pow_mul_fact_le_df n
  have hdf_pos : 0 < df n := df_pos n
  have hpoly_pos : 0 < (n : ℝ) ^ 2 + 7 * n + 9 := by positivity
  have hpoly_le : 3 * ((n : ℝ) + 1) * ((n : ℝ) + 5) ≤ 3 * ((n : ℝ) ^ 2 + 7 * n + 9) := by
    nlinarith
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hfac_nonneg : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := by positivity
  have h1 :
      3 * ((n : ℝ) + 1) * ((n : ℝ) + 5) * (Nat.factorial n : ℝ) ≤
        3 * ((n : ℝ) ^ 2 + 7 * n + 9) * (Nat.factorial n : ℝ) :=
    mul_le_mul_of_nonneg_right hpoly_le hfac_nonneg
  have h2 :
      3 * ((n : ℝ) ^ 2 + 7 * n + 9) * (Nat.factorial n : ℝ) =
        (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n *
          (2 * ((n : ℝ) ^ 2 + 7 * n + 9) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) := by
    rw [one_div, inv_pow]
    field_simp
  have h3 :
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n *
          (2 * ((n : ℝ) ^ 2 + 7 * n + 9) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) ≤
        (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n *
          (2 * ((n : ℝ) ^ 2 + 7 * n + 9) * df n) := by
    gcongr
  linarith

private lemma tendsto_dens_div_nums :
    Tendsto (fun n : ℕ => ramanujanCF.dens n / ramanujanCF.nums n) atTop
      (nhds ((3 * Real.pi - 8) / 4)) := by
  have h1 :
      Tendsto
        (fun n : ℕ =>
          (3 / 2) * S n - 2 +
            (3 * ((n : ℝ) + 1) * ((n : ℝ) + 5) * (Nat.factorial n : ℝ)) /
              (2 * ((n : ℝ) ^ 2 + 7 * n + 9) * df n))
        atTop (nhds ((3 / 2) * (Real.pi / 2) - 2 + 0)) :=
    ((tendsto_S.const_mul (3 / 2)).sub tendsto_const_nhds).add tendsto_tail
  have hlim : (3 / 2) * (Real.pi / 2) - 2 + 0 = (3 * Real.pi - 8) / 4 := by ring
  rw [hlim] at h1
  simpa [dens_div_nums_eq] using h1

end OMA_oeis_a309420_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a309420.main := by
  have hne : (3 * Real.pi - 8) / 4 ≠ 0 := by linarith [Real.pi_gt_three]
  have hinv := OMA_oeis_a309420_Proof.tendsto_dens_div_nums.inv₀ hne
  have hlim : ((3 * Real.pi - 8) / 4)⁻¹ = 4 / (3 * Real.pi - 8) := by
    rw [inv_div]
  rw [hlim] at hinv
  refine hinv.congr fun n => ?_
  rw [inv_div]
  rfl
