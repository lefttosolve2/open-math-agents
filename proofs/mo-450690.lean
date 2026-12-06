import OMAStatements.S_mo_450690

namespace OMA.P_mo_450690

open OMA.S_mo_450690 MeasureTheory

private def N_ce : ℕ := 2 ^ 100

private lemma N_ce_pos : 0 < N_ce := by
  dsimp [N_ce]
  positivity

private instance : NeZero N_ce := ⟨N_ce_pos.ne'⟩
private instance : Nonempty (Fin N_ce) := Fin.pos_iff_nonempty.mp N_ce_pos

private def a_ce : Fin N_ce → Fin 1 → ℝ := fun x _ => if x = 0 then 0 else 500

private noncomputable def r_ce : ℝ := (N_ce : ℝ) - 1

private noncomputable def u_ce (t : ℝ) : ℝ := r_ce * Real.exp (-500 * t)

private noncomputable def Z1 (t : ℝ) : ℝ := 1 + u_ce t

private noncomputable def h1 (t : ℝ) : ℝ := Real.log (Z1 t) + 500 * t * u_ce t / Z1 t

private lemma r_ce_eq : r_ce = (2 : ℝ) ^ 100 - 1 := by
  dsimp [r_ce, N_ce]
  norm_num

private lemma N_ce_cast : (N_ce : ℝ) = (2 : ℝ) ^ 100 := by
  dsimp [N_ce]
  norm_num

private lemma r_ce_pos : 0 < r_ce := by
  rw [r_ce_eq]
  have : (2 : ℝ) ≤ (2 : ℝ) ^ 100 := le_self_pow₀ (by norm_num) (by norm_num)
  linarith

private lemma u_ce_pos (t : ℝ) : 0 < u_ce t := by
  dsimp [u_ce]
  exact mul_pos r_ce_pos (Real.exp_pos _)

private lemma Z1_gt_one (t : ℝ) : 1 < Z1 t := by
  dsimp [Z1]
  linarith [u_ce_pos t]

private lemma Z1_pos (t : ℝ) : 0 < Z1 t := by
  linarith [Z1_gt_one t]

private lemma cube_integral_eq (f : (Fin 1 → ℝ) → ℝ) :
    ∫ w in cube 1, f w = ∫ t in (0 : ℝ)..1, f (fun _ => t) := by
  have hIcc : ∫ w in Set.Icc (0 : Fin 1 → ℝ) 1, f w =
      ∫ t in Set.Icc (0 : ℝ) 1, f (fun _ => t) := by
    convert! (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) f _).symm
    exact ((OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc (0 : Fin 1 → ℝ) 1).symm
  rw [cube, hIcc, ← setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma sum_fin_erase_zero {g : Fin N_ce → ℝ} (c : ℝ) (h0 : g 0 = g 0)
    (hrest : ∀ x : Fin N_ce, x ≠ 0 → g x = c) :
    ∑ x : Fin N_ce, g x = g 0 + r_ce * c := by
  have _ := h0
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin N_ce))]
  have hsum : ∑ x ∈ Finset.univ.erase (0 : Fin N_ce), g x =
      ∑ _x ∈ Finset.univ.erase (0 : Fin N_ce), c :=
    Finset.sum_congr rfl fun x hx => hrest x (Finset.mem_erase.mp hx).1
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin N_ce)),
    Finset.card_fin, nsmul_eq_mul]
  have hcast : ((N_ce - 1 : ℕ) : ℝ) = r_ce := by
    rw [Nat.cast_sub N_ce_pos, Nat.cast_one]
    rfl
  rw [hcast]

private lemma J_ce_apply (x : Fin N_ce) (w : Fin 1 → ℝ) :
    J a_ce x w = if x = 0 then 0 else 500 * w 0 := by
  dsimp [J, a_ce]
  rw [Fin.sum_univ_one]
  split_ifs <;> simp

private lemma Z_ce_apply (w : Fin 1 → ℝ) : Z a_ce 1 w = Z1 (w 0) := by
  dsimp [Z]
  rw [sum_fin_erase_zero (Real.exp (-500 * w 0)) rfl]
  · simp [J_ce_apply, Z1, u_ce]
  · intro x hx
    simp [J_ce_apply, hx]

private lemma gibbs_ce_zero (w : Fin 1 → ℝ) : gibbs a_ce 1 0 w = 1 / Z1 (w 0) := by
  simp [gibbs, J_ce_apply, Z_ce_apply]

private lemma gibbs_ce_ne (x : Fin N_ce) (hx : x ≠ 0) (w : Fin 1 → ℝ) :
    gibbs a_ce 1 x w = Real.exp (-500 * w 0) / Z1 (w 0) := by
  simp [gibbs, J_ce_apply, hx, Z_ce_apply]

private lemma gibbs_ce_pos (x : Fin N_ce) (w : Fin 1 → ℝ) : 0 < gibbs a_ce 1 x w := by
  dsimp [gibbs]
  rw [Z_ce_apply]
  exact div_pos (Real.exp_pos _) (Z1_pos _)

private lemma sum_gibbs_ce (w : Fin 1 → ℝ) : ∑ x : Fin N_ce, gibbs a_ce 1 x w = 1 := by
  rw [sum_fin_erase_zero (Real.exp (-500 * w 0) / Z1 (w 0)) rfl]
  · rw [gibbs_ce_zero]
    have hZ : Z1 (w 0) ≠ 0 := (Z1_pos (w 0)).ne'
    dsimp [Z1, u_ce] at hZ ⊢
    ring_nf at hZ ⊢
    field_simp [hZ]
    ring
  · intro x hx
    exact gibbs_ce_ne x hx w

private lemma sum_gibbs_log_ce (w : Fin 1 → ℝ) :
    ∑ x : Fin N_ce, gibbs a_ce 1 x w * Real.log (gibbs a_ce 1 x w) = -h1 (w 0) := by
  have hZpos : 0 < Z1 (w 0) := Z1_pos (w 0)
  have hZ : Z1 (w 0) ≠ 0 := hZpos.ne'
  rw [sum_fin_erase_zero
    ((Real.exp (-500 * w 0) / Z1 (w 0)) * (-500 * w 0 - Real.log (Z1 (w 0)))) rfl]
  · rw [gibbs_ce_zero, one_div, Real.log_inv]
    dsimp [h1, Z1, u_ce] at hZ ⊢
    ring_nf at hZ ⊢
    field_simp [hZ]
    ring
  · intro x hx
    rw [gibbs_ce_ne x hx w, Real.log_div (Real.exp_pos _).ne' hZ, Real.log_exp]

private lemma continuous_Z1 : Continuous Z1 := by
  unfold Z1 u_ce
  continuity

private lemma continuous_h1 : Continuous h1 := by
  unfold h1
  refine (continuous_Z1.log fun t => (Z1_pos t).ne').add ?_
  refine Continuous.div ?_ continuous_Z1 (fun t => (Z1_pos t).ne')
  unfold u_ce
  continuity

private lemma integral_Z1_exact (c : ℝ) :
    ∫ t in (0 : ℝ)..c, Z1 t = c + r_ce * (1 - Real.exp (-500 * c)) / 500 := by
  let F : ℝ → ℝ := fun t => t - (r_ce / 500) * Real.exp (-500 * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) c, HasDerivAt F (Z1 t) t := by
    intro t _
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-500 * x)) (Real.exp (-500 * t) * (-500)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-500 * t)).comp t
        ((hasDerivAt_id t).const_mul (-500 : ℝ))
    rw [show Z1 t = 1 - (r_ce / 500) * (Real.exp (-500 * t) * (-500)) by unfold Z1 u_ce; ring]
    exact (hasDerivAt_id t).sub (hexp.const_mul (r_ce / 500))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_Z1.intervalIntegrable 0 c)]
  dsimp [F]
  simp
  ring

private lemma exp_two_gt_four : (4 : ℝ) < Real.exp 2 := by
  have h : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by
    nlinarith [Real.exp_one_gt_two]
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  linarith

private lemma exp_two_lt_nine : Real.exp 2 < (9 : ℝ) := by
  have h : (Real.exp 1) ^ 2 < (3 : ℝ) ^ 2 := by
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt : (Real.exp (1 / 2)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [hexp2]
    linarith [Real.exp_one_lt_three]
  nlinarith [Real.exp_pos (1 / 2)]

private lemma exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.exp_neg]
  have hpow : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    rw [show (n : ℝ) = (n : ℕ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le n
  exact inv_anti₀ (by positivity) hpow

private lemma h1_le_log_N (t : ℝ) : h1 t ≤ 100 * Real.log 2 := by
  let w : Fin 1 → ℝ := fun _ => t
  let q : ℝ := (1 : ℝ) / (N_ce : ℝ)
  have hq_pos : 0 < q := div_pos zero_lt_one (Nat.cast_pos.mpr N_ce_pos)
  have hstep : ∀ x : Fin N_ce,
      gibbs a_ce 1 x w * (Real.log q - Real.log (gibbs a_ce 1 x w)) ≤ q - gibbs a_ce 1 x w := by
    intro x
    have hp_pos : 0 < gibbs a_ce 1 x w := gibbs_ce_pos x w
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hsimp : gibbs a_ce 1 x w * (q / gibbs a_ce 1 x w - 1) = q - gibbs a_ce 1 x w := by
      field_simp [hp_pos.ne']
    linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin N_ce))) => hstep x
  have hsum_q : ∑ _x : Fin N_ce, q = 1 := by
    simp [q, N_ce_cast]
  have hsum_rhs : ∑ x : Fin N_ce, (q - gibbs a_ce 1 x w) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_q, sum_gibbs_ce, sub_self]
  have hsum_lhs :
      ∑ x : Fin N_ce, gibbs a_ce 1 x w * (Real.log q - Real.log (gibbs a_ce 1 x w)) =
        Real.log q + h1 t := by
    have hexp :
        (∑ x : Fin N_ce, gibbs a_ce 1 x w * (Real.log q - Real.log (gibbs a_ce 1 x w))) =
          Real.log q * (∑ x : Fin N_ce, gibbs a_ce 1 x w) -
            ∑ x : Fin N_ce, gibbs a_ce 1 x w * Real.log (gibbs a_ce 1 x w) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hexp, sum_gibbs_ce, sum_gibbs_log_ce]
    change Real.log q * 1 - -h1 t = Real.log q + h1 t
    ring
  have hlog_q : Real.log q = -(100 * Real.log 2) := by
    dsimp [q]
    rw [N_ce_cast, one_div, Real.log_inv, Real.log_pow]
    norm_num
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_450690.main) := by
  intro hmain
  have hpos_a : ∀ x : Fin N_ce, ∀ w ∈ cube 1, 0 ≤ J a_ce x w := by
    intro x w hw
    rw [J_ce_apply]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hw.1 0)
  have hle := hmain (Fin N_ce) 1 a_ce hpos_a 1 zero_le_one
  let EZ : ℝ := ∫ v in cube 1, Z a_ce 1 v
  have hEZ_int : EZ = ∫ t in (0 : ℝ)..1, Z1 t := by
    dsimp [EZ]
    have hsub := cube_integral_eq (Z a_ce 1)
    rw [hsub]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact Z_ce_apply (fun _ => t)
  have hEZ_eq : EZ = 1 + r_ce * (1 - Real.exp (-500)) / 500 := by
    rw [hEZ_int, integral_Z1_exact]
    norm_num
  have hexp500 : Real.exp (-500 : ℝ) ≤ 1 / 2 := by
    have hm : Real.exp (-500 : ℝ) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
    rw [Real.exp_neg (1 : ℝ)] at hm
    linarith [hm, hinv, show ((2 : ℝ)⁻¹ : ℝ) = 1 / 2 by norm_num]
  have hEZ_ge1 : (1 : ℝ) < EZ := by
    rw [hEZ_eq]
    have h1m : 0 < 1 - Real.exp (-500 : ℝ) := by linarith
    have hterm : 0 < r_ce * (1 - Real.exp (-500 : ℝ)) / 500 := by
      exact div_pos (mul_pos r_ce_pos h1m) (by norm_num)
    linarith
  have hEZ_pos : 0 < EZ := by linarith
  have hHq_eq : Hq a_ce 1 = ∫ t in (0 : ℝ)..1, h1 t := by
    dsimp [Hq]
    rw [cube_integral_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [sum_gibbs_log_ce]
    simp
  have hHa_eq :
      Ha a_ce 1 =
        (∫ t in (0 : ℝ)..1, (Z1 t / EZ) * h1 t) -
          (∫ t in (0 : ℝ)..1, (Z1 t / EZ) * Real.log (Z1 t / EZ)) := by
    dsimp [Ha]
    rw [cube_integral_eq, ← intervalIntegral.integral_neg]
    have hpt :
        ∀ t : ℝ,
          -(∑ x : Fin N_ce,
            (gibbs a_ce 1 x (fun _ => t) * nu a_ce 1 (fun _ => t)) *
              Real.log (gibbs a_ce 1 x (fun _ => t) * nu a_ce 1 (fun _ => t))) =
            (Z1 t / EZ) * h1 t - (Z1 t / EZ) * Real.log (Z1 t / EZ) := by
      intro t
      have hnu : nu a_ce 1 (fun _ => t) = Z1 t / EZ := by
        dsimp [nu]
        rw [Z_ce_apply]
      have hnu_pos : 0 < Z1 t / EZ := div_pos (Z1_pos t) hEZ_pos
      have hexp :
          (∑ x : Fin N_ce,
            (gibbs a_ce 1 x (fun _ => t) * (Z1 t / EZ)) *
              Real.log (gibbs a_ce 1 x (fun _ => t) * (Z1 t / EZ))) =
            (Z1 t / EZ) * (∑ x : Fin N_ce, gibbs a_ce 1 x (fun _ => t) *
                Real.log (gibbs a_ce 1 x (fun _ => t))) +
              ((Z1 t / EZ) * Real.log (Z1 t / EZ)) * (∑ x : Fin N_ce, gibbs a_ce 1 x (fun _ => t)) := by
        have hterm : ∀ x : Fin N_ce,
            (gibbs a_ce 1 x (fun _ => t) * (Z1 t / EZ)) *
              Real.log (gibbs a_ce 1 x (fun _ => t) * (Z1 t / EZ)) =
              (Z1 t / EZ) * (gibbs a_ce 1 x (fun _ => t) * Real.log (gibbs a_ce 1 x (fun _ => t))) +
                ((Z1 t / EZ) * Real.log (Z1 t / EZ)) * gibbs a_ce 1 x (fun _ => t) := by
          intro x
          rw [Real.log_mul (gibbs_ce_pos x _).ne' hnu_pos.ne']
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hnu, hexp, sum_gibbs_log_ce, sum_gibbs_ce]
      ring
    have hcont1 : Continuous (fun t : ℝ => (Z1 t / EZ) * h1 t) :=
      (continuous_Z1.div_const EZ).mul continuous_h1
    have hcont2 : Continuous (fun t : ℝ => (Z1 t / EZ) * Real.log (Z1 t / EZ)) :=
      (continuous_Z1.div_const EZ).mul
        ((continuous_Z1.div_const EZ).log (fun t => (div_pos (Z1_pos t) hEZ_pos).ne'))
    rw [intervalIntegral.integral_congr (fun t _ => hpt t),
      intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1)]
  -- Upper bound on Hq
  have h1_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h1 t := by
    intro t ht
    have hlog : 0 ≤ Real.log (Z1 t) := Real.log_nonneg (Z1_gt_one t).le
    have hterm : 0 ≤ 500 * t * u_ce t / Z1 t := by
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (u_ce_pos t).le) (Z1_pos t).le
    dsimp [h1]
    linarith
  have h1_tail : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, h1 t ≤ 1 := by
    intro t ht
    have ht14 : (125 : ℝ) ≤ 500 * t := by linarith [ht.1]
    have hexp_le : Real.exp (-500 * t) ≤ ((2 : ℝ) ^ 125)⁻¹ := by
      have hm : Real.exp (-500 * t) ≤ Real.exp (-((125 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by rw [Nat.cast_ofNat]; linarith)
      exact hm.trans (exp_neg_nat_le 125)
    have hu_le : u_ce t ≤ ((2 : ℝ) ^ 25)⁻¹ := by
      dsimp [u_ce]
      have hr2 : r_ce ≤ (2 : ℝ) ^ 100 := by rw [r_ce_eq]; linarith
      calc
        r_ce * Real.exp (-500 * t) ≤ (2 : ℝ) ^ 100 * ((2 : ℝ) ^ 125)⁻¹ :=
          mul_le_mul hr2 hexp_le (Real.exp_pos _).le (by positivity)
        _ = ((2 : ℝ) ^ 25)⁻¹ := by
          rw [show (2 : ℝ) ^ 125 = (2 : ℝ) ^ 100 * (2 : ℝ) ^ 25 by ring, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
    have hlog_le : Real.log (Z1 t) ≤ u_ce t := by
      have h := Real.log_le_sub_one_of_pos (Z1_pos t)
      dsimp [Z1] at h ⊢
      linarith
    have hdiv_le : 500 * t * u_ce t / Z1 t ≤ 500 * u_ce t := by
      have hnum : 500 * t * u_ce t ≤ 500 * u_ce t := by
        have h500t : 500 * t ≤ 500 := by linarith [ht.2]
        exact mul_le_mul_of_nonneg_right h500t (u_ce_pos t).le
      have hnn : 0 ≤ 500 * t * u_ce t :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.1])) (u_ce_pos t).le
      exact (div_le_self hnn (Z1_gt_one t).le).trans hnum
    have h501 : (501 : ℝ) ≤ (2 : ℝ) ^ 25 := by norm_num
    have hprod : 501 * ((2 : ℝ) ^ 25)⁻¹ ≤ 1 := by
      calc
        501 * ((2 : ℝ) ^ 25)⁻¹ ≤ (2 : ℝ) ^ 25 * ((2 : ℝ) ^ 25)⁻¹ :=
          mul_le_mul_of_nonneg_right h501 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    dsimp [h1]
    linarith
  have hHq_ub : Hq a_ce 1 ≤ 25 * Real.log 2 + 1 := by
    rw [hHq_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_h1.intervalIntegrable 0 (1 / 4))
      (continuous_h1.intervalIntegrable (1 / 4) 1)]
    have hpart1 : ∫ t in (0 : ℝ)..(1 / 4), h1 t ≤ (1 / 4) * (100 * Real.log 2) := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (continuous_h1.intervalIntegrable 0 (1 / 4)) (intervalIntegrable_const (μ := volume))
        fun t _ => h1_le_log_N t
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      linarith
    have hpart2 : ∫ t in (1 / 4 : ℝ)..1, h1 t ≤ 1 := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 1)
        (continuous_h1.intervalIntegrable (1 / 4) 1) (intervalIntegrable_const (μ := volume))
        h1_tail
      have hle' : ∫ _t in (1 / 4 : ℝ)..1, (1 : ℝ) ≤ 1 := by norm_num
      linarith
    linarith
  -- Upper bound on D_KL
  have hEZ_lb : r_ce / 1000 ≤ EZ := by
    rw [hEZ_eq]
    have h1m : (1 / 2 : ℝ) ≤ 1 - Real.exp (-500 : ℝ) := by linarith
    have hdiv : r_ce * (1 / 2 : ℝ) / 500 ≤ r_ce * (1 - Real.exp (-500 : ℝ)) / 500 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1m r_ce_pos.le) (by norm_num)
    linarith
  have hDkl_ub : ∫ t in (0 : ℝ)..1, (Z1 t / EZ) * Real.log (Z1 t / EZ) ≤ 11 * Real.log 2 := by
    have hnu_ub : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z1 t / EZ ≤ (2 : ℝ) ^ 11 := by
      intro t ht
      have hu_le : u_ce t ≤ r_ce := by
        dsimp [u_ce]
        exact mul_le_of_le_one_right r_ce_pos.le (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
      have hZ_ub : Z1 t ≤ (2 : ℝ) ^ 100 := by
        dsimp [Z1]
        rw [r_ce_eq] at hu_le
        linarith
      have hr2 : (2 : ℝ) ^ 100 ≤ 2 * r_ce := by
        rw [r_ce_eq]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ 100 := le_self_pow₀ (by norm_num) (by norm_num)
        linarith
      calc
        Z1 t / EZ ≤ (2 : ℝ) ^ 100 / (r_ce / 1000) :=
          div_le_div₀ (by positivity) hZ_ub (div_pos r_ce_pos (by norm_num)) hEZ_lb
        _ ≤ (2 * r_ce) / (r_ce / 1000) :=
          div_le_div_of_nonneg_right hr2 (div_pos r_ce_pos (by norm_num)).le
        _ = 2000 := by field_simp [r_ce_pos.ne']; norm_num
        _ ≤ (2 : ℝ) ^ 11 := by norm_num
    have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (Z1 t / EZ) * Real.log (Z1 t / EZ) ≤ (Z1 t / EZ) * (11 * Real.log 2) := by
      intro t ht
      have hlog : Real.log (Z1 t / EZ) ≤ 11 * Real.log 2 := by
        have h := Real.log_le_log (div_pos (Z1_pos t) hEZ_pos) (hnu_ub t ht)
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_left hlog (div_pos (Z1_pos t) hEZ_pos).le
    have hcont_nu : Continuous (fun t : ℝ => Z1 t / EZ) := continuous_Z1.div_const EZ
    have hcont_dkl : Continuous (fun t : ℝ => (Z1 t / EZ) * Real.log (Z1 t / EZ)) :=
      hcont_nu.mul (hcont_nu.log (fun t => (div_pos (Z1_pos t) hEZ_pos).ne'))
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hcont_dkl.intervalIntegrable (μ := volume) 0 1)
      ((hcont_nu.mul_const (11 * Real.log 2)).intervalIntegrable (μ := volume) 0 1) hpt_le
    rw [intervalIntegral.integral_mul_const, show (∫ t in (0 : ℝ)..1, Z1 t / EZ) = 1 by
      rw [intervalIntegral.integral_div, ← hEZ_int, div_self hEZ_pos.ne'], one_mul] at hmono
    exact hmono
  -- Lower bound on E_nu[h]
  have hEZ_ub : EZ ≤ (11 / 10 : ℝ) * (r_ce / 500) := by
    rw [hEZ_eq]
    have h1m : 1 - Real.exp (-500 : ℝ) ≤ 1 := by linarith [Real.exp_pos (-500 : ℝ)]
    have hdiv : r_ce * (1 - Real.exp (-500 : ℝ)) / 500 ≤ r_ce / 500 := by
      nlinarith [r_ce_pos]
    have h5000 : (5000 : ℝ) ≤ r_ce := by
      rw [r_ce_eq]
      have h213 : (2 : ℝ) ^ 13 ≤ (2 : ℝ) ^ 100 :=
        pow_le_pow_right₀ (by norm_num) (by norm_num)
      have : (8192 : ℝ) ≤ (2 : ℝ) ^ 13 := by norm_num
      linarith
    linarith
  have hZ1_small_int : (3 / 4 : ℝ) * (r_ce / 500) ≤ ∫ t in (0 : ℝ)..(1 / 250), Z1 t := by
    rw [integral_Z1_exact]
    have hexp2 : Real.exp (-500 * (1 / 250 : ℝ)) ≤ 1 / 4 := by
      rw [show (-500 * (1 / 250 : ℝ)) = -2 by norm_num, Real.exp_neg]
      have hinv : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) exp_two_gt_four.le
      norm_num at hinv ⊢
      exact hinv
    nlinarith [r_ce_pos]
  have hnu_mass : (2 / 3 : ℝ) ≤ ∫ t in (0 : ℝ)..(1 / 250), Z1 t / EZ := by
    rw [intervalIntegral.integral_div]
    have hZ1_small_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 250), Z1 t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => (Z1_pos t).le
    have hdiv : (3 / 4 : ℝ) * (r_ce / 500) / ((11 / 10 : ℝ) * (r_ce / 500)) ≤
        (∫ t in (0 : ℝ)..(1 / 250), Z1 t) / EZ :=
      div_le_div₀ hZ1_small_nonneg hZ1_small_int hEZ_pos hEZ_ub
    have heq : (3 / 4 : ℝ) * (r_ce / 500) / ((11 / 10 : ℝ) * (r_ce / 500)) = 15 / 22 := by
      field_simp [r_ce_pos.ne']
      norm_num
    linarith
  have hEnu_lb : (190 / 3 : ℝ) * Real.log 2 ≤ ∫ t in (0 : ℝ)..1, (Z1 t / EZ) * h1 t := by
    have hcont_nu : Continuous (fun t : ℝ => Z1 t / EZ) := continuous_Z1.div_const EZ
    have hcont_prod : Continuous (fun t : ℝ => (Z1 t / EZ) * h1 t) := hcont_nu.mul continuous_h1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_prod.intervalIntegrable 0 (1 / 250))
      (hcont_prod.intervalIntegrable (1 / 250) 1)]
    have htail_nonneg : 0 ≤ ∫ t in (1 / 250 : ℝ)..1, (Z1 t / EZ) * h1 t := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
      exact mul_nonneg (div_pos (Z1_pos t) hEZ_pos).le
        (h1_nonneg t ⟨by linarith [ht.1], ht.2⟩)
    have h1_small : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 250), 95 * Real.log 2 ≤ h1 t := by
      intro t ht
      have hexp_lb : (1 / 9 : ℝ) ≤ Real.exp (-500 * t) := by
        have hm : Real.exp (-2 : ℝ) ≤ Real.exp (-500 * t) :=
          Real.exp_le_exp.mpr (by linarith [ht.2])
        rw [Real.exp_neg] at hm
        have hinv : (9 : ℝ)⁻¹ ≤ (Real.exp 2)⁻¹ := inv_anti₀ (Real.exp_pos 2) exp_two_lt_nine.le
        norm_num at hinv
        linarith
      have hZ_lb : (2 : ℝ) ^ 95 ≤ Z1 t := by
        dsimp [Z1, u_ce]
        have hr : (2 : ℝ) ^ 100 = (2 : ℝ) ^ 95 * 32 := by ring
        rw [r_ce_eq, hr]
        nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 95 by norm_num]
      have hlog : 95 * Real.log 2 ≤ Real.log (Z1 t) := by
        have h := Real.log_le_log (by positivity) hZ_lb
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hterm : 0 ≤ 500 * t * u_ce t / Z1 t :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (u_ce_pos t).le) (Z1_pos t).le
      dsimp [h1]
      linarith
    have hhead_lb : (95 * Real.log 2) * (∫ t in (0 : ℝ)..(1 / 250), Z1 t / EZ) ≤
        ∫ t in (0 : ℝ)..(1 / 250), (Z1 t / EZ) * h1 t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 250)
        ((hcont_nu.const_mul _).intervalIntegrable 0 (1 / 250))
        (hcont_prod.intervalIntegrable 0 (1 / 250)) fun t ht => ?_
      have hle_pt := mul_le_mul_of_nonneg_left (h1_small t ht) (div_pos (Z1_pos t) hEZ_pos).le
      linarith
    have hmul_lb : (190 / 3 : ℝ) * Real.log 2 ≤
        (95 * Real.log 2) * (∫ t in (0 : ℝ)..(1 / 250), Z1 t / EZ) := by
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      nlinarith
    linarith
  have hdiff : Hq a_ce 1 < Ha a_ce 1 := by
    rw [hHa_eq]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
    linarith
  linarith

end OMA.P_mo_450690

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450690.main) :=
  OMA.P_mo_450690.disproof
