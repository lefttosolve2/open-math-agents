import OMAReductions.R_wp_zauner_s_conjecture_R1

open Complex OMA.S_wp_zauner_s_conjecture

namespace OMA_Zauner_H1

private noncomputable def zphase (d : ℕ) (x : ZMod d) : ℂ :=
  exp (2 * Real.pi * I * (x.val : ℂ) / d)

private lemma zphase_add (d : ℕ) [NeZero d] (x y : ZMod d) :
    zphase d (x + y) = zphase d x * zphase d y := by
  unfold zphase
  rw [← Complex.exp_add]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hval : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) - (d : ℤ) * (((x.val + y.val) / d : ℕ) : ℤ) := by
    have h1 : (x + y).val = (x.val + y.val) % d := ZMod.val_add x y
    have h2 : d * ((x.val + y.val) / d) + (x.val + y.val) % d = x.val + y.val :=
      Nat.div_add_mod (x.val + y.val) d
    omega
  set q : ℕ := (x.val + y.val) / d
  have hvalC : (((x + y).val : ℕ) : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (d : ℂ) * (q : ℂ) := by
    exact_mod_cast hval
  have hexp :
      2 * (Real.pi : ℂ) * I * ((x + y).val : ℂ) / (d : ℂ) =
      (2 * (Real.pi : ℂ) * I * (x.val : ℂ) / (d : ℂ) +
       2 * (Real.pi : ℂ) * I * (y.val : ℂ) / (d : ℂ)) +
      ((- (q : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    rw [hvalC]
    push_cast
    field_simp [hd]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma zphase_zero (d : ℕ) : zphase d 0 = 1 := by
  simp [zphase]

private lemma conj_zphase (d : ℕ) [NeZero d] (x : ZMod d) :
    starRingEnd ℂ (zphase d x) = zphase d (-x) := by
  have hmul : zphase d x * zphase d (-x) = 1 := by
    rw [← zphase_add, add_neg_cancel, zphase_zero]
  have hnorm : starRingEnd ℂ (zphase d x) * zphase d x = 1 := by
    unfold zphase
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * I * (x.val : ℂ) / (d : ℂ)) =
        -(2 * (Real.pi : ℂ) * I * (x.val : ℂ) / (d : ℂ)) := by
      have hv : ((x.val : ℕ) : ℂ) = (((x.val : ℕ) : ℝ) : ℂ) := rfl
      rw [hv]
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hz_ne : zphase d x ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hz_ne (hnorm.trans (by rw [mul_comm]; exact hmul.symm))

private lemma norm_zphase (d : ℕ) (x : ZMod d) : ‖zphase d x‖ = 1 := by
  unfold zphase
  have harg : 2 * (Real.pi : ℂ) * I * (x.val : ℂ) / (d : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_herm_displace (d : ℕ) [NeZero d] (φ : ZMod d → ℂ)
    (a b : ZMod d × ZMod d) :
    ‖herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ)‖ =
    ‖herm d φ (displace d (b.1 - a.1) (b.2 - a.2) φ)‖ := by
  have hsum : herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ) =
      zphase d (-(a.1 * (b.2 - a.2))) * herm d φ (displace d (b.1 - a.1) (b.2 - a.2) φ) := by
    unfold herm displace
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight a.2) _ _ fun n => ?_
    change starRingEnd ℂ (zphase d (a.1 * (n - a.2)) * φ (n - a.2)) *
        (zphase d (b.1 * (n - b.2)) * φ (n - b.2)) =
      zphase d (-(a.1 * (b.2 - a.2))) *
        (starRingEnd ℂ (φ (n - a.2)) *
          (zphase d ((b.1 - a.1) * ((n - a.2) - (b.2 - a.2))) * φ ((n - a.2) - (b.2 - a.2))))
    have hsub2 : (n - a.2) - (b.2 - a.2) = n - b.2 := by ring
    rw [hsub2, map_mul, conj_zphase]
    have hph : zphase d (-(a.1 * (n - a.2))) * zphase d (b.1 * (n - b.2)) =
        zphase d (-(a.1 * (b.2 - a.2))) * zphase d ((b.1 - a.1) * (n - b.2)) := by
      rw [← zphase_add, ← zphase_add]
      congr 1; ring
    calc zphase d (-(a.1 * (n - a.2))) * starRingEnd ℂ (φ (n - a.2)) *
          (zphase d (b.1 * (n - b.2)) * φ (n - b.2))
        = (zphase d (-(a.1 * (n - a.2))) * zphase d (b.1 * (n - b.2))) *
          (starRingEnd ℂ (φ (n - a.2)) * φ (n - b.2)) := by ring
      _ = (zphase d (-(a.1 * (b.2 - a.2))) * zphase d ((b.1 - a.1) * (n - b.2))) *
          (starRingEnd ℂ (φ (n - a.2)) * φ (n - b.2)) := by rw [hph]
      _ = zphase d (-(a.1 * (b.2 - a.2))) *
          (starRingEnd ℂ (φ (n - a.2)) * (zphase d ((b.1 - a.1) * (n - b.2)) * φ (n - b.2))) := by
            ring
  rw [hsum, norm_mul, norm_zphase, one_mul]

private lemma zphase_two_zero : zphase 2 (0 : ZMod 2) = 1 := zphase_zero 2

private lemma zphase_two_one : zphase 2 (1 : ZMod 2) = -1 := by
  unfold zphase
  have harg : 2 * (Real.pi : ℂ) * I * ((1 : ZMod 2).val : ℂ) / ((2 : ℕ) : ℂ) = (Real.pi : ℂ) * I := by
    rw [show ((1 : ZMod 2).val : ℕ) = 1 by decide]
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma exists_dim_two :
    ∃ φ : ZMod 2 → ℂ, herm 2 φ φ = 1 ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ (0, 0) →
        ‖herm 2 φ (displace 2 c.1 c.2 φ)‖ ^ 2 = 1 / ((2 : ℝ) + 1) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have hinv_lt1 : 1 / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr hs3_gt1
  have hinv_pos : 0 < 1 / Real.sqrt 3 := div_pos zero_lt_one hs3_pos
  set r0 : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 3) / 2)
  set r1 : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 3) / 2)
  have hr0_sq : r0 ^ 2 = (1 + 1 / Real.sqrt 3) / 2 := Real.sq_sqrt (by linarith)
  have hr1_sq : r1 ^ 2 = (1 - 1 / Real.sqrt 3) / 2 := Real.sq_sqrt (by linarith)
  have hr0_nn : 0 ≤ r0 := Real.sqrt_nonneg _
  have hr1_nn : 0 ≤ r1 := Real.sqrt_nonneg _
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_neC : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs2_ne
  let φ : ZMod 2 → ℂ := fun n =>
    if n = 0 then (r0 : ℂ) else (r1 : ℂ) * ((1 + I) / (Real.sqrt 2 : ℂ))
  have hφ0 : φ 0 = (r0 : ℂ) := by simp [φ]
  have hφ1 : φ 1 = (r1 : ℂ) * ((1 + I) / (Real.sqrt 2 : ℂ)) := by
    have : (1 : ZMod 2) ≠ 0 := by decide
    simp [φ, this]
  have hsum2' : ∀ f : ZMod 2 → ℂ, ∑ n : ZMod 2, f n = f 0 + f 1 := by
    intro f
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  refine ⟨φ, ?_, ?_⟩
  · unfold herm
    rw [hsum2', hφ0, hφ1]
    simp only [map_mul, map_div₀, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, ← sub_eq_add_neg]
    have hcalc : (r0 : ℂ) * (r0 : ℂ) +
        (r1 : ℂ) * ((1 - I) / (Real.sqrt 2 : ℂ)) * ((r1 : ℂ) * ((1 + I) / (Real.sqrt 2 : ℂ))) =
        ((r0 ^ 2 + r1 ^ 2 : ℝ) : ℂ) := by
      have hI : (1 - I) * (1 + I) = 2 := by
        rw [show (1 - I) * (1 + I) = 1 - I ^ 2 by ring, Complex.I_sq]; norm_num
      have h2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast (by rw [← sq]; exact hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2)
      have hfrac : ((1 - I) / (Real.sqrt 2 : ℂ)) * ((1 + I) / (Real.sqrt 2 : ℂ)) = 1 := by
        rw [div_mul_div_comm, hI, h2C, div_self (by norm_num)]
      push_cast
      calc (r0 : ℂ) * r0 + r1 * ((1 - I) / (Real.sqrt 2 : ℂ)) * (r1 * ((1 + I) / (Real.sqrt 2 : ℂ)))
          = r0 ^ 2 + r1 ^ 2 * (((1 - I) / (Real.sqrt 2 : ℂ)) * ((1 + I) / (Real.sqrt 2 : ℂ))) := by ring
        _ = r0 ^ 2 + r1 ^ 2 * 1 := by rw [hfrac]
        _ = r0 ^ 2 + r1 ^ 2 := by ring
    rw [hcalc]
    have h1 : r0 ^ 2 + r1 ^ 2 = 1 := by linarith [hr0_sq, hr1_sq]
    rw [h1, ofReal_one]
  · intro c hc
    have hprod_sq : (Real.sqrt 2 * r0 * r1) ^ 2 = 1 / 3 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2 * r0 * r1) ^ 2
          = Real.sqrt 2 ^ 2 * r0 ^ 2 * r1 ^ 2 := by ring
        _ = 2 * ((1 + 1 / Real.sqrt 3) / 2) * ((1 - 1 / Real.sqrt 3) / 2) := by
            rw [hs2_sq, hr0_sq, hr1_sq]
        _ = (1 - (1 / Real.sqrt 3) ^ 2) / 2 := by ring
        _ = (1 - 1 / 3) / 2 := by rw [div_pow, one_pow, h3]
        _ = 1 / 3 := by norm_num
    have hdiff_sq : (r0 ^ 2 - r1 ^ 2) ^ 2 = 1 / 3 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hd : r0 ^ 2 - r1 ^ 2 = 1 / Real.sqrt 3 := by linarith [hr0_sq, hr1_sq]
      rw [hd, div_pow, one_pow, h3]
    rcases c with ⟨j, k⟩
    fin_cases j <;> fin_cases k
    · exact absurd rfl hc
    · -- c = (0, 1)
      have hval : herm 2 φ (displace 2 0 1 φ) = ((Real.sqrt 2 * r0 * r1 : ℝ) : ℂ) := by
        unfold herm displace
        rw [hsum2']
        have h01 : (0 : ZMod 2) - 1 = 1 := by decide
        have h11 : (1 : ZMod 2) - 1 = 0 := by decide
        change starRingEnd ℂ (φ 0) * (zphase 2 (0 * (0 - 1)) * φ (0 - 1)) +
               starRingEnd ℂ (φ 1) * (zphase 2 (0 * (1 - 1)) * φ (1 - 1)) = _
        rw [h01, h11, zero_mul, zero_mul, zphase_two_zero, one_mul, one_mul, hφ0, hφ1]
        simp only [map_mul, map_div₀, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, ← sub_eq_add_neg]
        have h2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          exact_mod_cast (by rw [← sq]; exact hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2)
        have hsum_I : (1 + I) / (Real.sqrt 2 : ℂ) + (1 - I) / (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
          rw [← add_div, show (1 + I) + (1 - I) = 2 by ring, ← h2C, mul_div_cancel_right₀ _ hs2_neC]
        push_cast
        calc (r0 : ℂ) * (r1 * ((1 + I) / (Real.sqrt 2 : ℂ))) +
              r1 * ((1 - I) / (Real.sqrt 2 : ℂ)) * r0
            = (r0 : ℂ) * r1 * ((1 + I) / (Real.sqrt 2 : ℂ) + (1 - I) / (Real.sqrt 2 : ℂ)) := by ring
          _ = (r0 : ℂ) * r1 * (Real.sqrt 2 : ℂ) := by rw [hsum_I]
          _ = (Real.sqrt 2 : ℂ) * r0 * r1 := by ring
      change ‖herm 2 φ (displace 2 0 1 φ)‖ ^ 2 = 1 / ((2 : ℝ) + 1)
      rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, hprod_sq]
      norm_num
    · -- c = (1, 0)
      have hval : herm 2 φ (displace 2 1 0 φ) = ((r0 ^ 2 - r1 ^ 2 : ℝ) : ℂ) := by
        unfold herm displace
        rw [hsum2']
        have h00 : (0 : ZMod 2) - 0 = 0 := by decide
        have h10 : (1 : ZMod 2) - 0 = 1 := by decide
        change starRingEnd ℂ (φ 0) * (zphase 2 (1 * (0 - 0)) * φ (0 - 0)) +
               starRingEnd ℂ (φ 1) * (zphase 2 (1 * (1 - 0)) * φ (1 - 0)) = _
        rw [h00, h10, mul_zero, mul_one, zphase_two_zero, zphase_two_one, one_mul, hφ0, hφ1]
        simp only [map_mul, map_div₀, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, ← sub_eq_add_neg]
        have hI : (1 - I) * (1 + I) = 2 := by
          rw [show (1 - I) * (1 + I) = 1 - I ^ 2 by ring, Complex.I_sq]; norm_num
        have h2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          exact_mod_cast (by rw [← sq]; exact hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2)
        have hfrac : ((1 - I) / (Real.sqrt 2 : ℂ)) * ((1 + I) / (Real.sqrt 2 : ℂ)) = 1 := by
          rw [div_mul_div_comm, hI, h2C, div_self (by norm_num)]
        push_cast
        calc (r0 : ℂ) * r0 + r1 * ((1 - I) / (Real.sqrt 2 : ℂ)) * (-1 * (r1 * ((1 + I) / (Real.sqrt 2 : ℂ))))
            = r0 ^ 2 - r1 ^ 2 * (((1 - I) / (Real.sqrt 2 : ℂ)) * ((1 + I) / (Real.sqrt 2 : ℂ))) := by ring
          _ = r0 ^ 2 - r1 ^ 2 * 1 := by rw [hfrac]
          _ = r0 ^ 2 - r1 ^ 2 := by ring
      change ‖herm 2 φ (displace 2 1 0 φ)‖ ^ 2 = 1 / ((2 : ℝ) + 1)
      rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, hdiff_sq]
      norm_num
    · -- c = (1, 1)
      have hval : herm 2 φ (displace 2 1 1 φ) = ((Real.sqrt 2 * r0 * r1 : ℝ) : ℂ) * (-I) := by
        unfold herm displace
        rw [hsum2']
        have h01 : (0 : ZMod 2) - 1 = 1 := by decide
        have h11 : (1 : ZMod 2) - 1 = 0 := by decide
        change starRingEnd ℂ (φ 0) * (zphase 2 (1 * (0 - 1)) * φ (0 - 1)) +
               starRingEnd ℂ (φ 1) * (zphase 2 (1 * (1 - 1)) * φ (1 - 1)) = _
        rw [h01, h11, mul_one, mul_zero, zphase_two_one, zphase_two_zero, one_mul, hφ0, hφ1]
        simp only [map_mul, map_div₀, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, ← sub_eq_add_neg]
        have h2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          exact_mod_cast (by rw [← sq]; exact hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2)
        have hdiff_I : (1 - I) / (Real.sqrt 2 : ℂ) - (1 + I) / (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) * (-I) := by
          rw [← sub_div, show (1 - I) - (1 + I) = 2 * (-I) by ring, ← h2C, mul_assoc,
            mul_div_cancel_left₀ _ hs2_neC]
        push_cast
        calc (r0 : ℂ) * (-1 * (r1 * ((1 + I) / (Real.sqrt 2 : ℂ)))) +
              r1 * ((1 - I) / (Real.sqrt 2 : ℂ)) * r0
            = (r0 : ℂ) * r1 * ((1 - I) / (Real.sqrt 2 : ℂ) - (1 + I) / (Real.sqrt 2 : ℂ)) := by ring
          _ = (r0 : ℂ) * r1 * ((Real.sqrt 2 : ℂ) * (-I)) := by rw [hdiff_I]
          _ = (Real.sqrt 2 : ℂ) * r0 * r1 * (-I) := by ring
      change ‖herm 2 φ (displace 2 1 1 φ)‖ ^ 2 = 1 / ((2 : ℝ) + 1)
      rw [hval, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, hprod_sq]
      norm_num

end OMA_Zauner_H1

theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1.H1 := by
  open OMA_Zauner_H1 in
  intro hcore d hd _
  have hex : ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
      ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
        ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1) := by
    by_cases hd2 : d = 2
    · subst hd2
      exact exists_dim_two
    · exact hcore d (by omega)
  obtain ⟨φ, hunit, hsic⟩ := hex
  refine ⟨φ, hunit, fun a b hab => ?_⟩
  rw [norm_herm_displace]
  apply hsic (b.1 - a.1, b.2 - a.2)
  intro h0
  apply hab
  ext
  · exact (sub_eq_zero.mp (congrArg Prod.fst h0)).symm
  · exact (sub_eq_zero.mp (congrArg Prod.snd h0)).symm
