import OMAReductions.R_mo_401719_R1

-- Step mo-401719.R1.H1: hypothesis H1 of reduction mo-401719.R1
-- Credit: @dywsy21
-- H1 := ∀ a : ℤ, a ≠ 0 → Irrational (Real.exp (a : ℝ))

open Polynomial

namespace Mo401719H1

private noncomputable def gPoly (k n : ℕ) : ℤ[X] :=
  X ^ n * (C (k : ℤ) - X) ^ n

private lemma natDegree_gPoly_le (k n : ℕ) : (gPoly k n).natDegree ≤ 2 * n := by
  unfold gPoly
  refine natDegree_mul_le.trans ?_
  have h1 : (X ^ n : ℤ[X]).natDegree ≤ n := natDegree_X_pow_le n
  have h2 : ((C (k : ℤ) - X) ^ n).natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have hsub : (C (k : ℤ) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have hmul := Nat.mul_le_mul_left n hsub
    omega
  omega

private lemma iterate_deriv_eval_zero_dvd (P : ℤ[X]) (n j : ℕ) (hX : X ^ n ∣ P) :
    (n.factorial : ℤ) ∣ (derivative^[j] P).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add]
  by_cases hj : j < n
  · obtain ⟨Q, rfl⟩ := hX
    rw [coeff_X_pow_mul']
    have hnot : ¬ n ≤ j := by omega
    simp [hnot]
  · have hnj : n ≤ j := Nat.le_of_not_lt hj
    have hdesc : j.descFactorial j = j.factorial := Nat.descFactorial_self j
    rw [hdesc, nsmul_eq_mul]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial hnj)) _

private lemma gPoly_comp_sub (k n : ℕ) :
    (gPoly k n).comp (C (k : ℤ) - X) = gPoly k n := by
  unfold gPoly
  rw [mul_comp, pow_comp, pow_comp, X_comp, sub_comp, C_comp, X_comp]
  have hsub : C (k : ℤ) - (C (k : ℤ) - X) = X := by ring
  rw [hsub, mul_comm]

private lemma iterate_deriv_comp_sub (k : ℕ) :
    ∀ (j : ℕ) (P : ℤ[X]),
      derivative^[j] (P.comp (C (k : ℤ) - X)) =
        (-1 : ℤ) ^ j • (derivative^[j] P).comp (C (k : ℤ) - X)
  | 0, P => by simp
  | j + 1, P => by
    rw [Function.iterate_succ_apply', iterate_deriv_comp_sub k j P]
    rw [map_zsmul, derivative_comp, derivative_sub, derivative_C, derivative_X]
    simp only [zero_sub, mul_neg, mul_one, Function.iterate_succ_apply', pow_succ]
    ext m
    simp [zsmul_eq_mul]

private lemma iterate_deriv_gPoly_eval_zero_dvd (k n j : ℕ) :
    (n.factorial : ℤ) ∣ (derivative^[j] (gPoly k n)).eval 0 :=
  iterate_deriv_eval_zero_dvd (gPoly k n) n j ⟨(C (k : ℤ) - X) ^ n, rfl⟩

private lemma iterate_deriv_gPoly_eval_k_dvd (k n j : ℕ) :
    (n.factorial : ℤ) ∣ (derivative^[j] (gPoly k n)).eval (k : ℤ) := by
  have hcomp := iterate_deriv_comp_sub k j (gPoly k n)
  rw [gPoly_comp_sub k n] at hcomp
  have h1 := congr_arg (fun P : ℤ[X] => P.eval 0) hcomp
  simp only [zsmul_eq_mul, eval_mul, eval_intCast, Int.cast_id, eval_comp, eval_sub, eval_C, eval_X,
    sub_zero] at h1
  have hdvd : (n.factorial : ℤ) ∣ (-1 : ℤ) ^ j * (derivative^[j] (gPoly k n)).eval (k : ℤ) := by
    rw [← h1]
    exact iterate_deriv_gPoly_eval_zero_dvd k n j
  have hunit : IsUnit ((-1 : ℤ) ^ j) := (isUnit_one.neg).pow j
  exact (hunit.dvd_mul_left).mp hdvd

private noncomputable def FPoly (k n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (2 * n + 1), derivative^[j] (gPoly k n)

private lemma FPoly_sub_deriv (k n : ℕ) :
    FPoly k n - derivative (FPoly k n) = gPoly k n := by
  unfold FPoly
  rw [map_sum]
  have hshift :
      ∑ j ∈ Finset.range (2 * n + 1), derivative (derivative^[j] (gPoly k n)) =
        ∑ j ∈ Finset.range (2 * n + 1), derivative^[j + 1] (gPoly k n) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Function.iterate_succ_apply' (derivative : ℤ[X] →ₗ[ℤ] ℤ[X]) j (gPoly k n)).symm
  rw [hshift]
  have htop : derivative^[2 * n + 1] (gPoly k n) = 0 :=
    iterate_derivative_eq_zero (Nat.lt_succ_of_le (natDegree_gPoly_le k n))
  have htel :
      ∑ j ∈ Finset.range (2 * n + 1), (derivative^[j] (gPoly k n) - derivative^[j + 1] (gPoly k n)) =
        derivative^[0] (gPoly k n) - derivative^[2 * n + 1] (gPoly k n) :=
    Finset.sum_range_sub' (fun j => derivative^[j] (gPoly k n)) (2 * n + 1)
  rw [← Finset.sum_sub_distrib, htel, htop]
  simp

private lemma FPoly_eval_zero_dvd (k n : ℕ) :
    (n.factorial : ℤ) ∣ (FPoly k n).eval 0 := by
  unfold FPoly
  rw [eval_finsetSum]
  exact Finset.dvd_sum fun j _ => iterate_deriv_gPoly_eval_zero_dvd k n j

private lemma FPoly_eval_k_dvd (k n : ℕ) :
    (n.factorial : ℤ) ∣ (FPoly k n).eval (k : ℤ) := by
  unfold FPoly
  rw [eval_finsetSum]
  exact Finset.dvd_sum fun j _ => iterate_deriv_gPoly_eval_k_dvd k n j

private lemma irrational_exp_nat (k : ℕ) (hk : 0 < k) : Irrational (Real.exp (k : ℝ)) := by
  intro ⟨r, hr⟩
  have hq_pos : 0 < r.den := r.pos
  have hp_pos : (0 : ℝ) < (r.num : ℝ) := by
    have h1 : (r.num : ℝ) / (r.den : ℝ) = Real.exp (k : ℝ) := by
      simpa [Rat.cast_def] using hr
    have h2 : (r.num : ℝ) = (r.den : ℝ) * Real.exp (k : ℝ) := by
      rw [← h1, mul_div_cancel₀]
      exact_mod_cast hq_pos.ne'
    rw [h2]
    positivity
  have hmul : (r.den : ℝ) * Real.exp (k : ℝ) = (r.num : ℝ) := by
    have h1 : (r.num : ℝ) / (r.den : ℝ) = Real.exp (k : ℝ) := by
      simpa [Rat.cast_def] using hr
    rw [← h1, mul_div_cancel₀]
    exact_mod_cast hq_pos.ne'
  have hbound : ∀ n : ℕ, (n.factorial : ℝ) ≤ (k : ℝ) * (r.num : ℝ) * ((k : ℝ) ^ 2) ^ n := by
    intro n
    let F : ℝ[X] := (FPoly k n).map (Int.castRingHom ℝ)
    let G : ℝ[X] := (gPoly k n).map (Int.castRingHom ℝ)
    let H : ℝ → ℝ := fun x => Real.exp (-x) * F.eval x
    have hH_deriv : ∀ x : ℝ, HasDerivAt H (-Real.exp (-x) * G.eval x) x := by
      intro x
      have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
        have hc := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        simpa [Function.comp_def] using hc
      have h2 : HasDerivAt (fun t => F.eval t) (F.derivative.eval x) x := F.hasDerivAt x
      have h3 := h1.mul h2
      have hFG : F - F.derivative = G := by
        dsimp only [F, G]
        rw [derivative_map, ← Polynomial.map_sub, FPoly_sub_deriv]
      have hval : F.eval x - F.derivative.eval x = G.eval x := by
        have := congr_arg (fun P : ℝ[X] => P.eval x) hFG
        simpa using this
      have heq : -Real.exp (-x) * F.eval x + Real.exp (-x) * F.derivative.eval x =
          -Real.exp (-x) * G.eval x := by
        rw [← hval]
        ring
      exact heq ▸ h3
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hcont : ContinuousOn H (Set.Icc 0 (k : ℝ)) :=
      fun x _ => (hH_deriv x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo 0 (k : ℝ), HasDerivAt H (-Real.exp (-x) * G.eval x) x :=
      fun x _ => hH_deriv x
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H _ hk_pos hcont hdiff
    rw [sub_zero] at hslope
    have hslope' : H (k : ℝ) - H 0 = (-Real.exp (-c) * G.eval c) * (k : ℝ) :=
      (div_eq_iff hk_pos.ne').mp hslope.symm
    let f0 : ℤ := (FPoly k n).eval 0
    let fk : ℤ := (FPoly k n).eval (k : ℤ)
    have hF0 : F.eval 0 = (f0 : ℝ) := by
      dsimp only [F, f0]
      simp
    have hFk : F.eval (k : ℝ) = (fk : ℝ) := by
      dsimp only [F, fk]
      simp
    have hGc : G.eval c = c ^ n * ((k : ℝ) - c) ^ n := by
      dsimp only [G, gPoly]
      simp
    have hN_eq :
        ((r.num * f0 - (r.den : ℤ) * fk : ℤ) : ℝ) =
          (k : ℝ) * (r.den : ℝ) * Real.exp ((k : ℝ) - c) * (c ^ n * ((k : ℝ) - c) ^ n) := by
      have hH0 : H 0 = (f0 : ℝ) := by simp [H, hF0]
      have hHk : H (k : ℝ) = Real.exp (-(k : ℝ)) * (fk : ℝ) := by
        simp [H, hFk]
      rw [hHk, hH0, hGc] at hslope'
      have hexp : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp2 : Real.exp (k : ℝ) * Real.exp (-c) = Real.exp ((k : ℝ) - c) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      push_cast
      calc
        (r.num : ℝ) * (f0 : ℝ) - (r.den : ℝ) * (fk : ℝ)
            = -(r.den : ℝ) * Real.exp (k : ℝ) *
                (Real.exp (-(k : ℝ)) * (fk : ℝ) - (f0 : ℝ)) := by
              rw [mul_sub]
              have hA : -(r.den : ℝ) * Real.exp (k : ℝ) *
                  (Real.exp (-(k : ℝ)) * (fk : ℝ)) =
                  -(r.den : ℝ) * (fk : ℝ) := by
                calc
                  -(r.den : ℝ) * Real.exp (k : ℝ) *
                      (Real.exp (-(k : ℝ)) * (fk : ℝ))
                      = -(r.den : ℝ) * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) *
                          (fk : ℝ) := by ring
                  _ = -(r.den : ℝ) * (fk : ℝ) := by rw [hexp, mul_one]
              rw [hA, neg_mul, neg_mul, hmul]
              ring
        _ = -(r.den : ℝ) * Real.exp (k : ℝ) *
              ((-Real.exp (-c) * (c ^ n * ((k : ℝ) - c) ^ n)) * (k : ℝ)) := by
              rw [hslope']
        _ = (k : ℝ) * (r.den : ℝ) * (Real.exp (k : ℝ) * Real.exp (-c)) *
              (c ^ n * ((k : ℝ) - c) ^ n) := by ring
        _ = (k : ℝ) * (r.den : ℝ) * Real.exp ((k : ℝ) - c) *
              (c ^ n * ((k : ℝ) - c) ^ n) := by rw [hexp2]
    set N : ℤ := r.num * f0 - (r.den : ℤ) * fk
    have hN_pos_real : (0 : ℝ) < (N : ℝ) := by
      rw [hN_eq]
      have hc0 : 0 < c := hc.1
      have hck : 0 < (k : ℝ) - c := sub_pos.mpr hc.2
      positivity
    have hN_pos : 0 < N := by exact_mod_cast hN_pos_real
    have hN_dvd : (n.factorial : ℤ) ∣ N :=
      dvd_sub (dvd_mul_of_dvd_right (FPoly_eval_zero_dvd k n) _)
        (dvd_mul_of_dvd_right (FPoly_eval_k_dvd k n) _)
    have hfac_le_N : (n.factorial : ℤ) ≤ N := Int.le_of_dvd hN_pos hN_dvd
    have hfac_le_real : (n.factorial : ℝ) ≤ (N : ℝ) := by exact_mod_cast hfac_le_N
    have hexp_le : Real.exp ((k : ℝ) - c) ≤ Real.exp (k : ℝ) :=
      Real.exp_le_exp.mpr (by linarith [hc.1])
    have hprod_le : c ^ n * ((k : ℝ) - c) ^ n ≤ ((k : ℝ) ^ 2) ^ n := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by nlinarith [hc.1, hc.2]) ?_ n
      nlinarith [hc.1, hc.2]
    calc
      (n.factorial : ℝ) ≤ (N : ℝ) := hfac_le_real
      _ = (k : ℝ) * ((r.den : ℝ) * Real.exp ((k : ℝ) - c)) * (c ^ n * ((k : ℝ) - c) ^ n) := by
            rw [hN_eq]; ring
      _ ≤ (k : ℝ) * ((r.den : ℝ) * Real.exp (k : ℝ)) * ((k : ℝ) ^ 2) ^ n := by
            have h1 : (r.den : ℝ) * Real.exp ((k : ℝ) - c) ≤ (r.den : ℝ) * Real.exp (k : ℝ) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
            have h2 : (k : ℝ) * ((r.den : ℝ) * Real.exp ((k : ℝ) - c)) ≤
                (k : ℝ) * ((r.den : ℝ) * Real.exp (k : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hk_pos.le
            have hprod_nonneg : 0 ≤ c ^ n * ((k : ℝ) - c) ^ n :=
              mul_nonneg (pow_nonneg hc.1.le n) (pow_nonneg (sub_pos.mpr hc.2).le n)
            exact mul_le_mul h2 hprod_le hprod_nonneg (by positivity)
      _ = (k : ℝ) * (r.num : ℝ) * ((k : ℝ) ^ 2) ^ n := by rw [hmul]
  have htend := (Real.summable_pow_div_factorial ((k : ℝ) ^ 2)).tendsto_atTop_zero
  have hkp : 0 < (k : ℝ) * (r.num : ℝ) := mul_pos (by exact_mod_cast hk) hp_pos
  have hev := (tendsto_order.mp htend).2 (1 / ((k : ℝ) * (r.num : ℝ))) (one_div_pos.mpr hkp)
  obtain ⟨n, hn⟩ := hev.exists
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : ((k : ℝ) ^ 2) ^ n / (n.factorial : ℝ) < 1 / ((k : ℝ) * (r.num : ℝ)) := hn
  have h2 : (k : ℝ) * (r.num : ℝ) * ((k : ℝ) ^ 2) ^ n < (n.factorial : ℝ) := by
    have h3 := (div_lt_div_iff₀ hfac_pos hkp).mp h1
    linarith
  linarith [hbound n]

end Mo401719H1

theorem OMA.solution : OMA.R_mo_401719_R1.H1 := by
  intro a ha
  rcases Int.lt_trichotomy a 0 with hneg | hzero | hpos
  · have hnat : 0 < (-a).toNat := by omega
    have hcast : (((-a).toNat : ℕ) : ℝ) = -(a : ℝ) := by
      have : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hirr := Mo401719H1.irrational_exp_nat (-a).toNat hnat
    rw [hcast, Real.exp_neg] at hirr
    simpa [inv_inv] using hirr.inv
  · exact absurd hzero ha
  · have hnat : 0 < a.toNat := by omega
    have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    simpa [hcast] using Mo401719H1.irrational_exp_nat a.toNat hnat
