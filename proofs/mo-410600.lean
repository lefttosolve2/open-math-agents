import OMAStatements.S_mo_410600

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Filter Topology

namespace MO410600Proof

private noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma ω_cube : ω ^ 3 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma ω_ne_one : ω ≠ 1 := by
  intro h
  have him : ω.im = (1 : ℂ).im := congrArg Complex.im h
  have hω : ω = Complex.exp (↑(2 * Real.pi / 3) * Complex.I) := by
    unfold ω
    congr 1
    push_cast
    ring
  rw [hω, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

private lemma ω_sum : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    linear_combination ω_cube
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ω_ne_one)

private lemma prod_cube (x a : ℂ) :
    (1 + x / a) * (1 + ω * x / a) * (1 + ω ^ 2 * x / a) = 1 + x ^ 3 / a ^ 3 := by
  by_cases ha : a = 0
  · simp [ha]
  · field_simp [ha]
    linear_combination (a ^ 2 * x + a * x ^ 2 * ω) * ω_sum + x ^ 3 * (sub_eq_zero.mpr ω_cube)

private lemma prod_range_eq_factorial_mul_prod_Icc (z : ℂ) :
    ∀ N : ℕ, ∏ j ∈ Finset.range N, (1 + z + (j : ℂ)) =
      (N.factorial : ℂ) * ∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))
  | 0 => by simp
  | N + 1 => by
    rw [Finset.prod_range_succ, prod_range_eq_factorial_mul_prod_Icc z N]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.factorial_succ, Nat.cast_mul]
    have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hterm : ((N + 1 : ℕ) : ℂ) * (1 + z / ((N + 1 : ℕ) : ℂ)) = 1 + z + (N : ℂ) := by
      field_simp [hne]
      push_cast
      ring
    calc
      (N.factorial : ℂ) * (∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) * (1 + z + (N : ℂ))
          = (N.factorial : ℂ) * (∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) *
              (((N + 1 : ℕ) : ℂ) * (1 + z / ((N + 1 : ℕ) : ℂ))) := by rw [hterm]
      _ = ((N + 1 : ℕ) : ℂ) * (N.factorial : ℂ) *
            ((∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) * (1 + z / ((N + 1 : ℕ) : ℂ))) := by ring

private lemma gammaSeq_one_add_eq (z : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    Complex.GammaSeq (1 + z) N =
      ((N : ℂ) / ((N : ℂ) + 1 + z)) * (N : ℂ) ^ z /
        ∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [Complex.GammaSeq, Finset.prod_range_succ, prod_range_eq_factorial_mul_prod_Icc]
  rw [Complex.cpow_add _ _ hN0, Complex.cpow_one]
  have hcomm : 1 + z + (N : ℂ) = (N : ℂ) + 1 + z := by ring
  rw [hcomm]
  have h1 :
      (N : ℂ) * (N : ℂ) ^ z * (N.factorial : ℂ) /
        ((N.factorial : ℂ) * (∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) * ((N : ℂ) + 1 + z)) =
      (N : ℂ) * (N : ℂ) ^ z /
        ((∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) * ((N : ℂ) + 1 + z)) := by
    calc
      (N : ℂ) * (N : ℂ) ^ z * (N.factorial : ℂ) /
          ((N.factorial : ℂ) * (∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) * ((N : ℂ) + 1 + z))
          = ((N.factorial : ℂ) * ((N : ℂ) * (N : ℂ) ^ z)) /
              ((N.factorial : ℂ) * ((∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) * ((N : ℂ) + 1 + z))) := by
                ring
      _ = (N : ℂ) * (N : ℂ) ^ z /
            ((∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) * ((N : ℂ) + 1 + z)) :=
              mul_div_mul_left _ _ hfac
  rw [h1]
  rw [mul_comm (∏ n ∈ Finset.Icc 1 N, (1 + z / (n : ℂ))) ((N : ℂ) + 1 + z), ← div_div, mul_div_right_comm]

private lemma gammaSeq_triple_eq (x : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    Complex.GammaSeq (1 + x) N * Complex.GammaSeq (1 + ω * x) N * Complex.GammaSeq (1 + ω ^ 2 * x) N =
      (((N : ℂ) / ((N : ℂ) + 1 + x)) *
        ((N : ℂ) / ((N : ℂ) + 1 + ω * x)) *
        ((N : ℂ) / ((N : ℂ) + 1 + ω ^ 2 * x))) /
        ∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gammaSeq_one_add_eq x hN, gammaSeq_one_add_eq (ω * x) hN, gammaSeq_one_add_eq (ω ^ 2 * x) hN]
  have hcpow : (N : ℂ) ^ x * (N : ℂ) ^ (ω * x) * (N : ℂ) ^ (ω ^ 2 * x) = 1 := by
    rw [← Complex.cpow_add _ _ hN0, ← Complex.cpow_add _ _ hN0]
    have hexp : x + ω * x + ω ^ 2 * x = 0 := by linear_combination x * ω_sum
    rw [hexp, Complex.cpow_zero]
  have hprod :
      (∏ n ∈ Finset.Icc 1 N, (1 + x / (n : ℂ))) *
        (∏ n ∈ Finset.Icc 1 N, (1 + ω * x / (n : ℂ))) *
        (∏ n ∈ Finset.Icc 1 N, (1 + ω ^ 2 * x / (n : ℂ))) =
      ∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => prod_cube x (n : ℂ)
  rw [div_mul_div_comm, div_mul_div_comm, hprod]
  congr 1
  calc
    (N : ℂ) / ((N : ℂ) + 1 + x) * (N : ℂ) ^ x *
        ((N : ℂ) / ((N : ℂ) + 1 + ω * x) * (N : ℂ) ^ (ω * x)) *
        ((N : ℂ) / ((N : ℂ) + 1 + ω ^ 2 * x) * (N : ℂ) ^ (ω ^ 2 * x))
        = ((N : ℂ) / ((N : ℂ) + 1 + x) * ((N : ℂ) / ((N : ℂ) + 1 + ω * x)) *
            ((N : ℂ) / ((N : ℂ) + 1 + ω ^ 2 * x))) *
            ((N : ℂ) ^ x * (N : ℂ) ^ (ω * x) * (N : ℂ) ^ (ω ^ 2 * x)) := by ring
    _ = (N : ℂ) / ((N : ℂ) + 1 + x) * ((N : ℂ) / ((N : ℂ) + 1 + ω * x)) *
          ((N : ℂ) / ((N : ℂ) + 1 + ω ^ 2 * x)) := by rw [hcpow, mul_one]

private lemma tendsto_nat_div_add (z : ℂ) :
    Tendsto (fun N : ℕ => (N : ℂ) / ((N : ℂ) + 1 + z)) atTop (𝓝 1) := by
  have hinv_real : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => ((N : ℂ))⁻¹) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_real)
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero] using h
  have hden : Tendsto (fun N : ℕ => (1 : ℂ) + (1 + z) * ((N : ℂ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hquot : Tendsto (fun N : ℕ => (1 : ℂ) / (1 + (1 + z) * ((N : ℂ))⁻¹)) atTop (𝓝 1) := by
    simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : (1 : ℂ) + (1 + z) * ((N : ℂ))⁻¹ = ((N : ℂ) + 1 + z) / (N : ℂ) := by
    field_simp [hN0]
    ring
  rw [hrew, one_div_div]

private lemma gamma_eq_zero_of_one_add_div_eq_zero {z : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (h : 1 + z / (m : ℂ) = 0) : Complex.Gamma (1 + z) = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz : z = -(m : ℂ) := by
    have h1 : (m : ℂ) + z = 0 := by
      have := congrArg (fun t => (m : ℂ) * t) h
      simpa [mul_add, mul_div_cancel₀ _ hm0] using this
    linear_combination h1
  have h1z : 1 + z = -((m - 1 : ℕ) : ℂ) := by
    rw [hz]
    have hm1 : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hm).symm
    linear_combination -hm1
  rw [h1z]
  exact Complex.Gamma_neg_nat_eq_zero (m - 1)

private lemma main_proof (x : ℂ) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3)) atTop
      (𝓝 (Complex.Gamma (1 + x) * Complex.Gamma (1 + ω * x) * Complex.Gamma (1 + ω ^ 2 * x))⁻¹) := by
  by_cases hpole : ∃ m : ℕ, 1 ≤ m ∧ 1 + x ^ 3 / (m : ℂ) ^ 3 = 0
  · rcases hpole with ⟨m, hm, hzero⟩
    have hprod_zero :
        Complex.Gamma (1 + x) * Complex.Gamma (1 + ω * x) * Complex.Gamma (1 + ω ^ 2 * x) = 0 := by
      rw [← prod_cube x (m : ℂ)] at hzero
      rcases mul_eq_zero.mp hzero with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rw [gamma_eq_zero_of_one_add_div_eq_zero hm h1]; ring
        · rw [gamma_eq_zero_of_one_add_div_eq_zero hm h2]; ring
      · rw [gamma_eq_zero_of_one_add_div_eq_zero hm h3]; ring
    rw [hprod_zero, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    symm
    exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hm, hN⟩) hzero
  · push Not at hpole
    have hnot_neg_nat : ∀ z ∈ ({x, ω * x, ω ^ 2 * x} : Set ℂ), ∀ k : ℕ, 1 + z ≠ -(k : ℂ) := by
      intro z hz k hk
      have hdiv : 1 + z / ((k + 1 : ℕ) : ℂ) = 0 := by
        have hkne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hkne]
        push_cast
        linear_combination hk
      have hcube : 1 + x ^ 3 / ((k + 1 : ℕ) : ℂ) ^ 3 = 0 := by
        rw [← prod_cube x ((k + 1 : ℕ) : ℂ)]
        rcases hz with rfl | rfl | rfl
        · rw [hdiv]; ring
        · rw [hdiv]; ring
        · rw [hdiv]; ring
      exact hpole (k + 1) (by omega) hcube
    have hG1 : Complex.Gamma (1 + x) ≠ 0 :=
      Complex.Gamma_ne_zero (hnot_neg_nat x (by simp))
    have hG2 : Complex.Gamma (1 + ω * x) ≠ 0 :=
      Complex.Gamma_ne_zero (hnot_neg_nat (ω * x) (by simp))
    have hG3 : Complex.Gamma (1 + ω ^ 2 * x) ≠ 0 :=
      Complex.Gamma_ne_zero (hnot_neg_nat (ω ^ 2 * x) (by simp))
    set P : ℂ := Complex.Gamma (1 + x) * Complex.Gamma (1 + ω * x) * Complex.Gamma (1 + ω ^ 2 * x)
    have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero hG1 hG2) hG3
    have hG_tendsto :
        Tendsto (fun N : ℕ =>
          Complex.GammaSeq (1 + x) N * Complex.GammaSeq (1 + ω * x) N *
            Complex.GammaSeq (1 + ω ^ 2 * x) N) atTop (𝓝 P) :=
      ((Complex.GammaSeq_tendsto_Gamma (1 + x)).mul
        (Complex.GammaSeq_tendsto_Gamma (1 + ω * x))).mul
        (Complex.GammaSeq_tendsto_Gamma (1 + ω ^ 2 * x))
    have hR_tendsto :
        Tendsto (fun N : ℕ =>
          ((N : ℂ) / ((N : ℂ) + 1 + x)) *
            ((N : ℂ) / ((N : ℂ) + 1 + ω * x)) *
            ((N : ℂ) / ((N : ℂ) + 1 + ω ^ 2 * x))) atTop (𝓝 1) := by
      simpa only [mul_one] using
        ((tendsto_nat_div_add x).mul (tendsto_nat_div_add (ω * x))).mul
          (tendsto_nat_div_add (ω ^ 2 * x))
    have hquot :
        Tendsto (fun N : ℕ =>
          (((N : ℂ) / ((N : ℂ) + 1 + x)) *
            ((N : ℂ) / ((N : ℂ) + 1 + ω * x)) *
            ((N : ℂ) / ((N : ℂ) + 1 + ω ^ 2 * x))) /
          (Complex.GammaSeq (1 + x) N * Complex.GammaSeq (1 + ω * x) N *
            Complex.GammaSeq (1 + ω ^ 2 * x) N)) atTop (𝓝 P⁻¹) := by
      have h := hR_tendsto.div hG_tendsto hP
      rw [one_div] at h
      exact h
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hG_tendsto.eventually_ne hP] with N hN hGne
    have hFne : ∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun n hn => ?_
      exact hpole n (Finset.mem_Icc.mp hn).1
    have htrip := gammaSeq_triple_eq x hN
    have hR :
        (Complex.GammaSeq (1 + x) N * Complex.GammaSeq (1 + ω * x) N *
          Complex.GammaSeq (1 + ω ^ 2 * x) N) *
          (∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3)) =
        ((N : ℂ) / ((N : ℂ) + 1 + x)) *
          ((N : ℂ) / ((N : ℂ) + 1 + ω * x)) *
          ((N : ℂ) / ((N : ℂ) + 1 + ω ^ 2 * x)) := by
      rw [htrip, div_mul_cancel₀ _ hFne]
    rw [← hR, mul_div_cancel_left₀ _ hGne]

end MO410600Proof

theorem OMA.solution : type_of% @OMA.S_mo_410600.main :=
  MO410600Proof.main_proof
