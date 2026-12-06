import OMAStatements.S_arxiv_2402_02638

open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_02638.main := by
  intro m β ν hβ _ hν M J Z hZ
  have h_pow : ∀ n : ℕ, Z ^ n =
      (M : Matrix (Fin m) (Fin m) ℂ) * J ^ n * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, hZ]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc (J ^ n), ← pow_succ]
  have h_gamma_lb : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x → x ≤ 2 → c ≤ Real.Gamma x := by
    have h_cont : ContinuousOn Real.Gamma (Set.Icc 1 2) := by
      intro x hx
      refine (Real.differentiableAt_Gamma fun k => ?_).continuousAt.continuousWithinAt
      have hx1 : 1 ≤ x := hx.1
      linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num⟩ h_cont
    refine ⟨Real.Gamma x₀, Real.Gamma_pos_of_pos (by linarith [hx₀.1]), fun x hx1 hx2 => ?_⟩
    exact hmin ⟨hx1, hx2⟩
  obtain ⟨c, hc_pos, hc_lb⟩ := h_gamma_lb
  have h_gamma_nat : ∀ (k : ℕ) (r : ℝ), 1 ≤ r → r ≤ 2 →
      (Nat.factorial k : ℝ) * c ≤ Real.Gamma (r + k) := by
    intro k
    induction k with
    | zero =>
      intro r hr1 hr2
      simpa using hc_lb r hr1 hr2
    | succ k ih =>
      intro r hr1 hr2
      have h_pos : 0 < r + k := by positivity
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one h_pos.ne',
        Nat.factorial_succ, Nat.cast_mul]
      have h_le : ((k + 1 : ℕ) : ℝ) ≤ r + k := by
        push_cast
        linarith
      calc (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) * c
          = ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℝ) * c) := by ring
        _ ≤ (r + k) * Real.Gamma (r + k) :=
          mul_le_mul h_le (ih r hr1 hr2) (by positivity) (by positivity)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (1 / β)
  have hK_pos : 0 < K := by
    by_contra h
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK_gt
    have : 0 < 1 / β := one_div_pos.mpr hβ
    linarith
  have hKβ : 1 ≤ (K : ℝ) * β := by
    have := (div_lt_iff₀ hβ).mp hK_gt
    linarith
  let C : ℝ := max 1 ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖
  let R : ℝ := max 1 ‖J‖
  have hC1 : 1 ≤ C := le_max_left _ _
  have hR1 : 1 ≤ R := le_max_left _ _
  have hJ_pow : ∀ n : ℕ, ‖J ^ n‖ ≤ C * R ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact le_max_right _ _
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc ‖J ^ n * J‖ ≤ ‖J ^ n‖ * ‖J‖ := norm_mul_le _ _
        _ ≤ (C * R ^ n) * R := mul_le_mul ih (le_max_right _ _) (norm_nonneg _) (by positivity)
        _ = C * (R ^ n * R) := by ring
  have h_sum_div : Summable (fun n : ℕ => R ^ K * ((R ^ K) ^ (n / K) / (Nat.factorial (n / K) : ℝ))) := by
    let e : ℕ ≃ Fin K × ℕ :=
      { toFun := fun n => (⟨n % K, Nat.mod_lt n hK_pos⟩, n / K)
        invFun := fun p => K * p.2 + p.1.val
        left_inv := fun n => Nat.div_add_mod n K
        right_inv := fun ⟨r, q⟩ => by
          ext
          · simp [Nat.mod_eq_of_lt r.isLt]
          · simp [Nat.mul_add_div hK_pos, Nat.div_eq_of_lt r.isLt] }
    rw [← e.symm.summable_iff]
    have h_eq_fn : (fun n => R ^ K * ((R ^ K) ^ (n / K) / (Nat.factorial (n / K) : ℝ))) ∘ e.symm =
        fun p : Fin K × ℕ => R ^ K * ((R ^ K) ^ p.2 / (Nat.factorial p.2 : ℝ)) := by
      ext ⟨r, q⟩
      simp [e, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt r.isLt]
    rw [h_eq_fn]
    rw [summable_prod_of_nonneg (fun _ => by positivity)]
    refine ⟨fun r => (Real.summable_pow_div_factorial (R ^ K)).mul_left (R ^ K), ?_⟩
    simp only [tsum_mul_left]
    exact Summable.of_finite
  have h_summable : Summable (fun n : ℕ =>
      (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • J ^ n) := by
    rw [← summable_nat_add_iff K]
    refine Summable.of_norm_bounded (((h_sum_div.mul_left (R ^ K)).mul_left C).mul_left c⁻¹) ?_
    intro n
    have hx_ge : (1 : ℝ) + (n / K : ℕ) ≤ ((n + K : ℕ) : ℝ) * β + ν := by
      have h1 : ((n + K : ℕ) : ℝ) ≥ (K : ℝ) * ((n / K : ℕ) + 1) := by
        have h_nat : K * (n / K + 1) ≤ n + K := by
          have := Nat.div_mul_le_self n K
          linarith
        exact_mod_cast h_nat
      calc (1 : ℝ) + (n / K : ℕ)
          ≤ ((n / K : ℕ) + 1) * ((K : ℝ) * β) := by
            nlinarith [hKβ]
        _ = ((K : ℝ) * ((n / K : ℕ) + 1)) * β := by ring
        _ ≤ ((n + K : ℕ) : ℝ) * β := mul_le_mul_of_nonneg_right h1 hβ.le
        _ ≤ ((n + K : ℕ) : ℝ) * β + ν := by linarith
    set x : ℝ := ((n + K : ℕ) : ℝ) * β + ν
    have hx1 : 1 ≤ x := by linarith [show (0 : ℝ) ≤ (n / K : ℕ) from Nat.cast_nonneg _]
    have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
    set k : ℕ := ⌊x⌋₊ - 1
    have hk_ge : n / K ≤ k := by
      have : n / K + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    have hr1 : 1 ≤ x - (k : ℝ) := by
      have h_le : (k : ℝ) + 1 ≤ x := by
        have : (k + 1 : ℕ) ≤ ⌊x⌋₊ := by omega
        exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
      linarith
    have hr2 : x - (k : ℝ) ≤ 2 := by
      have h_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h_k : (⌊x⌋₊ : ℝ) = (k : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hfl).symm
      linarith
    have h_gam : (Nat.factorial (n / K) : ℝ) * c ≤ Real.Gamma x := by
      have h_fact : (Nat.factorial (n / K) : ℝ) ≤ (Nat.factorial k : ℝ) := by
        exact_mod_cast Nat.factorial_le hk_ge
      calc (Nat.factorial (n / K) : ℝ) * c ≤ (Nat.factorial k : ℝ) * c := mul_le_mul_of_nonneg_right h_fact hc_pos.le
        _ ≤ Real.Gamma ((x - (k : ℝ)) + k) := h_gamma_nat k (x - k) hr1 hr2
        _ = Real.Gamma x := by ring_nf
    have h_gam_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
    rw [norm_smul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg h_gam_pos.le]
    have h_inv : (Real.Gamma x)⁻¹ ≤ c⁻¹ * ((Nat.factorial (n / K) : ℝ)⁻¹) := by
      rw [← mul_inv, inv_le_inv₀ h_gam_pos (by positivity)]
      linarith
    have h_pow_le : ‖J ^ (n + K)‖ ≤ C * R ^ (n + K) := hJ_pow (n + K)
    have h_pow_R : R ^ (n + K) ≤ R ^ K * (R ^ K * (R ^ K) ^ (n / K)) := by
      have h_exp : n + K ≤ K + K + K * (n / K) := by
        have h_lt := Nat.lt_mul_div_succ n hK_pos
        rw [Nat.mul_add, Nat.mul_one] at h_lt
        omega
      calc R ^ (n + K) ≤ R ^ (K + K + K * (n / K)) := pow_le_pow_right₀ hR1 h_exp
        _ = R ^ K * (R ^ K * (R ^ K) ^ (n / K)) := by
          simp only [pow_add, pow_mul]
          ring
    calc (Real.Gamma x)⁻¹ * ‖J ^ (n + K)‖
        ≤ (c⁻¹ * (Nat.factorial (n / K) : ℝ)⁻¹) * (C * (R ^ K * (R ^ K * (R ^ K) ^ (n / K)))) :=
          mul_le_mul h_inv (le_trans h_pow_le (mul_le_mul_of_nonneg_left h_pow_R (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = c⁻¹ * (C * (R ^ K * (R ^ K * ((R ^ K) ^ (n / K) / (Nat.factorial (n / K) : ℝ))))) := by
          rw [div_eq_mul_inv]
          ring
  let L : Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toLinearMap :=
        { toFun := fun X => (M : Matrix (Fin m) (Fin m) ℂ) * X * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)
          map_add' := fun X Y => by noncomm_ring
          map_smul' := fun r X => by simp }
      cont := by fun_prop }
  change OMA.S_arxiv_2402_02638.mittagLeffler β ν Z = L (OMA.S_arxiv_2402_02638.mittagLeffler β ν J)
  rw [OMA.S_arxiv_2402_02638.mittagLeffler, OMA.S_arxiv_2402_02638.mittagLeffler,
    L.map_tsum h_summable]
  refine tsum_congr fun n => ?_
  dsimp [L]
  rw [h_pow n, mul_smul_comm, smul_mul_assoc]
