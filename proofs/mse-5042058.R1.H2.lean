import OMAReductions.R_mse_5042058_R1

-- Step mse-5042058.R1.H2: hypothesis H2 of reduction mse-5042058.R1

open Filter Real

lemma oma5042_ncard (x : ℕ) :
    ({p : ℕ | p ≤ x ∧ p.Prime}.ncard : ℕ) = Nat.primeCounting x := by
  have : {p : ℕ | p ≤ x ∧ p.Prime} = ((Nat.primesLE x : Finset ℕ) : Set ℕ) := by
    ext p; simp [Nat.mem_primesLE]
  rw [this, Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]

lemma oma5042_cheb (n : ℕ) :
    (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) ≤ (Nat.primeCounting n : ℝ) * Real.log n :=
  (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)

lemma oma5042_one (x : ℕ) (hx : 2 ≤ x) : (1 : ℝ) ≤ (Nat.primeCounting x : ℝ) := by
  have h2 : Nat.primeCounting 2 ≤ Nat.primeCounting x := Nat.monotone_primeCounting hx
  have h1 : 0 < Nat.primeCounting 2 := by
    rw [Nat.pos_iff_ne_zero, Ne, Nat.primeCounting_eq_zero_iff]; omega
  exact_mod_cast (h1.trans_le h2)

theorem OMA.solution : OMA.R_mse_5042058_R1.H2 := by
  intro ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : ∀ᶠ y : ℝ in atTop, Real.log y ≤ (Real.log 2 / 4) * y ^ ε := by
    have h := (isLittleO_log_rpow_atTop hε).bound (by positivity : 0 < Real.log 2 / 4)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with y hy hy1
    rw [Real.norm_of_nonneg (Real.log_nonneg hy1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hy
    exact hy
  have e2 : ∀ᶠ y : ℝ in atTop, Real.log (y + 1) ≤ (Real.log 2 / 4) * (y + 1) := by
    have h := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < Real.log 2 / 4)
    have h' := (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually h
    filter_upwards [h', eventually_ge_atTop (1 : ℝ)] with y hy hy1
    simp only [id] at hy
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (by linarith)] at hy
    exact hy
  have e3 := tendsto_natCast_atTop_atTop.eventually ((e1.and e2).and (eventually_ge_atTop 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp e3
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx => ?_⟩
  rw [oma5042_ncard]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hpow_le : (x : ℝ) ^ (1 - ε) ≤ x := by
    calc (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one _
  have hpow_nn : 0 ≤ (x : ℝ) ^ (1 - ε) := Real.rpow_nonneg (by linarith) _
  have hπ1 := oma5042_one x hx
  have hc_le : 1 / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  by_cases hxN : N ≤ x
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hN x hxN
    have hlogpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hch := oma5042_cheb x
    have hmul : (x : ℝ) ^ (1 - ε) * (x : ℝ) ^ ε = x := by
      rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
    have hA : (x : ℝ) ^ (1 - ε) * Real.log x ≤ (Real.log 2 / 4) * x := by
      calc (x : ℝ) ^ (1 - ε) * Real.log x
          ≤ (x : ℝ) ^ (1 - ε) * ((Real.log 2 / 4) * (x : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left h1 hpow_nn
        _ = (Real.log 2 / 4) * ((x : ℝ) ^ (1 - ε) * (x : ℝ) ^ ε) := by ring
        _ = (Real.log 2 / 4) * x := by rw [hmul]
    have hB : (x : ℝ) ^ (1 - ε) * Real.log x ≤ (Nat.primeCounting x : ℝ) * Real.log x := by
      nlinarith
    have hC : (x : ℝ) ^ (1 - ε) ≤ (Nat.primeCounting x : ℝ) :=
      le_of_mul_le_mul_right hB hlogpos
    calc 1 / ((N : ℝ) + 1) * (x : ℝ) ^ (1 - ε) ≤ 1 * (x : ℝ) ^ (1 - ε) :=
          mul_le_mul_of_nonneg_right hc_le hpow_nn
      _ ≤ _ := by rw [one_mul]; exact hC
  · replace hxN := not_le.mp hxN
    have hxN' : (x : ℝ) ≤ N := by exact_mod_cast hxN.le
    calc 1 / ((N : ℝ) + 1) * (x : ℝ) ^ (1 - ε) ≤ 1 / ((N : ℝ) + 1) * ((N : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = 1 := by field_simp
      _ ≤ _ := hπ1
