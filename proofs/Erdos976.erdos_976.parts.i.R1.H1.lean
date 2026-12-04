import OMAReductions.R_Erdos976_erdos_976_parts_i_R1

-- Credit: @Oceanswave
/-! Rootlessness of irreducible degree-`≥ 2` polynomials over `ℤ` and `maxPrimeFac`
rational-exponent bound for `Erdos976.erdos_976.parts.i.R1.H1`. -/

open Filter Asymptotics Polynomial

private lemma eval_ne_zero_of_irreducible_deg_ge_two {f : ℤ[X]} (hf : Irreducible f)
    (hd : 2 ≤ f.natDegree) (a : ℤ) : f.eval a ≠ 0 := by
  intro hroot
  have hdvd : Polynomial.X - Polynomial.C a ∣ f := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with hu | hq_unit
  · have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  · have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hne1 : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
    have hne2 : q ≠ 0 := hq_unit.ne_zero
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hne1 hne2, Polynomial.natDegree_X_sub_C, hqdeg] at hdeg
    omega

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_i_R1.H1 := by
  intro h2 f hf hd
  obtain ⟨k, C, N₀, hk1, hC1, hN₀⟩ := h2 f hf hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), eventually_atTop.mpr ⟨max N₀ 1, fun n hn => ?_⟩⟩
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨m, hm1, hmn, p, hp, hpdvd, hineq⟩ := hN₀ n hnN₀
  have hprod_ne : (∏ j ∈ Finset.Icc 1 n, f.eval (j : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => eval_ne_zero_of_irreducible_deg_ge_two hf hd (j : ℤ)
  have hp_dvd_prod : (p : ℤ) ∣ ∏ j ∈ Finset.Icc 1 n, f.eval (j : ℤ) :=
    dvd_trans hpdvd (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, hmn⟩))
  have hp_dvd_nat : p ∣ (∏ j ∈ Finset.Icc 1 n, f.eval (j : ℤ)).natAbs :=
    Int.natCast_dvd.mp hp_dvd_prod
  have hp_le_F : p ≤ Erdos976.F f n :=
    Nat.le_maxPrimeFac (Int.natAbs_ne_zero.mpr hprod_ne) hp hp_dvd_nat
  have hnat_F : n ^ (k + 1) ≤ (C * Erdos976.F f n) ^ k :=
    hineq.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left C hp_le_F) k)
  have hreal_F : ((n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ ((C : ℝ) * (Erdos976.F f n : ℝ)) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) k, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast hnat_F
  have hle : (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (C : ℝ) * (Erdos976.F f n : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity : (0 : ℝ) ≤ (C : ℝ) * (Erdos976.F f n : ℝ))
      (by omega : k ≠ 0)
    linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle
