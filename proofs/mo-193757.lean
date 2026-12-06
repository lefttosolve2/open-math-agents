import OMAStatements.S_mo_193757

open scoped Multiplicative

open PowerSeries in
theorem OMA.root_exists {k : Type*} [Field k] (u : PowerSeries k) (hu : constantCoeff u = 1)
    (n : ℕ) (hn : (n : k) ≠ 0) : ∃ w : PowerSeries k, w ^ n = u := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hunit : IsUnit (n : PowerSeries k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa using hn
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (I := Ideal.span {(X : PowerSeries k)})
    (Polynomial.X ^ n - Polynomial.C u) (Polynomial.monic_X_pow_sub_C u hn0) 1
    (by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
        Polynomial.eval_C]
      exact Ideal.mem_span_singleton.2 (X_dvd_iff.2 (by simp [hu])))
    (by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, mul_one]

      exact hunit.map (Ideal.Quotient.mk _))
  refine ⟨a, ?_⟩
  have := ha.eq_zero
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at this
  exact sub_eq_zero.1 this

theorem OMA.val_eq_one {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (y : LaurentSeries k) (hy : y ≠ 0)
    (h : ∀ n : ℕ, (n : k) ≠ 0 → ∃ z : LaurentSeries k, z ^ n = y) :
    Valued.v y = (1 : WithZero (Multiplicative ℤ)) := by
  set a := WithZero.log (Valued.v y) with ha
  have hvy : Valued.v y ≠ 0 := by simpa using hy
  set n := p * a.natAbs + 1 with hn
  have hnk : (n : k) ≠ 0 := by simp [hn, CharP.cast_eq_zero]
  obtain ⟨z, hz⟩ := h n hnk
  have hz0 : z ≠ 0 := by rintro rfl; apply hy; rw [← hz]; simp [hn]
  have hvz : Valued.v z ≠ 0 := by simpa using hz0
  have h1 : (n : ℤ) * WithZero.log (Valued.v z) = a := by
    rw [ha, ← hz, map_pow, WithZero.log_pow, nsmul_eq_mul]
  have hp := (Fact.out : p.Prime).one_lt
  have ha0 : a = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, h1.symm⟩
    simp only [Int.natAbs_natCast, hn]
    nlinarith
  rw [← WithZero.exp_log hvy, ← ha, ha0]
  rfl

theorem OMA.integral_coe {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (σ : LaurentSeries k ≃ₐ[k] LaurentSeries k) (F : PowerSeries k) :
    Valued.v (σ (F : LaurentSeries k)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
  set c := PowerSeries.constantCoeff F
  set u := F - PowerSeries.C c + 1 with hu
  have hu1 : PowerSeries.constantCoeff u = 1 := by simp [hu, c]
  have hF : F = u + PowerSeries.C (c - 1) := by simp [hu, map_sub]
  have hC : ∀ d : k, ((PowerSeries.C d : PowerSeries k) : LaurentSeries k) =
      algebraMap k (LaurentSeries k) d := by
    intro d; rw [PowerSeries.coe_C, LaurentSeries.algebraMap_apply]
  have hu0 : (u : LaurentSeries k) ≠ 0 := by
    intro h0
    have : u = 0 := (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
    rw [this] at hu1; simp at hu1
  have hvu : Valued.v (σ (u : LaurentSeries k)) = 1 := by
    apply OMA.val_eq_one (p := p)
    · simpa using hu0
    · intro n hn
      obtain ⟨w, hw⟩ := OMA.root_exists u hu1 n hn
      exact ⟨σ (w : LaurentSeries k), by rw [← map_pow, ← hw]; simp⟩
  rw [hF, map_add, map_add, hC, AlgEquiv.commutes]
  refine le_trans (Valuation.map_add _ _ _) (max_le hvu.le ?_)
  rw [← hC]
  exact (LaurentSeries.val_le_one_iff_eq_coe _ _).2 ⟨_, rfl⟩

theorem OMA.integral {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (σ : LaurentSeries k ≃ₐ[k] LaurentSeries k) (x : LaurentSeries k)
    (hx : Valued.v x ≤ (1 : WithZero (Multiplicative ℤ))) : Valued.v (σ x) ≤ (1 : WithZero (Multiplicative ℤ)) := by
  obtain ⟨F, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe _ x).1 hx
  exact OMA.integral_coe (p := p) σ F

theorem OMA.lt_one_le {a : WithZero (Multiplicative ℤ)} (ha : a < 1) :
    a ≤ WithZero.exp (-1) := by
  by_cases h0 : a = 0
  · rw [h0]; exact zero_le
  · rw [← WithZero.exp_log h0] at ha ⊢
    rw [WithZero.exp_le_exp]
    have : WithZero.log a < 0 := by
      rw [← WithZero.exp_lt_exp]; simpa using ha
    omega

theorem OMA.solution : type_of% @OMA.S_mo_193757.main := by
  intro p _ k _ _ _ σ
  set X' : LaurentSeries k := ((PowerSeries.X : PowerSeries k) : LaurentSeries k) with hX'
  have hX : Valued.v X' = WithZero.exp (-1) := by
    have := LaurentSeries.valuation_X_pow (K := k) 1
    rw [pow_one] at this
    rw [hX', this]; rfl
  have hX0 : X' ≠ 0 := by
    intro h; rw [h, map_zero] at hX; exact WithZero.exp_ne_zero hX.symm
  have hσle : Valued.v (σ X') ≤ 1 := OMA.integral_coe (p := p) σ _
  have hσlt : Valued.v (σ X') < 1 := by
    refine lt_of_le_of_ne hσle (fun heq => ?_)
    have h1 : Valued.v (σ X'⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀, heq, inv_one]
    have h2 := OMA.integral (p := p) σ.symm _ h1
    rw [AlgEquiv.symm_apply_apply, map_inv₀, hX] at h2
    have : WithZero.exp (1 : ℤ) ≤ WithZero.exp 0 := by
      simpa [← WithZero.exp_neg] using h2
    rw [WithZero.exp_le_exp] at this
    omega
  have hσX := OMA.lt_one_le hσlt
  apply continuous_of_continuousAt_zero σ
  rw [ContinuousAt, map_zero]
  refine ((Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)).2 ?_
  intro γ _
  obtain ⟨n, hn⟩ := Valued.exists_pow_lt_of_le_exp_neg_one hσX
    (Units.mk0 _ (ne_of_gt (MonoidWithZeroHom.ValueGroup₀.embedding_unit_pos γ)))
  have hXv : Valued.v (X' ^ n) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ (by rw [hX]; exact WithZero.exp_ne_zero)
  have hXn : Valued.v.restrict (X' ^ n) ≠ 0 := by
    rw [Ne, Valuation.restrict_eq_zero_iff]; exact hXv
  refine ⟨Units.mk0 _ hXn, trivial, fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx ⊢
  rw [Valuation.restrict_lt_iff_lt_embedding]
  have hdiv : Valued.v (x / X' ^ n) ≤ 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 hXv)).2 hx |>.le
  have h3 := OMA.integral (p := p) σ _ hdiv
  have hx' : x = x / X' ^ n * X' ^ n := by field_simp
  rw [hx', map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * Valued.v (σ X') ^ n := mul_le_mul_left h3 _
    _ = Valued.v (σ X') ^ n := one_mul _
    _ < _ := hn
