import OMAStatements.S_mo_506494

namespace OMA.P_mo_506494

open scoped Topology

private abbrev GZ := Multiplicative ℤ

private def discTop : TopologicalSpace GZ := ⊥

private lemma disc_discrete : @DiscreteTopology GZ discTop := ⟨rfl⟩

private lemma disc_t2 : @T2Space GZ discTop := by
  letI : TopologicalSpace GZ := discTop
  haveI : DiscreteTopology GZ := disc_discrete
  infer_instance

private lemma disc_lc : @LocallyCompactSpace GZ discTop := by
  letI : TopologicalSpace GZ := discTop
  haveI : DiscreteTopology GZ := disc_discrete
  infer_instance

private lemma disc_tg : @IsTopologicalGroup GZ discTop _ := by
  letI : TopologicalSpace GZ := discTop
  haveI : DiscreteTopology GZ := disc_discrete
  infer_instance

private noncomputable def chi0 : @ContinuousMonoidHom GZ Circle _ _ discTop _ := by
  letI : TopologicalSpace GZ := discTop
  haveI : DiscreteTopology GZ := disc_discrete
  refine
    { toFun := fun x => Circle.exp ((Multiplicative.toAdd x : ℤ) : ℝ)
      map_one' := by simp
      map_mul' := fun x y => by
        simp [toAdd_mul, Int.cast_add, Circle.exp_add]
      continuous_toFun := continuous_of_discreteTopology }

private lemma chi0_coe (n : ℤ) :
    ((chi0 (Multiplicative.ofAdd n) : Circle) : ℂ) = Complex.exp ((n : ℝ) * Complex.I) := by
  change ((Circle.exp ((Multiplicative.toAdd (Multiplicative.ofAdd n) : ℤ) : ℝ) : Circle) : ℂ) = _
  simp [Circle.coe_exp]

private lemma chi0_ne_neg_one (x : GZ) : ((chi0 x : Circle) : ℂ) ≠ -1 := by
  intro h
  set n : ℤ := Multiplicative.toAdd x
  have hx : Complex.exp ((n : ℝ) * Complex.I) = Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    have hx' : x = Multiplicative.ofAdd n := rfl
    rw [hx', chi0_coe] at h
    exact h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hx
  have him := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.add_im, Complex.mul_re] at him
  have hpi : Real.pi = (n : ℝ) / (2 * (k : ℝ) + 1) := by
    have h2k : 2 * (k : ℝ) + 1 ≠ 0 := by
      have : ((2 * k + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (2 * k + 1 : ℤ) ≠ 0)
      push_cast at this; exact this
    rw [eq_div_iff h2k]
    nlinarith
  exact irrational_pi ⟨(n : ℚ) / (2 * k + 1 : ℚ), by push_cast; exact hpi.symm⟩

private lemma chi0_re_add_one_ne_zero (x : GZ) : (((chi0 x : Circle) : ℂ).re + 1) ≠ 0 := by
  intro h
  have hre : ((chi0 x : Circle) : ℂ).re = -1 := by linarith
  have hns : Complex.normSq ((chi0 x : Circle) : ℂ) = 1 := by
    have h1 : ‖((chi0 x : Circle) : ℂ)‖ = 1 := Circle.norm_coe (chi0 x)
    rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  rw [Complex.normSq_apply, hre] at hns
  have him : ((chi0 x : Circle) : ℂ).im = 0 := by nlinarith
  apply chi0_ne_neg_one x
  apply Complex.ext
  · simpa using hre
  · simpa using him

private lemma chi0_ne_one_of_pos {k : ℤ} (hk : 0 < k) :
    ((chi0 (Multiplicative.ofAdd k) : Circle) : ℂ) ≠ 1 := by
  intro h
  rw [chi0_coe] at h
  have hx : Complex.exp ((k : ℝ) * Complex.I) = Complex.exp (0 : ℂ) := by simpa using h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hx
  have him := congrArg Complex.im hm
  simp [Complex.mul_im, Complex.add_im, Complex.mul_re] at him
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at him
    have : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
    linarith
  have hpi : Real.pi = (k : ℝ) / (2 * (m : ℝ)) := by
    have h2m : 2 * (m : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm0)
    rw [eq_div_iff h2m]
    nlinarith
  exact irrational_pi ⟨(k : ℚ) / (2 * m : ℚ), by push_cast; exact hpi.symm⟩

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ =
      2 * |Real.sin ((a - b) / 2)| := by
    have heq : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1 =
        (Complex.cos ((a - b : ℝ) : ℂ) - 1) + Complex.sin ((a - b : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I]; ring
    have hns : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
        (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, heq, Complex.normSq_apply]
      have hre : ((Complex.cos ((a - b : ℝ) : ℂ) - 1) + Complex.sin ((a - b : ℝ) : ℂ) * Complex.I).re =
          Real.cos (a - b) - 1 := by
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : ((Complex.cos ((a - b : ℝ) : ℂ) - 1) + Complex.sin ((a - b : ℝ) : ℂ) * Complex.I).im =
          Real.sin (a - b) := by
        simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero, zero_add,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [hre, him, mul_pow, sq_abs]
      have hhalf : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
        have := Real.cos_two_mul' ((a - b) / 2)
        have hsq := Real.sin_sq_add_cos_sq ((a - b) / 2)
        have h2 : 2 * ((a - b) / 2) = a - b := by ring
        rw [h2] at this
        linarith
      have hs2 : Real.sin (a - b) = 2 * Real.sin ((a - b) / 2) * Real.cos ((a - b) / 2) := by
        have := Real.sin_two_mul ((a - b) / 2)
        have h2 : 2 * ((a - b) / 2) = a - b := by ring
        rw [h2] at this
        exact this
      have hsq := Real.sin_sq_add_cos_sq ((a - b) / 2)
      rw [hhalf, hs2]
      nlinarith
    have hnn1 : 0 ≤ ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin ((a - b) / 2)| := by positivity
    nlinarith
  rw [h2]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma chi0_dense (θ η : ℝ) (hη : 0 < η) :
    ∃ n : ℤ, ‖((chi0 (Multiplicative.ofAdd n) : Circle) : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ < η := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / η)
  have hMpos : 0 < M := by
    by_contra h0
    have : M = 0 := by omega
    subst this
    have : 0 < 2 * Real.pi / η := div_pos h2pi hη
    linarith
  have hM_lt : 2 * Real.pi / (M : ℝ) < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMpos)]
    have := (div_lt_iff₀ hη).mp hM
    linarith
  let rem : ℕ → ℝ := fun k => (k : ℝ) - 2 * Real.pi * (⌊(k : ℝ) / (2 * Real.pi)⌋ : ℝ)
  have hrem_nn : ∀ k, 0 ≤ rem k := by
    intro k
    dsimp [rem]
    have hfl := Int.floor_le ((k : ℝ) / (2 * Real.pi))
    have := (le_div_iff₀ h2pi).mp hfl
    linarith
  have hrem_lt : ∀ k, rem k < 2 * Real.pi := by
    intro k
    dsimp [rem]
    have hfl := Int.lt_floor_add_one ((k : ℝ) / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi).mp hfl
    linarith
  let bin : ℕ → ℕ := fun k => ⌊(M : ℝ) * rem k / (2 * Real.pi)⌋₊
  have hbin_lt : ∀ k, bin k < M := by
    intro k
    dsimp [bin]
    rw [Nat.floor_lt (by have := hrem_nn k; positivity)]
    rw [div_lt_iff₀ h2pi]
    have := hrem_lt k
    have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    nlinarith
  have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
  obtain ⟨a, ha, b, hb, hab, hbineq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => Finset.mem_range.mpr (hbin_lt k))
  let d : ℝ := rem b - rem a
  have hd_lt : |d| < η := by
    have h1 : (bin a : ℝ) ≤ (M : ℝ) * rem a / (2 * Real.pi) :=
      Nat.floor_le (by have := hrem_nn a; positivity)
    have h2 : (M : ℝ) * rem a / (2 * Real.pi) < (bin a : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h3 : (bin b : ℝ) ≤ (M : ℝ) * rem b / (2 * Real.pi) :=
      Nat.floor_le (by have := hrem_nn b; positivity)
    have h4 : (M : ℝ) * rem b / (2 * Real.pi) < (bin b : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hbineq] at h1 h2
    have hdiff : |(M : ℝ) * rem b / (2 * Real.pi) - (M : ℝ) * rem a / (2 * Real.pi)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hfac : (M : ℝ) * rem b / (2 * Real.pi) - (M : ℝ) * rem a / (2 * Real.pi) =
        (M : ℝ) / (2 * Real.pi) * d := by dsimp [d]; ring
    rw [hfac, abs_mul, abs_of_pos (by have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos; positivity)] at hdiff
    have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    have hd1 : |d| < 2 * Real.pi / (M : ℝ) := by
      rw [lt_div_iff₀ hMR]
      have hmul : (M : ℝ) * |d| / (2 * Real.pi) < 1 := by
        simpa [div_mul_eq_mul_div] using hdiff
      have := (div_lt_iff₀ h2pi).mp hmul
      linarith
    exact hd1.trans hM_lt
  set da : ℤ := (b : ℤ) - (a : ℤ)
  set dm : ℤ := ⌊(b : ℝ) / (2 * Real.pi)⌋ - ⌊(a : ℝ) / (2 * Real.pi)⌋
  have hd_eq : d = (da : ℝ) - 2 * Real.pi * (dm : ℝ) := by
    dsimp [d, rem, da, dm]; push_cast; ring
  have hd_ne : d ≠ 0 := by
    intro h0
    have hda0 : da ≠ 0 := by omega
    have hdm0 : dm ≠ 0 := by
      intro hdm
      rw [hdm] at hd_eq
      simp only [Int.cast_zero, mul_zero, sub_zero] at hd_eq
      have hdaR : (da : ℝ) = 0 := by linarith [hd_eq, h0]
      exact (Int.cast_ne_zero (α := ℝ)).mpr hda0 hdaR
    have hpi : Real.pi = (da : ℝ) / (2 * (dm : ℝ)) := by
      have h2m : 2 * (dm : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hdm0)
      rw [eq_div_iff h2m]
      nlinarith
    exact irrational_pi ⟨(da : ℚ) / (2 * dm : ℚ), by push_cast; exact hpi.symm⟩
  let q : ℤ := ⌊θ / d⌋
  refine ⟨q * da, ?_⟩
  rw [chi0_coe]
  have hexp_eq : Complex.exp (((q * da : ℤ) : ℝ) * Complex.I) =
      Complex.exp ((((q : ℝ) * d : ℝ) : ℂ) * Complex.I) := by
    have hdiff : (((q * da : ℤ) : ℝ) : ℂ) * Complex.I =
        (((q : ℝ) * d : ℝ) : ℂ) * Complex.I + ((q * dm : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hd_eq]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  have hqd : |(q : ℝ) * d - θ| ≤ |d| := by
    have hfl1 : (q : ℝ) ≤ θ / d := Int.floor_le (θ / d)
    have hfl2 : θ / d < (q : ℝ) + 1 := Int.lt_floor_add_one (θ / d)
    rcases lt_or_gt_of_ne hd_ne with hneg | hpos
    · rw [abs_of_neg hneg, abs_le]
      have h1 : θ ≤ (q : ℝ) * d := (le_div_iff_of_neg hneg).mp hfl1
      have h2 : ((q : ℝ) + 1) * d < θ := (div_lt_iff_of_neg hneg).mp hfl2
      constructor <;> linarith
    · rw [abs_of_pos hpos, abs_le]
      have h1 : (q : ℝ) * d ≤ θ := (le_div_iff₀ hpos).mp hfl1
      have h2 : θ < ((q : ℝ) + 1) * d := (div_lt_iff₀ hpos).mp hfl2
      constructor <;> linarith
  exact (norm_exp_I_sub_le ((q : ℝ) * d) θ).trans_lt (hqd.trans_lt hd_lt)

private noncomputable def phi (z : Circle) : ℂ :=
  ((Real.sin (1 / (((z : Circle) : ℂ).re + 1))) : ℂ)

private noncomputable def fCounter (x : GZ) : ℂ := phi (chi0 x)

private lemma fCounter_bdd : ∃ M : ℝ, ∀ x : GZ, ‖fCounter x‖ ≤ M := by
  refine ⟨1, fun x => ?_⟩
  simp only [fCounter, phi, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma fCounter_bohr_cont :
    @Continuous GZ ℂ
      (⨅ χ : @ContinuousMonoidHom GZ Circle _ _ discTop _,
        TopologicalSpace.induced (fun x : GZ => χ x) inferInstance)
      inferInstance fCounter := by
  letI : TopologicalSpace GZ :=
    ⨅ χ : @ContinuousMonoidHom GZ Circle _ _ discTop _,
      TopologicalSpace.induced (fun x : GZ => χ x) inferInstance
  have hchi0_cont : Continuous (fun x : GZ => chi0 x) :=
    continuous_iInf_dom (i := chi0) continuous_induced_dom
  rw [continuous_iff_continuousAt]
  intro x
  have hphi_at : ContinuousAt phi (chi0 x) := by
    unfold phi
    have hre : ContinuousAt (fun z : Circle => ((z : ℂ).re + 1)) (chi0 x) :=
      ((Complex.continuous_re.comp continuous_subtype_val).add continuous_const).continuousAt
    have hdiv : ContinuousAt (fun z : Circle => 1 / ((z : ℂ).re + 1)) (chi0 x) :=
      continuousAt_const.div hre (chi0_re_add_one_ne_zero x)
    exact Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sin.continuousAt.comp hdiv)
  exact hphi_at.comp hchi0_cont.continuousAt

private lemma exists_almost_period
    (s : Finset (@ContinuousMonoidHom GZ Circle _ _ discTop _))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℤ, 0 < k ∧ ∀ ψ ∈ s, ‖((ψ (Multiplicative.ofAdd k) : Circle) : ℂ) - 1‖ < δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / δ)
  have hKpos : 0 < K := by
    by_contra h0
    have : K = 0 := by omega
    subst this
    have : 0 < 4 / δ := by positivity
    linarith
  have hK_lt : 4 / (K : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hKpos)]
    have := (div_lt_iff₀ hδ).mp hK
    linarith
  let box : ℕ → ({ψ // ψ ∈ s} → Fin (K + 1) × Fin (K + 1)) := fun m ψ =>
    let z : ℂ := ((ψ.1 (Multiplicative.ofAdd (m : ℤ)) : Circle) : ℂ)
    let a := min K ⌊(z.re + 1) * (K : ℝ) / 2⌋₊
    let b := min K ⌊(z.im + 1) * (K : ℝ) / 2⌋₊
    (⟨a, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩, ⟨b, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩)
  obtain ⟨m₁, m₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite box
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this m₂ m₁ hne.symm heq.symm (by omega)
  refine ⟨(m₂ : ℤ) - (m₁ : ℤ), by omega, ?_⟩
  intro ψ hψ
  have hpair := congrFun heq ⟨ψ, hψ⟩
  set z₁ : ℂ := ((ψ (Multiplicative.ofAdd (m₁ : ℤ)) : Circle) : ℂ)
  set z₂ : ℂ := ((ψ (Multiplicative.ofAdd (m₂ : ℤ)) : Circle) : ℂ)
  have hmul : ((ψ (Multiplicative.ofAdd ((m₂ : ℤ) - (m₁ : ℤ))) : Circle) : ℂ) * z₁ = z₂ := by
    have h1 : Multiplicative.ofAdd ((m₂ : ℤ) - (m₁ : ℤ)) * Multiplicative.ofAdd (m₁ : ℤ) =
        Multiplicative.ofAdd (m₂ : ℤ) := by
      rw [← ofAdd_add]; congr 1; omega
    have h2 := congrArg (fun x => ((ψ x : Circle) : ℂ)) h1
    simpa [map_mul, z₁, z₂] using h2
  have hnorm_eq : ‖((ψ (Multiplicative.ofAdd ((m₂ : ℤ) - (m₁ : ℤ))) : Circle) : ℂ) - 1‖ =
      ‖z₂ - z₁‖ := by
    have h1 : ‖(((ψ (Multiplicative.ofAdd ((m₂ : ℤ) - (m₁ : ℤ))) : Circle) : ℂ) - 1) * z₁‖ =
        ‖z₂ - z₁‖ := by
      rw [sub_mul, one_mul, hmul]
    rw [norm_mul, Circle.norm_coe, mul_one] at h1
    exact h1
  rw [hnorm_eq]
  have hcoord : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      min K ⌊(x + 1) * (K : ℝ) / 2⌋₊ = min K ⌊(y + 1) * (K : ℝ) / 2⌋₊ →
      |x - y| ≤ 2 / (K : ℝ) := by
    intro x y hx1 hx2 hy1 hy2 hmin
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    set u := (x + 1) * (K : ℝ) / 2
    set v := (y + 1) * (K : ℝ) / 2
    have hu0 : 0 ≤ u := by
      have : 0 ≤ x + 1 := by linarith
      dsimp [u]; positivity
    have huK : u ≤ K := by dsimp [u]; nlinarith
    have hv0 : 0 ≤ v := by
      have : 0 ≤ y + 1 := by linarith
      dsimp [v]; positivity
    have hvK : v ≤ K := by dsimp [v]; nlinarith
    have huv : |u - v| ≤ 1 := by
      by_cases h1 : ⌊u⌋₊ < K
      · have h2 : ⌊v⌋₊ < K := by omega
        rw [Nat.min_eq_right (le_of_lt h1), Nat.min_eq_right (le_of_lt h2)] at hmin
        have ha := Nat.floor_le hu0
        have hb := Nat.lt_floor_add_one u
        have hc := Nat.floor_le hv0
        have hd := Nat.lt_floor_add_one v
        rw [hmin] at ha hb
        rw [abs_le]; constructor <;> linarith
      · have hu_eq : u = K := by
          have : (K : ℝ) ≤ (⌊u⌋₊ : ℝ) := Nat.cast_le.mpr (by omega)
          linarith [Nat.floor_le hu0]
        have hv_ge : K ≤ ⌊v⌋₊ := by omega
        have hv_eq : v = K := by
          have : (K : ℝ) ≤ (⌊v⌋₊ : ℝ) := Nat.cast_le.mpr hv_ge
          linarith [Nat.floor_le hv0]
        rw [hu_eq, hv_eq, sub_self, abs_zero]; norm_num
    have hrel : |x - y| = 2 / (K : ℝ) * |u - v| := by
      have : u - v = (K : ℝ) / 2 * (x - y) := by dsimp [u, v]; ring
      rw [this, abs_mul, abs_of_pos (div_pos hKR (by norm_num : (0 : ℝ) < 2))]
      field_simp [hKR.ne']
    rw [hrel]
    calc 2 / (K : ℝ) * |u - v| ≤ 2 / (K : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left huv (by positivity)
      _ = 2 / (K : ℝ) := mul_one _
  have hz1_re : |z₁.re| ≤ 1 := (Complex.abs_re_le_norm z₁).trans (by rw [Circle.norm_coe])
  have hz2_re : |z₂.re| ≤ 1 := (Complex.abs_re_le_norm z₂).trans (by rw [Circle.norm_coe])
  have hz1_im : |z₁.im| ≤ 1 := (Complex.abs_im_le_norm z₁).trans (by rw [Circle.norm_coe])
  have hz2_im : |z₂.im| ≤ 1 := (Complex.abs_im_le_norm z₂).trans (by rw [Circle.norm_coe])
  have hfst : min K ⌊(z₁.re + 1) * (K : ℝ) / 2⌋₊ = min K ⌊(z₂.re + 1) * (K : ℝ) / 2⌋₊ := by
    have := congrArg (fun p => p.1.val) hpair
    simpa [box, z₁, z₂] using this
  have hsnd : min K ⌊(z₁.im + 1) * (K : ℝ) / 2⌋₊ = min K ⌊(z₂.im + 1) * (K : ℝ) / 2⌋₊ := by
    have := congrArg (fun p => p.2.val) hpair
    simpa [box, z₁, z₂] using this
  have hre_le := hcoord z₁.re z₂.re (neg_le_of_abs_le hz1_re) (le_of_abs_le hz1_re)
    (neg_le_of_abs_le hz2_re) (le_of_abs_le hz2_re) hfst
  have him_le := hcoord z₁.im z₂.im (neg_le_of_abs_le hz1_im) (le_of_abs_le hz1_im)
    (neg_le_of_abs_le hz2_im) (le_of_abs_le hz2_im) hsnd
  have htri : ‖z₂ - z₁‖ ≤ |(z₂ - z₁).re| + |(z₂ - z₁).im| := Complex.norm_le_abs_re_add_abs_im _
  rw [Complex.sub_re, Complex.sub_im, abs_sub_comm z₂.re z₁.re, abs_sub_comm z₂.im z₁.im] at htri
  have hsumK : 2 / (K : ℝ) + 2 / (K : ℝ) = 4 / (K : ℝ) := by ring
  linarith

private lemma exists_near_neg_one_val (η : ℝ) (hη : 0 < η) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ x : GZ, ‖((chi0 x : Circle) : ℂ) + 1‖ < η ∧
      |Real.sin (1 / (((chi0 x : Circle) : ℂ).re + 1)) - sgn| < 1 / 4 := by
  let r0 : ℝ := min (1 / 2) (η / 2) ^ 2 / 4
  have hr0_pos : 0 < r0 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * Real.pi * r0))
  let target : ℝ := if sgn = 1 then (2 * (N : ℝ) + 1 / 2) * Real.pi else (2 * (N : ℝ) + 3 / 2) * Real.pi
  have ht_pos : 0 < target := by
    dsimp [target]; split_ifs <;> positivity
  have hr_lt : 1 / target < r0 := by
    rw [div_lt_iff₀ ht_pos]
    have h1 : 1 / (2 * Real.pi * r0) < (N : ℝ) := hN
    have hden : 0 < 2 * Real.pi * r0 := by positivity
    have h2 : 1 < (N : ℝ) * (2 * Real.pi * r0) := (div_lt_iff₀ hden).mp h1
    dsimp [target]; split_ifs <;> nlinarith [Real.pi_pos]
  have hr_lt_one : 1 / target < 1 := by
    have : r0 ≤ 1 / 16 := by
      dsimp [r0]
      have hmin : min (1 / 2) (η / 2) ≤ 1 / 2 := min_le_left _ _
      have hmin0 : 0 ≤ min (1 / 2) (η / 2) := by positivity
      nlinarith
    linarith
  have hr_pos : 0 < 1 / target := by positivity
  -- Use IVT on α ↦ 1 - cos α over [0, π/2] to find α with 1 - cos α = 1 / target
  have hcont_cos : ContinuousOn (fun α : ℝ => 1 - Real.cos α) (Set.Icc 0 (Real.pi / 2)) :=
    (continuous_const.sub Real.continuous_cos).continuousOn
  have hivt : 1 / target ∈ Set.Icc (1 - Real.cos 0) (1 - Real.cos (Real.pi / 2)) := by
    rw [Real.cos_zero, Real.cos_pi_div_two]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨α, hα, hα_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2) hcont_cos hivt
  let θ : ℝ := Real.pi + α
  let w0 : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw0_re : w0.re + 1 = 1 / target := by
    dsimp [w0, θ]
    rw [show ((Real.pi + α : ℝ) : ℂ) * Complex.I = (Real.pi + α : ℂ) * Complex.I by push_cast; rfl]
    rw [Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero]
    have hre1 : (Complex.cos ((Real.pi : ℂ) + α)).re = Real.cos (Real.pi + α) := by
      simpa using Complex.cos_ofReal_re (Real.pi + α)
    have him1 : (Complex.sin ((Real.pi : ℂ) + α)).im = 0 := by
      simpa using Complex.sin_ofReal_im (Real.pi + α)
    rw [hre1, him1, sub_zero, add_comm Real.pi α, Real.cos_add_pi]
    linarith
  have hw0_norm : ‖w0 + 1‖ < η := by
    have hns : ‖w0 + 1‖ ^ 2 = 2 * (w0.re + 1) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have h1 : Complex.normSq w0 = 1 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [Complex.normSq_apply] at h1
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    have h2 : 2 * (w0.re + 1) < (η / 2) ^ 2 := by
      rw [hw0_re]
      have hmin : min (1 / 2) (η / 2) ≤ η / 2 := min_le_right _ _
      have hmin0 : 0 ≤ min (1 / 2) (η / 2) := by positivity
      have hr0_le : r0 ≤ (η / 2) ^ 2 / 4 := by
        dsimp [r0]; nlinarith
      nlinarith
    have hnn : 0 ≤ ‖w0 + 1‖ := norm_nonneg _
    nlinarith
  have hsin_w0 : Real.sin (1 / (w0.re + 1)) = sgn := by
    rw [hw0_re, one_div_one_div]
    rcases hsgn with rfl | rfl
    · dsimp [target]; rw [if_pos rfl]
      rw [show (2 * (N : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (N : ℕ) * (2 * Real.pi) by ring]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    · dsimp [target]; rw [if_neg (by norm_num)]
      rw [show (2 * (N : ℝ) + 3 / 2) * Real.pi = (Real.pi / 2 + Real.pi) + (N : ℕ) * (2 * Real.pi) by ring]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcont_at : ContinuousAt (fun w : ℂ => Real.sin (1 / (w.re + 1))) w0 := by
    have hne : w0.re + 1 ≠ 0 := by rw [hw0_re]; positivity
    exact Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div (Complex.continuous_re.continuousAt.add continuousAt_const) hne)
  rw [Metric.continuousAt_iff] at hcont_at
  obtain ⟨δ1, hδ1, hball⟩ := hcont_at (1 / 4) (by norm_num)
  let δ := min δ1 (η - ‖w0 + 1‖)
  have hδ : 0 < δ := lt_min hδ1 (by linarith)
  obtain ⟨n, hn⟩ := chi0_dense θ δ hδ
  refine ⟨Multiplicative.ofAdd n, ?_, ?_⟩
  · have htri : ‖((chi0 (Multiplicative.ofAdd n) : Circle) : ℂ) + 1‖ ≤
        ‖((chi0 (Multiplicative.ofAdd n) : Circle) : ℂ) - w0‖ + ‖w0 + 1‖ := by
      have hrewrite : ((chi0 (Multiplicative.ofAdd n) : Circle) : ℂ) + 1 =
          (((chi0 (Multiplicative.ofAdd n) : Circle) : ℂ) - w0) + (w0 + 1) := by ring
      rw [hrewrite]
      exact norm_add_le _ _
    have hlt2 : ‖((chi0 (Multiplicative.ofAdd n) : Circle) : ℂ) - w0‖ < η - ‖w0 + 1‖ :=
      hn.trans_le (min_le_right _ _)
    linarith
  · have hlt1 : dist ((chi0 (Multiplicative.ofAdd n) : Circle) : ℂ) w0 < δ1 := by
      rw [dist_eq_norm]
      exact hn.trans_le (min_le_left _ _)
    have hres := hball hlt1
    rw [Real.dist_eq, hsin_w0] at hres
    exact hres

end OMA.P_mo_506494

theorem OMA.solution : type_of% @OMA.S_mo_506494.main := by
  intro hall
  letI : TopologicalSpace OMA.P_mo_506494.GZ := OMA.P_mo_506494.discTop
  haveI : IsTopologicalGroup OMA.P_mo_506494.GZ := OMA.P_mo_506494.disc_tg
  haveI : T2Space OMA.P_mo_506494.GZ := OMA.P_mo_506494.disc_t2
  haveI : LocallyCompactSpace OMA.P_mo_506494.GZ := OMA.P_mo_506494.disc_lc
  have heq := hall OMA.P_mo_506494.GZ
  have hmem_rhs : OMA.P_mo_506494.fCounter ∈
      {f : OMA.P_mo_506494.GZ → ℂ | (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
        @Continuous OMA.P_mo_506494.GZ ℂ
          (⨅ χ : ContinuousMonoidHom OMA.P_mo_506494.GZ Circle,
            TopologicalSpace.induced (fun x => χ x) inferInstance)
          inferInstance f} :=
    ⟨OMA.P_mo_506494.fCounter_bdd, OMA.P_mo_506494.fCounter_bohr_cont⟩
  rw [← heq] at hmem_rhs
  obtain ⟨g, hg_span, hg_approx⟩ := hmem_rhs (1 / 10) (by norm_num)
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hg_span
  obtain ⟨c, hc⟩ := hg_span
  let C : ℝ := (∑ ψ ∈ c.support, ‖c ψ‖) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ ψ ∈ c.support, ‖c ψ‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  let δ : ℝ := (1 / 10) / C
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨k, hk_pos, hk_ap⟩ := OMA.P_mo_506494.exists_almost_period c.support hδ_pos
  let t : OMA.P_mo_506494.GZ := Multiplicative.ofAdd k
  have hg_shift : ∀ x : OMA.P_mo_506494.GZ, ‖g (x * t) - g x‖ ≤ 1 / 10 := by
    intro x
    have hgx : g x = ∑ ψ ∈ c.support, c ψ * ((ψ x : Circle) : ℂ) := by
      have hfun := congrFun hc x
      simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfun.symm
    have hgxt : g (x * t) = ∑ ψ ∈ c.support, c ψ * ((ψ (x * t) : Circle) : ℂ) := by
      have hfun := congrFun hc (x * t)
      simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfun.symm
    rw [hgxt, hgx, ← Finset.sum_sub_distrib]
    calc ‖∑ ψ ∈ c.support, (c ψ * ((ψ (x * t) : Circle) : ℂ) - c ψ * ((ψ x : Circle) : ℂ))‖
        ≤ ∑ ψ ∈ c.support, ‖c ψ * ((ψ (x * t) : Circle) : ℂ) - c ψ * ((ψ x : Circle) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ ψ ∈ c.support, ‖c ψ‖ * ‖((ψ t : Circle) : ℂ) - 1‖ := by
          apply Finset.sum_congr rfl
          intro ψ _
          have : c ψ * ((ψ (x * t) : Circle) : ℂ) - c ψ * ((ψ x : Circle) : ℂ) =
              c ψ * ((ψ x : Circle) : ℂ) * (((ψ t : Circle) : ℂ) - 1) := by
            rw [map_mul]; push_cast; ring
          rw [this, norm_mul, norm_mul, Circle.norm_coe, mul_one]
      _ ≤ ∑ ψ ∈ c.support, ‖c ψ‖ * δ := by
          apply Finset.sum_le_sum
          intro ψ hψ
          exact mul_le_mul_of_nonneg_left (hk_ap ψ hψ).le (norm_nonneg _)
      _ = (∑ ψ ∈ c.support, ‖c ψ‖) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hδ_pos.le
      _ = 1 / 10 := by dsimp [δ]; field_simp [hC_pos.ne']
  -- Continuity of w ↦ sin(1 / ((w * chi0 t).re + 1)) at w = -1
  let zt : ℂ := ((OMA.P_mo_506494.chi0 t : Circle) : ℂ)
  have hzt_ne : zt ≠ 1 := OMA.P_mo_506494.chi0_ne_one_of_pos hk_pos
  have hneg_zt_re : ((-1 : ℂ) * zt).re + 1 ≠ 0 := by
    intro h
    have hre : zt.re = 1 := by simp at h; linarith
    have hns : Complex.normSq zt = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [Complex.normSq_apply, hre] at hns
    have him : zt.im = 0 := by nlinarith
    apply hzt_ne
    apply Complex.ext
    · simpa using hre
    · simpa using him
  have hcont_shift : ContinuousAt (fun w : ℂ => Real.sin (1 / ((w * zt).re + 1))) (-1 : ℂ) := by
    have h1 : ContinuousAt (fun w : ℂ => (w * zt).re + 1) (-1 : ℂ) :=
      ((Complex.continuous_re.comp (continuous_id.mul continuous_const)).add continuous_const).continuousAt
    exact Real.continuous_sin.continuousAt.comp (continuousAt_const.div h1 hneg_zt_re)
  rw [Metric.continuousAt_iff] at hcont_shift
  obtain ⟨η, hη, hball_shift⟩ := hcont_shift (1 / 10) (by norm_num)
  obtain ⟨x₁, hx₁_near, hx₁_val⟩ :=
    OMA.P_mo_506494.exists_near_neg_one_val η hη 1 (Or.inl rfl)
  obtain ⟨x₂, hx₂_near, hx₂_val⟩ :=
    OMA.P_mo_506494.exists_near_neg_one_val η hη (-1) (Or.inr rfl)
  have hft_close : ‖OMA.P_mo_506494.fCounter (x₁ * t) - OMA.P_mo_506494.fCounter (x₂ * t)‖ < 2 / 10 := by
    have hd1 : dist ((OMA.P_mo_506494.chi0 x₁ : Circle) : ℂ) (-1 : ℂ) < η := by
      simpa [dist_eq_norm, sub_neg_eq_add] using hx₁_near
    have hd2 : dist ((OMA.P_mo_506494.chi0 x₂ : Circle) : ℂ) (-1 : ℂ) < η := by
      simpa [dist_eq_norm, sub_neg_eq_add] using hx₂_near
    have hb1 := hball_shift hd1
    have hb2 := hball_shift hd2
    rw [Real.dist_eq] at hb1 hb2
    have hEq1 : OMA.P_mo_506494.fCounter (x₁ * t) =
        ((Real.sin (1 / ((((OMA.P_mo_506494.chi0 x₁ : Circle) : ℂ) * zt).re + 1))) : ℂ) := by
      simp [OMA.P_mo_506494.fCounter, OMA.P_mo_506494.phi, map_mul, zt]
    have hEq2 : OMA.P_mo_506494.fCounter (x₂ * t) =
        ((Real.sin (1 / ((((OMA.P_mo_506494.chi0 x₂ : Circle) : ℂ) * zt).re + 1))) : ℂ) := by
      simp [OMA.P_mo_506494.fCounter, OMA.P_mo_506494.phi, map_mul, zt]
    rw [hEq1, hEq2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have htri := abs_sub_le
      (Real.sin (1 / ((((OMA.P_mo_506494.chi0 x₁ : Circle) : ℂ) * zt).re + 1)))
      (Real.sin (1 / (((-1 : ℂ) * zt).re + 1)))
      (Real.sin (1 / ((((OMA.P_mo_506494.chi0 x₂ : Circle) : ℂ) * zt).re + 1)))
    rw [abs_sub_comm (Real.sin (1 / (((-1 : ℂ) * zt).re + 1)))] at htri
    linarith
  have hbig : (3 / 2 : ℝ) < ‖OMA.P_mo_506494.fCounter x₁ - OMA.P_mo_506494.fCounter x₂‖ := by
    have hre_eq : OMA.P_mo_506494.fCounter x₁ - OMA.P_mo_506494.fCounter x₂ =
        (((Real.sin (1 / (((OMA.P_mo_506494.chi0 x₁ : Circle) : ℂ).re + 1))) -
          (Real.sin (1 / (((OMA.P_mo_506494.chi0 x₂ : Circle) : ℂ).re + 1)))) : ℂ) := by
      simp [OMA.P_mo_506494.fCounter, OMA.P_mo_506494.phi]
    rw [hre_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_lt] at hx₁_val hx₂_val
    have : 3 / 2 < Real.sin (1 / (((OMA.P_mo_506494.chi0 x₁ : Circle) : ℂ).re + 1)) -
        Real.sin (1 / (((OMA.P_mo_506494.chi0 x₂ : Circle) : ℂ).re + 1)) := by linarith
    exact lt_of_lt_of_le this (le_abs_self _)
  have hsmall : ‖OMA.P_mo_506494.fCounter x₁ - OMA.P_mo_506494.fCounter x₂‖ < 8 / 10 := by
    have h1 := hg_approx x₁
    have h2 := hg_shift x₁
    have h3 := hg_approx (x₁ * t)
    have h4 := hft_close
    have h5 := hg_approx (x₂ * t)
    have h6 := hg_shift x₂
    have h7 := hg_approx x₂
    have hdecomp : OMA.P_mo_506494.fCounter x₁ - OMA.P_mo_506494.fCounter x₂ =
        (OMA.P_mo_506494.fCounter x₁ - g x₁) +
        (-(g (x₁ * t) - g x₁)) +
        (-(OMA.P_mo_506494.fCounter (x₁ * t) - g (x₁ * t))) +
        (OMA.P_mo_506494.fCounter (x₁ * t) - OMA.P_mo_506494.fCounter (x₂ * t)) +
        (OMA.P_mo_506494.fCounter (x₂ * t) - g (x₂ * t)) +
        (g (x₂ * t) - g x₂) +
        (-(OMA.P_mo_506494.fCounter x₂ - g x₂)) := by ring
    rw [hdecomp]
    have t1 := norm_add_le
      ((OMA.P_mo_506494.fCounter x₁ - g x₁) + (-(g (x₁ * t) - g x₁)) +
        (-(OMA.P_mo_506494.fCounter (x₁ * t) - g (x₁ * t))) +
        (OMA.P_mo_506494.fCounter (x₁ * t) - OMA.P_mo_506494.fCounter (x₂ * t)) +
        (OMA.P_mo_506494.fCounter (x₂ * t) - g (x₂ * t)) +
        (g (x₂ * t) - g x₂))
      (-(OMA.P_mo_506494.fCounter x₂ - g x₂))
    have t2 := norm_add_le
      ((OMA.P_mo_506494.fCounter x₁ - g x₁) + (-(g (x₁ * t) - g x₁)) +
        (-(OMA.P_mo_506494.fCounter (x₁ * t) - g (x₁ * t))) +
        (OMA.P_mo_506494.fCounter (x₁ * t) - OMA.P_mo_506494.fCounter (x₂ * t)) +
        (OMA.P_mo_506494.fCounter (x₂ * t) - g (x₂ * t)))
      (g (x₂ * t) - g x₂)
    have t3 := norm_add_le
      ((OMA.P_mo_506494.fCounter x₁ - g x₁) + (-(g (x₁ * t) - g x₁)) +
        (-(OMA.P_mo_506494.fCounter (x₁ * t) - g (x₁ * t))) +
        (OMA.P_mo_506494.fCounter (x₁ * t) - OMA.P_mo_506494.fCounter (x₂ * t)))
      (OMA.P_mo_506494.fCounter (x₂ * t) - g (x₂ * t))
    have t4 := norm_add_le
      ((OMA.P_mo_506494.fCounter x₁ - g x₁) + (-(g (x₁ * t) - g x₁)) +
        (-(OMA.P_mo_506494.fCounter (x₁ * t) - g (x₁ * t))))
      (OMA.P_mo_506494.fCounter (x₁ * t) - OMA.P_mo_506494.fCounter (x₂ * t))
    have t5 := norm_add_le
      ((OMA.P_mo_506494.fCounter x₁ - g x₁) + (-(g (x₁ * t) - g x₁)))
      (-(OMA.P_mo_506494.fCounter (x₁ * t) - g (x₁ * t)))
    have t6 := norm_add_le
      (OMA.P_mo_506494.fCounter x₁ - g x₁)
      (-(g (x₁ * t) - g x₁))
    simp only [norm_neg] at t1 t2 t3 t4 t5 t6
    linarith
  linarith
