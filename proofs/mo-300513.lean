import OMAStatements.S_mo_300513

open OMA.S_mo_300513

private lemma linear_neg {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] {f : U → V} (hf : IsLinearMap f) (x : U) :
    f (-x) = -f x := by
  have h := hf.2 (-1) x
  simpa using h

private lemma linear_sub {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] {f : U → V} (hf : IsLinearMap f) (x y : U) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf.1, linear_neg hf, sub_eq_add_neg]

-- =========================================================================
-- Part 1: Cochain exactness criterion for `rho : H^1(B) -> H^1(C)`
-- =========================================================================

private lemma cochain_exactness_criterion
    (A0 A1 A2 B0 B1 B2 C0 C1 C2 : Type)
    [AddCommGroup A0] [Module ℝ A0] [AddCommGroup A1] [Module ℝ A1] [AddCommGroup A2] [Module ℝ A2]
    [AddCommGroup B0] [Module ℝ B0] [AddCommGroup B1] [Module ℝ B1] [AddCommGroup B2] [Module ℝ B2]
    [AddCommGroup C0] [Module ℝ C0] [AddCommGroup C1] [Module ℝ C1] [AddCommGroup C2] [Module ℝ C2]
    (dA0 : A0 → A1) (dA1 : A1 → A2)
    (dB0 : B0 → B1) (dB1 : B1 → B2)
    (dC0 : C0 → C1) (dC1 : C1 → C2)
    (i0 : A0 → B0) (i1 : A1 → B1) (i2 : A2 → B2)
    (r0 : B0 → C0) (r1 : B1 → C1)
    (_hdA0 : IsLinearMap dA0) (_hdA1 : IsLinearMap dA1)
    (_hdB0 : IsLinearMap dB0) (hdB1 : IsLinearMap dB1)
    (_hdC0 : IsLinearMap dC0) (_hdC1 : IsLinearMap dC1)
    (_hi0 : IsLinearMap i0) (_hi1 : IsLinearMap i1) (_hi2 : IsLinearMap i2)
    (_hr0 : IsLinearMap r0) (hr1 : IsLinearMap r1)
    (_hcA : IsCochainSegment dA0 dA1) (hcB : IsCochainSegment dB0 dB1)
    (_hcC : IsCochainSegment dC0 dC1)
    (_hcomm_i0 : ∀ x, i1 (dA0 x) = dB0 (i0 x))
    (hcomm_i1 : ∀ x, i2 (dA1 x) = dB1 (i1 x))
    (hcomm_r0 : ∀ x, r1 (dB0 x) = dC0 (r0 x))
    (hi2_inj : HasTrivialKernel i2)
    (hr0_surj : ∀ c : C0, ∃ b0 : B0, r0 b0 = c)
    (hex : IsExactAt i1 r1) :
    (∀ b : B1, dB1 b = 0 →
      (IsCoboundary dC0 (r1 b) ↔
        ∃ a : A1, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a))) ∧
    ((∀ a : A1, dA1 a = 0 → IsCoboundary dB0 (i1 a)) →
      ∀ b : B1, dB1 b = 0 → IsCoboundary dC0 (r1 b) → IsCoboundary dB0 b) := by
  have hiff : ∀ b : B1, dB1 b = 0 →
      (IsCoboundary dC0 (r1 b) ↔
        ∃ a : A1, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a)) := by
    intro b hb
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨b0, hb0⟩ := hr0_surj c
      have hker : r1 (b - dB0 b0) = 0 := by
        rw [linear_sub hr1, hcomm_r0, hb0, hc, sub_self]
      obtain ⟨a, ha⟩ := hex.2 (b - dB0 b0) hker
      refine ⟨a, ?_, b0, ?_⟩
      · apply hi2_inj
        rw [hcomm_i1, ha, linear_sub hdB1, hb, hcB b0, sub_self]
      · rw [ha, sub_sub_cancel]
    · rintro ⟨a, _ha, b0, hb0⟩
      refine ⟨r0 b0, ?_⟩
      have hb_eq : b = i1 a + dB0 b0 := eq_add_of_sub_eq' hb0
      rw [hb_eq, hr1.1, hex.1 a, zero_add, hcomm_r0]
  refine ⟨hiff, ?_⟩
  intro hpush b hb hcob
  obtain ⟨a, ha, b0, hb0⟩ := (hiff b hb).1 hcob
  obtain ⟨b1, hb1⟩ := hpush a ha
  refine ⟨b0 + b1, ?_⟩
  have hb_eq : b = dB0 b0 + i1 a := eq_add_of_sub_eq hb0
  rw [hb_eq, ← hb1, ← _hdB0.1]

-- =========================================================================
-- Part 2: Exact Gysin sequence and fundamental-class obstruction
-- =========================================================================

private lemma exact_gysin_criterion
    (HA HB HC : Type) [AddCommGroup HA] [Module ℝ HA]
    [AddCommGroup HB] [Module ℝ HB] [AddCommGroup HC] [Module ℝ HC]
    (iStar : HA → HB) (rho : HB → HC)
    (_hi : IsLinearMap iStar) (_hrho : IsLinearMap rho)
    (hex : IsExactAt iStar rho) :
    (HasTrivialKernel rho ↔ ∀ a : HA, iStar a = 0) ∧
    ((∀ a : HA, a = 0) → HasTrivialKernel rho) ∧
    (∀ dClass : HA, iStar dClass ≠ 0 →
      ∃ x : HB, x ≠ 0 ∧ rho x = 0) := by
  have h1 : HasTrivialKernel rho ↔ ∀ a : HA, iStar a = 0 := by
    constructor
    · intro htriv a
      exact htriv (iStar a) (hex.1 a)
    · intro hzero x hx
      obtain ⟨a, ha⟩ := hex.2 x hx
      rw [← ha, hzero a]
  refine ⟨h1, ?_, ?_⟩
  · intro hA
    rw [h1]
    intro a
    rw [hA a]
    have h0 := _hi.2 0 0
    simpa using h0
  · intro dClass hd
    exact ⟨iStar dClass, hd, hex.1 dClass⟩

-- =========================================================================
-- Part 3: Explicit (p, q) classification for (CP^n, CP^{n-1})
-- =========================================================================

private lemma cp_classification (n p q : ℕ) :
    (p = q ∧ p ≤ n →
      IsExactAt (cpGysinPush n p q) (cpRestrict p q) ∧
      (HasTrivialKernel (cpRestrict p q) ↔ p = 0)) ∧
    (∀ (x : ℝ), p = q ∧ 1 ≤ p ∧ p ≤ n →
      cpGysinPush n p q x = x ∧ cpRestrict p q x = 0) ∧
    (q = 0 → ∀ x : ℝ, cpGysinPush n p q x = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hpq, hpn⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x
      by_cases hp0 : p = 0
      · subst hp0
        simp [cpGysinPush, cpRestrict]
      · simp [cpRestrict, hp0]
    · intro x hx
      by_cases hp0 : p = 0
      · subst hp0
        have hq0 : q = 0 := hpq.symm
        subst hq0
        simp [cpRestrict] at hx
        exact ⟨0, by simp [cpGysinPush, hx]⟩
      · subst hpq
        have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
        refine ⟨x, ?_⟩
        simp [cpGysinPush, hp1, hpn]
    · constructor
      · intro htriv
        by_contra hp0
        have h1 : cpRestrict p q 1 = 0 := by simp [cpRestrict, hp0]
        have h0 := htriv 1 h1
        exact one_ne_zero h0
      · intro hp0 x hx
        subst hp0
        have hq0 : q = 0 := hpq.symm
        subst hq0
        simpa [cpRestrict] using hx
  · rintro x ⟨hpq, hp1, hpn⟩
    subst hpq
    have hp0 : p ≠ 0 := by omega
    simp [cpGysinPush, cpRestrict, hp1, hpn, hp0]
  · intro hq0 x
    subst hq0
    simp only [cpGysinPush]
    split_ifs with h
    · exfalso; omega
    · rfl

-- =========================================================================
-- Part 4: Explicit Kahler surface (CP^1 x CP^1, D) polarization contrast
-- =========================================================================

private lemma quadric_polarization (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsLinearMap (quadricGysinPush a b) ∧
    IsLinearMap (quadricRestrict a b) ∧
    IsExactAt (quadricGysinPush a b) (quadricRestrict a b) ∧
    ¬ HasTrivialKernel (quadricRestrict a b) ∧
    (a ≠ 0 → b ≠ 0 →
      quadricRestrict a b (a, -b) = 2 * a * b ∧
      quadricRestrict a b (a, -b) ≠ 0) := by
  have hlin1 : IsLinearMap (quadricGysinPush a b) := by
    refine ⟨?_, ?_⟩
    · intro x y
      ext <;> simp [quadricGysinPush, add_mul]
    · intro c x
      ext <;> simp [quadricGysinPush, mul_assoc]
  have hlin2 : IsLinearMap (quadricRestrict a b) := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp only [quadricRestrict, Prod.fst_add, Prod.snd_add, mul_add]
      rw [add_sub_add_comm]
    · intro c x
      simp only [quadricRestrict, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← mul_assoc, mul_comm b c, mul_assoc c b, ← mul_assoc a c, mul_comm a c,
        mul_assoc c a, ← mul_sub]
  have hex : IsExactAt (quadricGysinPush a b) (quadricRestrict a b) := by
    refine ⟨?_, ?_⟩
    · intro c
      simp only [quadricGysinPush, quadricRestrict]
      rw [← mul_assoc, mul_comm b c, mul_assoc c b a, mul_comm b a, ← mul_assoc a c b,
        mul_comm a c, mul_assoc c a b, sub_self]
    · rintro ⟨x, y⟩ hxy
      simp only [quadricRestrict] at hxy
      have hbx : b * x = a * y := eq_of_sub_eq_zero hxy
      rcases hab with ha | hb
      · refine ⟨x / a, Prod.ext ?_ ?_⟩
        · simp only [quadricGysinPush]
          exact div_mul_cancel₀ x ha
        · simp only [quadricGysinPush]
          apply mul_left_cancel₀ ha
          calc a * (x / a * b) = a * (x / a) * b := by rw [mul_assoc]
            _ = x * b := by rw [mul_div_cancel₀ x ha]
            _ = b * x := mul_comm x b
            _ = a * y := hbx
      · refine ⟨y / b, Prod.ext ?_ ?_⟩
        · simp only [quadricGysinPush]
          apply mul_left_cancel₀ hb
          calc b * (y / b * a) = b * (y / b) * a := by rw [mul_assoc]
            _ = y * a := by rw [mul_div_cancel₀ y hb]
            _ = a * y := mul_comm y a
            _ = b * x := hbx.symm
        · simp only [quadricGysinPush]
          exact div_mul_cancel₀ y hb
  refine ⟨hlin1, hlin2, hex, ?_, ?_⟩
  · intro htriv
    have h0 : quadricRestrict a b (a, b) = 0 := by
      simp only [quadricRestrict, mul_comm b a, sub_self]
    have hpair := htriv (a, b) h0
    rcases hab with ha | hb
    · exact ha (congrArg Prod.fst hpair)
    · exact hb (congrArg Prod.snd hpair)
  · intro ha hb
    have hval : quadricRestrict a b (a, -b) = 2 * a * b := by
      simp only [quadricRestrict, mul_neg, sub_neg_eq_add, mul_comm b a, ← two_mul, mul_assoc]
    refine ⟨hval, ?_⟩
    rw [hval]
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb

theorem OMA.solution : type_of% @OMA.S_mo_300513.main := by
  refine ⟨cochain_exactness_criterion, exact_gysin_criterion, cp_classification, quadric_polarization⟩
