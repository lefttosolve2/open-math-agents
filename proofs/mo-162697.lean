import OMAStatements.S_mo_162697

open OMA.S_mo_162697

-- =========================================================================
-- Part 1: Hamilton's soliton conservation law
-- =========================================================================

private lemma hamilton_conservation
    (lam R₀ f₀ gNormSq : ℝ) (R_val f_val gradSq : ℝ → ℝ)
    (hflow : ∀ t, ∃ dR df dg,
      (∀ h, R_val (t + h) - R_val t = dR * h) ∧
      (∀ h, f_val (t + h) - f_val t = df * h) ∧
      (∀ h, gradSq (t + h) - gradSq t = dg * h) ∧
      dR + dg = 2 * lam * df)
    (hR0 : R_val 0 = R₀) (hf0 : f_val 0 = f₀) (hg0 : gradSq 0 = gNormSq) :
    ∀ t : ℝ, R_val t + gradSq t - 2 * lam * f_val t = R₀ + gNormSq - 2 * lam * f₀ := by
  intro t
  obtain ⟨dR, df, dg, hR, hf, hg, heq⟩ := hflow 0
  have hRt := hR t
  have hft := hf t
  have hgt := hg t
  rw [zero_add, hR0] at hRt
  rw [zero_add, hf0] at hft
  rw [zero_add, hg0] at hgt
  have hR_eq : R_val t = R₀ + dR * t := eq_add_of_sub_eq' hRt
  have hf_eq : f_val t = f₀ + df * t := eq_add_of_sub_eq' hft
  have hg_eq : gradSq t = gNormSq + dg * t := eq_add_of_sub_eq' hgt
  rw [hR_eq, hf_eq, hg_eq, mul_add]
  have h1 : R₀ + dR * t + (gNormSq + dg * t) - 2 * lam * f₀ - 2 * lam * (df * t) =
      (R₀ + gNormSq - 2 * lam * f₀) + ((dR + dg) * t - (2 * lam * df) * t) := by
    simp only [sub_eq_add_neg, add_mul, mul_assoc]
    ac_rfl
  calc R₀ + dR * t + (gNormSq + dg * t) - (2 * lam * f₀ + 2 * lam * (df * t))
      = R₀ + dR * t + (gNormSq + dg * t) - 2 * lam * f₀ - 2 * lam * (df * t) := by
        rw [sub_add_eq_sub_sub]
    _ = (R₀ + gNormSq - 2 * lam * f₀) + ((dR + dg) * t - (2 * lam * df) * t) := h1
    _ = (R₀ + gNormSq - 2 * lam * f₀) + 0 := by rw [heq, sub_self]
    _ = R₀ + gNormSq - 2 * lam * f₀ := add_zero _

-- =========================================================================
-- Part 2: General product soliton theorem and non-Einstein obstruction
-- =========================================================================

private lemma symm_bilinear_zero_left {V : Type} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsSymmBilinear B) (y : V) : B 0 y = 0 := by
  have h := hB.2.1 0 0 y
  simpa using h

private lemma pos_def_nonneg {V : Type} [AddCommGroup V] [Module ℝ V]
    {g : V → V → ℝ} (hg_sym : IsSymmBilinear g) (hg : IsPosDef g) (x : V) :
    0 ≤ g x x := by
  by_cases hx : x = 0
  · subst hx
    rw [symm_bilinear_zero_left hg_sym]
  · exact le_of_lt (hg x hx)

private lemma product_soliton_theorem
    (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (lam : ℝ) (g₁ Ric₁ H₁ : V₁ → V₁ → ℝ) (g₂ Ric₂ H₂ : V₂ → V₂ → ℝ)
    (hg₁ : IsSymmBilinear g₁) (_hR₁ : IsSymmBilinear Ric₁) (_hH₁ : IsSymmBilinear H₁)
    (hg₂ : IsSymmBilinear g₂) (hR₂ : IsSymmBilinear Ric₂) (_hH₂ : IsSymmBilinear H₂)
    (hpd₁ : IsPosDef g₁) (hpd₂ : IsPosDef g₂)
    (hnn₁ : HasNonnegRicci Ric₁) (hnn₂ : HasNonnegRicci Ric₂)
    (hsol₁ : IsShrinkingSoliton lam g₁ Ric₁ H₁)
    (hsol₂ : IsShrinkingSoliton lam g₂ Ric₂ H₂) :
    IsSymmBilinear (prodBilinear g₁ g₂) ∧
    IsPosDef (prodBilinear g₁ g₂) ∧
    HasNonnegRicci (prodBilinear Ric₁ Ric₂) ∧
    IsShrinkingSoliton lam (prodBilinear g₁ g₂) (prodBilinear Ric₁ Ric₂) (prodBilinear H₁ H₂) ∧
    ((∃ u : V₁, Ric₁ u u ≠ 0 ∧ Ric₁ u u ≠ lam * g₁ u u) →
      ¬ HasEinsteinProductRicci lam (prodBilinear g₁ g₂) (prodBilinear Ric₁ Ric₂)) := by
  have hsymm : IsSymmBilinear (prodBilinear g₁ g₂) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [prodBilinear, Prod.fst_add, Prod.snd_add, hg₁.1, hg₂.1]
      ac_rfl
    · intro c x y
      simp only [prodBilinear, Prod.smul_fst, Prod.smul_snd, hg₁.2.1, hg₂.2.1, mul_add]
    · intro x y
      simp only [prodBilinear, hg₁.2.2, hg₂.2.2]
  have hpos : IsPosDef (prodBilinear g₁ g₂) := by
    rintro ⟨x₁, x₂⟩ hx
    simp only [prodBilinear]
    by_cases hx1 : x₁ = 0
    · have hx2 : x₂ ≠ 0 := by
        intro h2
        apply hx
        exact Prod.ext hx1 h2
      have h1 : 0 ≤ g₁ x₁ x₁ := pos_def_nonneg hg₁ hpd₁ x₁
      have h2 : 0 < g₂ x₂ x₂ := hpd₂ x₂ hx2
      exact add_pos_of_nonneg_of_pos h1 h2
    · have h1 : 0 < g₁ x₁ x₁ := hpd₁ x₁ hx1
      have h2 : 0 ≤ g₂ x₂ x₂ := pos_def_nonneg hg₂ hpd₂ x₂
      exact add_pos_of_pos_of_nonneg h1 h2
  have hnn : HasNonnegRicci (prodBilinear Ric₁ Ric₂) := by
    intro ⟨x₁, x₂⟩
    exact add_nonneg (hnn₁ x₁) (hnn₂ x₂)
  have hsol : IsShrinkingSoliton lam (prodBilinear g₁ g₂)
      (prodBilinear Ric₁ Ric₂) (prodBilinear H₁ H₂) := by
    refine ⟨hsol₁.1, ?_⟩
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [prodBilinear]
    calc Ric₁ x₁ y₁ + Ric₂ x₂ y₂ + (H₁ x₁ y₁ + H₂ x₂ y₂)
        = (Ric₁ x₁ y₁ + H₁ x₁ y₁) + (Ric₂ x₂ y₂ + H₂ x₂ y₂) := by ac_rfl
      _ = lam * g₁ x₁ y₁ + lam * g₂ x₂ y₂ := by rw [hsol₁.2 x₁ y₁, hsol₂.2 x₂ y₂]
      _ = lam * (g₁ x₁ y₁ + g₂ x₂ y₂) := by rw [mul_add]
  refine ⟨hsymm, hpos, hnn, hsol, ?_⟩
  rintro ⟨u, hu0, hu_lam⟩ heinst
  have h := heinst (u, 0)
  simp only [prodBilinear, symm_bilinear_zero_left hR₂, symm_bilinear_zero_left hg₂, add_zero] at h
  rcases h with h0 | hlam
  · exact hu0 h0
  · exact hu_lam hlam

-- =========================================================================
-- Part 3: Explicit Euclidean Gaussian shrinker on Fin k -> R
-- =========================================================================

private lemma eucl_sum_add (k : ℕ) (f g : Fin k → ℝ) :
    (∑ i : Fin k, (f i + g i)) = (∑ i : Fin k, f i) + (∑ i : Fin k, g i) :=
  Finset.sum_add_distrib

private lemma eucl_mul_sum (k : ℕ) (c : ℝ) (f : Fin k → ℝ) :
    c * (∑ i : Fin k, f i) = ∑ i : Fin k, c * f i := by
  have hgen : ∀ (s : Finset (Fin k)), c * (∑ i ∈ s, f i) = ∑ i ∈ s, c * f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]
  exact hgen Finset.univ

private lemma gaussian_shrinker_explicit (k : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    IsSymmBilinear (euclDot k) ∧
    IsPosDef (euclDot k) ∧
    HasNonnegRicci (fun _ _ : Fin k → ℝ => 0) ∧
    IsShrinkingSoliton lam (euclDot k) (fun _ _ => 0) (fun u v => lam * euclDot k u v) ∧
    (∀ x : Fin k → ℝ,
      0 + euclDot k (lam • x) (lam • x) - 2 * lam * gaussianPotential k lam x = 0) := by
  have hsymm : IsSymmBilinear (euclDot k) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [euclDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · intro c x y
      simp only [euclDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← eucl_mul_sum]
    · intro x y
      simp only [euclDot]
      congr 1
      ext i
      exact mul_comm (x i) (y i)
  have hpos : IsPosDef (euclDot k) := by
    intro x hx
    have hgen : ∀ (s : Finset (Fin k)),
        0 ≤ ∑ i ∈ s, x i * x i ∧ ((∑ i ∈ s, x i * x i) = 0 → ∀ i ∈ s, x i * x i = 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha0 : 0 ≤ x a * x a := mul_self_nonneg (x a)
        rw [Finset.sum_insert ha]
        refine ⟨add_nonneg ha0 ih.1, ?_⟩
        intro hsum i hi
        have hzero : x a * x a = 0 ∧ ∑ j ∈ s, x j * x j = 0 :=
          (add_eq_zero_iff_of_nonneg ha0 ih.1).mp hsum
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hzero.1
        · exact ih.2 hzero.2 i his
    have hs := hgen Finset.univ
    by_contra hle
    have hle' : euclDot k x x ≤ 0 := le_of_not_gt hle
    have heq : euclDot k x x = 0 := le_antisymm hle' hs.1
    apply hx
    funext i
    exact mul_self_eq_zero.mp (hs.2 heq i (Finset.mem_univ i))
  refine ⟨hsymm, hpos, fun _ => le_refl 0, ⟨hlam, fun u v => zero_add _⟩, ?_⟩
  intro x
  simp only [gaussianPotential, euclDot, Pi.smul_apply, smul_eq_mul, zero_add]
  have h1 : (∑ i : Fin k, (lam * x i) * (lam * x i)) =
      lam * lam * (∑ i : Fin k, x i * x i) := by
    rw [eucl_mul_sum]
    congr 1
    ext i
    rw [mul_assoc, mul_assoc, mul_left_comm (x i) lam (x i), ← mul_assoc]
  rw [h1]
  have h2 : 2 * lam * (lam / 2 * ∑ i : Fin k, x i * x i) =
      lam * lam * ∑ i : Fin k, x i * x i := by
    rw [← mul_assoc (2 * lam) (lam / 2), mul_comm (2 * lam) (lam / 2),
      ← mul_assoc (lam / 2) 2 lam, div_mul_cancel₀ lam two_ne_zero]
  rw [h2, sub_self]

-- =========================================================================
-- Part 4: Explicit non-Einstein Ric >= 0 product counterexample (R^2 x R^1)
-- =========================================================================

private lemma non_einstein_counterexample (lam : ℝ) (hlam : 0 < lam) :
    let gP := prodBilinear stdR2Dot (euclDot 1)
    let ricP := prodBilinear (nonEinsteinRic lam) (fun _ _ : Fin 1 → ℝ => 0)
    let hessP := prodBilinear (nonEinsteinHess lam) (fun u v : Fin 1 → ℝ => lam * euclDot 1 u v)
    IsPosDef gP ∧
    HasNonnegRicci ricP ∧
    IsShrinkingSoliton lam gP ricP hessP ∧
    (∃ v_flat : (ℝ × ℝ) × (Fin 1 → ℝ), v_flat ≠ 0 ∧ ricP v_flat v_flat = 0) ∧
    (∃ v_pos : (ℝ × ℝ) × (Fin 1 → ℝ),
      0 < ricP v_pos v_pos ∧ ricP v_pos v_pos < lam * gP v_pos v_pos) ∧
    ¬ HasEinsteinProductRicci lam gP ricP := by
  intro gP ricP hessP
  have hsymmR2 : IsSymmBilinear stdR2Dot := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [stdR2Dot, Prod.fst_add, Prod.snd_add, add_mul]
      ac_rfl
    · intro c x y
      simp only [stdR2Dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, mul_assoc]
    · intro x y
      simp only [stdR2Dot, mul_comm]
  have hsymmRic : IsSymmBilinear (nonEinsteinRic lam) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [nonEinsteinRic, Prod.fst_add, Prod.snd_add, add_mul, mul_add]
      ac_rfl
    · intro c x y
      simp only [nonEinsteinRic, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add]
      congr 1 <;> ac_rfl
    · intro x y
      simp only [nonEinsteinRic]
      congr 1 <;> [rw [mul_comm x.1 y.1]; rw [mul_comm x.2 y.2]]
  have hsymmHess : IsSymmBilinear (nonEinsteinHess lam) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [nonEinsteinHess, Prod.fst_add, Prod.snd_add, add_mul, mul_add]
      simp only [sub_eq_add_neg, neg_add]
      ac_rfl
    · intro c x y
      simp only [nonEinsteinHess, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_sub]
      congr 1 <;> ac_rfl
    · intro x y
      simp only [nonEinsteinHess]
      congr 1 <;> [rw [mul_comm x.1 y.1]; rw [mul_comm x.2 y.2]]
  have hpdR2 : IsPosDef stdR2Dot := by
    rintro ⟨a, b⟩ hab
    simp only [stdR2Dot]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hab (Prod.ext ha hb)
      rw [ha, zero_mul, zero_add]
      exact mul_self_pos.mpr hb
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg b)
  have hnnR2 : HasNonnegRicci (nonEinsteinRic lam) := by
    rintro ⟨a, b⟩
    simp only [nonEinsteinRic]
    have h1 : 0 ≤ (lam / 2) * (a * a) :=
      mul_nonneg (div_nonneg (le_of_lt hlam) (by norm_num)) (mul_self_nonneg a)
    have h2 : 0 ≤ (3 * lam / 2) * (b * b) :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (le_of_lt hlam)) (by norm_num))
        (mul_self_nonneg b)
    exact add_nonneg h1 h2
  have hsolR2 : IsShrinkingSoliton lam stdR2Dot (nonEinsteinRic lam) (nonEinsteinHess lam) := by
    refine ⟨hlam, ?_⟩
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [nonEinsteinRic, nonEinsteinHess, stdR2Dot]
    have hhalf : lam / 2 + lam / 2 = lam := add_halves lam
    have hthree : 3 * lam / 2 - lam / 2 = lam := by
      have hnum : (3 : ℝ) = 2 + 1 := by exact_mod_cast (rfl : (3 : ℕ) = 2 + 1)
      rw [← sub_div, hnum, add_mul, one_mul, add_sub_cancel_right]
      exact mul_div_cancel_left₀ lam two_ne_zero
    calc (lam / 2) * (x₁ * y₁) + (3 * lam / 2) * (x₂ * y₂) +
          ((lam / 2) * (x₁ * y₁) - (lam / 2) * (x₂ * y₂))
        = (lam / 2 + lam / 2) * (x₁ * y₁) + (3 * lam / 2 - lam / 2) * (x₂ * y₂) := by
          rw [add_mul, sub_mul]
          simp only [sub_eq_add_neg]
          ac_rfl
      _ = lam * (x₁ * y₁ + x₂ * y₂) := by rw [hhalf, hthree, mul_add]
  have hgauss := gaussian_shrinker_explicit 1 lam hlam
  have hsymmZero : IsSymmBilinear (fun _ _ : Fin 1 → ℝ => (0 : ℝ)) :=
    ⟨fun _ _ _ => (add_zero 0).symm, fun _ _ _ => (mul_zero _).symm, fun _ _ => rfl⟩
  have hsymmLam : IsSymmBilinear (fun u v : Fin 1 → ℝ => lam * euclDot 1 u v) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ y; simp only [hgauss.1.1, mul_add]
    · intro c x y; simp only [hgauss.1.2.1, mul_left_comm]
    · intro x y; simp only [hgauss.1.2.2]
  have hprod := product_soliton_theorem (ℝ × ℝ) (Fin 1 → ℝ) lam
    stdR2Dot (nonEinsteinRic lam) (nonEinsteinHess lam)
    (euclDot 1) (fun _ _ => 0) (fun u v => lam * euclDot 1 u v)
    hsymmR2 hsymmRic hsymmHess hgauss.1 hsymmZero hsymmLam
    hpdR2 hgauss.2.1 hnnR2 hgauss.2.2.1 hsolR2 hgauss.2.2.2.1
  refine ⟨hprod.2.1, hprod.2.2.1, hprod.2.2.2.1, ?_, ?_, ?_⟩
  · refine ⟨((0, 0), fun _ => 1), ?_, ?_⟩
    · intro h
      have h2 := congrFun (congrArg Prod.snd h) 0
      exact one_ne_zero h2
    · simp [ricP, prodBilinear, nonEinsteinRic]
  · refine ⟨((1, 0), fun _ => 0), ?_⟩
    simp only [ricP, gP, prodBilinear, nonEinsteinRic, stdR2Dot, euclDot, Finset.sum_const,
      nsmul_zero, mul_zero, add_zero, mul_one]
    refine ⟨half_pos hlam, ?_⟩
    exact half_lt_self hlam
  · apply hprod.2.2.2.2
    refine ⟨(1, 0), ?_, ?_⟩
    · simp only [nonEinsteinRic, mul_one, mul_zero, add_zero]
      exact ne_of_gt (half_pos hlam)
    · simp only [nonEinsteinRic, stdR2Dot, mul_one, mul_zero, add_zero]
      exact ne_of_lt (half_lt_self hlam)

theorem OMA.solution : type_of% @OMA.S_mo_162697.main :=
  ⟨hamilton_conservation, product_soliton_theorem, gaussian_shrinker_explicit,
    non_einstein_counterexample⟩
