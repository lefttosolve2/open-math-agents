import OMAStatements.S_mo_348835

open OMA.S_mo_348835

namespace OMA.P_mo_348835

-- ============================================================================
-- Section 0: Shared Finite-Sum Derivative & Differential Grönwall Lemmas
-- ============================================================================

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i t) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    have ha' : HasDerivAt (f a) (f' a t) t := h a (Finset.mem_insert_self a s)
    have hs' : HasDerivAt (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i t) t :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have heq : (fun τ => ∑ i ∈ insert a s, f i τ) = (fun τ => f a τ + ∑ i ∈ s, f i τ) := by
      ext τ
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact ha'.fun_add hs'

private theorem gronwall_le (g g' : ℝ → ℝ) (α : ℝ)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hle : ∀ t : ℝ, 0 ≤ t → g' t ≤ α * g t) :
    ∀ t : ℝ, 0 ≤ t → g t ≤ Real.exp (α * t) * g 0 := by
  let h : ℝ → ℝ := fun t => Real.exp (-α * t) * g t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (Real.exp (-α * t) * (g' t - α * g t)) t := by
    intro t
    have hexp : HasDerivAt (fun τ => Real.exp (-α * τ)) (Real.exp (-α * t) * (-α)) t := by
      have hlin : HasDerivAt (fun τ => -α * τ) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      simpa using hlin.exp
    exact (hexp.fun_mul (hd t)).congr_deriv (by ring)
  have hcont : ContinuousOn h (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ h (interior (Set.Ici (0 : ℝ))) := fun t _ =>
    (hh_deriv t).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv h t ≤ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hh_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr (hle t ht0))
  have hanti : AntitoneOn h (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hnonpos
  intro t ht
  have hle0 : h t ≤ h 0 := hanti (le_refl (0 : ℝ)) ht ht
  have h0_val : h 0 = g 0 := by simp [h]
  rw [h0_val] at hle0
  have hmul_pos := mul_le_mul_of_nonneg_left hle0 (le_of_lt (Real.exp_pos (α * t)))
  have hcancel : Real.exp (α * t) * h t = g t := by
    simp only [h, ← mul_assoc, ← Real.exp_add]
    have hzero : α * t + -α * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul_pos

-- ============================================================================
-- Section 1: Part 1 — Global Lipschitz & Quadratic Growth from Bounded F'
-- ============================================================================

private theorem part1_lipschitz_growth (F F' : ℝ → ℝ) (L : ℝ)
    (_hL : 0 ≤ L)
    (hF : ∀ s : ℝ, HasDerivAt F (F' s) s)
    (hbd : ∀ s : ℝ, |F' s| ≤ L) :
    (∀ x y : ℝ, |F x - F y| ≤ L * |x - y|) ∧
    (∀ x : ℝ, (F x) ^ 2 ≤ 2 * (F 0) ^ 2 + 2 * L ^ 2 * x ^ 2) := by
  have hlip : ∀ x y : ℝ, |F x - F y| ≤ L * |x - y| := by
    have hlt : ∀ a b : ℝ, a < b → |F b - F a| ≤ L * (b - a) := by
      intro a b hab
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F F' hab
        (fun s _ => (hF s).continuousAt.continuousWithinAt)
        (fun s _ => hF s)
      have hba : 0 < b - a := sub_pos.mpr hab
      have heq : F b - F a = F' c * (b - a) := by
        rw [hc, div_mul_cancel₀ _ (ne_of_gt hba)]
      rw [heq, abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right (hbd c) (le_of_lt hba)
    intro x y
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [abs_sub_comm (F x) (F y), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]
      exact hlt x y hxy
    · simp
    · rw [abs_of_pos (sub_pos.mpr hyx)]
      exact hlt y x hyx
  refine ⟨hlip, ?_⟩
  intro x
  have h1 : |F x - F 0| ≤ L * |x| := by simpa using hlip x 0
  have h2 : |F x| ≤ |F 0| + L * |x| := by
    have htri := abs_add_le (F x - F 0) (F 0)
    have hsub : F x - F 0 + F 0 = F x := by ring
    rw [hsub] at htri
    linarith
  have hsq1 : (F x) ^ 2 ≤ (|F 0| + L * |x|) ^ 2 := by
    rw [← sq_abs (F x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hsq2 : (|F 0| + L * |x|) ^ 2 ≤ 2 * |F 0| ^ 2 + 2 * (L * |x|) ^ 2 := by
    nlinarith [sq_nonneg (|F 0| - L * |x|)]
  have h3 : 2 * |F 0| ^ 2 + 2 * (L * |x|) ^ 2 = 2 * (F 0) ^ 2 + 2 * L ^ 2 * x ^ 2 := by
    rw [sq_abs, mul_pow, sq_abs]
    ring
  linarith

-- ============================================================================
-- Section 2: Part 2 — First Galerkin Energy Estimate (L∞(L²) ∩ L²(H¹₀))
-- ============================================================================

private theorem part2_first_energy (M : ℕ) (lam : Fin M → ℝ) (u u' F : Fin M → ℝ → ℝ)
    (C₀ C₁ : ℝ)
    (hlam : ∀ k : Fin M, 0 < lam k)
    (_hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hu : ∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t)
    (hpde : ∀ (k : Fin M) (t : ℝ), u' k t + lam k * u k t = F k t)
    (hgrow : ∀ t : ℝ, 0 ≤ t → l2NormSq (fun k => F k t) ≤ C₀ + C₁ * l2NormSq (fun k => u k t)) :
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun τ => l2NormSq (fun k => u k τ))
        (∑ k : Fin M, 2 * u k t * u' k t) t ∧
      (∑ k : Fin M, 2 * u k t * u' k t) + 2 * h1NormSq lam (fun k => u k t) ≤
        C₀ + (1 + C₁) * l2NormSq (fun k => u k t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      l2NormSq (fun k => u k t) ≤
        Real.exp ((1 + C₁) * t) * l2NormSq (fun k => u k 0) +
          (C₀ / (1 + C₁)) * (Real.exp ((1 + C₁) * t) - 1)) := by
  have hE_deriv : ∀ t : ℝ, HasDerivAt (fun τ => l2NormSq (fun k => u k τ))
      (∑ k : Fin M, 2 * u k t * u' k t) t := by
    intro t
    refine hasDerivAt_finset_sum Finset.univ
      (fun k τ => (u k τ) ^ 2) (fun k τ => 2 * u k τ * u' k τ) t ?_
    intro k _
    have h := (hu k t).fun_pow 2
    simp only [Nat.cast_ofNat] at h
    exact h.congr_deriv (by ring)
  have hineq : ∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin M, 2 * u k t * u' k t) + 2 * h1NormSq lam (fun k => u k t) ≤
        C₀ + (1 + C₁) * l2NormSq (fun k => u k t) := by
    intro t ht
    have hsum_le : (∑ k : Fin M, 2 * u k t * u' k t) + 2 * h1NormSq lam (fun k => u k t) ≤
        l2NormSq (fun k => u k t) + l2NormSq (fun k => F k t) := by
      simp only [h1NormSq, l2NormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hdu : u' k t = F k t - lam k * u k t := by linarith [hpde k t]
      rw [hdu]
      nlinarith [sq_nonneg (u k t - F k t)]
    have hg := hgrow t ht
    linarith
  refine ⟨fun t ht => ⟨hE_deriv t, hineq t ht⟩, ?_⟩
  intro t ht
  have hpos : 0 < 1 + C₁ := by linarith
  have hne : 1 + C₁ ≠ 0 := ne_of_gt hpos
  let g : ℝ → ℝ := fun τ => l2NormSq (fun k => u k τ) + C₀ / (1 + C₁)
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g (∑ k : Fin M, 2 * u k τ * u' k τ) τ := fun τ =>
    (hE_deriv τ).add_const (C₀ / (1 + C₁))
  have hg_ineq : ∀ τ : ℝ, 0 ≤ τ →
      (∑ k : Fin M, 2 * u k τ * u' k τ) ≤ (1 + C₁) * g τ := by
    intro τ hτ
    have hh1 : 0 ≤ h1NormSq lam (fun k => u k τ) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hlam k)) (sq_nonneg _)
    have h1 := hineq τ hτ
    have h2 : (1 + C₁) * g τ = (1 + C₁) * l2NormSq (fun k => u k τ) + C₀ := by
      simp only [g]
      field_simp [hne]
    linarith
  have hgr := gronwall_le g (fun τ => ∑ k : Fin M, 2 * u k τ * u' k τ) (1 + C₁)
    hg_deriv hg_ineq t ht
  simp only [g] at hgr
  linarith

-- ============================================================================
-- Section 3: Part 3 — Second Galerkin Energy Estimate (H¹₀, H², and u_t ∈ L²)
-- ============================================================================

private theorem part3_second_energy (M : ℕ) (lam : Fin M → ℝ) (u u' F : Fin M → ℝ → ℝ)
    (_hlam : ∀ k : Fin M, 0 < lam k)
    (hu : ∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t)
    (hu'_cont : ∀ k : Fin M, Continuous (u' k))
    (hF_cont : ∀ k : Fin M, Continuous (F k))
    (hpde : ∀ (k : Fin M) (t : ℝ), u' k t + lam k * u k t = F k t) :
    ∀ t : ℝ, 0 ≤ t →
      (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => u' k τ)) + h1NormSq lam (fun k => u k t) ≤
        h1NormSq lam (fun k => u k 0) + ∫ τ in (0 : ℝ)..t, l2NormSq (fun k => F k τ) ∧
      (∫ τ in (0 : ℝ)..t, h2NormSq lam (fun k => u k τ)) ≤
        2 * (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => F k τ)) +
        2 * (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => u' k τ)) := by
  have hu_cont : ∀ k : Fin M, Continuous (u k) := fun k =>
    continuous_iff_continuousAt.mpr fun τ => (hu k τ).continuousAt
  have hcont_u'sq : Continuous (fun τ => l2NormSq (fun k => u' k τ)) :=
    continuous_finsetSum Finset.univ fun k _ => (hu'_cont k).pow 2
  have hcont_Fsq : Continuous (fun τ => l2NormSq (fun k => F k τ)) :=
    continuous_finsetSum Finset.univ fun k _ => (hF_cont k).pow 2
  have hcont_h2 : Continuous (fun τ => h2NormSq lam (fun k => u k τ)) :=
    continuous_finsetSum Finset.univ fun k _ => (continuous_const.mul (hu_cont k)).pow 2
  have hH1_deriv : ∀ τ : ℝ, HasDerivAt (fun r => h1NormSq lam (fun k => u k r))
      (∑ k : Fin M, 2 * lam k * u k τ * u' k τ) τ := by
    intro τ
    refine hasDerivAt_finset_sum Finset.univ
      (fun k r => lam k * (u k r) ^ 2) (fun k r => 2 * lam k * u k r * u' k r) τ ?_
    intro k _
    have h := ((hu k τ).fun_pow 2).const_mul (lam k)
    simp only [Nat.cast_ofNat] at h
    exact h.congr_deriv (by ring)
  have hcont_H1' : Continuous (fun τ => ∑ k : Fin M, 2 * lam k * u k τ * u' k τ) :=
    continuous_finsetSum Finset.univ fun k _ =>
      ((continuous_const.mul (hu_cont k)).mul (hu'_cont k))
  intro t ht
  constructor
  · have hftc : (∫ τ in (0 : ℝ)..t, ∑ k : Fin M, 2 * lam k * u k τ * u' k τ) =
        h1NormSq lam (fun k => u k t) - h1NormSq lam (fun k => u k 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ => hH1_deriv τ) (hcont_H1'.intervalIntegrable 0 t)
    have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) t,
        l2NormSq (fun k => u' k τ) + (∑ k : Fin M, 2 * lam k * u k τ * u' k τ) ≤
          l2NormSq (fun k => F k τ) := by
      intro τ _
      simp only [l2NormSq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hlu : lam k * u k τ = F k τ - u' k τ := by linarith [hpde k τ]
      have h1 : 2 * lam k * u k τ * u' k τ = 2 * (F k τ - u' k τ) * u' k τ := by linear_combination 2 * u' k τ * hlu
      rw [h1]
      nlinarith [sq_nonneg (F k τ - u' k τ)]
    have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
      ((hcont_u'sq.add hcont_H1').intervalIntegrable 0 t)
      (hcont_Fsq.intervalIntegrable 0 t) hpt
    simp only [Pi.add_apply] at hint_le
    rw [intervalIntegral.integral_add (hcont_u'sq.intervalIntegrable 0 t)
      (hcont_H1'.intervalIntegrable 0 t), hftc] at hint_le
    linarith
  · have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) t,
        h2NormSq lam (fun k => u k τ) ≤
          2 * l2NormSq (fun k => F k τ) + 2 * l2NormSq (fun k => u' k τ) := by
      intro τ _
      simp only [h2NormSq, l2NormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hlu : lam k * u k τ = F k τ - u' k τ := by linarith [hpde k τ]
      rw [hlu]
      nlinarith [sq_nonneg (F k τ + u' k τ)]
    have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
      (hcont_h2.intervalIntegrable 0 t)
      (((continuous_const.mul hcont_Fsq).add (continuous_const.mul hcont_u'sq)).intervalIntegrable 0 t)
      hpt
    simp only [Pi.add_apply, Pi.mul_apply] at hint_le
    rw [intervalIntegral.integral_add ((hcont_Fsq.const_mul 2).intervalIntegrable 0 t)
      ((hcont_u'sq.const_mul 2).intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    exact hint_le

-- ============================================================================
-- Section 4: Part 4 — L² Continuous Dependence & Uniqueness
-- ============================================================================

private theorem part4_uniqueness (M : ℕ) (lam : Fin M → ℝ)
    (u u' Fu v v' Fv : Fin M → ℝ → ℝ) (L : ℝ)
    (hlam : ∀ k : Fin M, 0 < lam k)
    (hL : 0 ≤ L)
    (hu : ∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t)
    (hv : ∀ (k : Fin M) (t : ℝ), HasDerivAt (v k) (v' k t) t)
    (hpde_u : ∀ (k : Fin M) (t : ℝ), u' k t + lam k * u k t = Fu k t)
    (hpde_v : ∀ (k : Fin M) (t : ℝ), v' k t + lam k * v k t = Fv k t)
    (hlip : ∀ t : ℝ, 0 ≤ t →
      l2NormSq (fun k => Fu k t - Fv k t) ≤ L ^ 2 * l2NormSq (fun k => u k t - v k t)) :
    (∀ t : ℝ, 0 ≤ t →
      l2NormSq (fun k => u k t - v k t) ≤
        Real.exp (2 * L * t) * l2NormSq (fun k => u k 0 - v k 0)) ∧
    ((∀ k : Fin M, u k 0 = v k 0) →
      ∀ (k : Fin M) (t : ℝ), 0 ≤ t → u k t = v k t) := by
  let w : Fin M → ℝ → ℝ := fun k τ => u k τ - v k τ
  let w' : Fin M → ℝ → ℝ := fun k τ => u' k τ - v' k τ
  let G : Fin M → ℝ → ℝ := fun k τ => Fu k τ - Fv k τ
  have hw_deriv : ∀ (k : Fin M) (τ : ℝ), HasDerivAt (w k) (w' k τ) τ := fun k τ =>
    (hu k τ).fun_sub (hv k τ)
  have hw_pde : ∀ (k : Fin M) (τ : ℝ), w' k τ + lam k * w k τ = G k τ := by
    intro k τ
    have h1 := hpde_u k τ
    have h2 := hpde_v k τ
    simp only [w, w', G]
    linarith
  have hE_deriv : ∀ τ : ℝ, HasDerivAt (fun r => l2NormSq (fun k => w k r))
      (∑ k : Fin M, 2 * w k τ * w' k τ) τ := by
    intro τ
    refine hasDerivAt_finset_sum Finset.univ
      (fun k r => (w k r) ^ 2) (fun k r => 2 * w k r * w' k r) τ ?_
    intro k _
    have h := (hw_deriv k τ).fun_pow 2
    simp only [Nat.cast_ofNat] at h
    exact h.congr_deriv (by ring)
  have hE_ineq : ∀ τ : ℝ, 0 ≤ τ →
      (∑ k : Fin M, 2 * w k τ * w' k τ) ≤ 2 * L * l2NormSq (fun k => w k τ) := by
    intro τ hτ
    have hsplit : (∑ k : Fin M, 2 * w k τ * w' k τ) ≤ ∑ k : Fin M, 2 * w k τ * G k τ := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hdw : w' k τ = G k τ - lam k * w k τ := by linarith [hw_pde k τ]
      rw [hdw]
      have hpos : 0 ≤ lam k * (w k τ) ^ 2 := mul_nonneg (le_of_lt (hlam k)) (sq_nonneg _)
      nlinarith
    rcases eq_or_lt_of_le hL with rfl | hLpos
    · have hG0 : l2NormSq (fun k => G k τ) ≤ 0 := by simpa using hlip τ hτ
      have hG_each : ∀ k : Fin M, G k τ = 0 := by
        intro k
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin M)), 0 ≤ (G j τ) ^ 2 := fun j _ => sq_nonneg _
        have hle0 : (G k τ) ^ 2 ≤ 0 := le_trans (Finset.single_le_sum hnonneg (Finset.mem_univ k)) hG0
        have hsq0 : (G k τ) ^ 2 = 0 := le_antisymm hle0 (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      have hzero : (∑ k : Fin M, 2 * w k τ * G k τ) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hG_each k]
      linarith
    · have hyoung : L * (∑ k : Fin M, 2 * w k τ * G k τ) ≤
          L ^ 2 * l2NormSq (fun k => w k τ) + l2NormSq (fun k => G k τ) := by
        simp only [l2NormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hsq : 0 ≤ (L * w k τ - G k τ) ^ 2 := sq_nonneg _
        nlinarith
      have hlip_τ := hlip τ hτ
      have hmul_le : L * (∑ k : Fin M, 2 * w k τ * G k τ) ≤ L * (2 * L * l2NormSq (fun k => w k τ)) := by
        nlinarith
      have hcancel := le_of_mul_le_mul_left hmul_le hLpos
      linarith
  have hstab : ∀ t : ℝ, 0 ≤ t →
      l2NormSq (fun k => u k t - v k t) ≤
        Real.exp (2 * L * t) * l2NormSq (fun k => u k 0 - v k 0) :=
    gronwall_le (fun τ => l2NormSq (fun k => w k τ))
      (fun τ => ∑ k : Fin M, 2 * w k τ * w' k τ) (2 * L) hE_deriv hE_ineq
  refine ⟨hstab, ?_⟩
  intro hinit k t ht
  have h0 : l2NormSq (fun j => u j 0 - v j 0) = 0 := by
    simp only [l2NormSq]
    exact Finset.sum_eq_zero fun j _ => by simp [hinit j]
  have hle0 : l2NormSq (fun j => u j t - v j t) ≤ 0 := by
    have h := hstab t ht
    rw [h0, mul_zero] at h
    exact h
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin M)), 0 ≤ (u j t - v j t) ^ 2 := fun j _ => sq_nonneg _
  have hsq_le : (u k t - v k t) ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum hnonneg (Finset.mem_univ k)) hle0
  have hsq0 : (u k t - v k t) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end OMA.P_mo_348835

theorem OMA.solution : type_of% @OMA.S_mo_348835.main :=
  ⟨OMA.P_mo_348835.part1_lipschitz_growth,
   OMA.P_mo_348835.part2_first_energy,
   OMA.P_mo_348835.part3_second_energy,
   OMA.P_mo_348835.part4_uniqueness⟩
