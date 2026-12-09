import OMAStatements.S_mo_476863
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases

open Filter MeasureTheory OMA.S_mo_476863

namespace MO476863Proof

/-! ### Section 1: Uniqueness of the completed L-function and valid triple `(2, 5, 13)` -/

private lemma differentiable_nat_cpow_half {N : ℕ} (hN : 0 < N) :
    Differentiable ℂ (fun s : ℂ => (N : ℂ) ^ (s / 2)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hEq : (fun s : ℂ => (N : ℂ) ^ (s / 2)) =
      fun s : ℂ => Complex.exp (Complex.log (N : ℂ) * (s / 2)) := by
    ext s
    exact Complex.cpow_def_of_ne_zero hN0 (s / 2)
  rw [hEq]
  exact ((differentiable_id.div_const (2 : ℂ)).const_mul _).cexp

private lemma completedL_unique {A : ℤ} {N₁ N₂ : ℕ} {w₁ w₂ : ℤ} {Λ₁ Λ₂ : ℂ → ℂ}
    (h₁ : HasCompletedLFunction A N₁ w₁ Λ₁)
    (h₂ : HasCompletedLFunction A N₂ w₂ Λ₂)
    (hL2 : hasseWeilL A 2 ≠ 0) :
    N₁ = N₂ ∧ w₁ = w₂ ∧ Λ₁ = Λ₂ := by
  rcases h₁ with ⟨hN₁, hw₁, hd₁, heq₁, hfe₁⟩
  rcases h₂ with ⟨hN₂, hw₂, hd₂, heq₂, hfe₂⟩
  let F : ℂ → ℂ := fun s => (N₁ : ℂ) ^ (s / 2) * Λ₂ s - (N₂ : ℂ) ^ (s / 2) * Λ₁ s
  have hF_diff : Differentiable ℂ F :=
    ((differentiable_nat_cpow_half hN₁).mul hd₂).sub
      ((differentiable_nat_cpow_half hN₂).mul hd₁)
  have hF_an : AnalyticOnNhd ℂ F Set.univ := fun z _ =>
    hF_diff.analyticAt z
  have hopen : IsOpen {s : ℂ | (3 : ℝ) / 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | (3 : ℝ) / 2 < s.re} := by
    change (3 : ℝ) / 2 < (2 : ℂ).re; norm_num
  have hF_ev : F =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds hmem] with s hs
    simp only [F, Pi.zero_apply, heq₁ s hs, heq₂ s hs]
    ring
  have hF_zero : ∀ s : ℂ, F s = 0 := fun s =>
    hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) hF_ev (Set.mem_univ s)
  have hF0 : Λ₂ 0 = Λ₁ 0 := by
    have h := hF_zero 0
    simp only [F, zero_div, Complex.cpow_zero, one_mul, sub_eq_zero] at h
    exact h
  have hF2 : (N₁ : ℂ) * Λ₂ 2 = (N₂ : ℂ) * Λ₁ 2 := by
    have h := hF_zero 2
    simp only [F, div_self (two_ne_zero' ℂ), Complex.cpow_one, sub_eq_zero] at h
    exact h
  have hΛ1_2 : Λ₁ 2 ≠ 0 := by
    rw [heq₁ 2 hmem]
    have hN1c : (N₁ : ℂ) ^ ((2 : ℂ) / 2) ≠ 0 := by
      rw [div_self (two_ne_zero' ℂ), Complex.cpow_one]
      exact Nat.cast_ne_zero.mpr hN₁.ne'
    have hpic : (2 * (Real.pi : ℂ)) ^ (-(2 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
        Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hG2 : Complex.Gamma 2 ≠ 0 := by
      rw [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN1c hpic) hG2) hL2
  have hrel : (w₂ : ℂ) * (N₂ : ℂ) = (w₁ : ℂ) * (N₁ : ℂ) := by
    have h02 : (w₂ : ℂ) * Λ₂ 2 = (w₁ : ℂ) * Λ₁ 2 := by
      have a := hfe₂ 2; have b := hfe₁ 2
      rw [sub_self] at a b
      rw [← a, ← b, hF0]
    have hmul : (w₂ : ℂ) * ((N₁ : ℂ) * Λ₂ 2) = (w₁ : ℂ) * (N₁ : ℂ) * Λ₁ 2 := by
      calc (w₂ : ℂ) * ((N₁ : ℂ) * Λ₂ 2) = (N₁ : ℂ) * ((w₂ : ℂ) * Λ₂ 2) := by ring
        _ = (N₁ : ℂ) * ((w₁ : ℂ) * Λ₁ 2) := by rw [h02]
        _ = (w₁ : ℂ) * (N₁ : ℂ) * Λ₁ 2 := by ring
    rw [hF2, ← mul_assoc] at hmul
    exact mul_right_cancel₀ hΛ1_2 hmul
  have hrelZ : w₂ * (N₂ : ℤ) = w₁ * (N₁ : ℤ) := by
    exact_mod_cast hrel
  have hNw : N₁ = N₂ ∧ w₁ = w₂ := by
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;> omega
  refine ⟨hNw.1, hNw.2, funext fun s => ?_⟩
  have h := hF_zero s
  simp only [F, hNw.1, ← mul_sub] at h
  have hnc : (N₂ : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hN₂.ne')]
    exact Complex.exp_ne_zero _
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hnc)).symm

private lemma no_neg_root_no_pos_rank {A : ℤ} {N : ℕ} {Λ : ℂ → ℂ}
    (hΛ : HasCompletedLFunction A N 1 Λ)
    (hL2 : hasseWeilL A 2 ≠ 0)
    (hΛ1 : Λ 1 ≠ 0) :
    ¬ HasRootNumber A (-1) ∧ ∀ r : ℕ, HasAnalyticRank A r → r = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨N', Λ', h'⟩
    have hw := (completedL_unique hΛ h' hL2).2.1
    omega
  · rintro r ⟨N', w', Λ', G, h', _, _, hfac⟩
    have hEq := (completedL_unique hΛ h' hL2).2.2
    by_contra hr
    have h1 : Λ 1 = 0 := by
      rw [hEq, hfac 1, sub_self, zero_pow hr, zero_mul]
    exact hΛ1 h1

private lemma int_prime_squarefree {p : ℕ} (hp : Nat.Prime p) : Squarefree (p : ℤ) :=
  (Nat.prime_iff_prime_int.mp hp).squarefree

private lemma jacobiSym_eq_legendre {p : ℕ} [Fact (Nat.Prime p)] (a : ℤ) :
    jacobiSym a p = legendreSym p a := by
  simp [jacobiSym, Nat.primeFactorsList_prime (Fact.out : Nat.Prime p)]

private lemma prime_five : Nat.Prime 5 := by
  refine Nat.prime_def_lt'.mpr ⟨by norm_num, fun m hm1 hm2 => ?_⟩
  interval_cases m <;> omega

private lemma prime_thirteen : Nat.Prime 13 := by
  refine Nat.prime_def_lt'.mpr ⟨by norm_num, fun m hm1 hm2 => ?_⟩
  interval_cases m <;> omega

private lemma validTriple_2_5_13 : ValidTriple 2 5 13 :=
  ⟨int_prime_squarefree Nat.prime_two,
   int_prime_squarefree prime_five,
   int_prime_squarefree prime_thirteen,
   ⟨-2, 1, by norm_num⟩,
   ⟨-6, 1, by norm_num⟩,
   ⟨-5, 2, by norm_num⟩,
   by norm_num, by norm_num, by norm_num⟩

/-! ### Section 2: The Hecke character `ψ_m` on `GaussianInt` and its 2D Gauss sum -/

private def gToC (z : GaussianInt) : ℂ := ⟨(z.re : ℝ), (z.im : ℝ)⟩

private lemma gToC_zero : gToC 0 = 0 := by
  apply Complex.ext; · exact Int.cast_zero
  · exact Int.cast_zero

private lemma gToC_one : gToC 1 = 1 := by
  apply Complex.ext; · exact Int.cast_one
  · exact Int.cast_zero

private lemma gToC_mul (z w : GaussianInt) : gToC (z * w) = gToC z * gToC w := by
  apply Complex.ext
  · simp only [gToC, Complex.mul_re, Zsqrtd.re_mul]; push_cast; ring
  · simp only [gToC, Complex.mul_im, Zsqrtd.im_mul]; push_cast; ring

private lemma gToC_star (z : GaussianInt) : gToC (star z) = star (gToC z) := by
  apply Complex.ext
  · rfl
  · exact Int.cast_neg z.im

private def gNormNat (z : GaussianInt) : ℕ := z.re.natAbs ^ 2 + z.im.natAbs ^ 2

private lemma gNormNat_cast (z : GaussianInt) :
    (gNormNat z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  simp [gNormNat]

private lemma gNormNat_eq_norm (z : GaussianInt) : (gNormNat z : ℤ) = z.norm := by
  rw [gNormNat_cast]; simp [Zsqrtd.norm]; ring

private lemma gNormNat_mul (z w : GaussianInt) :
    gNormNat (z * w) = gNormNat z * gNormNat w := by
  have h : ((gNormNat (z * w) : ℕ) : ℤ) = ((gNormNat z * gNormNat w : ℕ) : ℤ) := by
    rw [Nat.cast_mul, gNormNat_eq_norm, gNormNat_eq_norm, gNormNat_eq_norm, Zsqrtd.norm_mul]
  exact_mod_cast h

private lemma gToC_mul_star (z : GaussianInt) :
    gToC z * gToC (star z) = (gNormNat z : ℂ) := by
  rw [show (gNormNat z : ℂ) = ((gNormNat z : ℤ) : ℂ) by norm_cast, gNormNat_cast]
  apply Complex.ext
  · change (z.re : ℝ) * (z.re : ℝ) - (z.im : ℝ) * ((-(z.im) : ℤ) : ℝ) = ((z.re ^ 2 +
      z.im ^ 2 : ℤ) : ℝ); push_cast; ring
  · change (z.re : ℝ) * ((-(z.im) : ℤ) : ℝ) + (z.im : ℝ) * (z.re : ℝ) = 0; push_cast; ring

private lemma norm_gToC_sq (z : GaussianInt) : ‖gToC z‖ ^ 2 = (gNormNat z : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h : (gNormNat z : ℝ) = ((gNormNat z : ℤ) : ℝ) := by norm_cast
  rw [h, gNormNat_cast]; push_cast
  change (z.re : ℝ) * (z.re : ℝ) + (z.im : ℝ) * (z.im : ℝ) = _
  ring

private def IsPrimary (z : GaussianInt) : Prop :=
  z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1

private lemma isPrimary_mul {z w : GaussianInt} (hz : IsPrimary z) (hw : IsPrimary w) :
    IsPrimary (z * w) := by
  rcases hz with ⟨hz1, hz2, hz3⟩
  rcases hw with ⟨hw1, hw2, hw3⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  · obtain ⟨u, hu⟩ : ∃ u, z.im = 2 * u := ⟨z.im / 2, by omega⟩
    rw [hu, show z.re * w.re + -1 * (2 * u) * w.im = z.re * w.re + 2 * (-(u * w.im)) by ring,
      Int.add_mul_emod_self_left, Int.mul_emod, hz1, hw1]; norm_num
  · rw [Int.add_emod, Int.mul_emod z.re w.im, hw2, Int.mul_emod z.im w.re, hz2]; norm_num
  · have : (z.re * w.re + -1 * z.im * w.im + (z.re * w.im + z.im * w.re)) =
        (z.re + z.im) * (w.re + w.im) - 2 * z.im * w.im := by ring
    rw [this]
    have h1 : (z.re + z.im) * (w.re + w.im) % 4 = 1 := by
      rw [Int.mul_emod, hz3, hw3]; norm_num
    have h2 : (2 * z.im * w.im) % 4 = 0 := by
      obtain ⟨u, hu⟩ : ∃ u, z.im = 2 * u := ⟨z.im / 2, by omega⟩
      rw [show 2 * z.im * w.im = 4 * (u * w.im) by rw [hu]; ring]; omega
    omega

/-- Fourth-root-of-unity power `(-I)^k` for `k : ℤ` (periodic mod `4`). -/
private def negIPow (k : ℤ) : ℂ :=
  if k % 4 = 0 then 1
  else if k % 4 = 1 then -Complex.I
  else if k % 4 = 2 then -1
  else Complex.I

private lemma negIPow_add (a b : ℤ) : negIPow (a + b) = negIPow a * negIPow b := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  unfold negIPow
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    (have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Int.add_emod a b 4
     rw [ha, hb] at hab
     simp [ha, hb, hab])

private lemma negIPow_neg (a : ℤ) : negIPow (-a) = star (negIPow a) := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  unfold negIPow
  rcases ha with ha | ha | ha | ha <;>
    (have hn : (-a) % 4 = (4 - a % 4) % 4 := by omega
     rw [ha] at hn
     simp [ha, hn])

private lemma norm_negIPow (a : ℤ) : ‖negIPow a‖ = 1 := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  unfold negIPow
  rcases ha with ha | ha | ha | ha <;> simp [ha]

/-- The finite-order character `χ₀` of conductor `8` on `GaussianInt`. -/
private def chi0 (z : GaussianInt) : ℂ :=
  if z.re % 2 = 1 ∧ z.im % 2 = 0 then
    if (z.re + z.im) % 4 = 1 then negIPow (z.im / 2)
    else -negIPow ((-z.im) / 2)
  else if z.re % 2 = 0 ∧ z.im % 2 = 1 then
    if (-z.im + z.re) % 4 = 1 then Complex.I * negIPow (z.re / 2)
    else -Complex.I * negIPow ((-z.re) / 2)
  else 0

private lemma chi0_of_primary {z : GaussianInt} (hz : IsPrimary z) :
    chi0 z = negIPow (z.im / 2) := by
  rcases hz with ⟨h1, h2, h3⟩
  simp [chi0, h1, h2, h3]

private lemma chi0_primary_mul {z w : GaussianInt} (hz : IsPrimary z) (hw : IsPrimary w) :
    chi0 (z * w) = chi0 z * chi0 w := by
  rw [chi0_of_primary (isPrimary_mul hz hw), chi0_of_primary hz, chi0_of_primary hw,
    ← negIPow_add]
  rcases hz with ⟨hz1, hz2, hz3⟩
  rcases hw with ⟨hw1, hw2, hw3⟩
  have hmod : ((z * w).im / 2) % 4 = (z.im / 2 + w.im / 2) % 4 := by
    simp only [Zsqrtd.im_mul]
    obtain ⟨a, ha⟩ : ∃ a, z.im = 2 * a := ⟨z.im / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, w.im = 2 * b := ⟨w.im / 2, by omega⟩
    have hdiv1 : (z.re * (2 * b) + 2 * a * w.re) / 2 = z.re * b + a * w.re := by
      rw [show z.re * (2 * b) + 2 * a * w.re = 2 * (z.re * b + a * w.re) by ring]; omega
    rw [ha, hb, hdiv1, show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega]
    have hzr : z.re % 4 = (1 - 2 * a) % 4 := by omega
    have hwr : w.re % 4 = (1 - 2 * b) % 4 := by omega
    have : (z.re * b + a * w.re - (a + b)) % 4 = 0 := by
      have hsub : z.re * b + a * w.re - (a + b) = (z.re - 1) * b + a * (w.re - 1) := by ring
      rw [hsub]
      have ha4 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb4 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4
      · have h1 : (z.re - 1) % 4 = 0 := by omega
        have h2 : (w.re - 1) % 4 = 0 := by omega
        have : 4 ∣ (z.re - 1) * b + a * (w.re - 1) :=
          dvd_add (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h1) b)
            (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h2) a)
        exact Int.emod_eq_zero_of_dvd this
      · have h1 : (z.re - 1) % 4 = 0 := by omega
        have h2 : a % 2 = 0 ∧ (w.re - 1) % 2 = 0 := by omega
        have : 4 ∣ a * (w.re - 1) := by
          obtain ⟨u, rfl⟩ : ∃ u, a = 2 * u := ⟨a / 2, by omega⟩
          obtain ⟨v, hv⟩ : ∃ v, w.re - 1 = 2 * v := ⟨(w.re - 1) / 2, by omega⟩
          exact ⟨u * v, by rw [hv]; ring⟩
        exact Int.emod_eq_zero_of_dvd
          (dvd_add (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h1) b) this)
      · have h2 : (w.re - 1) % 4 = 0 := by omega
        have : 4 ∣ (z.re - 1) * b := by
          obtain ⟨u, hu⟩ : ∃ u, z.re - 1 = 2 * u := ⟨(z.re - 1) / 2, by omega⟩
          obtain ⟨v, rfl⟩ : ∃ v, b = 2 * v := ⟨b / 2, by omega⟩
          exact ⟨u * v, by rw [hu]; ring⟩
        exact Int.emod_eq_zero_of_dvd
          (dvd_add this (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h2) a))
      · obtain ⟨u, hu⟩ : ∃ u, z.re - 1 = 4 * u + 2 := ⟨(z.re - 3) / 4, by omega⟩
        obtain ⟨v, hv⟩ : ∃ v, w.re - 1 = 4 * v + 2 := ⟨(w.re - 3) / 4, by omega⟩
        have : (z.re - 1) * b + a * (w.re - 1) = 4 * (u * b + a * v) + 2 * (a + b) := by
          rw [hu, hv]; ring
        rw [this]; omega
    omega
  unfold negIPow
  rw [hmod]

private lemma chi0_periodic (z : GaussianInt) (a b : ℤ) :
    chi0 ⟨z.re + 8 * a, z.im + 8 * b⟩ = chi0 z := by
  have h1 : (z.re + 8 * a) % 2 = z.re % 2 := by omega
  have h2 : (z.im + 8 * b) % 2 = z.im % 2 := by omega
  have h3 : (z.re + 8 * a + (z.im + 8 * b)) % 4 = (z.re + z.im) % 4 := by omega
  have h4 : (-(z.im + 8 * b) + (z.re + 8 * a)) % 4 = (-z.im + z.re) % 4 := by omega
  have h5 : ((z.im + 8 * b) / 2) % 4 = (z.im / 2) % 4 := by omega
  have h6 : ((-(z.im + 8 * b)) / 2) % 4 = ((-z.im) / 2) % 4 := by omega
  have h7 : ((z.re + 8 * a) / 2) % 4 = (z.re / 2) % 4 := by omega
  have h8 : ((-(z.re + 8 * a)) / 2) % 4 = ((-z.re) / 2) % 4 := by omega
  unfold chi0 negIPow
  simp only [h1, h2, h3, h4, h5, h6, h7, h8]

private lemma chi0_mod8 (z w : GaussianInt) (hre : z.re % 8 = w.re % 8)
    (him : z.im % 8 = w.im % 8) : chi0 z = chi0 w := by
  have hz : z = ⟨w.re + 8 * ((z.re - w.re) / 8), w.im + 8 * ((z.im - w.im) / 8)⟩ := by
    ext <;> dsimp <;> omega
  rw [hz, chi0_periodic]

private def gI : GaussianInt := ⟨0, 1⟩

private lemma chi0_mul_gI (z : GaussianInt) : chi0 (gI * z) = -Complex.I * chi0 z := by
  have hgz : gI * z = ⟨-z.im, z.re⟩ := by ext <;> simp [gI]
  rw [hgz]; unfold chi0; dsimp
  by_cases h1 : z.re % 2 = 1 ∧ z.im % 2 = 0
  · have ha : ¬ ((-z.im) % 2 = 1 ∧ z.re % 2 = 0) := by omega
    have hb : (-z.im) % 2 = 0 ∧ z.re % 2 = 1 := by omega
    rw [if_pos h1, if_neg ha, if_pos hb]
    by_cases hc : (z.re + z.im) % 4 = 1
    · rw [if_pos hc, if_neg (by omega : ¬ ((-z.re + -z.im) % 4 = 1))]; ring
    · rw [if_neg hc, if_pos (by omega : (-z.re + -z.im) % 4 = 1)]; ring
  · by_cases h2 : z.re % 2 = 0 ∧ z.im % 2 = 1
    · have ha : (-z.im) % 2 = 1 ∧ z.re % 2 = 0 := by omega
      rw [if_neg h1, if_pos h2, if_pos ha]
      by_cases hc : (-z.im + z.re) % 4 = 1
      · rw [if_pos hc, if_pos hc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      · rw [if_neg hc, if_neg hc]; simp [← mul_assoc]
    · rw [if_neg h1, if_neg h2,
        if_neg (by omega : ¬ ((-z.im) % 2 = 1 ∧ z.re % 2 = 0)),
        if_neg (by omega : ¬ ((-z.im) % 2 = 0 ∧ z.re % 2 = 1)), mul_zero]

private lemma exists_primary_assoc {z : GaussianInt} (hodd : gNormNat z % 2 = 1) :
    ∃ k : Fin 4, IsPrimary (gI ^ (k : ℕ) * z) := by
  have hoddZ : (z.re ^ 2 + z.im ^ 2) % 2 = 1 := by
    rw [← gNormNat_cast]; exact_mod_cast hodd
  have hpar : (z.re % 2 = 1 ∧ z.im % 2 = 0) ∨ (z.re % 2 = 0 ∧ z.im % 2 = 1) := by
    have hr : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
    have hi : z.im % 2 = 0 ∨ z.im % 2 = 1 := by omega
    rcases hr with hr | hr <;> rcases hi with hi | hi
    · exfalso
      have : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by
        obtain ⟨a, ha⟩ : ∃ a, z.re = 2 * a := ⟨z.re / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b := ⟨z.im / 2, by omega⟩
        rw [ha, hb, show (2 * a) ^ 2 + (2 * b) ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2) by ring]; omega
      omega
    · exact Or.inr ⟨hr, hi⟩
    · exact Or.inl ⟨hr, hi⟩
    · exfalso
      have : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by
        obtain ⟨a, ha⟩ : ∃ a, z.re = 2 * a + 1 := ⟨(z.re - 1) / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b + 1 := ⟨(z.im - 1) / 2, by omega⟩
        rw [ha, hb, show (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 +
          2 * b + 1) by ring]; omega
      omega
  rcases hpar with ⟨hr, hi⟩ | ⟨hr, hi⟩
  · by_cases hc : (z.re + z.im) % 4 = 1
    · exact ⟨0, by simp only [Fin.val_zero, pow_zero, one_mul]; exact ⟨hr, hi, hc⟩⟩
    · refine ⟨2, ?_⟩
      have hsq : gI ^ (2 : ℕ) * z = -z := by ext <;> simp [gI, sq]
      change IsPrimary (gI ^ (2 : ℕ) * z); rw [hsq]; exact ⟨by dsimp; omega, by dsimp; omega,
        by dsimp; omega⟩
  · by_cases hc : (-z.im + z.re) % 4 = 1
    · refine ⟨1, ?_⟩
      have h1z : gI ^ (1 : ℕ) * z = ⟨-z.im, z.re⟩ := by ext <;> simp [gI]
      change IsPrimary (gI ^ (1 : ℕ) * z); rw [h1z]
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · refine ⟨3, ?_⟩
      have hcb : gI ^ (3 : ℕ) * z = ⟨z.im, -z.re⟩ := by ext <;> simp [gI, pow_succ]
      change IsPrimary (gI ^ (3 : ℕ) * z); rw [hcb]
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

private lemma chi0_mul_gI_pow (k : ℕ) (z : GaussianInt) :
    chi0 (gI ^ k * z) = (-Complex.I) ^ k * chi0 z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, chi0_mul_gI, ih, pow_succ', mul_assoc]

private lemma chi0_eq_zero_of_even {z : GaussianInt} (hev : gNormNat z % 2 = 0) :
    chi0 z = 0 := by
  have hevZ : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by
    rw [← gNormNat_cast]; exact_mod_cast hev
  have h1 : ¬ (z.re % 2 = 1 ∧ z.im % 2 = 0) := by
    rintro ⟨hr, hi⟩
    obtain ⟨a, ha⟩ : ∃ a, z.re = 2 * a + 1 := ⟨(z.re - 1) / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b := ⟨z.im / 2, by omega⟩
    have : z.re ^ 2 + z.im ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2) + 1 := by rw [ha, hb]; ring
    omega
  have h2 : ¬ (z.re % 2 = 0 ∧ z.im % 2 = 1) := by
    rintro ⟨hr, hi⟩
    obtain ⟨a, ha⟩ : ∃ a, z.re = 2 * a := ⟨z.re / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b + 1 := ⟨(z.im - 1) / 2, by omega⟩
    have : z.re ^ 2 + z.im ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2 + 2 * b) + 1 := by rw [ha, hb]; ring
    omega
  unfold chi0; rw [if_neg h1, if_neg h2]

private lemma chi0_one : chi0 1 = 1 := by
  have hp : IsPrimary 1 := by simp [IsPrimary]
  rw [chi0_of_primary hp]; simp [negIPow]

private lemma chi0_mul (z w : GaussianInt) : chi0 (z * w) = chi0 z * chi0 w := by
  by_cases hz : gNormNat z % 2 = 1
  · by_cases hw : gNormNat w % 2 = 1
    · obtain ⟨j, hj⟩ := exists_primary_assoc hz
      obtain ⟨k, hk⟩ := exists_primary_assoc hw
      have hmul := chi0_primary_mul hj hk
      rw [show gI ^ (j : ℕ) * z * (gI ^ (k : ℕ) * w) = gI ^ ((j : ℕ) + (k : ℕ)) * (z * w) by
        rw [pow_add]; ring] at hmul
      rw [chi0_mul_gI_pow, chi0_mul_gI_pow, chi0_mul_gI_pow, pow_add] at hmul
      have hne : (-Complex.I) ^ (j : ℕ) * (-Complex.I) ^ (k : ℕ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
          (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
      exact mul_left_cancel₀ hne (by linear_combination hmul)
    · have hw0 : gNormNat w % 2 = 0 := by omega
      have hzw0 : gNormNat (z * w) % 2 = 0 := by rw [gNormNat_mul, Nat.mul_mod, hw0]; simp
      rw [chi0_eq_zero_of_even hw0, chi0_eq_zero_of_even hzw0, mul_zero]
  · have hz0 : gNormNat z % 2 = 0 := by omega
    have hzw0 : gNormNat (z * w) % 2 = 0 := by rw [gNormNat_mul, Nat.mul_mod, hz0]; simp
    rw [chi0_eq_zero_of_even hz0, chi0_eq_zero_of_even hzw0, zero_mul]

private lemma chi0_star (z : GaussianInt) : chi0 (star z) = star (chi0 z) := by
  by_cases hz : gNormNat z % 2 = 1
  · obtain ⟨k, hk⟩ := exists_primary_assoc hz
    have hks : IsPrimary (star (gI ^ (k : ℕ) * z)) := by
      rcases hk with ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ?_⟩ <;> simp only [Zsqrtd.re_star, Zsqrtd.im_star] <;> omega
    have h1 := chi0_of_primary hk
    have h2 := chi0_of_primary hks
    have him : (star (gI ^ (k : ℕ) * z)).im / 2 = -((gI ^ (k : ℕ) * z).im / 2) := by
      have he : (gI ^ (k : ℕ) * z).im % 2 = 0 := hk.2.1
      simp only [Zsqrtd.im_star]; omega
    rw [him, negIPow_neg, ← h1] at h2
    have hsgI : star (gI ^ (k : ℕ) * z) = gI ^ (3 * (k : ℕ)) * star z := by
      have hsg : star gI = gI ^ 3 := by ext <;> simp [gI, pow_succ]
      rw [star_mul, star_pow, hsg, ← pow_mul, mul_comm (star z)]
    rw [hsgI, chi0_mul_gI_pow, chi0_mul_gI_pow, star_mul, star_pow] at h2
    have hpow : (-Complex.I) ^ (3 * (k : ℕ)) = (star (-Complex.I)) ^ (k : ℕ) := by
      rw [pow_mul]; congr 1
      rw [show (-Complex.I) ^ 3 = Complex.I by rw [pow_succ, sq]; simp]
      simp
    rw [hpow] at h2
    have hne : (star (-Complex.I)) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (by simp)
    exact mul_left_cancel₀ hne (h2.trans (mul_comm _ _))
  · have hz0 : gNormNat z % 2 = 0 := by omega
    have hzs0 : gNormNat (star z) % 2 = 0 := by
      have : gNormNat (star z) = gNormNat z := by simp [gNormNat]
      rw [this]; exact hz0
    rw [chi0_eq_zero_of_even hz0, chi0_eq_zero_of_even hzs0, star_zero]

private lemma norm_chi0_of_odd {z : GaussianInt} (hz : gNormNat z % 2 = 1) :
    ‖chi0 z‖ = 1 := by
  obtain ⟨k, hk⟩ := exists_primary_assoc hz
  have h := chi0_of_primary hk
  rw [chi0_mul_gI_pow] at h
  have hn := congrArg norm h
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, norm_negIPow] at hn
  exact hn

private lemma chi0_five : chi0 ⟨5, 0⟩ = 1 := by
  rw [chi0_of_primary ⟨by norm_num, by norm_num, by norm_num⟩]; simp [negIPow]

private lemma chi0_thirteen : chi0 ⟨13, 0⟩ = 1 := by
  rw [chi0_of_primary ⟨by norm_num, by norm_num, by norm_num⟩]; simp [negIPow]

/-! ### Additive character `e(t) = exp(2πi t)` and exact 2D Gauss sums -/

private noncomputable def eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  unfold eAdd; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma eAdd_int (n : ℤ) : eAdd (n : ℝ) = 1 := by
  unfold eAdd
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) =
    (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma eAdd_add_int (x : ℝ) (n : ℤ) : eAdd (x + n) = eAdd x := by
  rw [eAdd_add, eAdd_int, mul_one]

private lemma eAdd_div_mod (a M : ℤ) (hM : M ≠ 0) :
    eAdd ((a % M : ℤ) / (M : ℝ)) = eAdd ((a : ℝ) / (M : ℝ)) := by
  have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have h : ((a : ℝ) / (M : ℝ)) = ((a % M : ℤ) : ℝ) / (M : ℝ) + ((a / M : ℤ) : ℝ) := by
    have hd := (Int.emod_add_mul_ediv a M).symm
    have hdr : (a : ℝ) = ((a % M : ℤ) : ℝ) + (M : ℝ) * ((a / M : ℤ) : ℝ) := by
      exact_mod_cast hd
    rw [hdr, add_div, mul_div_cancel_left₀ _ hM']
  rw [h, eAdd_add_int]

private lemma gauss_chi0_at_one :
    (∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 8,
      chi0 ⟨(a : ℤ), (b : ℤ)⟩ * eAdd (((a : ℤ) : ℝ) / 8)) = 8 * Complex.I := by
  have col : ∀ a : ℤ,
      (∑ b ∈ Finset.range 8, chi0 ⟨a, (b : ℤ)⟩) =
        4 * chi0 ⟨a, 1⟩ * (if a % 4 = 2 then 1 else 0) := by
    intro a
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have ha : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
        a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
    have hmod : ∀ b : ℤ, chi0 ⟨a, b⟩ = chi0 ⟨a % 8, b⟩ := fun b =>
      chi0_mod8 ⟨a, b⟩ ⟨a % 8, b⟩ (show a % 8 =
        a % 8 % 8 from (Int.emod_emod_of_dvd a (dvd_refl 8)).symm) rfl
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hmod]
    rcases ha with h | h | h | h | h | h | h | h <;>
      (have h4 : a % 4 = (a % 8) % 4 := by omega
       rw [h] at h4
       have h2 : a % 2 = (a % 8) % 2 := by omega
       rw [h] at h2
       have hm8 : ∀ b : ℤ, chi0 ⟨a % 8, b⟩ = chi0 ⟨a % 8, b⟩ := fun _ => rfl
       clear hm8; simp only [h, h4, chi0, negIPow]; norm_num)
  simp_rw [← Finset.sum_mul, col]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have c2 : chi0 ⟨2, 1⟩ = 1 := by simp only [chi0, negIPow]; norm_num
  have c6 : chi0 ⟨6, 1⟩ = -1 := by simp only [chi0, negIPow]; norm_num
  have e2 : eAdd ((2 : ℝ) / 8) = Complex.I := by
    unfold eAdd
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((2 : ℝ) / 8 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have e6 : eAdd ((6 : ℝ) / 8) = -Complex.I := by
    rw [show (6 : ℝ) / 8 = (2 : ℝ) / 8 + (2 : ℝ) / 8 + (2 : ℝ) / 8 by ring,
      eAdd_add, eAdd_add, e2]
    simp
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 : ℝ) / 8 = 1 / 4 by norm_num] at e2
  rw [show (6 : ℝ) / 8 = 3 / 4 by norm_num] at e6
  norm_num [c2, c6, e2, e6]
  ring

private lemma sum_range_eq_sum_zmod (M : ℕ) [NeZero M] (f : ℤ → ℂ) :
    (∑ a ∈ Finset.range M, f (a : ℤ)) = ∑ a : ZMod M, f (a.val : ℤ) := by
  refine Finset.sum_bij (fun a _ => (a : ZMod M)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ h
    rw [Finset.mem_range] at ha₁ ha₂
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha₁, ZMod.val_natCast_of_lt ha₂] at hv
  · intro b _
    exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  · intro a ha
    rw [Finset.mem_range] at ha
    rw [ZMod.val_natCast_of_lt ha]

private lemma zmod_val_cast_mod (M : ℕ) [NeZero M] (a : ZMod M) (x : ℤ)
    (h : (x : ZMod M) = a) : x % (M : ℤ) = (a.val : ℤ) := by
  have h1 : ((x % (M : ℤ) : ℤ) : ZMod M) = ((a.val : ℤ) : ZMod M) := by
    rw [ZMod.intCast_mod, h, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hM : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hlt := ZMod.val_lt a
  have h0 := Int.emod_nonneg x hM.ne'
  have h1' := Int.emod_lt_of_pos x hM
  obtain ⟨q, hq⟩ : (M : ℤ) ∣ (x % (M : ℤ) - (a.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by rw [Int.cast_sub, h1, sub_self])
  have hltZ : (a.val : ℤ) < (M : ℤ) := by exact_mod_cast hlt
  have h0a : (0 : ℤ) ≤ (a.val : ℤ) := Nat.cast_nonneg _
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq; linarith

private lemma gauss_mul_shift {M : ℕ} [NeZero M] {χ : GaussianInt → ℂ}
    (hper : ∀ z : GaussianInt, ∀ u v : ℤ, χ ⟨z.re + M * u, z.im + M * v⟩ = χ z)
    (hmul : ∀ z w : GaussianInt, χ (z * w) = χ z * χ w)
    (w w' : GaussianInt) (hinv : (w * w').re % M = 1 % M ∧ (w * w').im % M = 0)
    (x y : ℤ) :
    (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      χ ⟨(a : ℤ), (b : ℤ)⟩ *
        eAdd (((a : ℤ) * (w.re * x + w.im * y) +
          (b : ℤ) * (-w.im * x + w.re * y) : ℤ) / (M : ℝ))) =
    χ w' * (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      χ ⟨(a : ℤ), (b : ℤ)⟩ * eAdd (((a : ℤ) * x + (b : ℤ) * y : ℤ) / (M : ℝ))) := by
  have hM0 : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hχmod : ∀ z₁ z₂ : GaussianInt,
      (z₁.re : ZMod M) = (z₂.re : ZMod M) → (z₁.im : ZMod M) = (z₂.im : ZMod M) →
      χ z₁ = χ z₂ := by
    intro z₁ z₂ h1 h2
    obtain ⟨u, hu⟩ : (M : ℤ) ∣ z₁.re - z₂.re :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, h1, sub_self])
    obtain ⟨v, hv⟩ : (M : ℤ) ∣ z₁.im - z₂.im :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h2, sub_self])
    have hz : z₁ = ⟨z₂.re + M * u, z₂.im + M * v⟩ := by ext <;> dsimp <;> linarith
    rw [hz, hper]
  have heMod : ∀ r s : ℤ, (r : ZMod M) = (s : ZMod M) →
      eAdd ((r : ℝ) / (M : ℝ)) = eAdd ((s : ℝ) / (M : ℝ)) := by
    intro r s hrs
    obtain ⟨q, hq⟩ : (M : ℤ) ∣ r - s :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [hrs, sub_self])
    have hr : (r : ℝ) / (M : ℝ) = (s : ℝ) / (M : ℝ) + (q : ℝ) := by
      have hMr : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM0
      have : (r : ℝ) = (s : ℝ) + (M : ℝ) * (q : ℝ) := by
        have hq' : r = s + M * q := by linarith
        exact_mod_cast hq'
      rw [this, add_div, mul_div_cancel_left₀ _ hMr]
    rw [hr, eAdd_add_int]
  have hinv1 : ((w.re * w'.re - w.im * w'.im : ℤ) : ZMod M) = 1 := by
    have h : (((w * w').re % (M : ℤ) : ℤ) : ZMod M) = ((1 % (M : ℤ) : ℤ) : ZMod M) := by rw [hinv.1]
    rw [ZMod.intCast_mod, ZMod.intCast_mod, Int.cast_one] at h
    have hr : (w * w').re = w.re * w'.re - w.im * w'.im := by
      change w.re * w'.re + -1 * w.im * w'.im = _; ring
    rwa [hr] at h
  have hinv2 : ((w.re * w'.im + w.im * w'.re : ℤ) : ZMod M) = 0 := by
    have h : (((w * w').im % (M : ℤ) : ℤ) : ZMod M) = 0 := by rw [hinv.2, Int.cast_zero]
    rw [ZMod.intCast_mod] at h; exact h
  let T : ZMod M × ZMod M → ZMod M × ZMod M := fun p =>
    ((w'.re : ZMod M) * p.1 - (w'.im : ZMod M) * p.2,
     (w'.im : ZMod M) * p.1 + (w'.re : ZMod M) * p.2)
  let S : ZMod M × ZMod M → ZMod M × ZMod M := fun p =>
    ((w.re : ZMod M) * p.1 - (w.im : ZMod M) * p.2,
     (w.im : ZMod M) * p.1 + (w.re : ZMod M) * p.2)
  have hST : ∀ p, S (T p) = p := by
    intro ⟨a, b⟩
    have c1 : (w.re : ZMod M) * (w'.re : ZMod M) - (w.im : ZMod M) * (w'.im : ZMod M) = 1 := by
      exact_mod_cast hinv1
    have c2 : (w.re : ZMod M) * (w'.im : ZMod M) + (w.im : ZMod M) * (w'.re : ZMod M) = 0 := by
      exact_mod_cast hinv2
    ext <;> dsimp [S, T]
    · linear_combination a * c1 - b * c2
    · linear_combination a * c2 + b * c1
  have hTS : ∀ p, T (S p) = p := by
    intro ⟨a, b⟩
    have c1 : (w.re : ZMod M) * (w'.re : ZMod M) - (w.im : ZMod M) * (w'.im : ZMod M) = 1 := by
      exact_mod_cast hinv1
    have c2 : (w.re : ZMod M) * (w'.im : ZMod M) + (w.im : ZMod M) * (w'.re : ZMod M) = 0 := by
      exact_mod_cast hinv2
    ext <;> dsimp [S, T]
    · linear_combination a * c1 - b * c2
    · linear_combination a * c2 + b * c1
  let e : ZMod M × ZMod M ≃ ZMod M × ZMod M := ⟨T, S, hST, hTS⟩
  have hs2d : ∀ f : ℤ → ℤ → ℂ, (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, f a b) = ∑ a : ZMod M,
    ∑ b : ZMod M, f (a.val : ℤ) (b.val : ℤ) := fun f => (sum_range_eq_sum_zmod M fun a =>
    ∑ b ∈ Finset.range M, f a b).trans (Fintype.sum_congr _ _ fun a =>
    sum_range_eq_sum_zmod M (f (a.val : ℤ)))
  rw [hs2d (fun a b => χ ⟨a, b⟩ * eAdd (((a * (w.re * x + w.im * y) + b * (-w.im * x + w.re *
    y) : ℤ) : ℝ) / (M : ℝ))), hs2d (fun a b => χ ⟨a, b⟩ * eAdd (((a * x + b * y : ℤ) : ℝ) /
    (M : ℝ))), ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.mul_sum,
    ← Equiv.sum_comp e]
  refine Fintype.sum_congr _ _ fun ⟨a, b⟩ => ?_
  have hχ : χ ⟨((e (a, b)).1.val : ℤ), ((e (a, b)).2.val : ℤ)⟩ =
      χ w' * χ ⟨(a.val : ℤ), (b.val : ℤ)⟩ := by
    rw [← hmul]
    apply hχmod
    · change (((e (a, b)).1.val : ℤ) : ZMod M) = ((w'.re * (a.val : ℤ) + -1 * w'.im *
        (b.val : ℤ) : ℤ) : ZMod M)
      push_cast; simp only [ZMod.natCast_zmod_val, e, Equiv.coe_fn_mk, T]; ring
    · change (((e (a, b)).2.val : ℤ) : ZMod M) = ((w'.re * (b.val : ℤ) + w'.im *
        (a.val : ℤ) : ℤ) : ZMod M)
      push_cast; simp only [ZMod.natCast_zmod_val, e, Equiv.coe_fn_mk, T]; ring
  have he : eAdd (((((e (a, b)).1.val : ℤ) * (w.re * x + w.im * y) +
      ((e (a, b)).2.val : ℤ) * (-w.im * x + w.re * y) : ℤ) : ℝ) / (M : ℝ)) =
      eAdd ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) / (M : ℝ)) := by
    apply heMod
    have c1 : (w.re : ZMod M) * (w'.re : ZMod M) - (w.im : ZMod M) * (w'.im : ZMod M) = 1 := by
      exact_mod_cast hinv1
    have c2 : (w.re : ZMod M) * (w'.im : ZMod M) + (w.im : ZMod M) * (w'.re : ZMod M) = 0 := by
      exact_mod_cast hinv2
    push_cast
    simp only [e, Equiv.coe_fn_mk, T, ZMod.natCast_zmod_val]
    linear_combination (a * (x : ZMod M) + b * (y : ZMod M)) * c1 +
      (a * (y : ZMod M) - b * (x : ZMod M)) * c2
  rw [hχ, he, mul_assoc]

private lemma gauss_chi0 (x y : ℤ) :
    (∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 8,
      chi0 ⟨(a : ℤ), (b : ℤ)⟩ * eAdd ((((a : ℤ) * x + (b : ℤ) * y : ℤ) : ℝ) / 8)) =
    8 * Complex.I * chi0 ⟨x, y⟩ := by
  by_cases hodd : gNormNat ⟨x, y⟩ % 2 = 1
  · let n : ℤ := x ^ 2 + y ^ 2
    have hn : n % 8 = 1 ∨ n % 8 = 5 := by
      have hoddZ : n % 2 = 1 := by
        dsimp [n]; rw [← gNormNat_cast ⟨x, y⟩]; exact_mod_cast hodd
      have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
      have hsq : ∀ t : ℤ, (t ^ 2) % 8 = 0 ∨ (t ^ 2) % 8 = 1 ∨ (t ^ 2) % 8 = 4 := by
        intro t
        have ht : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
            t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
        rcases ht with h | h | h | h | h | h | h | h <;>
          (rw [sq, Int.mul_emod, h]; norm_num)
      rcases hsq x with hx8 | hx8 | hx8 <;> rcases hsq y with hy8 | hy8 | hy8 <;>
        (dsimp [n] at hoddZ ⊢; omega)
    let w : GaussianInt := ⟨x, -y⟩
    let w' : GaussianInt := ⟨n * x, n * y⟩
    have hinv : (w * w').re % 8 = 1 % 8 ∧ (w * w').im % 8 = 0 := by
      refine ⟨?_, ?_⟩
      · have hre : (w * w').re = n ^ 2 := by dsimp [w, w', n]; ring
        rw [hre, sq, Int.mul_emod]
        rcases hn with h | h <;> (rw [h]; norm_num)
      · have him : (w * w').im = 0 := by dsimp [w, w', n]; ring
        rw [him]; norm_num
    have hcw' : chi0 w' = chi0 ⟨x, y⟩ := by
      rw [show w' = ⟨n, 0⟩ * ⟨x, y⟩ by ext <;> simp [w'], chi0_mul]
      have hcn : chi0 ⟨n, 0⟩ = 1 := by
        rcases hn with h | h
        · rw [chi0_mod8 ⟨n, 0⟩ 1 (by simpa using h) rfl, chi0_one]
        · rw [chi0_mod8 ⟨n, 0⟩ ⟨5, 0⟩ (by simpa using h) rfl, chi0_five]
      rw [hcn, one_mul]
    have hgs := gauss_mul_shift (M := 8) chi0_periodic chi0_mul w w' hinv 1 0
    have hlhs : (∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 8,
        chi0 ⟨(a : ℤ), (b : ℤ)⟩ * eAdd ((((a : ℤ) * x + (b : ℤ) * y : ℤ) : ℝ) / 8)) =
        chi0 ⟨x, y⟩ * (8 * Complex.I) := by
      calc _ = ∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 8, chi0 ⟨(a : ℤ), (b : ℤ)⟩ *
          eAdd ((((a : ℤ) * (w.re * 1 + w.im * 0) + (b : ℤ) * (-w.im * 1 + w.re * 0) : ℤ) : ℝ) /
          8) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            dsimp [w]; congr 2; push_cast; ring
        _ = _ := by
          have hgs' : (∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 8,
              chi0 ⟨(a : ℤ), (b : ℤ)⟩ * eAdd ((((a : ℤ) * (w.re * 1 + w.im * 0) +
                (b : ℤ) * (-w.im * 1 + w.re * 0) : ℤ) : ℝ) / 8)) =
              chi0 w' * (∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 8,
                chi0 ⟨(a : ℤ), (b : ℤ)⟩ * eAdd (((a : ℤ) : ℝ) / 8)) := by
            simpa using hgs
          rw [hgs', hcw', gauss_chi0_at_one]
    linear_combination hlhs
  · have hev : gNormNat ⟨x, y⟩ % 2 = 0 := by omega
    rw [chi0_eq_zero_of_even hev, mul_zero]
    have hevZ : (x ^ 2 + y ^ 2) % 2 = 0 := by
      rw [← gNormNat_cast ⟨x, y⟩]; exact_mod_cast hev
    have hxy : (x + y) % 2 = 0 := by
      have : (x + y) ^ 2 = (x ^ 2 + y ^ 2) + 2 * (x * y) := by ring
      have hsq : ((x + y) ^ 2) % 2 = 0 := by rw [this, Int.add_mul_emod_self_left]; exact hevZ
      rcases (show (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 by omega) with h | h
      · exact h
      · rw [sq, Int.mul_emod, h] at hsq; norm_num at hsq
    let S := ∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 8,
      chi0 ⟨(a : ℤ), (b : ℤ)⟩ * eAdd ((((a : ℤ) * x + (b : ℤ) * y : ℤ) : ℝ) / 8)
    suffices hneg : S = -S by
      exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination hneg)
    have hsh : ∀ a b : ℤ, chi0 ⟨a + 4, b + 4⟩ = -chi0 ⟨a, b⟩ := by
      intro a b
      have hneg2 : ∀ t : ℤ, negIPow (t + 2) = -negIPow t := fun t => by
        rw [negIPow_add]; unfold negIPow; norm_num
      have h1 : (a + 4) % 2 = a % 2 := by omega
      have h2 : (b + 4) % 2 = b % 2 := by omega
      have h3 : (a + 4 + (b + 4)) % 4 = (a + b) % 4 := by omega
      have h4 : (-(b + 4) + (a + 4)) % 4 = (-b + a) % 4 := by omega
      have h5 : (b + 4) / 2 = b / 2 + 2 := by omega
      have h6 : (-(b + 4)) / 2 = (-b) / 2 + -2 := by omega
      have h7 : (a + 4) / 2 = a / 2 + 2 := by omega
      have h8 : (-(a + 4)) / 2 = (-a) / 2 + -2 := by omega
      have hneg2' : ∀ t : ℤ, negIPow (t + -2) = -negIPow t := fun t => by
        rw [negIPow_add]; unfold negIPow; norm_num
      unfold chi0; dsimp
      rw [h1, h2, h3, h4, h5, h6, h7, h8, hneg2, hneg2', hneg2, hneg2']
      split_ifs <;> ring
    dsimp [S]
    rw [sum_range_eq_sum_zmod 8 (fun a => ∑ b ∈ Finset.range 8, chi0 ⟨a, b⟩ * eAdd (((a * x + b *
      y : ℤ) : ℝ) / 8))]
    have hinner8 : ∀ a : ZMod 8, (∑ b ∈ Finset.range 8, chi0 ⟨(a.val : ℤ), b⟩ *
      eAdd ((((a.val : ℤ) * x + b * y : ℤ) : ℝ) / 8)) = ∑ b : ZMod 8, chi0 ⟨(a.val : ℤ),
      (b.val : ℤ)⟩ * eAdd ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) / 8) := fun a =>
      sum_range_eq_sum_zmod 8 (fun b => chi0 ⟨(a.val : ℤ), b⟩ * eAdd ((((a.val : ℤ) * x + b *
      y : ℤ) : ℝ) / 8))
    simp_rw [hinner8]
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.addRight (4 : ZMod 8))]
      arg 2; ext a
      rw [← Equiv.sum_comp (Equiv.addRight (4 : ZMod 8))]
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ fun b => ?_
    have hc : chi0 ⟨((a + 4).val : ℤ), ((b + 4).val : ℤ)⟩ = -chi0 ⟨(a.val : ℤ), (b.val : ℤ)⟩ := by
      rw [← hsh]
      apply chi0_mod8 <;> dsimp
      · have h1 := zmod_val_cast_mod 8 (a + 4) ((a.val : ℤ) + 4) (by push_cast; simp)
        have h2 : (((a + 4).val : ℤ)) % 8 = ((a + 4).val : ℤ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ZMod.val_lt (a + 4))
        exact h2.trans h1.symm
      · have h1 := zmod_val_cast_mod 8 (b + 4) ((b.val : ℤ) + 4) (by push_cast; simp)
        have h2 : (((b + 4).val : ℤ)) % 8 = ((b + 4).val : ℤ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ZMod.val_lt (b + 4))
        exact h2.trans h1.symm
    have he : eAdd (((((a + 4).val : ℤ) * x + ((b + 4).val : ℤ) * y : ℤ) : ℝ) / 8) =
        eAdd ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) / 8) := by
      obtain ⟨u, hu⟩ : (8 : ℤ) ∣ ((a + 4).val : ℤ) - ((a.val : ℤ) + 4) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; simp)
      obtain ⟨v, hv⟩ : (8 : ℤ) ∣ ((b + 4).val : ℤ) - ((b.val : ℤ) + 4) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; simp)
      obtain ⟨t, ht⟩ : ∃ t : ℤ, x + y = 2 * t := ⟨(x + y) / 2, by omega⟩
      have hdiff : ((a + 4).val : ℤ) * x + ((b + 4).val : ℤ) * y =
          (a.val : ℤ) * x + (b.val : ℤ) * y + 8 * (u * x + v * y + t) := by
        have h4xy : 4 * x + 4 * y = 8 * t := by linarith
        have hua : ((a + 4).val : ℤ) = (a.val : ℤ) + 4 + 8 * u := by linarith
        have hvb : ((b + 4).val : ℤ) = (b.val : ℤ) + 4 + 8 * v := by linarith
        rw [hua, hvb]; linarith
      rw [hdiff]
      have : ((((a.val : ℤ) * x + (b.val : ℤ) * y + 8 * (u * x + v * y + t) : ℤ) : ℝ) / 8) =
          ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) / 8) +
            ((u * x + v * y + t : ℤ) : ℝ) := by push_cast; ring
      rw [this, eAdd_add_int]
    change chi0 ⟨((a + 4).val : ℤ), ((b + 4).val : ℤ)⟩ * eAdd (((((a + 4).val : ℤ) * x + ((b +
      4).val : ℤ) * y : ℤ) : ℝ) / 8) = _
    rw [hc, he, neg_mul]

/-- The quadratic norm character `η_p(z) = ((z.re² + z.im²) / p)` for an odd prime `p`. -/
private def etaP (p : ℕ) (z : GaussianInt) : ℂ :=
  (jacobiSym (z.re ^ 2 + z.im ^ 2) p : ℂ)

private lemma etaP_one (p : ℕ) : etaP p 1 = 1 := by
  simp [etaP]

private lemma etaP_mul (p : ℕ) (z w : GaussianInt) :
    etaP p (z * w) = etaP p z * etaP p w := by
  unfold etaP
  have h : (z * w).re ^ 2 + (z * w).im ^ 2 = (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  rw [h, jacobiSym.mul_left]; push_cast; rfl

private lemma etaP_periodic (p : ℕ) (z : GaussianInt) (u v : ℤ) :
    etaP p ⟨z.re + p * u, z.im + p * v⟩ = etaP p z := by
  unfold etaP; dsimp
  congr 1
  apply jacobiSym.mod_left'
  have : (z.re + (p : ℤ) * u) ^ 2 + (z.im + (p : ℤ) * v) ^ 2 =
      (z.re ^ 2 + z.im ^ 2) + (p : ℤ) * (2 * z.re * u + (p : ℤ) * u ^ 2 +
        2 * z.im * v + (p : ℤ) * v ^ 2) := by ring
  rw [this, Int.add_mul_emod_self_left]

private lemma etaP_star (p : ℕ) (z : GaussianInt) : etaP p (star z) = star (etaP p z) := by
  simp [etaP]

/-- Exact 1D quadratic Gauss sum squared: for an odd prime `p ≡ 1 (mod 4)`,
`(∑ u : ZMod p, legendreSym p u * e(u / p))² = p`, and shifting by `c` pulls out `(c / p)`. -/
private lemma legendre_gauss_shift {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (c : ZMod p) :
    (∑ u : ZMod p, (jacobiSym (u.val : ℤ) p : ℂ) * eAdd (((u * c).val : ℝ) / (p : ℝ))) =
      (jacobiSym (c.val : ℤ) p : ℂ) *
        (∑ u : ZMod p, (jacobiSym (u.val : ℤ) p : ℂ) * eAdd ((u.val : ℝ) / (p : ℝ))) := by
  have hjac : ∀ u : ZMod p, jacobiSym (u.val : ℤ) p = quadraticChar (ZMod p) u := by
    intro u
    rw [jacobiSym_eq_legendre]
    simp [legendreSym]
  by_cases hc : c = 0
  · subst hc
    have hsum : (∑ u : ZMod p, quadraticChar (ZMod p) u) = 0 :=
      quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    have he0 : ∀ u : ZMod p, eAdd (((u * 0).val : ℝ) / (p : ℝ)) = 1 := fun _ => by simp [eAdd]
    simp_rw [hjac, he0, mul_one, MulChar.map_zero, Int.cast_zero, zero_mul, ← Int.cast_sum, hsum,
      Int.cast_zero]
  · let uc : (ZMod p)ˣ := Units.mk0 c hc
    conv_lhs => rw [← Equiv.sum_comp ⟨fun x => x * (↑uc⁻¹ : ZMod p), fun x => x * (uc : ZMod p),
      fun x => by dsimp; rw [mul_assoc, Units.inv_mul, mul_one], fun x => by dsimp; rw [mul_assoc,
      Units.mul_inv, mul_one]⟩]
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun u => ?_
    change (jacobiSym (((u * (↑uc⁻¹ : ZMod p)).val : ℤ)) p : ℂ) *
      eAdd ((((u * (↑uc⁻¹ : ZMod p) * c).val : ℝ)) / (p : ℝ)) = _
    have huc : u * (↑uc⁻¹ : ZMod p) * c = u := by
      rw [mul_assoc]; change u * ((↑uc⁻¹ : ZMod p) * (uc : ZMod p)) = u; rw [Units.inv_mul, mul_one]
    rw [huc, hjac, hjac, hjac, map_mul, Int.cast_mul]
    have hsq : (quadraticChar (ZMod p) c : ℂ) * (quadraticChar (ZMod p) (↑uc⁻¹ : ZMod p) : ℂ) =
      1 := by
      rw [← Int.cast_mul, ← map_mul, show c * (↑uc⁻¹ : ZMod p) = 1 from Units.mul_inv uc,
        map_one, Int.cast_one]
    have hinv_eq : (quadraticChar (ZMod p) (↑uc⁻¹ : ZMod p) : ℂ) =
        (quadraticChar (ZMod p) c : ℂ) := by
      have hpm : quadraticChar (ZMod p) c = 1 ∨ quadraticChar (ZMod p) c = -1 :=
        quadraticChar_dichotomy hc
      rcases hpm with h | h
      · rw [h] at hsq ⊢; push_cast at hsq ⊢; linear_combination hsq
      · rw [h] at hsq ⊢; push_cast at hsq ⊢; linear_combination -hsq
    rw [hinv_eq]; ring

private lemma legendre_gauss_sq {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    (∑ u : ZMod p, (jacobiSym (u.val : ℤ) p : ℂ) * eAdd ((u.val : ℝ) / (p : ℝ))) ^ 2 =
      (p : ℂ) := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpos : 0 < p := hp.pos
  have : NeZero p := ⟨hpos.ne'⟩
  let G := ∑ u : ZMod p, (jacobiSym (u.val : ℤ) p : ℂ) * eAdd ((u.val : ℝ) / (p : ℝ))
  have hjac : ∀ u : ZMod p, jacobiSym (u.val : ℤ) p = quadraticChar (ZMod p) u := by
    intro u
    rw [jacobiSym_eq_legendre]
    simp [legendreSym]
  have hgeom : ∀ w : ZMod p,
      (∑ v : ZMod p, eAdd (((v * w).val : ℝ) / (p : ℝ))) = if w = 0 then (p : ℂ) else 0 := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [eAdd]
    · let S := ∑ v : ZMod p, eAdd (((v * w).val : ℝ) / (p : ℝ))
      have hsh : eAdd ((w.val : ℝ) / (p : ℝ)) * S = S := by
        dsimp [S]; rw [Finset.mul_sum]
        conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))]
        refine Fintype.sum_congr _ _ fun v => ?_
        rw [← eAdd_add]
        have hadd : (w.val : ℝ) / (p : ℝ) + ((v * w).val : ℝ) / (p : ℝ) =
            ((((v + 1) * w).val : ℝ) / (p : ℝ)) +
              ((((w.val : ℤ) + ((v * w).val : ℤ) - (((v + 1) * w).val : ℤ)) / (p : ℤ) : ℤ) : ℝ) :=
                by
          obtain ⟨q, hq⟩ : (p : ℤ) ∣ (w.val : ℤ) + ((v * w).val : ℤ) - (((v + 1) * w).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            simp only [ZMod.natCast_zmod_val]; ring
          rw [hq, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hpos.ne')]
          have hq' : (w.val : ℝ) + ((v * w).val : ℝ) =
              (((v + 1) * w).val : ℝ) + (p : ℝ) * (q : ℝ) := by
            have : (w.val : ℤ) + ((v * w).val : ℤ) = (((v + 1) * w).val : ℤ) + (p : ℤ) * q := by
              linarith
            exact_mod_cast this
          have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
          rw [← add_div, hq', add_div, mul_div_cancel_left₀ _ hpr]
        change _ = eAdd ((((v + 1) * w).val : ℝ) / (p : ℝ)); rw [hadd, eAdd_add_int]
      have hne1 : eAdd ((w.val : ℝ) / (p : ℝ)) ≠ 1 := by
        unfold eAdd
        rw [ne_eq, Complex.exp_eq_one_iff]
        rintro ⟨n, hn⟩
        have hmul : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have heq : (((w.val : ℝ) / (p : ℝ) : ℝ) : ℂ) = (n : ℂ) :=
          mul_left_cancel₀ hmul (by rw [Complex.ofReal_div] at hn ⊢; linear_combination hn)
        have heqR : (w.val : ℝ) / (p : ℝ) = (n : ℝ) := by exact_mod_cast heq
        have hw0 : 0 < w.val := Nat.pos_of_ne_zero (fun h => hw (by
          rw [← ZMod.natCast_zmod_val w, h, Nat.cast_zero]))
        have hwlt : w.val < p := ZMod.val_lt w
        have h01 : (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by
          rw [← heqR]
          exact ⟨div_pos (Nat.cast_pos.mpr hw0) (Nat.cast_pos.mpr hpos),
            (div_lt_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_lt.mpr hwlt)⟩
        have : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h01.1, by exact_mod_cast h01.2⟩
        omega
      simp only [hw, ↓reduceIte]
      exact (mul_eq_zero.mp (show (eAdd ((w.val : ℝ) / (p : ℝ)) - 1) * S = 0 by
        linear_combination hsh)).resolve_left (sub_ne_zero.mpr hne1)
  have h1 : (∑ v : ZMod p, if v = 0 then (0 : ℂ) else
      (∑ u : ZMod p, (jacobiSym (u.val : ℤ) p : ℂ) * eAdd (((u * v).val : ℝ) / (p : ℝ))) *
      (∑ w : ZMod p, (jacobiSym (w.val : ℤ) p : ℂ) * eAdd (((w * v).val : ℝ) / (p : ℝ)))) =
      ((p : ℂ) - 1) * G ^ 2 := by
    calc _ = ∑ v : ZMod p, (if v = 0 then (0 : ℂ) else 1) * G ^ 2 := by
          refine Fintype.sum_congr _ _ fun v => ?_
          by_cases hv : v = 0
          · simp [hv]
          · rw [if_neg hv, if_neg hv, one_mul, legendre_gauss_shift hp2 v, hjac]
            have hsq : (quadraticChar (ZMod p) v : ℂ) ^ 2 = 1 := by
              rcases quadraticChar_dichotomy hv with h | h <;> simp [h]
            change ((quadraticChar (ZMod p) v : ℂ) * G) * ((quadraticChar (ZMod p) v : ℂ) * G) =
              G ^ 2
            linear_combination G ^ 2 * hsq
      _ = ((p : ℂ) - 1) * G ^ 2 := by
          rw [← Finset.sum_mul]; congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne', Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p,
            nsmul_eq_mul, mul_one, Nat.cast_sub hpos, Nat.cast_one]
  have h2 : (∑ v : ZMod p,
      (∑ u : ZMod p, (jacobiSym (u.val : ℤ) p : ℂ) * eAdd (((u * v).val : ℝ) / (p : ℝ))) *
      (∑ w : ZMod p, (jacobiSym (w.val : ℤ) p : ℂ) * eAdd (((w * v).val : ℝ) / (p : ℝ)))) =
      ((p : ℂ) - 1) * (p : ℂ) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have hsw : ∀ u : ZMod p, (∑ v : ZMod p, ∑ w : ZMod p,
        (jacobiSym (u.val : ℤ) p : ℂ) * eAdd (((u * v).val : ℝ) / (p : ℝ)) *
        ((jacobiSym (w.val : ℤ) p : ℂ) * eAdd (((w * v).val : ℝ) / (p : ℝ)))) =
        ∑ w : ZMod p, ∑ v : ZMod p,
        (jacobiSym (u.val : ℤ) p : ℂ) * eAdd (((u * v).val : ℝ) / (p : ℝ)) *
        ((jacobiSym (w.val : ℤ) p : ℂ) * eAdd (((w * v).val : ℝ) / (p : ℝ))) := fun _ =>
          Finset.sum_comm
    simp_rw [hsw]
    calc (∑ u : ZMod p, ∑ w : ZMod p, ∑ v : ZMod p,
          (jacobiSym (u.val : ℤ) p : ℂ) * eAdd (((u * v).val : ℝ) / (p : ℝ)) *
          ((jacobiSym (w.val : ℤ) p : ℂ) * eAdd (((w * v).val : ℝ) / (p : ℝ))))
        = ∑ u : ZMod p, ∑ w : ZMod p,
            (jacobiSym (u.val : ℤ) p : ℂ) * (jacobiSym (w.val : ℤ) p : ℂ) *
              (∑ v : ZMod p, eAdd (((v * (u + w)).val : ℝ) / (p : ℝ))) := by
          refine Fintype.sum_congr _ _ fun u => Fintype.sum_congr _ _ fun w => ?_
          rw [Finset.mul_sum]
          refine Fintype.sum_congr _ _ fun v => ?_
          have he : eAdd (((u * v).val : ℝ) / (p : ℝ)) * eAdd (((w * v).val : ℝ) / (p : ℝ)) =
              eAdd (((v * (u + w)).val : ℝ) / (p : ℝ)) := by
            rw [← eAdd_add]
            obtain ⟨q, hq⟩ : (p : ℤ) ∣
                ((u * v).val : ℤ) + ((w * v).val : ℤ) - ((v * (u + w)).val : ℤ) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
              simp only [ZMod.natCast_zmod_val]; ring
            have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
            have hq' : (((u * v).val : ℝ) + ((w * v).val : ℝ)) =
                ((v * (u + w)).val : ℝ) + (p : ℝ) * (q : ℝ) := by
              have : ((u * v).val : ℤ) + ((w * v).val : ℤ) =
                  ((v * (u + w)).val : ℤ) + (p : ℤ) * q := by linarith
              exact_mod_cast this
            rw [← add_div, hq', add_div, mul_div_cancel_left₀ _ hpr, eAdd_add_int]
          calc _ = (jacobiSym (u.val : ℤ) p : ℂ) * (jacobiSym (w.val : ℤ) p : ℂ) *
                (eAdd (((u * v).val : ℝ) / (p : ℝ)) * eAdd (((w * v).val : ℝ) / (p : ℝ))) := by
                ring
            _ = _ := by rw [he]
      _ = ∑ u : ZMod p, (quadraticChar (ZMod p) u : ℂ) *
            (quadraticChar (ZMod p) (-u) : ℂ) * (p : ℂ) := by
          refine Fintype.sum_congr _ _ fun u => ?_
          simp_rw [hgeom, hjac]
          rw [Finset.sum_eq_single (-u)]
          · simp
          · intro w _ hwu
            have : u + w ≠ 0 := fun h => hwu (eq_neg_of_add_eq_zero_right h)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ((p : ℂ) - 1) * (p : ℂ) := by
          have hneg1 : quadraticChar (ZMod p) (-1 : ZMod p) = 1 := by
            rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; exact hp2)]
            have : p % 4 ≠ 3 := by omega
            rw [ZMod.card, ZMod.χ₄_nat_mod_four, hp4]; rfl
          rw [← Finset.sum_mul]; congr 1
          calc (∑ u : ZMod p, (quadraticChar (ZMod p) u : ℂ) *
                (quadraticChar (ZMod p) (-u) : ℂ))
              = ∑ u : ZMod p, if u = 0 then (0 : ℂ) else 1 := by
                refine Fintype.sum_congr _ _ fun u => ?_
                by_cases hu : u = 0
                · simp [hu]
                · rw [show -u = (-1 : ZMod p) * u by ring, map_mul, hneg1, one_mul]
                  rcases quadraticChar_dichotomy hu with h | h <;> simp [hu, h]
            _ = (p : ℂ) - 1 := by
                rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne',
                  Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
                  ZMod.card p, nsmul_eq_mul, mul_one, Nat.cast_sub hpos, Nat.cast_one]
  have hv0 : (∑ u : ZMod p, (jacobiSym (u.val : ℤ) p : ℂ) * eAdd (((u * 0).val : ℝ) / (p : ℝ))) =
      0 := by
    have := legendre_gauss_shift hp2 (0 : ZMod p)
    simpa [jacobiSym.zero_left (by have := hp.two_le; omega : 1 < p)] using this
  have h12 : ((p : ℂ) - 1) * G ^ 2 = ((p : ℂ) - 1) * (p : ℂ) := by
    rw [← h1, ← h2]
    refine Fintype.sum_congr _ _ fun v => ?_
    by_cases hv : v = 0
    · subst hv; rw [if_pos rfl, hv0, zero_mul]
    · simp [hv]
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  exact mul_left_cancel₀ hp1 h12

private lemma gauss_etaP {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) (x y : ℤ) :
    (∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
      etaP p ⟨(a : ℤ), (b : ℤ)⟩ *
        eAdd ((((a : ℤ) * x + (b : ℤ) * y : ℤ) : ℝ) / (p : ℝ))) =
    (p : ℂ) * etaP p ⟨x, y⟩ := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : p ≠ 2 := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i₀, hi₀⟩ : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hi₀_sq : i₀ ^ 2 = -1 := by rwa [sq, eq_comm]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by have := hp.two_le; omega)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have hinv2 : (2 : ZMod p) * inv2 = 1 := ZMod.mul_inv_of_unit 2 (IsUnit.mk0 2 h2ne)
  let e' : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun q => (inv2 * (q.1 + q.2), -i₀ * inv2 * (q.1 - q.2))
      invFun := fun ab => (ab.1 + i₀ * ab.2, ab.1 - i₀ * ab.2)
      left_inv := fun ⟨u, v⟩ => by
        have h1 : inv2 * (u + v) + i₀ * (-i₀ * inv2 * (u - v)) = u := by
          calc inv2 * (u + v) + i₀ * (-i₀ * inv2 * (u - v))
              = inv2 * (u + v) - i₀ ^ 2 * inv2 * (u - v) := by ring
            _ = inv2 * (u + v) - (-1) * inv2 * (u - v) := by rw [hi₀_sq]
            _ = (2 * inv2) * u := by ring
            _ = u := by rw [hinv2, one_mul]
        have h2 : inv2 * (u + v) - i₀ * (-i₀ * inv2 * (u - v)) = v := by
          calc inv2 * (u + v) - i₀ * (-i₀ * inv2 * (u - v))
              = inv2 * (u + v) + i₀ ^ 2 * inv2 * (u - v) := by ring
            _ = inv2 * (u + v) + (-1) * inv2 * (u - v) := by rw [hi₀_sq]
            _ = (2 * inv2) * v := by ring
            _ = v := by rw [hinv2, one_mul]
        exact Prod.ext h1 h2
      right_inv := fun ⟨a, b⟩ => by
        have h1 : inv2 * (a + i₀ * b + (a - i₀ * b)) = a := by
          calc _ = (2 * inv2) * a := by ring
            _ = a := by rw [hinv2, one_mul]
        have h2 : -i₀ * inv2 * (a + i₀ * b - (a - i₀ * b)) = b := by
          calc _ = -(i₀ ^ 2) * (2 * inv2) * b := by ring
            _ = -(-1) * 1 * b := by rw [hi₀_sq, hinv2]
            _ = b := by ring
        exact Prod.ext h1 h2 }
  let c₁ : ZMod p := inv2 * ((x : ZMod p) - i₀ * (y : ZMod p))
  let c₂ : ZMod p := inv2 * ((x : ZMod p) + i₀ * (y : ZMod p))
  rw [sum_range_eq_sum_zmod p (fun a => ∑ b ∈ Finset.range p, etaP p ⟨a, b⟩ * eAdd (((a * x + b *
    y : ℤ) : ℝ) / (p : ℝ)))]
  have hinnerp : ∀ a : ZMod p, (∑ b ∈ Finset.range p, etaP p ⟨(a.val : ℤ), b⟩ *
    eAdd ((((a.val : ℤ) * x + b * y : ℤ) : ℝ) / (p : ℝ))) = ∑ b : ZMod p, etaP p ⟨(a.val : ℤ),
    (b.val : ℤ)⟩ * eAdd ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) / (p : ℝ)) := fun a =>
    sum_range_eq_sum_zmod p (fun b => etaP p ⟨(a.val : ℤ), b⟩ * eAdd ((((a.val : ℤ) * x + b *
    y : ℤ) : ℝ) / (p : ℝ)))
  simp_rw [hinnerp]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e']
  have hterm : ∀ q : ZMod p × ZMod p,
      etaP p ⟨((e' q).1.val : ℤ), ((e' q).2.val : ℤ)⟩ *
        eAdd (((((e' q).1.val : ℤ) * x + ((e' q).2.val : ℤ) * y : ℤ) : ℝ) / (p : ℝ)) =
      ((jacobiSym (q.1.val : ℤ) p : ℂ) * eAdd (((q.1 * c₁).val : ℝ) / (p : ℝ))) *
      ((jacobiSym (q.2.val : ℤ) p : ℂ) * eAdd (((q.2 * c₂).val : ℝ) / (p : ℝ))) := by
    intro ⟨u, v⟩
    have heta : etaP p ⟨((e' (u, v)).1.val : ℤ), ((e' (u, v)).2.val : ℤ)⟩ =
        (jacobiSym (u.val : ℤ) p : ℂ) * (jacobiSym (v.val : ℤ) p : ℂ) := by
      unfold etaP
      rw [← Int.cast_mul, ← jacobiSym.mul_left]
      simp only [jacobiSym_eq_legendre, legendreSym]
      congr 2
      push_cast
      simp only [ZMod.natCast_zmod_val, e', Equiv.coe_fn_mk]
      calc (inv2 * (u + v)) ^ 2 + (-i₀ * inv2 * (u - v)) ^ 2
          = inv2 ^ 2 * ((u + v) ^ 2 + i₀ ^ 2 * (u - v) ^ 2) := by ring
        _ = inv2 ^ 2 * ((u + v) ^ 2 + (-1) * (u - v) ^ 2) := by rw [hi₀_sq]
        _ = (2 * inv2) ^ 2 * (u * v) := by ring
        _ = u * v := by rw [hinv2]; ring
    have he : eAdd (((((e' (u, v)).1.val : ℤ) * x +
        ((e' (u, v)).2.val : ℤ) * y : ℤ) : ℝ) / (p : ℝ)) =
        eAdd (((u * c₁).val : ℝ) / (p : ℝ)) * eAdd (((v * c₂).val : ℝ) / (p : ℝ)) := by
      rw [← eAdd_add]
      obtain ⟨k, hk⟩ : (p : ℤ) ∣ (((e' (u, v)).1.val : ℤ) * x + ((e' (u, v)).2.val : ℤ) * y) -
          (((u * c₁).val : ℤ) + ((v * c₂).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        simp only [ZMod.natCast_zmod_val, e', Equiv.coe_fn_mk, c₁, c₂]; ring
      have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hk' : ((((e' (u, v)).1.val : ℤ) * x + ((e' (u, v)).2.val : ℤ) * y : ℤ) : ℝ) =
          (((u * c₁).val : ℝ) + ((v * c₂).val : ℝ)) + (p : ℝ) * (k : ℝ) := by
        have : ((e' (u, v)).1.val : ℤ) * x + ((e' (u, v)).2.val : ℤ) * y =
            (((u * c₁).val : ℤ) + ((v * c₂).val : ℤ)) + (p : ℤ) * k := by linarith
        exact_mod_cast this
      rw [hk', add_div, mul_div_cancel_left₀ _ hpr, eAdd_add_int, add_div]
    rw [heta, he]; ring
  rw [Fintype.sum_congr _ _ hterm, Fintype.sum_prod_type]
  change (∑ u : ZMod p, ∑ v : ZMod p,
    ((jacobiSym (u.val : ℤ) p : ℂ) * eAdd (((u * c₁).val : ℝ) / (p : ℝ))) *
    ((jacobiSym (v.val : ℤ) p : ℂ) * eAdd (((v * c₂).val : ℝ) / (p : ℝ)))) = _
  rw [← Finset.sum_mul_sum, legendre_gauss_shift hp2 c₁, legendre_gauss_shift hp2 c₂]
  let G := ∑ u : ZMod p, (jacobiSym (u.val : ℤ) p : ℂ) * eAdd ((u.val : ℝ) / (p : ℝ))
  have hG2 : G ^ 2 = (p : ℂ) := legendre_gauss_sq hp4
  have hcc : (jacobiSym (c₁.val : ℤ) p : ℂ) * (jacobiSym (c₂.val : ℤ) p : ℂ) =
      etaP p ⟨x, y⟩ := by
    unfold etaP
    rw [← Int.cast_mul, ← jacobiSym.mul_left]
    simp only [jacobiSym_eq_legendre, legendreSym]
    congr 1
    have h4 : quadraticChar (ZMod p) (inv2 ^ 2) = 1 := by
      rw [map_pow]
      exact quadraticChar_sq_one fun h => one_ne_zero (by
        rw [h, mul_zero] at hinv2; exact hinv2.symm)
    have hprod : (((c₁.val : ℤ) * (c₂.val : ℤ) : ℤ) : ZMod p) =
        inv2 ^ 2 * (((x ^ 2 + y ^ 2 : ℤ) : ZMod p)) := by
      push_cast; simp only [ZMod.natCast_zmod_val, c₁, c₂]
      calc inv2 * ((x : ZMod p) - i₀ * (y : ZMod p)) *
            (inv2 * ((x : ZMod p) + i₀ * (y : ZMod p)))
          = inv2 ^ 2 * ((x : ZMod p) ^ 2 - i₀ ^ 2 * (y : ZMod p) ^ 2) := by ring
        _ = inv2 ^ 2 * ((x : ZMod p) ^ 2 - (-1) * (y : ZMod p) ^ 2) := by rw [hi₀_sq]
        _ = inv2 ^ 2 * ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) := by ring
    rw [hprod, map_mul, h4, one_mul]
  calc ((jacobiSym (c₁.val : ℤ) p : ℂ) * G) * ((jacobiSym (c₂.val : ℤ) p : ℂ) * G)
      = ((jacobiSym (c₁.val : ℤ) p : ℂ) * (jacobiSym (c₂.val : ℤ) p : ℂ)) * G ^ 2 := by ring
    _ = (p : ℂ) * etaP p ⟨x, y⟩ := by rw [hcc, hG2, mul_comm]

/-- Coprime CRT multiplicativity of 2D Gauss sums. -/
private lemma gauss_crt {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hcop : Nat.Coprime M₁ M₂)
    {χ₁ χ₂ : GaussianInt → ℂ} {τ₁ τ₂ : ℂ}
    (hp₁ : ∀ z u v, χ₁ ⟨z.re + M₁ * u, z.im + M₁ * v⟩ = χ₁ z)
    (hp₂ : ∀ z u v, χ₂ ⟨z.re + M₂ * u, z.im + M₂ * v⟩ = χ₂ z)
    (hm₁ : ∀ z w, χ₁ (z * w) = χ₁ z * χ₁ w)
    (hm₂ : ∀ z w, χ₂ (z * w) = χ₂ z * χ₂ w)
    (hg₁ : ∀ x y : ℤ,
      (∑ a ∈ Finset.range M₁, ∑ b ∈ Finset.range M₁,
        χ₁ ⟨(a : ℤ), (b : ℤ)⟩ * eAdd ((((a : ℤ) * x + (b : ℤ) * y : ℤ) : ℝ) / (M₁ : ℝ))) =
      τ₁ * χ₁ ⟨x, y⟩)
    (hg₂ : ∀ x y : ℤ,
      (∑ a ∈ Finset.range M₂, ∑ b ∈ Finset.range M₂,
        χ₂ ⟨(a : ℤ), (b : ℤ)⟩ * eAdd ((((a : ℤ) * x + (b : ℤ) * y : ℤ) : ℝ) / (M₂ : ℝ))) =
      τ₂ * χ₂ ⟨x, y⟩)
    (x y : ℤ) :
    (∑ a ∈ Finset.range (M₁ * M₂), ∑ b ∈ Finset.range (M₁ * M₂),
      (χ₁ ⟨(a : ℤ), (b : ℤ)⟩ * χ₂ ⟨(a : ℤ), (b : ℤ)⟩) *
        eAdd ((((a : ℤ) * x + (b : ℤ) * y : ℤ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ))) =
    (τ₁ * τ₂ * χ₁ ⟨(M₂ : ℤ), 0⟩ * χ₂ ⟨(M₁ : ℤ), 0⟩) *
      (χ₁ ⟨x, y⟩ * χ₂ ⟨x, y⟩) := by
  have hM1 : 0 < M₁ := NeZero.pos M₁
  have hM2 : 0 < M₂ := NeZero.pos M₂
  have : NeZero (M₁ * M₂) := ⟨(Nat.mul_pos hM1 hM2).ne'⟩
  have hmod1 : ∀ z w : GaussianInt, (M₁ : ℤ) ∣ z.re - w.re → (M₁ : ℤ) ∣ z.im - w.im →
      χ₁ z = χ₁ w := by
    intro z w ⟨u, hu⟩ ⟨v, hv⟩
    rw [show z = ⟨w.re + M₁ * u, w.im + M₁ * v⟩ by ext <;> dsimp <;> linarith, hp₁]
  have hmod2 : ∀ z w : GaussianInt, (M₂ : ℤ) ∣ z.re - w.re → (M₂ : ℤ) ∣ z.im - w.im →
      χ₂ z = χ₂ w := by
    intro z w ⟨u, hu⟩ ⟨v, hv⟩
    rw [show z = ⟨w.re + M₂ * u, w.im + M₂ * v⟩ by ext <;> dsimp <;> linarith, hp₂]
  let crt : ZMod M₁ × ZMod M₂ → ZMod (M₁ * M₂) := fun q =>
    (M₂ : ZMod (M₁ * M₂)) * (q.1.val : ZMod (M₁ * M₂)) +
    (M₁ : ZMod (M₁ * M₂)) * (q.2.val : ZMod (M₁ * M₂))
  have hcrt_inj : Function.Injective crt := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    obtain ⟨k, hk⟩ : ((M₁ * M₂ : ℕ) : ℤ) ∣
        ((M₂ : ℤ) * (a₁.val : ℤ) + (M₁ : ℤ) * (a₂.val : ℤ)) -
        ((M₂ : ℤ) * (b₁.val : ℤ) + (M₁ : ℤ) * (b₂.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      dsimp [crt] at h; rw [h, sub_self]
    have hd1 : (M₁ : ℤ) ∣ (M₂ : ℤ) * ((a₁.val : ℤ) - (b₁.val : ℤ)) := by
      refine ⟨(b₂.val : ℤ) - (a₂.val : ℤ) + (M₂ : ℤ) * k, ?_⟩
      push_cast at hk; linarith
    have hd2 : (M₂ : ℤ) ∣ (M₁ : ℤ) * ((a₂.val : ℤ) - (b₂.val : ℤ)) := by
      refine ⟨(b₁.val : ℤ) - (a₁.val : ℤ) + (M₁ : ℤ) * k, ?_⟩
      push_cast at hk; linarith
    have hc1 : IsCoprime (M₁ : ℤ) (M₂ : ℤ) := hcop.isCoprime
    have he1 : a₁ = b₁ := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M₁).mpr (hc1.dvd_of_dvd_mul_left hd1)
      push_cast at this; simp only [ZMod.natCast_zmod_val, sub_eq_zero] at this; exact this
    have he2 : a₂ = b₂ := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M₂).mpr (hc1.symm.dvd_of_dvd_mul_left hd2)
      push_cast at this; simp only [ZMod.natCast_zmod_val, sub_eq_zero] at this; exact this
    exact Prod.ext he1 he2
  have hcard : Fintype.card (ZMod M₁ × ZMod M₂) = Fintype.card (ZMod (M₁ * M₂)) := by
    simp [ZMod.card]
  let ec : ZMod M₁ × ZMod M₂ ≃ ZMod (M₁ * M₂) :=
    Equiv.ofBijective crt ((Fintype.bijective_iff_injective_and_card crt).mpr ⟨hcrt_inj, hcard⟩)
  rw [sum_range_eq_sum_zmod (M₁ * M₂) (fun a => ∑ b ∈ Finset.range (M₁ * M₂), (χ₁ ⟨a, b⟩ * χ₂ ⟨a,
    b⟩) * eAdd (((a * x + b * y : ℤ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)))]
  have hinner12 : ∀ a : ZMod (M₁ * M₂), (∑ b ∈ Finset.range (M₁ * M₂), (χ₁ ⟨(a.val : ℤ), b⟩ *
    χ₂ ⟨(a.val : ℤ), b⟩) * eAdd ((((a.val : ℤ) * x + b * y : ℤ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ))) =
    ∑ b : ZMod (M₁ * M₂), (χ₁ ⟨(a.val : ℤ), (b.val : ℤ)⟩ * χ₂ ⟨(a.val : ℤ), (b.val : ℤ)⟩) *
    eAdd ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) := fun a =>
    sum_range_eq_sum_zmod (M₁ * M₂) (fun b => (χ₁ ⟨(a.val : ℤ), b⟩ * χ₂ ⟨(a.val : ℤ), b⟩) *
    eAdd ((((a.val : ℤ) * x + b * y : ℤ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)))
  simp_rw [hinner12]
  conv_lhs =>
    rw [← Equiv.sum_comp ec]
    arg 2; ext a
    rw [← Equiv.sum_comp ec]
  have hterm : ∀ (a b : ZMod M₁ × ZMod M₂),
      (χ₁ ⟨((ec a).val : ℤ), ((ec b).val : ℤ)⟩ * χ₂ ⟨((ec a).val : ℤ), ((ec b).val : ℤ)⟩) *
        eAdd (((((ec a).val : ℤ) * x + ((ec b).val : ℤ) * y : ℤ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) =
      χ₁ ⟨(M₂ : ℤ), 0⟩ * χ₂ ⟨(M₁ : ℤ), 0⟩ *
        (χ₁ ⟨(a.1.val : ℤ), (b.1.val : ℤ)⟩ *
          eAdd ((((a.1.val : ℤ) * x + (b.1.val : ℤ) * y : ℤ) : ℝ) / (M₁ : ℝ))) *
        (χ₂ ⟨(a.2.val : ℤ), (b.2.val : ℤ)⟩ *
          eAdd ((((a.2.val : ℤ) * x + (b.2.val : ℤ) * y : ℤ) : ℝ) / (M₂ : ℝ))) := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    obtain ⟨ka, hka⟩ : ((M₁ * M₂ : ℕ) : ℤ) ∣
        ((ec (a₁, a₂)).val : ℤ) - ((M₂ : ℤ) * (a₁.val : ℤ) + (M₁ : ℤ) * (a₂.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      simp [ec, crt]
    obtain ⟨kb, hkb⟩ : ((M₁ * M₂ : ℕ) : ℤ) ∣
        ((ec (b₁, b₂)).val : ℤ) - ((M₂ : ℤ) * (b₁.val : ℤ) + (M₁ : ℤ) * (b₂.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      simp [ec, crt]
    have hχ1 : χ₁ ⟨((ec (a₁, a₂)).val : ℤ), ((ec (b₁, b₂)).val : ℤ)⟩ =
        χ₁ ⟨(M₂ : ℤ), 0⟩ * χ₁ ⟨(a₁.val : ℤ), (b₁.val : ℤ)⟩ := by
      rw [← hm₁]
      refine hmod1 _ _ ⟨(a₂.val : ℤ) + (M₂ : ℤ) * ka, ?_⟩ ⟨(b₂.val : ℤ) + (M₂ : ℤ) * kb, ?_⟩ <;>
        (simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; push_cast at hka hkb; linarith)
    have hχ2 : χ₂ ⟨((ec (a₁, a₂)).val : ℤ), ((ec (b₁, b₂)).val : ℤ)⟩ =
        χ₂ ⟨(M₁ : ℤ), 0⟩ * χ₂ ⟨(a₂.val : ℤ), (b₂.val : ℤ)⟩ := by
      rw [← hm₂]
      refine hmod2 _ _ ⟨(a₁.val : ℤ) + (M₁ : ℤ) * ka, ?_⟩ ⟨(b₁.val : ℤ) + (M₁ : ℤ) * kb, ?_⟩ <;>
        (simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; push_cast at hka hkb; linarith)
    have he : eAdd (((((ec (a₁, a₂)).val : ℤ) * x + ((ec (b₁, b₂)).val : ℤ) * y : ℤ) : ℝ) /
        ((M₁ * M₂ : ℕ) : ℝ)) =
        eAdd ((((a₁.val : ℤ) * x + (b₁.val : ℤ) * y : ℤ) : ℝ) / (M₁ : ℝ)) *
        eAdd ((((a₂.val : ℤ) * x + (b₂.val : ℤ) * y : ℤ) : ℝ) / (M₂ : ℝ)) := by
      rw [← eAdd_add]
      have hr1 : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM1.ne'
      have hr2 : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM2.ne'
      have hsplit : ((((ec (a₁, a₂)).val : ℤ) * x + ((ec (b₁, b₂)).val : ℤ) * y : ℤ) : ℝ) /
          ((M₁ * M₂ : ℕ) : ℝ) =
          ((((a₁.val : ℤ) * x + (b₁.val : ℤ) * y : ℤ) : ℝ) / (M₁ : ℝ) +
           (((a₂.val : ℤ) * x + (b₂.val : ℤ) * y : ℤ) : ℝ) / (M₂ : ℝ)) +
          ((ka * x + kb * y : ℤ) : ℝ) := by
        have hlin : ((ec (a₁, a₂)).val : ℤ) * x + ((ec (b₁, b₂)).val : ℤ) * y =
            (M₂ : ℤ) * ((a₁.val : ℤ) * x + (b₁.val : ℤ) * y) +
            (M₁ : ℤ) * ((a₂.val : ℤ) * x + (b₂.val : ℤ) * y) +
            ((M₁ * M₂ : ℕ) : ℤ) * (ka * x + kb * y) := by
          have ea : ((ec (a₁, a₂)).val : ℤ) = (M₂ : ℤ) * (a₁.val : ℤ) + (M₁ : ℤ) * (a₂.val : ℤ) +
            ((M₁ * M₂ : ℕ) : ℤ) * ka := by linarith
          have eb : ((ec (b₁, b₂)).val : ℤ) = (M₂ : ℤ) * (b₁.val : ℤ) + (M₁ : ℤ) * (b₂.val : ℤ) +
            ((M₁ * M₂ : ℕ) : ℤ) * kb := by linarith
          rw [ea, eb]; ring
        have hlinR : ((((ec (a₁, a₂)).val : ℤ) * x + ((ec (b₁, b₂)).val : ℤ) * y : ℤ) : ℝ) =
            (M₂ : ℝ) * (((a₁.val : ℤ) * x + (b₁.val : ℤ) * y : ℤ) : ℝ) +
            (M₁ : ℝ) * (((a₂.val : ℤ) * x + (b₂.val : ℤ) * y : ℤ) : ℝ) +
            ((M₁ : ℝ) * (M₂ : ℝ)) * ((ka * x + kb * y : ℤ) : ℝ) := by
          exact_mod_cast hlin
        rw [hlinR, Nat.cast_mul]; field_simp
      rw [hsplit, eAdd_add_int]
    rw [hχ1, hχ2, he]; ring
  simp_rw [hterm]
  have hfact :
      (∑ a : ZMod M₁ × ZMod M₂, ∑ b : ZMod M₁ × ZMod M₂,
        χ₁ ⟨(M₂ : ℤ), 0⟩ * χ₂ ⟨(M₁ : ℤ), 0⟩ *
          (χ₁ ⟨(a.1.val : ℤ), (b.1.val : ℤ)⟩ *
            eAdd ((((a.1.val : ℤ) * x + (b.1.val : ℤ) * y : ℤ) : ℝ) / (M₁ : ℝ))) *
          (χ₂ ⟨(a.2.val : ℤ), (b.2.val : ℤ)⟩ *
            eAdd ((((a.2.val : ℤ) * x + (b.2.val : ℤ) * y : ℤ) : ℝ) / (M₂ : ℝ)))) =
      χ₁ ⟨(M₂ : ℤ), 0⟩ * χ₂ ⟨(M₁ : ℤ), 0⟩ *
        (∑ a₁ : ZMod M₁, ∑ b₁ : ZMod M₁,
          χ₁ ⟨(a₁.val : ℤ), (b₁.val : ℤ)⟩ *
            eAdd ((((a₁.val : ℤ) * x + (b₁.val : ℤ) * y : ℤ) : ℝ) / (M₁ : ℝ))) *
        (∑ a₂ : ZMod M₂, ∑ b₂ : ZMod M₂,
          χ₂ ⟨(a₂.val : ℤ), (b₂.val : ℤ)⟩ *
            eAdd ((((a₂.val : ℤ) * x + (b₂.val : ℤ) * y : ℤ) : ℝ) / (M₂ : ℝ))) := by
    let f₁ : ZMod M₁ → ZMod M₁ → ℂ := fun a b =>
      χ₁ ⟨(a.val : ℤ), (b.val : ℤ)⟩ * eAdd ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) /
        (M₁ : ℝ))
    let f₂ : ZMod M₂ → ZMod M₂ → ℂ := fun a b =>
      χ₂ ⟨(a.val : ℤ), (b.val : ℤ)⟩ * eAdd ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) /
        (M₂ : ℝ))
    set c : ℂ := χ₁ ⟨(M₂ : ℤ), 0⟩ * χ₂ ⟨(M₁ : ℤ), 0⟩
    change (∑ a : ZMod M₁ × ZMod M₂, ∑ b : ZMod M₁ × ZMod M₂, c * f₁ a.1 b.1 * f₂ a.2 b.2) =
      c * (∑ a₁, ∑ b₁, f₁ a₁ b₁) * (∑ a₂, ∑ b₂, f₂ a₂ b₂)
    have hinner : (∑ a : ZMod M₁ × ZMod M₂, ∑ b : ZMod M₁ × ZMod M₂, f₁ a.1 b.1 * f₂ a.2 b.2) =
        (∑ a₁, ∑ b₁, f₁ a₁ b₁) * (∑ a₂, ∑ b₂, f₂ a₂ b₂) := by
      calc (∑ a : ZMod M₁ × ZMod M₂, ∑ b : ZMod M₁ × ZMod M₂, f₁ a.1 b.1 * f₂ a.2 b.2)
          = ∑ a₁ : ZMod M₁, ∑ a₂ : ZMod M₂, ∑ b₁ : ZMod M₁, ∑ b₂ : ZMod M₂, f₁ a₁ b₁ * f₂ a₂ b₂ :=
            by
            rw [Fintype.sum_prod_type]
            exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ =>
              Fintype.sum_prod_type _
        _ = ∑ a₁ : ZMod M₁, ∑ b₁ : ZMod M₁, f₁ a₁ b₁ * (∑ a₂ : ZMod M₂, ∑ b₂ : ZMod M₂,
            f₂ a₂ b₂) := by
            refine Fintype.sum_congr _ _ fun a₁ => ?_
            rw [Finset.sum_comm]; refine Fintype.sum_congr _ _ fun b₁ => ?_
            simp_rw [← Finset.mul_sum]
        _ = (∑ a₁, ∑ b₁, f₁ a₁ b₁) * (∑ a₂, ∑ b₂, f₂ a₂ b₂) := by
            rw [Finset.sum_mul]; exact Fintype.sum_congr _ _ fun _ => (Finset.sum_mul _ _ _).symm
    have hpull : (∑ a : ZMod M₁ × ZMod M₂, ∑ b : ZMod M₁ × ZMod M₂, c * f₁ a.1 b.1 * f₂ a.2 b.2) =
        c * (∑ a : ZMod M₁ × ZMod M₂, ∑ b : ZMod M₁ × ZMod M₂, f₁ a.1 b.1 * f₂ a.2 b.2) := by
      rw [Finset.mul_sum]; refine Fintype.sum_congr _ _ fun a => ?_
      rw [Finset.mul_sum]; exact Fintype.sum_congr _ _ fun b => mul_assoc _ _ _
    rw [hpull, hinner, ← mul_assoc]
  rw [hfact]
  have hr1 : ∀ (M : ℕ) [NeZero M] (χ : GaussianInt → ℂ), (∑ a : ZMod M, ∑ b : ZMod M,
    χ ⟨(a.val : ℤ), (b.val : ℤ)⟩ * eAdd ((((a.val : ℤ) * x + (b.val : ℤ) * y : ℤ) : ℝ) /
    (M : ℝ))) = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, χ ⟨a, b⟩ * eAdd (((a * x + b *
    y : ℤ) : ℝ) / (M : ℝ)) := fun M _ χ => ((sum_range_eq_sum_zmod M fun a => ∑ b ∈ Finset.range M,
    χ ⟨a, b⟩ * eAdd (((a * x + b * y : ℤ) : ℝ) / (M : ℝ))).trans (Fintype.sum_congr _ _ fun a =>
    sum_range_eq_sum_zmod M (fun b => χ ⟨(a.val : ℤ), b⟩ * eAdd ((((a.val : ℤ) * x + b *
    y : ℤ) : ℝ) / (M : ℝ))))).symm
  change _ * _ * (∑ a : ZMod M₁, ∑ b : ZMod M₁, _) * (∑ a : ZMod M₂, ∑ b : ZMod M₂, _) = _
  rw [hr1 M₁ χ₁, hr1 M₂ χ₂]
  rw [hg₁, hg₂]; ring

/-- Twist parameter `m ∈ {1, 5, 13, 65}` and combined character `χ_m` of modulus `8 m`. -/
private def IsTwistParam (m : ℕ) : Prop := m = 1 ∨ m = 5 ∨ m = 13 ∨ m = 65

private def etaM (m : ℕ) (z : GaussianInt) : ℂ :=
  (if 5 ∣ m then etaP 5 z else 1) * (if 13 ∣ m then etaP 13 z else 1)

private def chiM (m : ℕ) (z : GaussianInt) : ℂ := chi0 z * etaM m z

private def psiM (m : ℕ) (z : GaussianInt) : ℂ := chiM m z * gToC z

private lemma chiM_one (m : ℕ) : chiM m 1 = 1 := by
  unfold chiM etaM; rw [chi0_one]
  split_ifs <;> simp [etaP_one]

private lemma chiM_mul (m : ℕ) (z w : GaussianInt) :
    chiM m (z * w) = chiM m z * chiM m w := by
  unfold chiM etaM; rw [chi0_mul]
  by_cases h5 : 5 ∣ m <;> by_cases h13 : 13 ∣ m <;> simp only [h5, h13, ↓reduceIte, etaP_mul] <;>
    ring

private lemma chiM_star (m : ℕ) (z : GaussianInt) : chiM m (star z) = star (chiM m z) := by
  unfold chiM etaM; rw [star_mul', star_mul', chi0_star]
  split_ifs <;> simp [etaP_star]

private lemma psiM_one (m : ℕ) : psiM m 1 = 1 := by
  simp [psiM, chiM_one, gToC_one]

private lemma psiM_mul (m : ℕ) (z w : GaussianInt) :
    psiM m (z * w) = psiM m z * psiM m w := by
  unfold psiM; rw [chiM_mul, gToC_mul]; ring

private lemma psiM_star (m : ℕ) (z : GaussianInt) : psiM m (star z) = star (psiM m z) := by
  unfold psiM; rw [star_mul', chiM_star, gToC_star]

private lemma psiM_mul_gI_pow (m k : ℕ) (z : GaussianInt) :
    psiM m (gI ^ k * z) = psiM m z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, psiM_mul, ih]
    have hgI : psiM m gI = 1 := by
      unfold psiM chiM etaM
      have hc : chi0 gI = -Complex.I := by
        simpa [chi0_one] using chi0_mul_gI 1
      have he5 : etaP 5 gI = 1 := by unfold etaP; dsimp [gI]; norm_num
      have he13 : etaP 13 gI = 1 := by unfold etaP; dsimp [gI]; norm_num
      have hg : gToC gI = Complex.I := by
        apply Complex.ext
        · simp [gToC, gI]
        · simp [gToC, gI]
      rw [hc, hg]; split_ifs <;> (simp only [he5, he13, mul_one, neg_mul, Complex.I_mul_I, neg_neg])
    rw [hgI, one_mul]

private lemma chiM_periodic {m : ℕ} (hm : IsTwistParam m) (z : GaussianInt) (u v : ℤ) :
    chiM m ⟨z.re + ((8 * m : ℕ) : ℤ) * u, z.im + ((8 * m : ℕ) : ℤ) * v⟩ = chiM m z := by
  unfold chiM etaM
  have hc0 : chi0 ⟨z.re + ((8 * m : ℕ) : ℤ) * u, z.im + ((8 * m : ℕ) : ℤ) * v⟩ = chi0 z := by
    rw [show ((8 * m : ℕ) : ℤ) * u = 8 * ((m : ℤ) * u) by push_cast; ring,
        show ((8 * m : ℕ) : ℤ) * v = 8 * ((m : ℤ) * v) by push_cast; ring]
    exact chi0_periodic z _ _
  rw [hc0]; congr 1
  rcases hm with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
    simpa [mul_assoc, mul_left_comm, mul_comm] using etaP_periodic 5 z (8 * u) (8 * v)
  · norm_num
    simpa [mul_assoc, mul_left_comm, mul_comm] using etaP_periodic 13 z (8 * u) (8 * v)
  · norm_num
    congr 1
    · simpa [mul_assoc, mul_left_comm, mul_comm] using etaP_periodic 5 z (104 * u) (104 * v)
    · simpa [mul_assoc, mul_left_comm, mul_comm] using etaP_periodic 13 z (40 * u) (40 * v)

private lemma gauss_chiM {m : ℕ} (hm : IsTwistParam m) (x y : ℤ) :
    (∑ a ∈ Finset.range (8 * m), ∑ b ∈ Finset.range (8 * m),
      chiM m ⟨(a : ℤ), (b : ℤ)⟩ *
        eAdd ((((a : ℤ) * x + (b : ℤ) * y : ℤ) : ℝ) / ((8 * m : ℕ) : ℝ))) =
    ((8 * m : ℕ) : ℂ) * Complex.I * chiM m ⟨x, y⟩ := by
  have _h5 : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have _h13 : Fact (Nat.Prime 13) := ⟨prime_thirteen⟩
  have he_sq : ∀ (a : ℤ) (q : ℕ), a.gcd q = 1 → etaP q ⟨a, 0⟩ = 1 := fun a q hcop => by
    unfold etaP
    have h1 : jacobiSym (a ^ 2) q = 1 := jacobiSym.sq_one' hcop
    have hre : (⟨a, 0⟩ : GaussianInt).re ^ 2 + (⟨a, 0⟩ : GaussianInt).im ^ 2 = a ^ 2 := by simp
    rw [hre, h1, Int.cast_one]
  have he5_8 : etaP 5 ⟨8, 0⟩ = 1 := he_sq 8 5 (by norm_num)
  have he13_8 : etaP 13 ⟨8, 0⟩ = 1 := he_sq 8 13 (by norm_num)
  have he5_13 : etaP 5 ⟨13, 0⟩ = 1 := he_sq 13 5 (by norm_num)
  have he13_40 : etaP 13 ⟨40, 0⟩ = 1 := he_sq 40 13 (by norm_num)
  have hchiM5 : ∀ z, chiM 5 z = chi0 z * etaP 5 z := fun z => by
    unfold chiM etaM; norm_num
  have hg40 : ∀ u v : ℤ,
      (∑ a ∈ Finset.range (8 * 5), ∑ b ∈ Finset.range (8 * 5),
        chiM 5 ⟨(a : ℤ), (b : ℤ)⟩ *
          eAdd ((((a : ℤ) * u + (b : ℤ) * v : ℤ) : ℝ) / ((8 * 5 : ℕ) : ℝ))) =
      (40 * Complex.I) * chiM 5 ⟨u, v⟩ := by
    intro u v
    simp_rw [hchiM5]
    have hgc := gauss_crt (M₁ := 8) (M₂ := 5) (by norm_num) chi0_periodic (etaP_periodic 5)
      chi0_mul (etaP_mul 5) gauss_chi0 (gauss_etaP (p := 5) (by norm_num)) u v
    rw [hgc]; simp only [Nat.cast_ofNat, chi0_five, he5_8]; ring
  rcases hm with rfl | rfl | rfl | rfl
  · have h1 : ∀ z, chiM 1 z = chi0 z := fun z => by unfold chiM etaM; norm_num
    simp_rw [h1, Nat.mul_one]; simpa using gauss_chi0 x y
  · simpa using hg40 x y
  · have h13c : ∀ z, chiM 13 z = chi0 z * etaP 13 z := fun z => by unfold chiM etaM; norm_num
    simp_rw [h13c]
    have hgc := gauss_crt (M₁ := 8) (M₂ := 13) (by norm_num) chi0_periodic (etaP_periodic 13)
      chi0_mul (etaP_mul 13) gauss_chi0 (gauss_etaP (p := 13) (by norm_num)) x y
    rw [hgc]; simp only [Nat.cast_ofNat, chi0_thirteen, he13_8]; push_cast; ring
  · have h65c : ∀ z, chiM 65 z = chiM 5 z * etaP 13 z := fun z => by
      unfold chiM etaM; norm_num; ring
    simp_rw [h65c, show (8 * 65 : ℕ) = 40 * 13 by norm_num]
    have hp40 : ∀ z u v, chiM 5 ⟨z.re + (40 : ℕ) * u, z.im + (40 : ℕ) * v⟩ = chiM 5 z :=
      chiM_periodic (Or.inr (Or.inl rfl))
    have hc5_13 : chiM 5 ⟨13, 0⟩ = 1 := by rw [hchiM5, chi0_thirteen, he5_13, mul_one]
    have hgc := gauss_crt (M₁ := 40) (M₂ := 13) (by norm_num) hp40 (etaP_periodic 13)
      (chiM_mul 5) (etaP_mul 13) hg40 (gauss_etaP (p := 13) (by norm_num)) x y
    rw [hgc]; simp only [Nat.cast_ofNat, hc5_13, he13_40]; push_cast; ring

/-! ### Part 3A: Frobenius trace in terms of `quadraticChar` -/

private def unitsMulLeftEquiv {R : Type*} [Monoid R] (u : Rˣ) : R ≃ R :=
  ⟨fun x => (u : R) * x, fun x => (↑u⁻¹ : R) * x,
   fun x => by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul],
   fun x => by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul]⟩

private def unitsMulRightEquiv {R : Type*} [Monoid R] (u : Rˣ) : R ≃ R :=
  ⟨fun x => x * (u : R), fun x => x * (↑u⁻¹ : R),
   fun x => by dsimp; rw [mul_assoc, Units.mul_inv, mul_one],
   fun x => by dsimp; rw [mul_assoc, Units.inv_mul, mul_one]⟩

private lemma card_sq_eq_zmod {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (a : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = a).card : ℤ) =
      1 + quadraticChar (ZMod p) a := by
  by_cases ha : a = 0
  · subst ha
    have hf : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    have hp : Nat.Prime p := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [hf, Finset.card_singleton, MulChar.map_zero]; norm_num
  · by_cases hsq : IsSquare a
    · rcases hsq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h => ha (by rw [hr, h, mul_zero])
      have hne : r ≠ -r := fun h => hr0 <|
        (mul_eq_zero.mp (show (2 : ZMod p) * r = 0 by linear_combination h)).resolve_left
          (fun hc => by
            have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp hc)
            have hge := (Fact.out : Nat.Prime p).two_le; omega)
      have hf : (Finset.univ.filter fun y : ZMod p => y ^ 2 = a) = {r, -r} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hf, Finset.card_pair hne, (quadraticChar_one_iff_isSquare ha).mpr ⟨r, by rw [hr]⟩]
      norm_num
    · have hf : (Finset.univ.filter fun y : ZMod p => y ^ 2 = a) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hy; exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hf, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num

private lemma frobeniusTrace_eq_neg_sum {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (A : ℤ) :
    frobeniusTrace A p =
      -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (A : ZMod p) * x) := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcnt : (affinePointCount A p : ℤ) =
      ∑ x : ZMod p, ((Finset.univ.filter fun y : ZMod p =>
        y ^ 2 = x ^ 3 + (A : ZMod p) * x).card : ℤ) := by
    unfold affinePointCount
    have hbij : ((Finset.range p ×ˢ Finset.range p).filter
        fun pt => ((pt.2 : ℤ) ^ 2) ≡ ((pt.1 : ℤ) ^ 3 + A * (pt.1 : ℤ)) [ZMOD (p : ℤ)]).card =
        ((Finset.univ ×ˢ (Finset.univ : Finset (ZMod p))).filter
          fun pt : ZMod p × ZMod p => pt.2 ^ 2 = pt.1 ^ 3 + (A : ZMod p) * pt.1).card := by
      refine Finset.card_bij (fun pt _ => ((pt.1 : ZMod p), (pt.2 : ZMod p))) ?_ ?_ ?_
      · intro ⟨x, y⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
          true_and, ← ZMod.intCast_eq_intCast_iff] at h ⊢
        push_cast at h; exact h.2
      · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
        have hx := congrArg (fun q : ZMod p × ZMod p => q.1.val) heq
        have hy := congrArg (fun q : ZMod p × ZMod p => q.2.val) heq
        dsimp at hx hy
        rw [ZMod.val_natCast_of_lt h₁.1.1, ZMod.val_natCast_of_lt h₂.1.1] at hx
        rw [ZMod.val_natCast_of_lt h₁.1.2, ZMod.val_natCast_of_lt h₂.1.2] at hy
        exact Prod.ext hx hy
      · intro ⟨x, y⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
        refine ⟨(x.val, y.val), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          ← ZMod.intCast_eq_intCast_iff]
        refine ⟨⟨ZMod.val_lt x, ZMod.val_lt y⟩, ?_⟩
        push_cast; simpa using h
    rw [hbij, Finset.card_filter, Finset.sum_product, Nat.cast_sum]
    refine Fintype.sum_congr _ _ fun x => ?_
    rw [Finset.card_filter]
  unfold frobeniusTrace
  rw [hcnt]
  simp_rw [card_sq_eq_zmod hp2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card p]
  simp

private lemma frobeniusTrace_mod_four_three {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 3)
    (A : ℤ) : frobeniusTrace A p = 0 := by
  have hp2 : p ≠ 2 := by omega
  rw [frobeniusTrace_eq_neg_sum hp2]
  have hneg1 : quadraticChar (ZMod p) (-1 : ZMod p) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; exact hp2), ZMod.card,
      ZMod.χ₄_nat_mod_four, hp4]
    rfl
  let S := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (A : ZMod p) * x)
  suffices h : S = -S by omega
  dsimp [S]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [Equiv.neg_apply]
  rw [show (-x) ^ 3 + (A : ZMod p) * (-x) = (-1 : ZMod p) * (x ^ 3 + (A : ZMod p) * x) by ring,
    map_mul, hneg1, neg_one_mul]

private lemma frobeniusTrace_quad_twist {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {m : ℕ} (hpm : ¬ (p : ℤ) ∣ (m : ℤ)) :
    frobeniusTrace (2 * (m : ℤ) ^ 2) p = jacobiSym (m : ℤ) p * frobeniusTrace 2 p := by
  have hp : Nat.Prime p := Fact.out
  have hm0 : (m : ZMod p) ≠ 0 := fun h => hpm <|
    (ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) p).mp (by simpa using h)
  rw [frobeniusTrace_eq_neg_sum hp2, frobeniusTrace_eq_neg_sum hp2]
  have hsum : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + ((2 * (m : ℤ) ^ 2 : ℤ) : ZMod p) *
    x)) =
      quadraticChar (ZMod p) (m : ZMod p) *
        (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + ((2 : ℤ) : ZMod p) * x)) := by
    let um : (ZMod p)ˣ := Units.mk0 (m : ZMod p) hm0
    conv_lhs => rw [← Equiv.sum_comp (unitsMulLeftEquiv um)]
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun x => ?_
    change quadraticChar (ZMod p) (((m : ZMod p) * x) ^ 3 + _ * ((m : ZMod p) * x)) = _
    have hfac : ((m : ZMod p) * x) ^ 3 + ((2 * (m : ℤ) ^ 2 : ℤ) : ZMod p) * ((m : ZMod p) * x) =
        (m : ZMod p) ^ 2 * (m : ZMod p) * (x ^ 3 + ((2 : ℤ) : ZMod p) * x) := by
      push_cast; ring
    rw [hfac, map_mul, map_mul, map_pow, quadraticChar_sq_one hm0, one_mul]
  rw [hsum, jacobiSym_eq_legendre]
  simp only [legendreSym, Int.cast_natCast]; ring

/-! ### Part 3B: Jacobi-Dirichlet evaluation of `frobeniusTrace 2 p` for `p ≡ 1 (mod 4)` -/

private lemma sum_zmod_eq_zero_of_pow_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {r : ℕ}
    (hr0 : 0 < r) (hr1 : r < p - 1) :
    (∑ v : ZMod p, v ^ r) = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hne1 : (g : ZMod p) ^ r ≠ 1 := by
    intro h
    have hu : g ^ r = 1 := Units.ext (by simpa using h)
    have hdvd : orderOf g ∣ r := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : Nat.Prime p)] at hdvd
    exact absurd (Nat.le_of_dvd hr0 hdvd) (by omega)
  let S := ∑ v : ZMod p, v ^ r
  have hmul : (g : ZMod p) ^ r * S = S := by
    dsimp [S]; rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (unitsMulLeftEquiv g)]
    refine Fintype.sum_congr _ _ fun v => ?_
    simp only [unitsMulLeftEquiv, Equiv.coe_fn_mk, mul_pow]
  exact (mul_eq_zero.mp (show ((g : ZMod p) ^ r - 1) * S = 0 by
    linear_combination hmul)).resolve_left (sub_ne_zero.mpr hne1)

private lemma jacobiSym_two_of_odd {n : ℕ} (hn : Odd n) :
    jacobiSym 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  rw [jacobiSym.at_two hn, ZMod.χ₈_nat_mod_eight]
  rcases hn with ⟨k, rfl⟩
  have h : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 ∨
      (2 * k + 1) % 8 = 5 ∨ (2 * k + 1) % 8 = 7 := by omega
  rcases h with h | h | h | h <;> (rw [h]; rfl)

private lemma jacobiSym_d_of_sum_sq {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {c d : ℤ} (hsum : c ^ 2 + d ^ 2 = (p : ℤ)) (hd : d ≠ 0) :
    ∀ k : ℕ, ∀ m : ℕ, d.natAbs = 2 ^ k * m → Odd m →
      jacobiSym d p = (jacobiSym 2 p) ^ k := by
  intro k m hdm hm
  have hsign : jacobiSym d p = jacobiSym (d.natAbs : ℤ) p := by
    rcases Int.natAbs_eq d with h | h
    · conv_lhs => rw [h]
    · conv_lhs => rw [h]
      rw [show (-(d.natAbs : ℤ)) = (-1) * (d.natAbs : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one (hp.odd_of_ne_two (by omega))]
      have h1 : ZMod.χ₄ p = 1 := by rw [ZMod.χ₄_nat_mod_four, hp4]; rfl
      rw [h1, one_mul]
  rw [hsign, hdm]; push_cast; rw [jacobiSym.mul_left, jacobiSym.pow_left]
  suffices hmp : jacobiSym (m : ℤ) p = 1 by rw [hmp, mul_one]
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  rw [jacobiSym.quadratic_reciprocity hm hpo]
  have hev : Even (m / 2 * (p / 2)) := Even.mul_left ⟨p / 4, by omega⟩ _
  rw [Even.neg_one_pow hev, one_mul]
  have hmod : (p : ℤ) % (m : ℤ) = (c ^ 2) % (m : ℤ) := by
    have hd2 : (m : ℤ) ∣ d ^ 2 := by
      rw [← Int.natAbs_sq, hdm]; push_cast
      exact ⟨(2 ^ k : ℤ) ^ 2 * (m : ℤ), by ring⟩
    rcases hd2 with ⟨t, ht⟩
    rw [← hsum, ht, Int.add_mul_emod_self_left]
  rw [jacobiSym.mod_left' hmod]
  apply jacobiSym.sq_one'
  by_contra hne
  obtain ⟨q, hqp, hqc, hqm⟩ : ∃ q : ℕ, Nat.Prime q ∧ (q : ℤ) ∣ c ∧ (q : ℤ) ∣ (m : ℤ) := by
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    exact ⟨q, hqp, Int.dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_left c m),
      Int.dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_right c m)⟩
  have hqd : (q : ℤ) ∣ d := by
    have : (m : ℤ) ∣ (d.natAbs : ℤ) := by rw [hdm]; exact ⟨(2 ^ k : ℤ), by push_cast; ring⟩
    exact Int.dvd_natAbs.mp (Int.dvd_trans hqm this)
  have hqp2 : (q ^ 2 : ℕ) ∣ p := by
    rw [← Int.ofNat_dvd, Nat.cast_pow, ← hsum]
    rcases hqc with ⟨a, rfl⟩; rcases hqd with ⟨b, rfl⟩
    exact ⟨a ^ 2 + b ^ 2, by ring⟩
  have hle : q ^ 2 ≤ p := Nat.le_of_dvd hp.pos hqp2
  have hqe : q = p := ((hp.dvd_iff_eq hqp.ne_one).mp (dvd_trans ⟨q, by ring⟩ hqp2)).symm
  subst hqe
  nlinarith [hqp.two_le]

private lemma exists_pow_two_mul_odd : ∀ n : ℕ, n ≠ 0 → ∃ k m : ℕ, n = 2 ^ k * m ∧ Odd m
  | 0, h => (h rfl).elim
  | n + 1, _ => by
    by_cases he : (n + 1) % 2 = 0
    · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      have hne : (n + 1) / 2 ≠ 0 := by omega
      obtain ⟨k, m, hm, ho⟩ := exists_pow_two_mul_odd ((n + 1) / 2) hne
      exact ⟨k + 1, m, by rw [pow_succ', mul_assoc, ← hm]; omega, ho⟩
    · exact ⟨0, n + 1, by simp, ⟨n / 2, by omega⟩⟩

private lemma jacobiSym_add_of_sum_sq {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {c d : ℤ} (hnorm : c ^ 2 + d ^ 2 = (p : ℤ)) (hcd_odd : (c + d) % 2 = 1) :
    jacobiSym (c + d) p = if (c + d) % 8 = 1 ∨ (c + d) % 8 = 7 then 1 else -1 := by
  have hpo : Odd p := ⟨p / 2, by omega⟩
  have hq : Even (p / 2) := ⟨p / 4, by omega⟩
  let n : ℕ := (c + d).natAbs
  have hn_odd : Odd n := by
    rw [Int.natAbs_odd]; exact ⟨(c + d - 1) / 2, by omega⟩
  have hsign : jacobiSym (c + d) p = jacobiSym (n : ℤ) p := by
    rcases Int.natAbs_eq (c + d) with h | h
    · conv_lhs => rw [h]
    · conv_lhs => rw [h]
      rw [show (-(n : ℤ)) = (-1) * (n : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hpo, ZMod.χ₄_nat_mod_four, hp4]
      simp
  rw [hsign, jacobiSym.quadratic_reciprocity hn_odd hpo,
    Even.neg_one_pow (Even.mul_left hq _), one_mul]
  have hmod : (p : ℤ) % (n : ℤ) = (2 * c ^ 2) % (n : ℤ) := by
    have h : (p : ℤ) = 2 * c ^ 2 + (n : ℤ) *
        (if 0 ≤ c + d then c + d - 2 * c else -(c + d - 2 * c)) := by
      split_ifs with h0
      · rw [Int.natAbs_of_nonneg h0, ← hnorm]; ring
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0), ← hnorm]; ring
    conv_lhs => rw [h]
    rw [Int.add_mul_emod_self_left]
  have hcop_cn : c.gcd (n : ℤ) = 1 := by
    by_contra hne
    obtain ⟨r, hrp, hrc, hrn⟩ : ∃ r : ℕ, Nat.Prime r ∧ (r : ℤ) ∣ c ∧ (r : ℤ) ∣ (n : ℤ) := by
      obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne
      exact ⟨r, hrp, Int.dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left c n),
        Int.dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right c n)⟩
    have hrcd : (r : ℤ) ∣ c + d := Int.dvd_natAbs.mp hrn
    have hrd : (r : ℤ) ∣ d := (dvd_add_right hrc).mp hrcd
    have hr2p : (r ^ 2 : ℕ) ∣ p := by
      rw [← Int.ofNat_dvd, Nat.cast_pow, ← hnorm]
      rcases hrc with ⟨a, rfl⟩; rcases hrd with ⟨b, rfl⟩; exact ⟨a ^ 2 + b ^ 2, by ring⟩
    have hre : r = p := ((hp.dvd_iff_eq hrp.ne_one).mp (dvd_trans ⟨r, by ring⟩ hr2p)).symm
    rw [hre] at hr2p
    nlinarith [Nat.le_of_dvd hp.pos hr2p, hp.two_le]
  rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.sq_one' hcop_cn, mul_one,
    jacobiSym_two_of_odd hn_odd]
  have hn8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
    rcases hn_odd with ⟨t, ht⟩; omega
  rcases Int.natAbs_eq (c + d) with h | h
  · have hm : (c + d) % 8 = ((n % 8 : ℕ) : ℤ) := by rw [h]; exact_mod_cast rfl
    rcases hn8 with h8 | h8 | h8 | h8 <;> (rw [h8] at hm ⊢; norm_num [hm])
  · rcases hn8 with h8 | h8 | h8 | h8 <;>
      (have hm : (c + d) % 8 = (8 - (n % 8 : ℕ)) % 8 := by omega
       rw [h8] at hm ⊢; norm_num [hm])

private lemma gInt_sum_ofInt {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, (⟨f x, 0⟩ : GaussianInt)) = ⟨∑ x ∈ s, f x, 0⟩ := by
  classical
  refine Finset.induction_on s rfl fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
  ext <;> simp

private lemma dirichlet_mod16_eq {p q k m : ℕ} {c d : ℤ} {i₀ : ZMod p}
    (hp_eq : (p : ℤ) = c ^ 2 + d ^ 2) (hq_eq : (q : ℤ) = ((p : ℤ) - 1) / 4)
    (hc_odd : c % 2 = 1) (hd_even : d % 2 = 0) (hcd_mod4 : (c + d) % 4 = 1)
    (hdm : d.natAbs = 2 ^ k * m) (hk_pos : 1 ≤ k) (hi₀_sq : i₀ ^ 2 = -1) :
    ((if (c + d) % 8 = 1 ∨ (c + d) % 8 = -1 % 8 then (1 : ℤ) else -1) : ZMod p) *
      (((if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℤ) else -1) ^ k : ℤ) : ZMod p) *
        i₀ ^ (q % 4) =
      ((( (-gI) ^ ((d / 2) % 4).toNat ).re : ZMod p) +
       ((( (-gI) ^ ((d / 2) % 4).toNat ).im : ZMod p) * i₀)) := by
  have h4 : (d / 2) % 4 = 0 ∨ (d / 2) % 4 = 1 ∨ (d / 2) % 4 = 2 ∨ (d / 2) % 4 = 3 := by omega
  have hi02 : i₀ * i₀ = -1 := by rwa [← sq]
  have hgI2 : gI * gI = -1 := by ext <;> simp [gI]
  have hgsq : (-gI) ^ (2 : ℕ) = -1 := by rw [neg_sq, sq, hgI2]
  have hng3 : (-(⟨0, 1⟩ : GaussianInt)) ^ (3 : ℕ) = ⟨0, 1⟩ := by
    rw [pow_succ, pow_succ, pow_one]; ext <;> simp
  have hk1_of : d % 4 = 2 → k = 1 := fun hd4 => by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have h4d : (4 : ℕ) ∣ d.natAbs := by
      rw [hdm]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk2) m
    have : (4 : ℤ) ∣ d := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h4d)
    omega
  rcases h4 with hd4 | hd4 | hd4 | hd4
  · obtain ⟨a, ha⟩ : ∃ a, d = 8 * a := ⟨d / 8, by omega⟩
    rcases (show c % 8 = 1 ∨ c % 8 = 5 by omega) with hc | hc
    · obtain ⟨b, hb⟩ : ∃ b, c = 8 * b + 1 := ⟨c / 8, by omega⟩
      have hp16 : (p : ℤ) - 1 = 16 * (4 * b ^ 2 + b + 4 * a ^ 2) := by rw [hp_eq, ha, hb]; ring
      rw [hd4, show p % 8 = 1 by omega, show q % 4 = 0 by omega, show (c + d) % 8 = 1 by omega]
      norm_num
    · obtain ⟨b, hb⟩ : ∃ b, c = 8 * b + 5 := ⟨c / 8, by omega⟩
      have hp16 : (p : ℤ) - 1 = 16 * (4 * b ^ 2 + 5 * b + 1 + 4 * a ^ 2) + 8 := by
        rw [hp_eq, ha, hb]; ring
      rw [hd4, show p % 8 = 1 by omega, show q % 4 = 2 by omega, show (c + d) % 8 = 5 by omega]
      norm_num [sq, hi02]
  · obtain ⟨a, ha⟩ : ∃ a, d = 8 * a + 2 := ⟨d / 8, by omega⟩
    have hk1 : k = 1 := hk1_of (by omega)
    rcases (show c % 8 = 3 ∨ c % 8 = 7 by omega) with hc | hc
    · obtain ⟨b, hb⟩ : ∃ b, c = 8 * b + 3 := ⟨c / 8, by omega⟩
      have hp16 : (p : ℤ) - 1 = 16 * (4 * b ^ 2 + 3 * b + 4 * a ^ 2 + 2 * a) + 12 := by
        rw [hp_eq, ha, hb]; ring
      rw [hd4, hk1, show p % 8 = 5 by omega, show q % 4 = 3 by omega, show (c + d) % 8 = 5 by omega]
      norm_num [pow_succ, hi02, gI]
    · obtain ⟨b, hb⟩ : ∃ b, c = 8 * b + 7 := ⟨c / 8, by omega⟩
      have hp16 : (p : ℤ) - 1 = 16 * (4 * b ^ 2 + 7 * b + 3 + 4 * a ^ 2 + 2 * a) + 4 := by
        rw [hp_eq, ha, hb]; ring
      rw [hd4, hk1, show p % 8 = 5 by omega, show q % 4 = 1 by omega, show (c + d) % 8 = 1 by omega]
      norm_num [gI]
  · obtain ⟨a, ha⟩ : ∃ a, d = 8 * a + 4 := ⟨d / 8, by omega⟩
    rcases (show c % 8 = 1 ∨ c % 8 = 5 by omega) with hc | hc
    · obtain ⟨b, hb⟩ : ∃ b, c = 8 * b + 1 := ⟨c / 8, by omega⟩
      have hp16 : (p : ℤ) - 1 = 16 * (4 * b ^ 2 + b + 4 * a ^ 2 + 4 * a + 1) := by
        rw [hp_eq, ha, hb]; ring
      rw [hd4, show p % 8 = 1 by omega, show q % 4 = 0 by omega, show (c + d) % 8 = 5 by omega]
      norm_num
      change (-1 : ZMod p) = (((-gI) ^ (2 : ℕ)).re : ZMod p) + (((-gI) ^ (2 : ℕ)).im : ZMod p) * i₀
      simp [hgsq]
    · obtain ⟨b, hb⟩ : ∃ b, c = 8 * b + 5 := ⟨c / 8, by omega⟩
      have hp16 : (p : ℤ) - 1 = 16 * (4 * b ^ 2 + 5 * b + 2 + 4 * a ^ 2 + 4 * a) + 8 := by
        rw [hp_eq, ha, hb]; ring
      rw [hd4, show p % 8 = 1 by omega, show q % 4 = 2 by omega, show (c + d) % 8 = 1 by omega]
      norm_num [sq, hi02]
      change (-1 : ZMod p) = (((-gI) ^ (2 : ℕ)).re : ZMod p) + (((-gI) ^ (2 : ℕ)).im : ZMod p) * i₀
      simp [hgsq]
  · obtain ⟨a, ha⟩ : ∃ a, d = 8 * a + 6 := ⟨d / 8, by omega⟩
    have hk1 : k = 1 := hk1_of (by omega)
    rcases (show c % 8 = 3 ∨ c % 8 = 7 by omega) with hc | hc
    · obtain ⟨b, hb⟩ : ∃ b, c = 8 * b + 3 := ⟨c / 8, by omega⟩
      have hp16 : (p : ℤ) - 1 = 16 * (4 * b ^ 2 + 3 * b + 4 * a ^ 2 + 6 * a + 2) + 12 := by
        rw [hp_eq, ha, hb]; ring
      rw [hd4, hk1, show p % 8 = 5 by omega, show q % 4 = 3 by omega, show (c + d) % 8 = 1 by omega]
      norm_num [pow_succ, hi02]; simp [gI, hng3]
    · obtain ⟨b, hb⟩ : ∃ b, c = 8 * b + 7 := ⟨c / 8, by omega⟩
      have hp16 : (p : ℤ) - 1 = 16 * (4 * b ^ 2 + 7 * b + 4 * a ^ 2 + 6 * a + 5) + 4 := by
        rw [hp_eq, ha, hb]; ring
      rw [hd4, hk1, show p % 8 = 5 by omega, show q % 4 = 1 by omega, show (c + d) % 8 = 5 by omega]
      norm_num; simp [gI, hng3]

private lemma dirichlet_cd_pow {p q : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1)
    (hq : p = 4 * q + 1) {c d : ℤ} {i₀ : ZMod p}
    (hnorm : c ^ 2 + d ^ 2 = (p : ℤ)) (hdi₀ : (d : ZMod p) * i₀ = -(c : ZMod p)) :
    (2 : ZMod p) ^ q * ((jacobiSym (c + d) p : ZMod p) * (jacobiSym d p : ZMod p) * (-i₀) ^ q) =
      1 := by
  have _ := hp4
  have hp : Nat.Prime p := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := fun hc => hp2 <|
    ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hc)).resolve_left hp.ne_one
  have hd_ne : (d : ZMod p) ≠ 0 := fun hd0 => by
    have hc0 : (c : ZMod p) = 0 := by
      have h := hdi₀; rw [hd0, zero_mul] at h; exact neg_eq_zero.mp h.symm
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0 with ⟨a, ha⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd0 with ⟨b, hb⟩
    have hpe : (p : ℤ) = (p : ℤ) ^ 2 * (a ^ 2 + b ^ 2) := by
      calc (p : ℤ) = c ^ 2 + d ^ 2 := hnorm.symm
        _ = (p : ℤ) ^ 2 * (a ^ 2 + b ^ 2) := by rw [ha, hb]; ring
    have hdv : (p : ℤ) ^ 2 ∣ (p : ℤ) := ⟨a ^ 2 + b ^ 2, hpe⟩
    have hle : (p : ℤ) ^ 2 ≤ (p : ℤ) := Int.le_of_dvd (Nat.cast_pos.mpr hp.pos) hdv
    have hp2z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith
  have hcd_sq : ((c + d : ℤ) : ZMod p) ^ (2 * q) =
      (2 : ZMod p) ^ q * ((c * d : ℤ) : ZMod p) ^ q := by
    have hsq : ((c + d : ℤ) : ZMod p) ^ 2 = (2 : ZMod p) * ((c * d : ℤ) : ZMod p) := by
      have h0 : ((c ^ 2 + d ^ 2 : ℤ) : ZMod p) = 0 := by
        rw [hnorm]; exact_mod_cast ZMod.natCast_self p
      push_cast at h0 ⊢; linear_combination h0
    rw [pow_mul, hsq, mul_pow]
  have hcd_i0 : ((c * d : ℤ) : ZMod p) ^ q = (-i₀) ^ q * (d : ZMod p) ^ (2 * q) := by
    have h1 : ((c * d : ℤ) : ZMod p) = (-i₀) * (d : ZMod p) ^ 2 := by
      push_cast
      calc (c : ZMod p) * (d : ZMod p) = -((d : ZMod p) * i₀) * (d : ZMod p) := by rw [hdi₀]; ring
        _ = (-i₀) * (d : ZMod p) ^ 2 := by ring
    rw [h1, mul_pow, ← pow_mul, mul_comm 2 q]
  rw [hcd_i0] at hcd_sq
  have hcd_ne : ((c + d : ℤ) : ZMod p) ≠ 0 := fun h0 => by
    have hqp : 2 * q ≠ 0 := by have := hp.two_le; omega
    rw [h0, zero_pow hqp] at hcd_sq
    have hi0_ne : (-i₀) ^ q ≠ 0 := fun h => by
      have hi0 : i₀ = 0 := neg_eq_zero.mp (eq_zero_of_pow_eq_zero h)
      have hc0 : (c : ZMod p) = 0 := by
        have ht := hdi₀; rw [hi0, mul_zero] at ht; exact neg_eq_zero.mp ht.symm
      have hpc : (p : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0
      have hcd : (p : ℤ) ∣ c + d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      exact hd_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr ((dvd_add_right hpc).mp hcd))
    exact mul_ne_zero (pow_ne_zero q h2_ne)
      (mul_ne_zero hi0_ne (pow_ne_zero (2 * q) hd_ne)) hcd_sq.symm
  have hjp : ∀ a : ℤ, (a : ZMod p) ^ (2 * q) = (jacobiSym a p : ZMod p) := fun a => by
    rw [show 2 * q = p / 2 by omega, jacobiSym_eq_legendre, ← legendreSym.eq_pow]
  have hcd_sq1 : (jacobiSym (c + d) p : ZMod p) ^ 2 = 1 := by
    rw [← hjp, ← pow_mul, show 2 * q * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hcd_ne
  rw [hjp (c + d), hjp d] at hcd_sq
  calc (2 : ZMod p) ^ q *
        ((jacobiSym (c + d) p : ZMod p) * (jacobiSym d p : ZMod p) * (-i₀) ^ q)
      = ((2 : ZMod p) ^ q * ((-i₀) ^ q * (jacobiSym d p : ZMod p))) *
          (jacobiSym (c + d) p : ZMod p) := by ring
    _ = (jacobiSym (c + d) p : ZMod p) ^ 2 := by rw [← hcd_sq]; ring
    _ = 1 := hcd_sq1

private lemma dirichlet_eval_eq {p q : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1)
    (hq : p = 4 * q + 1) {c d : ℤ} {i₀ : ZMod p}
    (hnorm : c ^ 2 + d ^ 2 = (p : ℤ)) (hc_odd : c % 2 = 1) (hd_even : d % 2 = 0)
    (hcd_mod4 : (c + d) % 4 = 1) (hd_ne : d ≠ 0) (hi₀_sq : i₀ ^ 2 = -1) :
    (jacobiSym (c + d) p : ZMod p) * (jacobiSym d p : ZMod p) *
      (-i₀) ^ q * (-1 : ZMod p) ^ q =
      ((((-gI) ^ ((d / 2) % 4).toNat).re : ZMod p) +
       ((((-gI) ^ ((d / 2) % 4).toNat).im : ZMod p) * i₀)) := by
  have hp : Nat.Prime p := Fact.out
  have hpo : Odd p := ⟨2 * q, by omega⟩
  have hjac_cd : jacobiSym (c + d) p =
      if (c + d) % 8 = 1 ∨ (c + d) % 8 = -1 % 8 then 1 else -1 := by
    have h7 : (-1 : ℤ) % 8 = 7 := by norm_num
    rw [h7]; exact jacobiSym_add_of_sum_sq hp hp4 hnorm (by omega)
  obtain ⟨k, m, hdm, hm_odd⟩ := exists_pow_two_mul_odd d.natAbs (Int.natAbs_ne_zero.mpr hd_ne)
  have hjac_d : jacobiSym d p = (jacobiSym 2 p) ^ k :=
    jacobiSym_d_of_sum_sq hp hp4 hnorm hd_ne k m hdm hm_odd
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero, one_mul] at hdm
    rcases Int.natAbs_odd.mp (hdm ▸ hm_odd) with ⟨t, ht⟩; omega
  have hsign : (jacobiSym (c + d) p : ZMod p) * (jacobiSym d p : ZMod p) *
      (-i₀) ^ q * (-1 : ZMod p) ^ q =
      (jacobiSym (c + d) p : ZMod p) * (jacobiSym d p : ZMod p) * i₀ ^ q := by
    rw [mul_assoc (_ * _), ← mul_pow, show -i₀ * (-1 : ZMod p) = i₀ by ring]
  have hi0_mod4 : i₀ ^ q = i₀ ^ (q % 4) := by
    have hi04 : i₀ ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hi₀_sq]; norm_num
    conv_lhs => rw [← Nat.mod_add_div q 4, pow_add, pow_mul, hi04, one_pow, mul_one]
  rw [hsign, hi0_mod4, hjac_d, jacobiSym_two_of_odd hpo, hjac_cd, Int.cast_pow]
  rw [apply_ite ((↑) : ℤ → ZMod p)]
  simpa only [Int.cast_pow, Int.cast_one, Int.cast_neg] using
    dirichlet_mod16_eq (i₀ := i₀) hnorm.symm (show (q : ℤ) = ((p : ℤ) - 1) / 4 by omega)
      hc_odd hd_even hcd_mod4 hdm hk_pos hi₀_sq

private def gEvalI {p : ℕ} (i₀ : ZMod p) (hi₀_sq : i₀ ^ 2 = -1) : GaussianInt →+* ZMod p where
  toFun z := (z.re : ZMod p) + (z.im : ZMod p) * i₀
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
    calc (z.re : ZMod p) * (w.re : ZMod p) + -(1 : ZMod p) * (z.im : ZMod p) * (w.im : ZMod p) +
          ((z.re : ZMod p) * (w.im : ZMod p) + (z.im : ZMod p) * (w.re : ZMod p)) * i₀
        = ((z.re : ZMod p) + (z.im : ZMod p) * i₀) *
            ((w.re : ZMod p) + (w.im : ZMod p) * i₀) -
          (z.im : ZMod p) * (w.im : ZMod p) * (i₀ ^ 2 + 1) := by ring
      _ = _ := by rw [hi₀_sq]; ring

private lemma jacobi_eq_neg_pi {p q : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1)
    (hq : p = 4 * q + 1) {π : GaussianInt} {i₀ : ZMod p} (hi₀_sq : i₀ ^ 2 = -1)
    (hprim : IsPrimary π) (hnorm : π.re ^ 2 + π.im ^ 2 = (p : ℤ))
    (_hdvd_of_evalI : ∀ z : GaussianInt, gEvalI i₀ hi₀_sq z = 0 → π ∣ z)
    (qChar : ZMod p → GaussianInt)
    (hq0 : qChar 0 = 0) (hq1 : qChar 1 = 1)
    (hqChar_eval : ∀ x : ZMod p, gEvalI i₀ hi₀_sq (qChar x) = x ^ q)
    (hqChar_mem : ∀ x : ZMod p, qChar x ∈ ({0, 1, -1, gI, -gI} : Finset GaussianInt))
    (hqChar_mul : ∀ x y : ZMod p, qChar (x * y) = qChar x * qChar y)
    (hqChar_sq : ∀ x : ZMod p, qChar x * qChar x = ⟨quadraticChar (ZMod p) x, 0⟩)
    (hqChar_mul_star : ∀ x : ZMod p, x ≠ 0 → qChar x * star (qChar x) = 1)
    (hqChar_sum : (∑ x : ZMod p, qChar x) = 0)
    (hJ_dvd : π ∣ ∑ v : ZMod p, qChar v * ⟨quadraticChar (ZMod p) (1 - v), 0⟩) :
    (∑ v : ZMod p, qChar v * ⟨quadraticChar (ZMod p) (1 - v), 0⟩) = -π := by
  have _ := hp4
  have hp : Nat.Prime p := Fact.out
  have hp2 : p ≠ 2 := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  set c : ℤ := π.re
  set d : ℤ := π.im
  rcases hprim with ⟨hc_odd, hd_even, hcd_mod4⟩
  let evalI : GaussianInt →+* ZMod p := gEvalI i₀ hi₀_sq
  let S5 : Finset GaussianInt := {0, 1, -1, gI, -gI}
  let q2 : ZMod p → GaussianInt := fun x => ⟨quadraticChar (ZMod p) x, 0⟩
  have hqc0 : quadraticChar (ZMod p) 0 = 0 := by rw [quadraticChar_apply, quadraticCharFun_zero]
  have hq20 : q2 0 = 0 := by dsimp only [q2]; rw [hqc0]; rfl
  have hq21 : q2 1 = 1 := by dsimp only [q2]; rw [map_one]; rfl
  let J : GaussianInt := ∑ v : ZMod p, qChar v * q2 (1 - v)
  have _ := evalI; have _ := hqChar_eval
  have hq2_sum : (∑ x : ZMod p, quadraticChar (ZMod p) x) = 0 :=
    quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hq2_shift : (∑ v : ZMod p, quadraticChar (ZMod p) (1 - v) *
      quadraticChar (ZMod p) (1 - v)) = (p : ℤ) - 1 := by
    calc _ = ∑ v : ZMod p, if 1 - v = 0 then (0 : ℤ) else 1 := by
          refine Fintype.sum_congr _ _ fun v => ?_
          by_cases hv : 1 - v = 0
          · simp [hv]
          · rw [← sq, quadraticChar_sq_one hv]; simp [hv]
      _ = (p : ℤ) - 1 := by
          have : (Finset.univ.filter fun v : ZMod p => ¬ (1 - v = 0)) =
              Finset.univ.erase 1 := by ext v; simp [sub_eq_zero, @eq_comm _ (1 : ZMod p) v]
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, this, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, ZMod.card p,
            nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos]; push_cast; rfl
  have hq2_corr' : ∀ t : ZMod p, t ≠ 0 → t ≠ 1 →
      (∑ v : ZMod p, quadraticChar (ZMod p) (1 - t * v) *
        quadraticChar (ZMod p) (1 - v)) = -quadraticChar (ZMod p) t := by
    intro t ht0 ht1
    have hv1 : quadraticChar (ZMod p) (1 - t * 1) * quadraticChar (ZMod p) (1 - 1) = 0 := by
      rw [sub_self, MulChar.map_zero, mul_zero]
    rw [← Finset.add_sum_erase Finset.univ (fun v : ZMod p => quadraticChar (ZMod p) (1 - t * v) *
      quadraticChar (ZMod p) (1 - v)) (Finset.mem_univ (1 : ZMod p)), hv1, zero_add]
    calc (∑ v ∈ Finset.univ.erase (1 : ZMod p),
          quadraticChar (ZMod p) (1 - t * v) * quadraticChar (ZMod p) (1 - v))
        = ∑ v ∈ Finset.univ.erase (1 : ZMod p),
            quadraticChar (ZMod p) ((1 - t * v) * (1 - v)⁻¹) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : 1 - v ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm
          rw [← map_mul, show (1 - t * v) * (1 - v) =
            ((1 - t * v) * (1 - v)⁻¹) * (1 - v) ^ 2 by
              rw [sq, ← mul_assoc, mul_assoc _ (1 - v)⁻¹,
                ZMod.inv_mul_of_unit _ (IsUnit.mk0 _ hne), mul_one],
            map_mul, map_pow, quadraticChar_sq_one hne, mul_one]
      _ = ∑ w ∈ Finset.univ.erase t, quadraticChar (ZMod p) w := by
          refine Finset.sum_bij (fun v _ => (1 - t * v) * (1 - v)⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro v hv
            have hne : 1 - v ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm
            refine Finset.mem_erase.mpr ⟨fun hc => ht1 ?_, Finset.mem_univ _⟩
            have : (1 - t * v) * (1 - v)⁻¹ * (1 - v) = t * (1 - v) := congrArg (fun z => z * (1 -
              v)) hc
            rw [mul_assoc, ZMod.inv_mul_of_unit _ (IsUnit.mk0 _ hne), mul_one] at this
            linear_combination -this
          · intro v₁ hv₁ v₂ hv₂ heq
            have h1 : 1 - v₁ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv₁).symm
            have h2 : 1 - v₂ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv₂).symm
            have hm : (1 - t * v₁) * (1 - v₂) = (1 - t * v₂) * (1 - v₁) := by
              calc (1 - t * v₁) * (1 - v₂)
                  = (1 - t * v₁) * (1 - v₁)⁻¹ * (1 - v₁) * (1 - v₂) := by
                      rw [mul_assoc (1 - t * v₁), ZMod.inv_mul_of_unit _ (IsUnit.mk0 _ h1), mul_one]
                _ = (1 - t * v₂) * (1 - v₂)⁻¹ * (1 - v₂) * (1 - v₁) := by rw [heq]; ring
                _ = (1 - t * v₂) * (1 - v₁) := by
                      rw [mul_assoc (1 - t * v₂), ZMod.inv_mul_of_unit _ (IsUnit.mk0 _ h2), mul_one]
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show (1 - t) * (v₁ - v₂) = 0 by
              linear_combination hm)).resolve_left (sub_ne_zero.mpr ht1.symm))
          · intro w hw
            have hwt : w - t ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hw)
            let v : ZMod p := (w - 1) * (w - t)⁻¹
            have h1v : 1 - v = (1 - t) * (w - t)⁻¹ := by
              dsimp [v]
              calc 1 - (w - 1) * (w - t)⁻¹
                  = (w - t) * (w - t)⁻¹ - (w - 1) * (w - t)⁻¹ := by
                      rw [ZMod.mul_inv_of_unit (w - t) (IsUnit.mk0 _ hwt)]
                _ = (1 - t) * (w - t)⁻¹ := by ring
            have h1v_ne : 1 - v ≠ 0 := by
              rw [h1v]
              refine mul_ne_zero (sub_ne_zero.mpr ht1.symm) fun hc => ?_
              have hu := ZMod.mul_inv_of_unit (w - t) (IsUnit.mk0 _ hwt)
              rw [hc, mul_zero] at hu; exact one_ne_zero hu.symm
            refine ⟨v, Finset.mem_erase.mpr ⟨fun hv => h1v_ne (by rw [hv, sub_self]),
              Finset.mem_univ _⟩, ?_⟩
            have htv : 1 - t * v = w * ((1 - t) * (w - t)⁻¹) := by
              dsimp [v]
              calc 1 - t * ((w - 1) * (w - t)⁻¹)
                  = (w - t) * (w - t)⁻¹ - t * ((w - 1) * (w - t)⁻¹) := by
                      rw [ZMod.mul_inv_of_unit (w - t) (IsUnit.mk0 _ hwt)]
                _ = w * ((1 - t) * (w - t)⁻¹) := by ring
            rw [htv, ← h1v, mul_assoc, ZMod.mul_inv_of_unit _ (IsUnit.mk0 _ h1v_ne), mul_one]
      _ = -quadraticChar (ZMod p) t := by
          have := Finset.add_sum_erase Finset.univ (quadraticChar (ZMod p)) (Finset.mem_univ t)
          rw [hq2_sum] at this
          have _ := ht0; linarith
  have hJ_norm : J * star J = ⟨(p : ℤ), 0⟩ := by
    have _ := hq0
    have hsum3 : (∑ t : ZMod p, qChar t * q2 t) = 0 := by
      have hcube : ∀ t : ZMod p, qChar t * q2 t = star (qChar t) := by
        intro t
        by_cases ht : t = 0
        · subst ht; simp [hq0, q2]
        · rw [show q2 t = qChar t * qChar t from (hqChar_sq t).symm]
          have hm := hqChar_mem t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h | h <;> rw [h] <;> ext <;> simp [gI]
      simp_rw [hcube]; rw [← star_sum, hqChar_sum, star_zero]
    dsimp [J]; rw [star_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    calc (∑ v : ZMod p, ∑ u : ZMod p,
          qChar u * q2 (1 - u) * star (qChar v * q2 (1 - v)))
        = ∑ v ∈ Finset.univ.erase 0, ∑ t : ZMod p,
            qChar t * ⟨quadraticChar (ZMod p) (1 - t * v) *
              quadraticChar (ZMod p) (1 - v), 0⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
          have h0s : (∑ u : ZMod p, qChar u * q2 (1 - u) * star (qChar 0 * q2 (1 - 0))) = 0 := by
            simp [hq0]
          rw [h0s, zero_add]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
          let uv := Units.mk0 v hv0
          conv_lhs => rw [← Equiv.sum_comp (unitsMulRightEquiv uv)]
          refine Fintype.sum_congr _ _ fun t => ?_
          simp only [unitsMulRightEquiv, Equiv.coe_fn_mk, uv, Units.val_mk0]; rw [hqChar_mul,
            star_mul']
          have hstar_q2 : star (q2 (1 - v)) = q2 (1 - v) := by dsimp only [q2]; ext <;> simp
          have hq2_mul : q2 (1 - t * v) * q2 (1 - v) =
              ⟨quadraticChar (ZMod p) (1 - t * v) * quadraticChar (ZMod p) (1 - v), 0⟩ := by
            dsimp only [q2]; ext <;> simp
          rw [hstar_q2]
          calc qChar t * qChar v * q2 (1 - t * v) * (star (qChar v) * q2 (1 - v))
              = qChar t * (qChar v * star (qChar v)) * (q2 (1 - t * v) * q2 (1 - v)) := by ring
            _ = _ := by rw [hqChar_mul_star v hv0, mul_one, hq2_mul]
      _ = ∑ t : ZMod p, qChar t *
            ⟨∑ v ∈ Finset.univ.erase (0 : ZMod p),
              quadraticChar (ZMod p) (1 - t * v) * quadraticChar (ZMod p) (1 - v), 0⟩ := by
          rw [Finset.sum_comm]
          refine Fintype.sum_congr _ _ fun t => ?_
          rw [← Finset.mul_sum, gInt_sum_ofInt]
      _ = ⟨(p : ℤ), 0⟩ := by
          have hinner : ∀ t : ZMod p, t ≠ 0 →
              (∑ v ∈ Finset.univ.erase (0 : ZMod p),
                quadraticChar (ZMod p) (1 - t * v) * quadraticChar (ZMod p) (1 - v)) =
              (if t = 1 then (p : ℤ) - 2 else -quadraticChar (ZMod p) t - 1) := by
            intro t ht0
            have hfull := Finset.add_sum_erase Finset.univ
              (fun v : ZMod p => quadraticChar (ZMod p) (1 - t * v) *
                quadraticChar (ZMod p) (1 - v)) (Finset.mem_univ 0)
            simp only [mul_zero, sub_zero, map_one, one_mul] at hfull
            by_cases ht1 : t = 1
            · subst ht1
              have hfull' : (1 : ℤ) + (∑ v ∈ Finset.univ.erase (0 : ZMod p),
                  quadraticChar (ZMod p) (1 - v) * quadraticChar (ZMod p) (1 - v)) =
                  (p : ℤ) - 1 := by
                simp only [one_mul] at hfull
                have hsq_eq : (∑ v : ZMod p,
                    quadraticChar (ZMod p) (1 - v) * quadraticChar (ZMod p) (1 - v)) =
                    (p : ℤ) - 1 := by simpa only [← sq] using hq2_shift
                exact hfull.trans hsq_eq
              simp only [one_mul, ↓reduceIte]; linarith
            · rw [hq2_corr' t ht0 ht1] at hfull; simp only [ht1, ↓reduceIte]; linarith
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
          simp only [hq0, zero_mul, zero_add]
          have h1 : (∑ t ∈ Finset.univ.erase (0 : ZMod p), qChar t *
              ⟨if t = 1 then (p : ℤ) - 2 else -quadraticChar (ZMod p) t - 1, 0⟩) =
              qChar 1 * ⟨(p : ℤ), 0⟩ - (∑ t : ZMod p, qChar t * q2 t) -
                (∑ t : ZMod p, qChar t) := by
            have _ := hq1
            have _ := hq21
            rw [← Finset.add_sum_erase (Finset.univ.erase 0) _
              (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)]
            have hsplit : ∀ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
                qChar t * (⟨if t = 1 then (p : ℤ) - 2 else -quadraticChar (ZMod p) t - 1, 0⟩ :
                  GaussianInt) = -(qChar t * q2 t) - qChar t := by
              intro t ht
              have ht1 : t ≠ 1 := Finset.ne_of_mem_erase ht
              simp only [ht1, ↓reduceIte]
              dsimp only [q2]; ext <;> simp <;> ring
            rw [Finset.sum_congr rfl hsplit]
            have expand_sum : ∀ f : ZMod p → GaussianInt, f 0 = 0 →
                (∑ t : ZMod p, f t) = f 1 + ∑ t ∈ (Finset.univ.erase 0).erase 1, f t := by
              intro f hf0
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hf0, zero_add,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)]
            rw [expand_sum (fun t => qChar t * q2 t) (by simp [hq0]),
              expand_sum qChar hq0]
            simp only [↓reduceIte, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
              hq1, hq21, mul_one]
            ext <;> simp <;> ring
          have hrew : (∑ t ∈ Finset.univ.erase (0 : ZMod p), qChar t *
              ⟨∑ v ∈ Finset.univ.erase (0 : ZMod p),
                quadraticChar (ZMod p) (1 - t * v) * quadraticChar (ZMod p) (1 - v), 0⟩) =
              ∑ t ∈ Finset.univ.erase (0 : ZMod p), qChar t *
                ⟨if t = 1 then (p : ℤ) - 2 else -quadraticChar (ZMod p) t - 1, 0⟩ :=
            Finset.sum_congr rfl fun t ht => by rw [hinner t (Finset.ne_of_mem_erase ht)]
          rw [hrew, h1, hsum3, hqChar_sum, hq1, one_mul,
            sub_zero, sub_zero]
  -- Congruence `J ≡ -1 (mod 2 + 2i)` forces `J = -π`
  have hJ_eq : J = -π := by
    rcases hJ_dvd with ⟨u, hJu⟩
    change J = π * u at hJu
    rw [hJu] at hJ_norm ⊢
    have hu_norm : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := congrArg Zsqrtd.re hJ_norm
      have hmul : ((π * u) * star (π * u)).re = (π.re ^ 2 + π.im ^ 2) * (u.re ^ 2 + u.im ^ 2) := by
        simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      rw [hmul, hnorm] at this; dsimp at this
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact mul_left_cancel₀ hp0 (by linarith)
    have hu4 : u = 1 ∨ u = -1 ∨ u = gI ∨ u = -gI := by
      have hr : u.re = 0 ∨ u.re = 1 ∨ u.re = -1 := by
        have : u.re ^ 2 ≤ 1 := by linarith [sq_nonneg u.im]
        have : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases hr with hr | hr | hr
      · have hi : u.im ^ 2 = 1 := by rw [hr] at hu_norm; linarith
        rcases sq_eq_one_iff.mp hi with hi1 | hi1
        · exact Or.inr (Or.inr (Or.inl (by ext <;> simp [gI, hr, hi1])))
        · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [gI, hr, hi1])))
      · have hi : u.im = 0 := by nlinarith [sq_nonneg u.im]
        exact Or.inl (by ext <;> simp [hr, hi])
      · have hi : u.im = 0 := by nlinarith [sq_nonneg u.im]
        exact Or.inr (Or.inl (by ext <;> simp [hr, hi]))
    -- Re-derive `⟨2, 2⟩ ∣ π * u + 1` cleanly (`-(p - 2) + 1 = 3 - p = 2 - 4 q`? Wait: `J + 1 = sum
    -- + (-1) + (-1) - (p - 2) + 1 = sum + (1 - p) = sum - 4 q`!!)
    have hdvd22 : (⟨2, 2⟩ : GaussianInt) ∣ π * u + 1 := by
      have hterm_dvd : ∀ v : ZMod p, v ≠ 0 → v ≠ 1 →
          (⟨2, 2⟩ : GaussianInt) ∣ (qChar v - 1) * (q2 (1 - v) - 1) := by
        intro v hv0 hv1
        have h1 : (⟨1, 1⟩ : GaussianInt) ∣ qChar v - 1 := by
          have hm := hqChar_mem v
          have hne0 : qChar v ≠ 0 := fun h => hv0 (eq_zero_of_pow_eq_zero (by
            have hv := hqChar_eval v; rw [h, map_zero] at hv; exact hv.symm))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h | h
          · exact (hne0 h).elim
          · rw [h]; exact ⟨0, by simp⟩
          · rw [h]; exact ⟨⟨-1, 1⟩, by ext <;> simp⟩
          · rw [h]; exact ⟨⟨0, 1⟩, by ext <;> simp [gI]⟩
          · rw [h]; exact ⟨⟨-1, 0⟩, by ext <;> simp [gI]⟩
        have h2 : (⟨2, 0⟩ : GaussianInt) ∣ q2 (1 - v) - 1 := by
          rcases quadraticChar_dichotomy (sub_ne_zero.mpr hv1.symm) with h | h
          · exact ⟨0, by dsimp only [q2]; ext <;> simp [h]⟩
          · exact ⟨-1, by dsimp only [q2]; ext <;> simp [h]⟩
        rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact ⟨a * b, by
          rw [ha, hb, show (⟨2, 2⟩ : GaussianInt) = ⟨1, 1⟩ * ⟨2, 0⟩ by ext <;> simp]; ring⟩
      let U := (Finset.univ.erase (0 : ZMod p)).erase 1
      have _ := hq0
      have _ := hq1
      have hJ' : π * u = ∑ v ∈ U, qChar v * q2 (1 - v) := by
        rw [← hJu]
        dsimp [J, U]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)]
        simp only [hq0, zero_mul, zero_add, sub_self, hq20, mul_zero]
      have hs1 : (∑ v ∈ U, qChar v) = -1 := by
        have := hqChar_sum
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero,
            Finset.mem_univ 1⟩)] at this
        simp only [hq0, hq1, zero_add] at this; linear_combination this
      have hs2 : (∑ v ∈ U, q2 (1 - v)) = -1 := by
        have hfull : (∑ v : ZMod p, q2 (1 - v)) = 0 := by
          rw [show (∑ v : ZMod p, q2 (1 - v)) = ∑ w : ZMod p, q2 w from
            Equiv.sum_comp (Equiv.subLeft 1) _]
          dsimp only [q2]; rw [gInt_sum_ofInt, hq2_sum]; rfl
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero,
            Finset.mem_univ 1⟩)] at hfull
        simp only [sub_zero, sub_self, hq21, hq20, zero_add] at hfull
        linear_combination hfull
      have hs3 : (∑ _v ∈ U, (1 : GaussianInt)) = ⟨(p : ℤ) - 2, 0⟩ := by
        have hcard : U.card = p - 2 := by
          dsimp [U]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩),
            Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
          omega
        rw [Finset.sum_const, hcard]; ext <;> simp [Nat.cast_sub hp.two_le]
      have hdec : π * u + 1 =
          (∑ v ∈ U, (qChar v - 1) * (q2 (1 - v) - 1)) + ⟨-(4 * (q : ℤ)), 0⟩ := by
        have hp1 : (1 : ℤ) - (p : ℤ) = -(4 * (q : ℤ)) := by omega
        have hexp : (∑ v ∈ U, (qChar v - 1) * (q2 (1 - v) - 1)) =
            (π * u) - (-1) - (-1) + ⟨(p : ℤ) - 2, 0⟩ := by
          have hlin : ∀ v, (qChar v - 1) * (q2 (1 - v) - 1) =
              qChar v * q2 (1 - v) + (-qChar v + (-q2 (1 - v) + 1)) := fun _ => by ring
          simp_rw [hlin]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← hJ', hs1, hs2, hs3]
          ring
        ext
        · have := congrArg Zsqrtd.re hexp; simp at this ⊢; linarith
        · have := congrArg Zsqrtd.im hexp; simp at this ⊢; linarith
      rw [hdec]
      refine dvd_add (Finset.dvd_sum fun v hv => hterm_dvd v
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv))
        ⟨⟨-(q : ℤ), (q : ℤ)⟩, by ext <;> simp <;> ring⟩
    have hpi1 : (⟨2, 2⟩ : GaussianInt) ∣ π - 1 := by
      refine ⟨⟨((c - 1) + d) / 4, (d - (c - 1)) / 4⟩, ?_⟩
      ext <;> simp [c, d] <;> omega
    have hu1 : (⟨2, 2⟩ : GaussianInt) ∣ u + 1 := by
      have : π * u + 1 = (π - 1) * u + (u + 1) := by ring
      exact (dvd_add_right (dvd_mul_of_dvd_left hpi1 u)).mp (this ▸ hdvd22)
    rcases hu1 with ⟨w, hw⟩
    have hr := congrArg Zsqrtd.re hw; have hi := congrArg Zsqrtd.im hw
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
      Zsqrtd.re_one, Zsqrtd.im_one] at hr hi
    rcases hu4 with rfl | rfl | rfl | rfl
    · exfalso; simp at hr hi; omega
    · simp
    · exfalso; simp [gI] at hr hi; omega
    · exfalso; simp [gI] at hr hi; omega
  exact hJ_eq

private lemma frobeniusTrace_two_mod_four_one {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1)
    {π : GaussianInt} (hprim : IsPrimary π) (hnorm : π.re ^ 2 + π.im ^ 2 = (p : ℤ)) :
    (frobeniusTrace 2 p : ℂ) = 2 * ((negIPow (π.im / 2) * gToC π).re : ℂ) := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have : NeZero p := ⟨hp.ne_zero⟩
  set c : ℤ := π.re
  set d : ℤ := π.im
  rcases hprim with ⟨hc_odd, hd_even, hcd_mod4⟩
  have hd_ne : d ≠ 0 := by
    intro h0
    have hpc : c ^ 2 = (p : ℤ) := by rw [← hnorm, h0]; ring
    have : ¬ IsSquare (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).not_isSquare
    exact this ⟨c, by rw [← sq, hpc]⟩
  have hdp : (d : ZMod p) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0
    have hge : (p : ℤ) ^ 2 ≤ d ^ 2 := by
      have ht2 : 1 ≤ t ^ 2 := by
        have ht0 : t ≠ 0 := fun h => hd_ne (by rw [ht, h, mul_zero])
        nlinarith [sq_nonneg (|t| - 1), abs_pos.mpr ht0, sq_abs t]
      rw [ht]; nlinarith
    nlinarith [sq_nonneg c, hp.two_le]
  let i₀ : ZMod p := -(c : ZMod p) * (d : ZMod p)⁻¹
  have hdi₀ : (d : ZMod p) * i₀ = -(c : ZMod p) := by
    dsimp [i₀]; rw [mul_comm (d : ZMod p), mul_assoc,
      ZMod.inv_mul_of_unit _ (IsUnit.mk0 _ hdp), mul_one]
  have hi₀_sq : i₀ ^ 2 = -1 := by
    have hd2 : (d : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hdp
    apply mul_left_cancel₀ hd2
    have hcd0 : (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 = 0 := by
      have : ((c ^ 2 + d ^ 2 : ℤ) : ZMod p) = ((p : ℤ) : ZMod p) := by rw [hnorm]
      simpa using this
    calc (d : ZMod p) ^ 2 * i₀ ^ 2 = ((d : ZMod p) * i₀) ^ 2 := by ring
      _ = (c : ZMod p) ^ 2 := by rw [hdi₀]; ring
      _ = (d : ZMod p) ^ 2 * (-1) := by linear_combination hcd0
  have hi₀_ne1 : i₀ ≠ 1 := fun h => by
    have : (2 : ZMod p) = 0 := by rw [h] at hi₀_sq; linear_combination hi₀_sq
    have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp this)
    have hge := hp.two_le; omega
  have h1_neg1 : (1 : ZMod p) ≠ -1 := fun h => by
    have : (2 : ZMod p) = 0 := by linear_combination h
    have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp this)
    have hge := hp.two_le; omega
  let evalI : GaussianInt →+* ZMod p := gEvalI i₀ hi₀_sq
  have hdvd_of_evalI : ∀ z : GaussianInt, evalI z = 0 → π ∣ z := by
    intro z hz
    have h1 : (p : ℤ) ∣ z.re * d - z.im * c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have : (d : ZMod p) * ((z.re : ZMod p) + (z.im : ZMod p) * i₀) = 0 := by
        change (d : ZMod p) * evalI z = 0; rw [hz, mul_zero]
      calc (z.re : ZMod p) * (d : ZMod p) - (z.im : ZMod p) * (c : ZMod p)
          = (z.re : ZMod p) * (d : ZMod p) + (z.im : ZMod p) * (-(c : ZMod p)) := by ring
        _ = (z.re : ZMod p) * (d : ZMod p) + (z.im : ZMod p) * ((d : ZMod p) * i₀) := by rw [hdi₀]
        _ = (d : ZMod p) * ((z.re : ZMod p) + (z.im : ZMod p) * i₀) := by ring
        _ = 0 := this
    have h2 : (p : ℤ) ∣ z.re * c + z.im * d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have : i₀ * (d : ZMod p) * ((z.re : ZMod p) + (z.im : ZMod p) * i₀) = 0 := by
        change i₀ * (d : ZMod p) * evalI z = 0; rw [hz, mul_zero]
      have hid : i₀ * ((d : ZMod p) * i₀) = -(i₀ * (c : ZMod p)) := by rw [hdi₀]; ring
      have hd2 : (d : ZMod p) * (i₀ ^ 2) = -(d : ZMod p) := by rw [hi₀_sq]; ring
      calc (z.re : ZMod p) * (c : ZMod p) + (z.im : ZMod p) * (d : ZMod p)
          = -(z.re : ZMod p) * ((d : ZMod p) * i₀) - (z.im : ZMod p) * ((d : ZMod p) * i₀ ^ 2) := by
              rw [hdi₀, hd2]; ring
        _ = 0 := by
              have hmul : (z.re : ZMod p) * ((d : ZMod p) * i₀) + (z.im : ZMod p) * ((d : ZMod p) *
                i₀ ^ 2) = 0 := by rw [← this]; ring
              linear_combination -hmul
    rcases h2 with ⟨u, hu⟩
    rcases h1 with ⟨v, hv⟩
    refine ⟨⟨u, -v⟩, ?_⟩
    have hmul : z * star π = ⟨(p : ℤ), 0⟩ * ⟨u, -v⟩ := by
      ext <;> simp <;> linarith
    have hpsp : (⟨(p : ℤ), 0⟩ : GaussianInt) = π * star π := by
      ext
      · change (p : ℤ) = c * c + -1 * d * -d; rw [← hnorm]; ring
      · change (0 : ℤ) = c * (-d) + d * c; ring
    rw [hpsp, mul_right_comm] at hmul
    have hsp0 : star π ≠ 0 := fun h => hd_ne (by
      have := congrArg Zsqrtd.im h; simp at this; exact this)
    exact mul_right_cancel₀ hsp0 hmul
  -- Quartic character `qChar : ZMod p → GaussianInt` with `evalI (qChar x) = x ^ q`
  let q : ℕ := (p - 1) / 4
  have hq4 : 4 * q = p - 1 := by omega
  have hq_pos : 0 < q := by have := hp.two_le; omega
  let qChar : ZMod p → GaussianInt := fun x =>
    if x = 0 then 0
    else if x ^ q = 1 then 1
    else if x ^ q = -1 then -1
    else if x ^ q = i₀ then gI
    else -gI
  have hpow4 : ∀ x : ZMod p, x ≠ 0 →
      x ^ q = 1 ∨ x ^ q = -1 ∨ x ^ q = i₀ ∨ x ^ q = -i₀ := by
    intro x hx
    have h4 : (x ^ q) ^ 4 = 1 := by
      rw [← pow_mul, mul_comm, hq4, ZMod.pow_card_sub_one_eq_one hx]
    have h2 : (x ^ q) ^ 2 = 1 ∨ (x ^ q) ^ 2 = -1 :=
      sq_eq_one_iff.mp (by rwa [show 4 = 2 * 2 by rfl, pow_mul] at h4)
    rcases h2 with h | h
    · rcases sq_eq_one_iff.mp h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · have : (x ^ q) ^ 2 = i₀ ^ 2 := by rw [h, hi₀_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
  have hqChar_eval : ∀ x : ZMod p, evalI (qChar x) = x ^ q := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [qChar, zero_pow hq_pos.ne']
    · rcases hpow4 x hx with h | h | h | h
      · simp [qChar, hx, h]
      · simp [qChar, hx, h, h1_neg1.symm]
      · have hne1' : i₀ ≠ -1 := fun hc => by
          rw [hc] at hi₀_sq; exact h1_neg1 (by linear_combination hi₀_sq)
        simp [qChar, hx, h, hi₀_ne1, hne1', evalI, gEvalI, gI]
      · have hn1 : -i₀ ≠ 1 := fun hc => by
          have : i₀ = -1 := by linear_combination -hc
          rw [this] at hi₀_sq; exact h1_neg1 (by linear_combination hi₀_sq)
        have hn2 : -i₀ ≠ -1 := fun hc => hi₀_ne1 (neg_injective hc)
        have hn3 : -i₀ ≠ i₀ := fun hc => by
          have h2i : (2 : ZMod p) * i₀ = 0 := by linear_combination -hc
          have hi0 : i₀ ≠ 0 := fun h0 => h1_neg1 (by rw [h0] at hi₀_sq; simpa using hi₀_sq.symm)
          have h20 : (2 : ZMod p) = 0 := (mul_eq_zero.mp h2i).resolve_right hi0
          exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h20)) (by
            have := hp.two_le; omega)
        simp [qChar, hx, h, hn1, hn2, hn3, evalI, gEvalI, gI]
  let S5 : Finset GaussianInt := {0, 1, -1, gI, -gI}
  have hqChar_mem : ∀ x : ZMod p, qChar x ∈ S5 := by
    intro x; dsimp [qChar, S5]; split_ifs <;> simp
  have hS5_mul : ∀ u v, u ∈ S5 → v ∈ S5 → u * v ∈ S5 := by
    intro u v hu hv
    have hgI2 : gI * gI = -1 := by ext <;> simp [gI]
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [hgI2]
  have hevalI_inj_S5 : ∀ u v, u ∈ S5 → v ∈ S5 → evalI u = evalI v → u = v := by
    intro u v hu hv heq
    have hdvd := hdvd_of_evalI (u - v) (by rw [map_sub, heq, sub_self])
    by_contra hne
    rcases hdvd with ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h => hne (sub_eq_zero.mp (by rw [hw, h, mul_zero]))
    have hnw : 1 ≤ w.re ^ 2 + w.im ^ 2 := by
      have : w.re ≠ 0 ∨ w.im ≠ 0 := by
        by_contra hc; push Not at hc; exact hw0 (by ext <;> simp [hc])
      rcases this with h | h
      · have h1 : 1 ≤ |w.re| := Int.one_le_abs h
        nlinarith [sq_nonneg w.im, sq_abs w.re]
      · have h1 : 1 ≤ |w.im| := Int.one_le_abs h
        nlinarith [sq_nonneg w.re, sq_abs w.im]
    have hnorm_uv : (u - v).re ^ 2 + (u - v).im ^ 2 = (p : ℤ) * (w.re ^ 2 + w.im ^ 2) := by
      rw [hw, ← hnorm]; simp [Zsqrtd.re_mul, Zsqrtd.im_mul, c, d]; ring
    have hle4 : (u - v).re ^ 2 + (u - v).im ^ 2 ≤ 4 := by
      have hS5 : ∀ x ∈ S5, x = 0 ∨ x = 1 ∨ x = -1 ∨ x = gI ∨ x = -gI := fun x hx =>
        by simpa [S5] using hx
      rcases hS5 u hu with rfl | rfl | rfl | rfl | rfl <;> rcases hS5 v hv with rfl | rfl | rfl |
        rfl | rfl <;> (dsimp [gI]; norm_num)
    have hp5 : (5 : ℤ) ≤ (p : ℤ) := by have := hp.two_le; omega
    nlinarith
  have hqChar_mul : ∀ x y : ZMod p, qChar (x * y) = qChar x * qChar y := fun x y =>
    hevalI_inj_S5 _ _ (hqChar_mem _) (hS5_mul _ _ (hqChar_mem _) (hqChar_mem _))
      (by rw [map_mul, hqChar_eval, hqChar_eval, hqChar_eval, mul_pow])
  have hqChar_sq : ∀ x : ZMod p, qChar x * qChar x = ⟨quadraticChar (ZMod p) x, 0⟩ := by
    intro x
    have hmem : (⟨quadraticChar (ZMod p) x, 0⟩ : GaussianInt) ∈ S5 := by
      by_cases hx : x = 0
      · subst hx; rw [MulChar.map_zero]; exact Finset.mem_insert_self 0 _
      · rcases quadraticChar_dichotomy hx with h | h <;> (rw [h]; simp [S5, show (⟨1,
          0⟩ : GaussianInt) = 1 from rfl, show (⟨-1, 0⟩ : GaussianInt) = -1 from rfl])
    apply hevalI_inj_S5 _ _ (hS5_mul _ _ (hqChar_mem _) (hqChar_mem _)) hmem
    rw [map_mul, hqChar_eval, ← sq, ← pow_mul, show q * 2 = p / 2 by omega]
    have hqc := legendreSym.eq_pow p (x.val : ℤ)
    simp only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val] at hqc
    dsimp [evalI, gEvalI]; rw [hqc]; simp
  have hqChar_mul_star : ∀ x : ZMod p, x ≠ 0 → qChar x * star (qChar x) = 1 := by
    intro x hx
    have hm : qChar x = 0 ∨ qChar x = 1 ∨ qChar x = -1 ∨ qChar x = gI ∨ qChar x = -gI := by
      simpa [S5] using hqChar_mem x
    have h0 : qChar x ≠ 0 := fun h => by
      have := hqChar_eval x; rw [h, map_zero] at this
      exact hx (eq_zero_of_pow_eq_zero this.symm)
    rcases hm with h | h | h | h | h <;> rw [h]
    · exact (h0 h).elim
    · ext <;> simp
    · ext <;> simp
    · ext <;> simp [gI]
    · ext <;> simp [gI]
  have hqChar_sum : (∑ x : ZMod p, qChar x) = 0 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hne1 : qChar (g : ZMod p) ≠ 1 := by
      intro h
      have hev := hqChar_eval (g : ZMod p); rw [h, map_one] at hev
      have hdvd : orderOf g ∣ q :=
        orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hev.symm))
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd
      exact absurd (Nat.le_of_dvd hq_pos hdvd) (by omega)
    let S := ∑ x : ZMod p, qChar x
    have hsh : qChar (g : ZMod p) * S = S := by
      dsimp [S]; rw [Finset.mul_sum]
      conv_rhs => rw [← Equiv.sum_comp (unitsMulLeftEquiv g)]
      exact Fintype.sum_congr _ _ fun x => by change _ = qChar ((g : ZMod p) * x); rw [hqChar_mul]
    exact (mul_eq_zero.mp (show (qChar (g : ZMod p) - 1) * S = 0 by
      linear_combination hsh)).resolve_left (sub_ne_zero.mpr hne1)
  -- Jacobi sum `J = ∑ v : ZMod p, qChar v * q₂(1 - v) = -π`
  let q2 : ZMod p → GaussianInt := fun x => ⟨quadraticChar (ZMod p) x, 0⟩
  have hqc0 : quadraticChar (ZMod p) 0 = 0 := by rw [quadraticChar_apply, quadraticCharFun_zero]
  have hq20 : q2 0 = 0 := by dsimp only [q2]; rw [hqc0]; rfl
  have hq21 : q2 1 = 1 := by dsimp only [q2]; rw [map_one]; rfl
  let J : GaussianInt := ∑ v : ZMod p, qChar v * q2 (1 - v)
  have hJ_eval : evalI J = 0 := by
    dsimp [J]; rw [map_sum]
    have hterm : ∀ v : ZMod p, evalI (qChar v * q2 (1 - v)) =
        ∑ k ∈ Finset.range (2 * q + 1),
          (Nat.choose (2 * q) k : ZMod p) * (-1 : ZMod p) ^ k * v ^ (q + k) := by
      intro v
      rw [map_mul, hqChar_eval]
      have hq2e : evalI (q2 (1 - v)) = (1 - v) ^ (2 * q) := by
        rw [show 2 * q = p / 2 by omega]
        have hqc := legendreSym.eq_pow p ((1 - v).val : ℤ)
        simp only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val] at hqc
        dsimp [q2, evalI, gEvalI]; rw [hqc]; simp
      rw [hq2e, show (1 - v : ZMod p) = -v + 1 by ring, add_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, show (-v : ZMod p) = (-1 : ZMod p) * v by ring, mul_pow, pow_add]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp_rw [← Finset.mul_sum]
    rw [sum_zmod_eq_zero_of_pow_eq_zero (by omega) (by omega), mul_zero]
  have hJ_dvd : π ∣ J := hdvd_of_evalI J hJ_eval
  -- `|J|² = p`
  have _ := hq20; have _ := hq21
  have hJ_eq : J = -π :=
    jacobi_eq_neg_pi hp4 (by omega) hi₀_sq ⟨hc_odd, hd_even, hcd_mod4⟩ hnorm
      hdvd_of_evalI qChar (by simp [qChar]) (by simp [qChar])
      hqChar_eval hqChar_mem hqChar_mul hqChar_sq hqChar_mul_star hqChar_sum hJ_dvd
  -- Dirichlet's law: `gToC (qChar (-1) * star (qChar 2)) = negIPow (d / 2)`
  have hdirichlet : gToC (qChar (-1) * star (qChar 2)) = negIPow (d / 2) := by
    have h2_ne : (2 : ZMod p) ≠ 0 := fun hc => hp2 <|
      ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hc)).resolve_left
        hp.ne_one
    have hpq : p = 4 * q + 1 := by omega
    have h2q : evalI (qChar 2) *
        ((jacobiSym (c + d) p : ZMod p) * (jacobiSym d p : ZMod p) * (-i₀) ^ q) = 1 := by
      rw [hqChar_eval]; exact dirichlet_cd_pow hp4 hpq hnorm hdi₀
    have hst : evalI (qChar 2) * evalI (star (qChar 2)) = 1 := by
      rw [← map_mul, hqChar_mul_star 2 h2_ne, map_one]
    have h2q_ne : evalI (qChar 2) ≠ 0 := fun h =>
      one_ne_zero (by rw [h, zero_mul] at hst; exact hst.symm)
    have hstar2_eval : evalI (qChar (-1) * star (qChar 2)) =
        (jacobiSym (c + d) p : ZMod p) * (jacobiSym d p : ZMod p) *
          (-i₀) ^ q * (-1 : ZMod p) ^ q := by
      rw [map_mul, hqChar_eval, mul_left_cancel₀ h2q_ne (hst.trans h2q.symm)]; ring
    let target : GaussianInt := (-gI) ^ ((d / 2) % 4).toNat
    have h4 : (d / 2) % 4 = 0 ∨ (d / 2) % 4 = 1 ∨ (d / 2) % 4 = 2 ∨ (d / 2) % 4 = 3 := by omega
    have hgI2 : gI * gI = -1 := by ext <;> simp [gI]
    have htarget_mem : target ∈ S5 := by
      dsimp [target]; rcases h4 with h | h | h | h <;> (rw [h]; simp [S5, pow_succ, hgI2])
    have htarget_C : gToC target = negIPow (d / 2) := by
      dsimp [target]; unfold negIPow
      rcases h4 with h | h | h | h <;>
        (rw [h]; simp [pow_succ, hgI2]; apply Complex.ext <;> simp [gToC, gI])
    have hlhs_mem : qChar (-1) * star (qChar 2) ∈ S5 := by
      refine hS5_mul _ _ (hqChar_mem _) ?_
      have hm := hqChar_mem 2
      have hsg : star gI = -gI := by ext <;> simp [gI]
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h <;> rw [h] <;> simp [hsg]
    have hde := dirichlet_eval_eq (i₀ := i₀) hp4 hpq hnorm hc_odd hd_even
      hcd_mod4 hd_ne hi₀_sq
    have hevt : evalI target =
        ((((-gI) ^ ((d / 2) % 4).toNat).re : ZMod p) +
         ((((-gI) ^ ((d / 2) % 4).toNat).im : ZMod p) * i₀)) := by
      rfl
    have heq : qChar (-1) * star (qChar 2) = target :=
      hevalI_inj_S5 _ _ hlhs_mem htarget_mem (hstar2_eval.trans (hde.trans hevt.symm))
    rw [heq, htarget_C]
  -- Relate `frobeniusTrace 2 p` to `2 * Re(qChar (-1) * star (qChar 2) * (-J))`!
  rw [frobeniusTrace_eq_neg_sum hp2]
  have htrace_J : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (2 : ZMod p) * x)) =
      2 * (qChar (-1) * star (qChar 2) * J).re := by
    have h2_ne : (2 : ZMod p) ≠ 0 := fun hc => hp2 <|
      ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hc)).resolve_left
        hp.ne_one
    have hstep1 : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (2 : ZMod p) * x)) =
        ∑ u : ZMod p, (qChar u + star (qChar u)).re * quadraticChar (ZMod p) (u + 2) := by
      have hterm : ∀ u : ZMod p,
          ((Finset.univ.filter fun x : ZMod p => x ^ 2 = u).sum fun x =>
            quadraticChar (ZMod p) (x ^ 3 + (2 : ZMod p) * x)) =
          (qChar u + star (qChar u)).re * quadraticChar (ZMod p) (u + 2) := by
        intro u
        by_cases hu : u = 0
        · subst hu
          have hf : (Finset.univ.filter fun x : ZMod p => x ^ 2 = 0) = {0} := by
            ext x; simp
          rw [hf]; simp [qChar]
        · by_cases hsq : IsSquare u
          · rcases hsq with ⟨r, hr⟩
            have hr0 : r ≠ 0 := fun h => hu (by rw [hr, h, mul_zero])
            have hne : r ≠ -r := fun h => hr0 (by
              have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
              exact (mul_eq_zero.mp h2r).resolve_left h2_ne)
            have hf : (Finset.univ.filter fun x : ZMod p => x ^ 2 = u) = {r, -r} := by
              ext x; simp [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
            have hneg1 : quadraticChar (ZMod p) (-1 : ZMod p) = 1 := by
              rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; exact hp2),
                ZMod.card, ZMod.χ₄_nat_mod_four, hp4]; rfl
            have hqu : qChar u = ⟨quadraticChar (ZMod p) r, 0⟩ := by
              rw [hr, hqChar_mul, hqChar_sq]
            rw [hf, Finset.sum_pair hne,
              show r ^ 3 + (2 : ZMod p) * r = r * (u + 2) by rw [hr]; ring,
              show (-r) ^ 3 + (2 : ZMod p) * (-r) = (-1) * r * (u + 2) by rw [hr]; ring,
              map_mul, map_mul, map_mul, hneg1, one_mul, hqu]
            simp; ring
          · have hf : (Finset.univ.filter fun x : ZMod p => x ^ 2 = u) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]; exact fun h => hsq ⟨x, by rw [← sq, h]⟩
            have hqu2 : qChar u * qChar u = -1 := by
              rw [hqChar_sq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; ext <;> simp
            have hqu_gi : qChar u = gI ∨ qChar u = -gI := by
              have hm := hqChar_mem u
              simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h | h | h
              · rw [h] at hqu2; simp at hqu2
              · rw [h] at hqu2; exfalso; have := congrArg Zsqrtd.re hqu2; simp at this
              · rw [h] at hqu2; exfalso; have := congrArg Zsqrtd.re hqu2; simp at this
              · exact Or.inl h
              · exact Or.inr h
            rw [hf, Finset.sum_empty]
            rcases hqu_gi with h | h <;> (rw [h]; simp [gI])
      simp_rw [← hterm]
      exact (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (x ^ 2)) _).symm
    have hstep2 : (∑ u : ZMod p, (qChar u + star (qChar u)).re *
        quadraticChar (ZMod p) (u + 2)) =
        2 * (∑ u : ZMod p, qChar u * q2 (u + 2)).re := by
      have hre : ∀ u : ZMod p, (qChar u + star (qChar u)).re * quadraticChar (ZMod p) (u + 2) =
          2 * (qChar u * q2 (u + 2)).re := fun u => by dsimp only [q2]; simp; ring
      simp_rw [hre, ← Finset.mul_sum]; congr 1
      have : ∀ (s : Finset (ZMod p)) (f : ZMod p → GaussianInt),
          (∑ u ∈ s, f u).re = ∑ u ∈ s, (f u).re := fun s f =>
        map_sum ({ toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ =>
          rfl } : GaussianInt →+ ℤ) f s
      rw [this]
    have hstep3 : (∑ u : ZMod p, qChar u * q2 (u + 2)) = qChar (-1) * star (qChar 2) * J := by
      let um2 := Units.mk0 (-2 : ZMod p) (neg_ne_zero.mpr h2_ne)
      conv_lhs => rw [← Equiv.sum_comp (unitsMulLeftEquiv um2)]
      dsimp [J]; rw [Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun v => ?_
      change qChar ((-2 : ZMod p) * v) * q2 ((-2 : ZMod p) * v + 2) = _
      rw [show (-2 : ZMod p) * v = (-1 : ZMod p) * 2 * v by ring,
        hqChar_mul, hqChar_mul,
        show (-1 : ZMod p) * 2 * v + 2 = 2 * (1 - v) by ring]
      have hq2_m : q2 (2 * (1 - v)) = q2 2 * q2 (1 - v) := by ext <;> simp [q2, map_mul]
      have h2cube : qChar 2 * q2 2 = star (qChar 2) := by
        rw [show q2 2 = qChar 2 * qChar 2 from (hqChar_sq 2).symm]
        have hm := hqChar_mem 2
        have h0 : qChar 2 ≠ 0 := fun h => h2_ne (eq_zero_of_pow_eq_zero (by
          have := hqChar_eval 2; rw [h, map_zero] at this; exact this.symm))
        simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h | h
        · exact (h0 h).elim
        · rw [h]; ext <;> simp
        · rw [h]; ext <;> simp
        · rw [h]; ext <;> simp [gI]
        · rw [h]; ext <;> simp [gI]
      rw [hq2_m]
      calc qChar (-1) * qChar 2 * qChar v * (q2 2 * q2 (1 - v))
          = qChar (-1) * (qChar 2 * q2 2) * (qChar v * q2 (1 - v)) := by ring
        _ = qChar (-1) * star (qChar 2) * (qChar v * q2 (1 - v)) := by rw [h2cube]
    rw [hstep1, hstep2, hstep3]
  have hgToC_mul : ∀ z w : GaussianInt, gToC (z * w) = gToC z * gToC w := gToC_mul
  have hgToC_re : ∀ z : GaussianInt, ((z.re : ℤ) : ℂ) = ((gToC z).re : ℂ) := fun z => by
    apply Complex.ext <;> simp [gToC]
  rw [show (2 : ℤ) = 2 from rfl]
  simp only [Int.cast_ofNat] at htrace_J ⊢
  rw [htrace_J, hJ_eq, mul_neg, Zsqrtd.re_neg, mul_neg, neg_neg, Int.cast_mul, Int.cast_ofNat,
    hgToC_re, hgToC_mul, hdirichlet]

private lemma gNormNat_eq_zero {z : GaussianInt} : gNormNat z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [gNormNat]⟩
  have hz : z.re ^ 2 + z.im ^ 2 = 0 := by
    rw [← gNormNat_cast, h, Nat.cast_zero]
  ext <;> dsimp
  · nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma gNormNat_dvd_of_dvd {z w : GaussianInt} (h : z ∣ w) :
    gNormNat z ∣ gNormNat w := by
  rcases h with ⟨u, rfl⟩; rw [gNormNat_mul]; exact dvd_mul_right _ _

private lemma gNormNat_eq_one_iff (z : GaussianInt) :
    gNormNat z = 1 ↔ ∃ k : Fin 4, z = gI ^ (k : ℕ) := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · have hz : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← gNormNat_cast, h]; rfl
    have hr : z.re = 1 ∨ z.re = -1 ∨ z.re = 0 := by
      have : -1 ≤ z.re ∧ z.re ≤ 1 := ⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩
      omega
    rcases hr with hr | hr | hr
    · have hi : z.im = 0 := by nlinarith [sq_nonneg z.im]
      exact ⟨0, by ext <;> simp [hr, hi]⟩
    · have hi : z.im = 0 := by nlinarith [sq_nonneg z.im]
      exact ⟨2, by ext <;> simp [gI, sq, hr, hi]⟩
    · have hi : z.im ^ 2 = 1 := by rw [hr] at hz; linarith
      rcases sq_eq_one_iff.mp hi with hi1 | hi1
      · exact ⟨1, by ext <;> simp [gI, hr, hi1]⟩
      · exact ⟨3, by ext <;> simp [gI, pow_succ, hr, hi1]⟩
  · subst hk
    fin_cases k <;> simp [gNormNat, gI, pow_succ]

private lemma isUnit_iff_gNormNat_eq_one (z : GaussianInt) :
    IsUnit z ↔ gNormNat z = 1 := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun h => ?_⟩
  · have := gNormNat_mul (u : GaussianInt) (↑u⁻¹ : GaussianInt)
    rw [Units.mul_inv, show gNormNat 1 = 1 by simp [gNormNat], hu] at this
    exact Nat.eq_one_of_mul_eq_one_right this.symm
  · obtain ⟨k, rfl⟩ := (gNormNat_eq_one_iff z).mp h
    have hgI : IsUnit gI := ⟨⟨gI, -gI, by ext <;> simp [gI], by ext <;> simp [gI]⟩, rfl⟩
    exact hgI.pow (k : ℕ)

private lemma isPrimary_one : IsPrimary 1 := ⟨by norm_num, by norm_num, by norm_num⟩

private lemma isPrimary_pow {z : GaussianInt} (hz : IsPrimary z) :
    ∀ k : ℕ, IsPrimary (z ^ k)
  | 0 => isPrimary_one
  | k + 1 => by rw [pow_succ]; exact isPrimary_mul (isPrimary_pow hz k) hz

private lemma isPrimary_star {z : GaussianInt} (hz : IsPrimary z) : IsPrimary (star z) := by
  rcases hz with ⟨h1, h2, h3⟩
  exact ⟨h1, by change (-z.im) % 2 = 0; omega, by change (z.re + -z.im) % 4 = 1; omega⟩

private lemma primary_gI_pow_unique {z : GaussianInt} {k : Fin 4}
    (hz : IsPrimary z) (hk : IsPrimary (gI ^ (k : ℕ) * z)) : k = 0 := by
  rcases hz with ⟨h1, h2, h3⟩
  rcases hk with ⟨k1, k2, k3⟩
  fin_cases k
  · rfl
  · exfalso; simp [gI] at k1; omega
  · exfalso; simp [gI, sq] at k3; omega
  · exfalso; simp [gI, pow_succ] at k1; omega

private lemma eq_of_associated_primary {z w : GaussianInt}
    (hz : IsPrimary z) (hw : IsPrimary w) (ha : Associated z w) : z = w := by
  rcases ha with ⟨u, rfl⟩
  have hu1 : gNormNat (u : GaussianInt) = 1 := (isUnit_iff_gNormNat_eq_one _).mp u.isUnit
  obtain ⟨k, hk⟩ := (gNormNat_eq_one_iff (u : GaussianInt)).mp hu1
  rw [hk, mul_comm] at hw ⊢
  rw [primary_gI_pow_unique hz hw]; simp

private lemma isPrimary_of_mul_left {z w : GaussianInt}
    (hz : IsPrimary z) (hzw : IsPrimary (z * w)) (hw_odd : gNormNat w % 2 = 1) :
    IsPrimary w := by
  obtain ⟨k, hk⟩ := exists_primary_assoc hw_odd
  have h1 : IsPrimary (gI ^ (k : ℕ) * (z * w)) := by
    rw [show gI ^ (k : ℕ) * (z * w) = z * (gI ^ (k : ℕ) * w) by ring]
    exact isPrimary_mul hz hk
  have hk0 : k = 0 := primary_gI_pow_unique hzw h1
  subst hk0; simpa using hk

/-- Finite set of Gaussian integers of norm `n`, and the subset of primary ones. -/
private noncomputable def normFinset (n : ℕ) : Finset GaussianInt :=
  let R : ℤ := (Nat.sqrt n : ℤ)
  ((Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R).filter
    fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)).map
    ⟨fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h => by
      exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)⟩

private lemma mem_normFinset {n : ℕ} {z : GaussianInt} :
    z ∈ normFinset n ↔ gNormNat z = n := by
  unfold normFinset
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨a, b⟩, ⟨_, hsq⟩, hab⟩ => ?_, fun hn => ?_⟩
  · subst hab
    have : ((gNormNat ⟨a, b⟩ : ℕ) : ℤ) = (n : ℤ) := by rw [gNormNat_cast]; exact hsq
    exact_mod_cast this
  · refine ⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · have h1 : z.re.natAbs ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← hn, gNormNat]; nlinarith)
      have h2 : |z.re| ≤ (Nat.sqrt n : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast h1
      exact abs_le.mp h2
    · have h1 : z.im.natAbs ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← hn, gNormNat]; nlinarith)
      have h2 : |z.im| ≤ (Nat.sqrt n : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast h1
      exact abs_le.mp h2
    · rw [← gNormNat_cast, hn]

private noncomputable def primFinset (n : ℕ) : Finset GaussianInt :=
  have := Classical.decPred IsPrimary
  (normFinset n).filter IsPrimary

private lemma mem_primFinset {n : ℕ} {z : GaussianInt} :
    z ∈ primFinset n ↔ gNormNat z = n ∧ IsPrimary z := by
  classical
  simp only [primFinset, Finset.mem_filter, mem_normFinset]

private lemma primFinset_zero : primFinset 0 = ∅ := by
  ext z; rw [mem_primFinset]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro h; rw [gNormNat_eq_zero.mp h]; intro hp; have := hp.1; simp at this

private lemma primFinset_one : primFinset 1 = {1} := by
  ext z; rw [mem_primFinset, Finset.mem_singleton]
  refine ⟨fun ⟨hn, hp⟩ => ?_, fun h => by subst h; exact ⟨by simp [gNormNat], isPrimary_one⟩⟩
  obtain ⟨k, rfl⟩ := (gNormNat_eq_one_iff z).mp hn
  have hk0 : k = 0 := primary_gI_pow_unique isPrimary_one (by simpa using hp)
  subst hk0; simp

private lemma primFinset_of_even {n : ℕ} (hn : n % 2 = 0) : primFinset n = ∅ := by
  ext z; rw [mem_primFinset]
  simp only [Finset.notMem_empty, iff_false, not_and]
  rintro rfl ⟨h1, h2, _⟩
  have hev : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by rw [← gNormNat_cast]; exact_mod_cast hn
  obtain ⟨a, ha⟩ : ∃ a, z.re = 2 * a + 1 := ⟨(z.re - 1) / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b := ⟨z.im / 2, by omega⟩
  have : z.re ^ 2 + z.im ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2) + 1 := by rw [ha, hb]; ring
  omega

/-- Coprime Gaussian factorization: if `gNormNat z = m * n` with `Coprime m n` and `IsPrimary z`,
then `z` factors uniquely as `z₁ * z₂` with `z₁ ∈ primFinset m` and `z₂ ∈ primFinset n`. -/
private lemma gaussian_coprime_of_norm {z w : GaussianInt}
    (hcop : Nat.Coprime (gNormNat z) (gNormNat w)) : IsCoprime z w := by
  refine EuclideanDomain.isCoprime_of_dvd (fun ⟨hz, hw⟩ => ?_) fun d hd _ hdz hdw => ?_
  · rw [hz, hw] at hcop; simp [gNormNat] at hcop
  · have h1 : gNormNat d ∣ Nat.gcd (gNormNat z) (gNormNat w) :=
      Nat.dvd_gcd (gNormNat_dvd_of_dvd hdz) (gNormNat_dvd_of_dvd hdw)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h1
    exact hd ((isUnit_iff_gNormNat_eq_one d).mpr h1)

private lemma exists_coprime_primary_factor :
    ∀ k : ℕ, ∀ {z : GaussianInt} {m n : ℕ},
      gNormNat z = k → k = m * n → Nat.Coprime m n → IsPrimary z →
      ∃ z₁ ∈ primFinset m, ∃ z₂ ∈ primFinset n, z = z₁ * z₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z m n hzk hk hcop hz
    by_cases hm1 : m = 1
    · subst hm1; simp only [one_mul] at hk
      exact ⟨1, by rw [primFinset_one]; simp, z, mem_primFinset.mpr ⟨hzk.trans hk, hz⟩,
        (one_mul z).symm⟩
    · have hz_odd : gNormNat z % 2 = 1 := by
        by_contra h
        have he : gNormNat z % 2 = 0 := by omega
        have : z ∈ primFinset (gNormNat z) := mem_primFinset.mpr ⟨rfl, hz⟩
        rw [primFinset_of_even he] at this; simp at this
      have hk_pos : 0 < k := by omega
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk; omega
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk; omega
      obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have hpn : ¬ p ∣ n := fun h => hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm h)
      have hz_nu : ¬ IsUnit z := fun hu => by
        have h1 := (isUnit_iff_gNormNat_eq_one z).mp hu
        rw [hzk, hk] at h1; exact hm1 (Nat.eq_one_of_mul_eq_one_right h1)
      have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd z ⟨(p : ℤ), 0⟩) := by
        intro hu
        have hcp : IsCoprime z ⟨(p : ℤ), 0⟩ :=
          isCoprime_of_dvd _ _ (fun ⟨_, h⟩ => hpp.ne_zero (by
            have : (p : ℤ) = 0 := congrArg Zsqrtd.re h; exact_mod_cast this))
            fun d hdu _ hdz hdp => hdu (isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd hdz hdp) hu)
        have hzp : (⟨(p : ℤ), 0⟩ : GaussianInt) ∣ z * star z := by
          have hzz : z * star z = ⟨(gNormNat z : ℤ), 0⟩ := by
            apply Zsqrtd.ext
            · change z.re * z.re + -1 * z.im * -z.im = (gNormNat z : ℤ); rw [gNormNat_cast]; ring
            · change z.re * -z.im + z.im * z.re = 0; ring
          rcases dvd_trans hpm ⟨n, rfl⟩ with ⟨t, ht⟩
          rw [hzz, hzk, hk, ht]; exact ⟨⟨(t : ℤ), 0⟩, by ext <;> simp⟩
        have hcp2 : IsCoprime (z * star z) ⟨(p : ℤ), 0⟩ := by
          refine hcp.mul_left ?_
          have : ∀ a b : GaussianInt, a * z + b * ⟨(p : ℤ), 0⟩ = 1 →
              star a * star z + star b * ⟨(p : ℤ), 0⟩ = 1 := fun a b h => by
            have hs := congrArg star h
            simpa [show star (⟨(p : ℤ), 0⟩ : GaussianInt) = ⟨(p : ℤ), 0⟩ by ext <;> simp] using hs
          rcases hcp with ⟨a, b, hab⟩; exact ⟨star a, star b, this a b hab⟩
        exact hpp.not_isUnit (by
          have hu' : IsUnit (⟨(p : ℤ), 0⟩ : GaussianInt) :=
            hcp2.isUnit_of_dvd' hzp dvd_rfl
          have hn1 := (isUnit_iff_gNormNat_eq_one _).mp hu'
          have hnp : gNormNat ⟨(p : ℤ), 0⟩ = p ^ 2 := by simp [gNormNat]
          rw [hnp] at hn1
          exact isUnit_iff_eq_one.mpr (by nlinarith [hpp.two_le]))
      obtain ⟨π₀, hπ₀_irr, hπ₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu
        (fun h0 => hpp.ne_zero (by
          have := EuclideanDomain.gcd_dvd_right z ⟨(p : ℤ), 0⟩
          rw [h0, zero_dvd_iff] at this
          have : (p : ℤ) = 0 := congrArg Zsqrtd.re this; exact_mod_cast this))
      have hπz : π₀ ∣ z := dvd_trans hπ₀_dvd (EuclideanDomain.gcd_dvd_left _ _)
      have hπp : π₀ ∣ ⟨(p : ℤ), 0⟩ := dvd_trans hπ₀_dvd (EuclideanDomain.gcd_dvd_right _ _)
      have hπ_nd : gNormNat π₀ ∣ p ^ 2 := by
        simpa [gNormNat] using gNormNat_dvd_of_dvd hπp
      have hπ_gt1 : 1 < gNormNat π₀ := by
        have hne1 : gNormNat π₀ ≠ 1 := fun h =>
          hπ₀_irr.not_isUnit ((isUnit_iff_gNormNat_eq_one _).mpr h)
        have hne0 : gNormNat π₀ ≠ 0 := fun h => hπ₀_irr.ne_zero (gNormNat_eq_zero.mp h)
        omega
      have hπ_p_or_p2 : gNormNat π₀ = p ∨ gNormNat π₀ = p ^ 2 := by
        obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hpp).mp hπ_nd
        interval_cases j
        · simp at hjeq; omega
        · exact Or.inl (by simpa using hjeq)
        · exact Or.inr hjeq
      have hπ_dm : gNormNat π₀ ∣ m := by
        have hmn : gNormNat π₀ ∣ m * n := hk ▸ hzk ▸ gNormNat_dvd_of_dvd hπz
        refine (Nat.Coprime.dvd_of_dvd_mul_right ?_ hmn)
        rcases hπ_p_or_p2 with h | h
        · rw [h]; exact hpp.coprime_iff_not_dvd.mpr hpn
        · rw [h]; exact (hpp.coprime_iff_not_dvd.mpr hpn).pow_left 2
      have hπ_odd : gNormNat π₀ % 2 = 1 := by
        rcases gNormNat_dvd_of_dvd hπz with ⟨t, ht⟩
        rw [ht, Nat.mul_mod] at hz_odd
        rcases (show gNormNat π₀ % 2 = 0 ∨ gNormNat π₀ % 2 = 1 by omega) with h0 | h1
        · rw [h0] at hz_odd; simp at hz_odd
        · exact h1
      obtain ⟨j, hj⟩ := exists_primary_assoc hπ_odd
      let π : GaussianInt := gI ^ (j : ℕ) * π₀
      have hπ_norm : gNormNat π = gNormNat π₀ := by
        dsimp [π]; rw [gNormNat_mul, (gNormNat_eq_one_iff _).mpr ⟨j, rfl⟩, one_mul]
      have hπ_dvd_z : π ∣ z := by
        rcases hπz with ⟨w₀, rfl⟩
        have hu : IsUnit (gI ^ (j : ℕ)) :=
          (isUnit_iff_gNormNat_eq_one _).mpr ((gNormNat_eq_one_iff _).mpr ⟨j, rfl⟩)
        rcases hu with ⟨u, hu⟩
        refine ⟨(↑u⁻¹ : GaussianInt) * w₀, ?_⟩
        dsimp [π]
        rw [← hu, show (u : GaussianInt) * π₀ * ((↑u⁻¹ : GaussianInt) * w₀) =
          ((u : GaussianInt) * (↑u⁻¹ : GaussianInt)) * (π₀ * w₀) by ring, Units.mul_inv, one_mul]
      rcases hπ_dvd_z with ⟨w, hzw⟩
      rcases hπ_dm with ⟨m', hm'⟩
      have hw_norm : gNormNat w = m' * n := by
        have := congrArg gNormNat hzw
        rw [hzk, hk, gNormNat_mul, hπ_norm, hm', mul_assoc] at this
        exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
      have hw_odd : gNormNat w % 2 = 1 := by
        rw [hzw, gNormNat_mul, Nat.mul_mod] at hz_odd
        rcases (show gNormNat w % 2 = 0 ∨ gNormNat w % 2 = 1 by omega) with h0 | h1
        · rw [h0] at hz_odd; simp at hz_odd
        · exact h1
      have hw_prim : IsPrimary w := isPrimary_of_mul_left hj (hzw ▸ hz) hw_odd
      have hw_lt : m' * n < k := by
        rw [hk, hm', mul_assoc]
        exact lt_mul_of_one_lt_left (Nat.mul_pos (by
          exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm'; omega) hn_pos) hπ_gt1
      have hcop' : Nat.Coprime m' n := hcop.coprime_dvd_left ⟨gNormNat π₀, by rw [hm', mul_comm]⟩
      obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := ih (m' * n) hw_lt hw_norm rfl hcop' hw_prim
      rw [mem_primFinset] at hw₁ hw₂
      refine ⟨π * w₁, mem_primFinset.mpr ⟨?_, isPrimary_mul hj hw₁.2⟩,
        w₂, mem_primFinset.mpr hw₂, by rw [hzw, hw_eq, ← mul_assoc]⟩
      rw [gNormNat_mul, hπ_norm, hw₁.1, ← hm']

private lemma sum_primFinset_mul_coprime {f : GaussianInt → ℂ}
    (hmul : ∀ z w, f (z * w) = f z * f w) {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ z ∈ primFinset (m * n), f z) =
      (∑ z₁ ∈ primFinset m, f z₁) * (∑ z₂ ∈ primFinset n, f z₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun p _ => (hmul p.1 p.2).symm)
  · intro ⟨z₁, z₂⟩ hp
    simp only [Finset.mem_product, mem_primFinset] at hp ⊢
    exact ⟨by rw [gNormNat_mul, hp.1.1, hp.2.1], isPrimary_mul hp.1.2 hp.2.2⟩
  · intro ⟨z₁, z₂⟩ h₁ ⟨w₁, w₂⟩ h₂ heq
    simp only [Finset.mem_product, mem_primFinset] at h₁ h₂
    dsimp at heq
    have hd1 : z₁ ∣ w₁ :=
      (gaussian_coprime_of_norm (by rw [h₁.1.1, h₂.2.1]; exact hcop)).dvd_of_dvd_mul_right
        ⟨z₂, heq.symm⟩
    have hd2 : w₁ ∣ z₁ :=
      (gaussian_coprime_of_norm (by rw [h₂.1.1, h₁.2.1]; exact hcop)).dvd_of_dvd_mul_right
        ⟨w₂, heq⟩
    have he1 : z₁ = w₁ := eq_of_associated_primary h₁.1.2 h₂.1.2
      (associated_of_dvd_dvd hd1 hd2)
    subst he1
    have hz0 : z₁ ≠ 0 := fun h => by
      have : z₁ ∈ primFinset m := mem_primFinset.mpr h₁.1
      rw [h] at this; have := (mem_primFinset.mp this).2.1; simp at this
    exact Prod.ext rfl (mul_left_cancel₀ hz0 heq)
  · intro z hz
    rw [mem_primFinset] at hz
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := exists_coprime_primary_factor (m * n) hz.1 rfl hcop hz.2
    exact ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩, rfl⟩

/-- Exact prime-power description of `primFinset (p ^ e)` for inert (`p % 4 = 3`) and
split (`p % 4 = 1`) odd primes `p`. -/
private lemma primFinset_prime_pow_inert {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 3) (e : ℕ) :
    primFinset (p ^ e) = if e % 2 = 0 then {(⟨-(p : ℤ), 0⟩ : GaussianInt) ^ (e / 2)} else ∅ := by
  have hp : Nat.Prime p := Fact.out
  have hp_prime : Prime (⟨(p : ℤ), 0⟩ : GaussianInt) :=
    by simpa [show (p : GaussianInt) = ⟨(p : ℤ), 0⟩ by ext <;>
      simp] using (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp4
  have hmp_prim : IsPrimary ⟨-(p : ℤ), 0⟩ := ⟨by dsimp; omega, by dsimp, by dsimp; omega⟩
  have hmem : ∀ k : ℕ, ∀ z : GaussianInt, gNormNat z = p ^ k → IsPrimary z →
      k % 2 = 0 ∧ z = (⟨-(p : ℤ), 0⟩ : GaussianInt) ^ (k / 2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hzn hzp
      rcases k with _ | k
      · exact ⟨rfl, by
          have : z ∈ primFinset 1 := mem_primFinset.mpr ⟨by simpa using hzn, hzp⟩
          rw [primFinset_one, Finset.mem_singleton] at this; simpa using this⟩
      · have hprod : (⟨(p : ℤ), 0⟩ : GaussianInt) ∣ z * star z := by
          have hzz : z * star z = ⟨(gNormNat z : ℤ), 0⟩ := by
            apply Zsqrtd.ext
            · change z.re * z.re + -1 * z.im * -z.im = (gNormNat z : ℤ); rw [gNormNat_cast]; ring
            · change z.re * -z.im + z.im * z.re = 0; ring
          rw [hzz, hzn, pow_succ']
          exact ⟨⟨((p ^ k : ℕ) : ℤ), 0⟩, by ext <;> simp⟩
        have hpdz : (⟨-(p : ℤ), 0⟩ : GaussianInt) ∣ z := by
          have h1 : (⟨(p : ℤ), 0⟩ : GaussianInt) ∣ z := by
            rcases hp_prime.dvd_or_dvd hprod with h | h
            · exact h
            · rcases h with ⟨u, hu⟩
              have := congrArg star hu
              rw [star_star, star_mul,
                show star (⟨(p : ℤ), 0⟩ : GaussianInt) = ⟨(p : ℤ), 0⟩ by ext <;> simp] at this
              exact ⟨star u, by rwa [mul_comm] at this⟩
          rcases h1 with ⟨u, rfl⟩; exact ⟨-u, by ext <;> simp⟩
        rcases hpdz with ⟨w, rfl⟩
        have hmpn : gNormNat ⟨-(p : ℤ), 0⟩ = p ^ 2 := by simp [gNormNat]
        rw [gNormNat_mul, hmpn] at hzn
        rcases k with _ | k'
        · exfalso
          have hle : p ^ 2 ≤ p ^ 1 := by
            rw [← hzn]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by
              rw [h0, mul_zero] at hzn; exact absurd hzn.symm (pow_ne_zero 1 hp.ne_zero))
          nlinarith [hp.two_le]
        · have hwn : gNormNat w = p ^ k' :=
            Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
              (by rw [hzn, pow_succ', pow_succ', ← mul_assoc, sq])
          have hw_odd : gNormNat w % 2 = 1 := by
            rw [hwn]
            have ho : Odd (p ^ k') := Odd.pow (hp.odd_of_ne_two (by omega)); rcases ho with ⟨t,
              ht⟩; omega
          have hwp : IsPrimary w := isPrimary_of_mul_left hmp_prim hzp hw_odd
          obtain ⟨hke, rfl⟩ := ih k' (by omega) w hwn hwp
          refine ⟨by omega, ?_⟩
          rw [show (k' + 1 + 1) / 2 = k' / 2 + 1 by omega, pow_succ']
  ext z; rw [mem_primFinset]
  split_ifs with he
  · rw [Finset.mem_singleton]
    refine ⟨fun ⟨hn, hzp⟩ => (hmem e z hn hzp).2, fun h => ?_⟩
    subst h
    refine ⟨?_, isPrimary_pow hmp_prim _⟩
    have : ∀ j : ℕ, gNormNat ((⟨-(p : ℤ), 0⟩ : GaussianInt) ^ j) = p ^ (2 * j) := by
      intro j; induction j with
      | zero => simp [gNormNat]
      | succ j ih => rw [pow_succ, gNormNat_mul, ih, show gNormNat ⟨-(p : ℤ), 0⟩ =
        p ^ 2 by simp [gNormNat], ← pow_add, Nat.mul_succ]
    rw [this]; congr 1; omega
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro hn hzp; exact he (hmem e z hn hzp).1

private lemma primFinset_prime_pow_split {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {π : GaussianInt} (hπp : IsPrimary π) (hπn : gNormNat π = p) (e : ℕ) :
    primFinset (p ^ e) =
      (Finset.range (e + 1)).map
        ⟨fun j => π ^ j * (star π) ^ (e - j), fun j₁ j₂ hj => by
          dsimp at hj
          have hπ_irr : Irreducible π := by
            refine ⟨fun hu => (by
              have := (isUnit_iff_gNormNat_eq_one _).mp hu; have := hp.two_le; omega),
              fun a b hab => ?_⟩
            have hn := congrArg gNormNat hab
            rw [hπn, gNormNat_mul] at hn
            rcases (Nat.dvd_prime hp).mp ⟨gNormNat b, hn⟩ with ha | ha
            · exact Or.inl ((isUnit_iff_gNormNat_eq_one _).mpr ha)
            · exact Or.inr ((isUnit_iff_gNormNat_eq_one _).mpr
                (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [ha] at hn; linarith)))
          have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
          have hnot_dvd : ¬ π ∣ star π := by
            intro hd
            rcases hd with ⟨u, hu⟩
            have hn := congrArg gNormNat hu
            have hsn : gNormNat (star π) = p := by rw [← hπn]; simp [gNormNat]
            rw [hsn, gNormNat_mul, hπn] at hn
            have hu1 : gNormNat u = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
            have heq : π = star π := eq_of_associated_primary hπp (isPrimary_star hπp)
              ⟨((isUnit_iff_gNormNat_eq_one u).mpr hu1).unit, hu.symm⟩
            have him0 : π.im = 0 := by
              have := congrArg Zsqrtd.im heq; simp at this; omega
            have hsq : π.re ^ 2 = (p : ℤ) := by
              have h1 : (gNormNat π : ℤ) = (p : ℤ) := by exact_mod_cast hπn
              rw [← h1, gNormNat_cast, him0]; ring
            exact (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨π.re, by rw [← sq, hsq]⟩
          by_contra hne
          have hlt_or : j₁ < j₂ ∨ j₂ < j₁ := by omega
          have haux : ∀ a b : ℕ, a < b → π ^ a * (star π) ^ (e - a) = π ^ b * (star π) ^ (e - b) →
            False := by
            intro a b hab heq
            obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
            have hcancel : (star π) ^ (e - a) = π ^ (d + 1) * (star π) ^ (e - (a + (d + 1))) :=
              mul_left_cancel₀ (pow_ne_zero a hπ_irr.ne_zero) (by rw [← mul_assoc, ← pow_add, heq])
            exact hnot_dvd (hπ_prime.dvd_of_dvd_pow ⟨π ^ d * (star π) ^ (e - (a + (d + 1))),
              by rw [hcancel, pow_succ']; ring⟩)
          exact hlt_or.elim (fun h => haux j₁ j₂ h hj) (fun h => haux j₂ j₁ h hj.symm)
⟩ := by
  have hπ_irr : Irreducible π := by
    refine ⟨fun hu => by have := (isUnit_iff_gNormNat_eq_one _).mp hu; have := hp.two_le; omega,
      fun a b hab => ?_⟩
    have hn := congrArg gNormNat hab
    rw [hπn, gNormNat_mul] at hn
    rcases (Nat.dvd_prime hp).mp ⟨gNormNat b, hn⟩ with ha | ha
    · exact Or.inl ((isUnit_iff_gNormNat_eq_one _).mpr ha)
    · exact Or.inr ((isUnit_iff_gNormNat_eq_one _).mpr
        (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [ha] at hn; linarith)))
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hsn : gNormNat (star π) = p := by rw [← hπn]; simp [gNormNat]
  have hgen : ∀ k : ℕ, ∀ z : GaussianInt, gNormNat z = p ^ k → IsPrimary z →
      ∃ j ≤ k, z = π ^ j * (star π) ^ (k - j) := by
    intro k; induction k with
    | zero =>
      intro z hzn hzp
      have : z = 1 := by
        have : z ∈ primFinset 1 := mem_primFinset.mpr ⟨by simpa using hzn, hzp⟩
        rwa [primFinset_one, Finset.mem_singleton] at this
      exact ⟨0, le_rfl, by simp [this]⟩
    | succ k ih =>
      intro z hzn hzp
      have hdvd : π ∣ z * star z := by
        have hzz : z * star z = ⟨(gNormNat z : ℤ), 0⟩ := by
          apply Zsqrtd.ext
          · simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]; rw [gNormNat_cast]; ring
          · simp only [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]; ring
        have hpp : (⟨(p : ℤ), 0⟩ : GaussianInt) = π * star π := by
          have h1 : (p : ℤ) = π.re ^ 2 + π.im ^ 2 := by rw [← gNormNat_cast, hπn]
          ext
          · change (p : ℤ) = π.re * π.re + -1 * π.im * -π.im; rw [h1]; ring
          · change (0 : ℤ) = π.re * (-π.im) + π.im * π.re; ring
        rw [hzz, hzn, pow_succ']
        exact ⟨star π * ⟨((p ^ k : ℕ) : ℤ), 0⟩, by
          calc (⟨((p * p ^ k : ℕ) : ℤ), 0⟩ : GaussianInt)
              = ⟨(p : ℤ), 0⟩ * ⟨((p ^ k : ℕ) : ℤ), 0⟩ := by ext <;> simp
            _ = π * (star π * ⟨((p ^ k : ℕ) : ℤ), 0⟩) := by rw [hpp, mul_assoc]⟩
      have hodd_k : (p ^ k) % 2 = 1 := by
        have ho : Odd (p ^ k) := Odd.pow (hp.odd_of_ne_two hp2); rcases ho with ⟨t, ht⟩; omega
      rcases hπ_prime.dvd_or_dvd hdvd with ⟨w, rfl⟩ | ⟨w, hw⟩
      · have hwn : gNormNat w = p ^ k :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by
            calc p * gNormNat w = gNormNat π * gNormNat w := by rw [hπn]
              _ = gNormNat (π * w) := (gNormNat_mul π w).symm
              _ = p * p ^ k := by rw [hzn, pow_succ'])
        have hwp : IsPrimary w := isPrimary_of_mul_left hπp hzp (by rw [hwn]; exact hodd_k)
        obtain ⟨j, hjk, rfl⟩ := ih w hwn hwp
        exact ⟨j + 1, Nat.succ_le_succ hjk, by
          rw [Nat.succ_sub_succ, pow_succ', mul_assoc]⟩
      · have hzs : z = star π * star w := by
          have := congrArg star hw; rw [star_star, star_mul, mul_comm] at this; exact this
        rw [hzs] at hzn hzp ⊢
        have hwn : gNormNat (star w) = p ^ k :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by
            calc p * gNormNat (star w) = gNormNat (star π) * gNormNat (star w) := by rw [hsn]
              _ = gNormNat (star π * star w) := (gNormNat_mul _ _).symm
              _ = p * p ^ k := by rw [hzn, pow_succ'])
        have hwp : IsPrimary (star w) :=
          isPrimary_of_mul_left (isPrimary_star hπp) hzp (by rw [hwn]; exact hodd_k)
        obtain ⟨j, hjk, hweq⟩ := ih (star w) hwn hwp
        refine ⟨j, Nat.le_succ_of_le hjk, ?_⟩
        rw [hweq, show k + 1 - j = (k - j) + 1 by omega, pow_succ']; ring
  ext z; simp only [mem_primFinset, Finset.mem_map, Finset.mem_range]
  refine ⟨fun ⟨hzn, hzp⟩ => ?_, fun ⟨j, hje, hzeq⟩ => ?_⟩
  · obtain ⟨j, hje, hzeq⟩ := hgen e z hzn hzp
    exact ⟨j, Nat.lt_succ_of_le hje, hzeq.symm⟩
  · subst hzeq
    have hpow_n : ∀ (a : GaussianInt) (k : ℕ), gNormNat (a ^ k) = gNormNat a ^ k := fun a k => by
      induction k with
      | zero => simp [gNormNat]
      | succ k ih => rw [pow_succ, gNormNat_mul, ih, pow_succ]
    refine ⟨?_, isPrimary_mul (isPrimary_pow hπp j) (isPrimary_pow (isPrimary_star hπp) (e - j))⟩
    change gNormNat (π ^ j * (star π) ^ (e - j)) = p ^ e
    rw [gNormNat_mul, hpow_n, hpow_n, hπn, hsn, ← pow_add, show j + (e - j) = e by omega]

private lemma summable_int_abs_mul_exp_neg_sq {c d : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => ((|n| : ℝ) + 1) * Real.exp (-c * (n : ℝ) ^ 2 + d * (|n| : ℝ))) := by
  have hnat : Summable (fun k : ℕ =>
      ((k : ℝ) + 1) * Real.exp (-c * (k : ℝ) ^ 2 + d * (k : ℝ))) := by
    apply summable_of_isBigO_nat (summable_geometric_of_lt_one (by positivity)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.exp ((|d| + 1 + c) ^ 2 / c), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((|d| + 1 + c) / c) + 1)] with k hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_add]
    have hk1 : (k : ℝ) + 1 ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
    have hge : (|d| + 1 + c) / c ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hk)
    have hck : |d| + 1 + c ≤ c * (k : ℝ) := by linarith [(div_le_iff₀ hc).mp hge]
    have hdk : d * (k : ℝ) ≤ |d| * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self d) (Nat.cast_nonneg k)
    have hexp : (k : ℝ) + (-c * (k : ℝ) ^ 2 + d * (k : ℝ)) ≤
        (|d| + 1 + c) ^ 2 / c + (k : ℝ) * (-c) := by
      have hnn : 0 ≤ (|d| + 1 + c) ^ 2 / c := by positivity
      have : (|d| + 1 + c) * (k : ℝ) ≤ c * (k : ℝ) ^ 2 := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg k)
      linarith
    calc ((k : ℝ) + 1) * Real.exp (-c * (k : ℝ) ^ 2 + d * (k : ℝ))
        ≤ Real.exp (k : ℝ) * Real.exp (-c * (k : ℝ) ^ 2 + d * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (Real.exp_pos _).le
      _ = Real.exp ((k : ℝ) + (-c * (k : ℝ) ^ 2 + d * (k : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((|d| + 1 + c) ^ 2 / c + (k : ℝ) * (-c)) := Real.exp_le_exp.mpr hexp
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa using hnat, by simpa [abs_neg] using hnat⟩

/-- Differentiated 1D Gaussian Poisson summation: for `α > 0` and `y : ℝ`,
`∑_{m : ℤ} (m + y) exp(-π α (m + y)²) = (-I / (α √α)) ∑_{k : ℤ} k exp(-π k² / α) e(k y)`. -/
private lemma poisson_1d_shifted_exp {α : ℝ} (hα : 0 < α) (y : ℝ) :
    (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + (y : ℂ)) ^ 2)) =
      1 / (Real.sqrt α : ℂ) *
        (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)) *
          eAdd ((k : ℝ) * y)) := by
  have ha : 0 < ((1 / α : ℝ) : ℂ).re := by simp [hα]
  have h := Complex.tsum_exp_neg_quadratic ha (Complex.I * (-(y : ℂ)))
  have hIb : Complex.I * (Complex.I * (-(y : ℂ))) = (y : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  have hpa : -(Real.pi : ℂ) / ((1 / α : ℝ) : ℂ) = -(Real.pi : ℂ) * (α : ℂ) := by
    push_cast; field_simp
  have hsqrt : (1 : ℂ) / ((1 / α : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt α : ℂ) := by
    have hc : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, one_div α, Real.sqrt_inv,
      one_div]
    push_cast
    have hs0 : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
    field_simp
  rw [hIb, hpa, hsqrt] at h
  have hsr0 : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  have hlhs : (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((1 / α : ℝ) : ℂ) * (k : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * (Complex.I * -(y : ℂ)) * (k : ℂ))) =
      ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)) *
        eAdd ((k : ℝ) * y) := by
    conv_lhs => rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun k => ?_
    unfold eAdd; simp only [Equiv.neg_apply]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp
  rw [hlhs] at h
  calc (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + (y : ℂ)) ^ 2))
      = 1 / (Real.sqrt α : ℂ) * ((Real.sqrt α : ℂ) *
          ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + (y : ℂ)) ^ 2)) := by
        field_simp
    _ = _ := by rw [← h]

private lemma hasDerivAt_tsum_int {F F' : ℂ → ℤ → ℂ} {x₀ : ℂ} {bound : ℤ → ℝ}
    (hs : Summable (fun n => ‖F x₀ n‖))
    (hb : Summable bound)
    (hbound : ∀ n : ℤ, ∀ x ∈ Metric.ball x₀ 1, ‖F' x n‖ ≤ bound n)
    (hderiv : ∀ n : ℤ, ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (fun z => F z n) (F' x n) x) :
    Summable (fun n => ‖F' x₀ n‖) ∧
      HasDerivAt (fun z => ∑' n : ℤ, F z n) (∑' n : ℤ, F' x₀ n) x₀ := by
  have hs' : Summable (fun n => ‖F' x₀ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => hbound n x₀ (Metric.mem_ball_self zero_lt_one)) hb
  refine ⟨hs', ?_⟩
  have hunif : TendstoUniformlyOn (fun (s : Finset ℤ) z => ∑ n ∈ s, F z n)
      (fun z => ∑' n : ℤ, F z n) atTop (Metric.ball x₀ 1) := by
    have hF_le : ∀ n : ℤ, ∀ z ∈ Metric.ball x₀ 1, ‖F z n‖ ≤ ‖F x₀ n‖ + bound n := by
      intro n z hz
      have hsub : ‖F z n - F x₀ n‖ ≤ bound n * ‖z - x₀‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw => (hderiv n w hw).hasDerivWithinAt)
          (fun w hw => hbound n w hw) (convex_ball x₀ 1) (Metric.mem_ball_self zero_lt_one) hz
      have hz1 : ‖z - x₀‖ ≤ 1 := (dist_eq_norm z x₀ ▸ (Metric.mem_ball.mp hz).le)
      have hbn : 0 ≤ bound n := le_trans (norm_nonneg _) (hbound n z hz)
      have h1 : ‖F z n - F x₀ n‖ ≤ bound n := le_trans hsub (mul_le_of_le_one_right hbn hz1)
      linarith [norm_sub_norm_le (F z n) (F x₀ n)]
    exact tendstoUniformlyOn_tsum (hs.add hb) hF_le
  have hdiff : ∀ᶠ s : Finset ℤ in atTop,
      DifferentiableOn ℂ (fun z => ∑ n ∈ s, F z n) (Metric.ball x₀ 1) :=
    Filter.Eventually.of_forall fun s z hz =>
      (HasDerivAt.fun_sum fun n _ => hderiv n z hz).differentiableAt.differentiableWithinAt
  have hd_lim := hunif.tendstoLocallyUniformlyOn.deriv hdiff Metric.isOpen_ball
  have hd_pt : Tendsto (fun s : Finset ℤ => deriv (fun z => ∑ n ∈ s, F z n) x₀) atTop
      (nhds (deriv (fun z => ∑' n : ℤ, F z n) x₀)) :=
    hd_lim.tendsto_at (Metric.mem_ball_self zero_lt_one)
  have hd_eq : ∀ s : Finset ℤ, deriv (fun z => ∑ n ∈ s, F z n) x₀ = ∑ n ∈ s, F' x₀ n :=
    fun s => (HasDerivAt.fun_sum fun n _ => hderiv n x₀ (Metric.mem_ball_self zero_lt_one)).deriv
  simp_rw [hd_eq] at hd_pt
  have hval : deriv (fun z => ∑' n : ℤ, F z n) x₀ = ∑' n : ℤ, F' x₀ n :=
    tendsto_nhds_unique hd_pt hs'.of_norm.hasSum
  have hdiff_lim : DifferentiableOn ℂ (fun z => ∑' n : ℤ, F z n) (Metric.ball x₀ 1) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn hdiff Metric.isOpen_ball
  rw [← hval]
  exact (hdiff_lim.differentiableAt (Metric.ball_mem_nhds x₀ zero_lt_one)).hasDerivAt

private lemma poisson_1d_shifted_linear {α : ℝ} (hα : 0 < α) (y : ℝ) :
    (∑' m : ℤ, ((m : ℂ) + (y : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + (y : ℂ)) ^ 2)) =
      -Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ)) *
        (∑' k : ℤ, (k : ℂ) * Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)) *
          eAdd ((k : ℝ) * y)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let a : ℝ := 1 / α
  have ha : 0 < a := one_div_pos.mpr hα
  let x₀ : ℂ := Complex.I * (-(y : ℂ))
  let F : ℂ → ℤ → ℂ := fun b k =>
    Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (k : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (k : ℂ))
  let F' : ℂ → ℤ → ℂ := fun b k => 2 * (Real.pi : ℂ) * (k : ℂ) * F b k
  let bndF : ℤ → ℝ := fun k =>
    2 * Real.pi * ((|k| : ℝ) + 1) *
      Real.exp (-(Real.pi * a) * (k : ℝ) ^ 2 + 2 * Real.pi * (‖x₀‖ + 1) * (|k| : ℝ))
  have hF_norm : ∀ b ∈ Metric.ball x₀ 1, ∀ k : ℤ,
      ‖F b k‖ ≤ Real.exp (-(Real.pi * a) * (k : ℝ) ^ 2 +
        2 * Real.pi * (‖x₀‖ + 1) * (|k| : ℝ)) := by
    intro b hb k
    have hb_le : ‖b‖ ≤ ‖x₀‖ + 1 := by
      have : dist b x₀ < 1 := Metric.mem_ball.mp hb
      linarith [norm_sub_rev x₀ b, norm_sub_norm_le b x₀, dist_eq_norm b x₀]
    dsimp [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have hre1 : (-(Real.pi : ℂ) * (a : ℂ) * (k : ℂ) ^ 2).re = -(Real.pi * a) * (k : ℝ) ^ 2 := by
      have : -(Real.pi : ℂ) * (a : ℂ) * (k : ℂ) ^ 2 =
          ((-(Real.pi * a) * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hre2 : (2 * (Real.pi : ℂ) * b * (k : ℂ)).re ≤ 2 * Real.pi * (‖x₀‖ + 1) * (|k| : ℝ) := by
      calc (2 * (Real.pi : ℂ) * b * (k : ℂ)).re
          ≤ ‖2 * (Real.pi : ℂ) * b * (k : ℂ)‖ := Complex.re_le_norm _
        _ = 2 * Real.pi * ‖b‖ * (|k| : ℝ) := by
            simp [abs_of_pos hpi]
        _ ≤ 2 * Real.pi * (‖x₀‖ + 1) * (|k| : ℝ) := by gcongr
    rw [Complex.add_re, hre1]; linarith
  have hdF : HasDerivAt (fun b => ∑' k : ℤ, F b k) (∑' k : ℤ, F' x₀ k) x₀ := by
    refine (hasDerivAt_tsum_int (bound := bndF) ?_ ?_ ?_ ?_).2
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (hF_norm x₀ (Metric.mem_ball_self zero_lt_one)) ?_
      refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
        (fun k => le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left (abs_nonneg _)))
        (summable_int_abs_mul_exp_neg_sq (c := Real.pi * a) (d := 2 * Real.pi * (‖x₀‖ +
          1)) (mul_pos hpi ha))
    · refine ((summable_int_abs_mul_exp_neg_sq (c := Real.pi * a) (d := 2 * Real.pi * (‖x₀‖ +
        1)) (mul_pos hpi ha)).mul_left (2 * Real.pi)).congr fun k => by dsimp [bndF]; ring
    · intro k b hb
      dsimp [F', bndF]
      have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos hpi]
      rw [norm_mul, norm_mul, h2pi]
      have hk : ‖(k : ℂ)‖ ≤ (|k| : ℝ) + 1 := by
        have : ‖(k : ℂ)‖ = (|k| : ℝ) := by simp
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity))
        (hF_norm b hb k) (norm_nonneg _) (by positivity)
    · intro k b _
      have hlin : HasDerivAt (fun z : ℂ => -(Real.pi : ℂ) * (a : ℂ) * (k : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * z * (k : ℂ)) (2 * (Real.pi : ℂ) * (k : ℂ)) b := by
        simpa using (((hasDerivAt_id b).const_mul (2 * (Real.pi : ℂ))).mul_const (k : ℂ)).const_add
          (-(Real.pi : ℂ) * (a : ℂ) * (k : ℂ) ^ 2)
      simpa [F, F', mul_comm] using hlin.cexp
  let G : ℂ → ℤ → ℂ := fun b m =>
    Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2)
  let G' : ℂ → ℤ → ℂ := fun b m =>
    -2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I * ((m : ℂ) + Complex.I * b) * G b m
  let C0 : ℝ := Real.exp (Real.pi * α * ((|y| + 1) ^ 2 + 1))
  let bndG : ℤ → ℝ := fun m =>
    2 * Real.pi * α * (|y| + 2) * C0 *
      (((|m| : ℝ) + 1) * Real.exp (-(Real.pi * α) * (m : ℝ) ^ 2 +
        2 * Real.pi * α * (|y| + 1) * (|m| : ℝ)))
  have hG_norm : ∀ b ∈ Metric.ball x₀ 1, ∀ m : ℤ,
      ‖G b m‖ ≤ C0 * Real.exp (-(Real.pi * α) * (m : ℝ) ^ 2 +
        2 * Real.pi * α * (|y| + 1) * (|m| : ℝ)) := by
    intro b hb m
    have hdist : ‖Complex.I * b - (y : ℂ)‖ < 1 := by
      have h1 : Complex.I * b - (y : ℂ) = Complex.I * (b - x₀) := by
        dsimp [x₀]; rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring
      rw [h1, norm_mul, Complex.norm_I, one_mul]
      simpa [dist_eq_norm] using Metric.mem_ball.mp hb
    set u : ℝ := (Complex.I * b).re
    set v : ℝ := (Complex.I * b).im
    have hu : |u| ≤ |y| + 1 := by
      have : |u - y| ≤ ‖Complex.I * b - (y : ℂ)‖ := by
        simpa [u] using Complex.abs_re_le_norm (Complex.I * b - (y : ℂ))
      rcases abs_cases u with ⟨_, _⟩ <;> rcases abs_cases y with ⟨_, _⟩ <;>
        rcases abs_cases (u - y) with ⟨_, _⟩ <;> linarith
    have hv : |v| ≤ 1 := by
      have : |v| ≤ ‖Complex.I * b - (y : ℂ)‖ := by
        simpa [v] using Complex.abs_im_le_norm (Complex.I * b - (y : ℂ))
      linarith
    have hre_sq : (m : ℝ) ^ 2 - 2 * (|y| + 1) * (|m| : ℝ) - ((|y| + 1) ^ 2 + 1) ≤
        (((m : ℂ) + Complex.I * b) ^ 2).re := by
      have hre : (((m : ℂ) + Complex.I * b) ^ 2).re = ((m : ℝ) + u) ^ 2 - v ^ 2 := by
        simp [sq, Complex.add_re, Complex.add_im, Complex.mul_re, u, v]
      have hmu : -(|u| * |(m : ℝ)|) ≤ (m : ℝ) * u := by
        have := neg_abs_le ((m : ℝ) * u); rwa [abs_mul, mul_comm] at this
      have hv2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hum : |u| * |(m : ℝ)| ≤ (|y| + 1) * (|m| : ℝ) := by
        exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
      rw [hre]; nlinarith [sq_nonneg (|y| + 1)]
    dsimp [G, C0]; rw [Complex.norm_exp, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hre_all : (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2).re =
        -(Real.pi * α) * (((m : ℂ) + Complex.I * b) ^ 2).re := by
      rw [show -(Real.pi : ℂ) * (α : ℂ) = ((-(Real.pi * α) : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [hre_all]
    nlinarith [mul_pos hpi hα]
  have hdG : HasDerivAt (fun b => ∑' m : ℤ, G b m) (∑' m : ℤ, G' x₀ m) x₀ := by
    refine (hasDerivAt_tsum_int (bound := bndG) ?_ ?_ ?_ ?_).2
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (hG_norm x₀ (Metric.mem_ball_self zero_lt_one)) ?_
      refine ((summable_int_abs_mul_exp_neg_sq (c := Real.pi * α) (d := 2 * Real.pi * α * (|y| +
        1)) (mul_pos hpi hα)).of_nonneg_of_le
        (fun _ => (Real.exp_pos _).le)
        (fun m =>
          le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left (abs_nonneg
          _)))).mul_left C0
    · exact (summable_int_abs_mul_exp_neg_sq (c := Real.pi * α) (d := 2 * Real.pi * α * (|y| +
        1)) (mul_pos hpi hα)).mul_left (2 * Real.pi * α * (|y| + 2) * C0)
    · intro m b hb
      have hIb : ‖(m : ℂ) + Complex.I * b‖ ≤ (|y| + 2) * ((|m| : ℝ) + 1) := by
        have hd : ‖Complex.I * b - (y : ℂ)‖ < 1 := by
          rw [show Complex.I * b - (y : ℂ) = Complex.I * (b - x₀) by
            dsimp [x₀]; rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring,
            norm_mul, Complex.norm_I, one_mul]
          simpa [dist_eq_norm] using Metric.mem_ball.mp hb
        have h1 : ‖(m : ℂ) + Complex.I * b‖ ≤ (|m| : ℝ) + |y| + 1 := by
          calc ‖(m : ℂ) + Complex.I * b‖
              = ‖(m : ℂ) + (y : ℂ) + (Complex.I * b - (y : ℂ))‖ := by ring_nf
            _ ≤ ‖(m : ℂ) + (y : ℂ)‖ + ‖Complex.I * b - (y : ℂ)‖ := norm_add_le _ _
            _ ≤ (‖(m : ℂ)‖ + ‖(y : ℂ)‖) + 1 := by linarith [norm_add_le (m : ℂ) (y : ℂ)]
            _ = (|m| : ℝ) + |y| + 1 := by simp
        nlinarith [abs_nonneg y, abs_nonneg (m : ℝ)]
      dsimp [G', bndG]
      have hcoef : ‖-2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I‖ = 2 * Real.pi * α := by
        simp [abs_of_pos hpi, abs_of_pos hα]
      rw [norm_mul, norm_mul, hcoef]
      calc 2 * Real.pi * α * ‖(m : ℂ) + Complex.I * b‖ * ‖G b m‖
          ≤ 2 * Real.pi * α * ((|y| + 2) * ((|m| : ℝ) + 1)) *
              (C0 * Real.exp (-(Real.pi * α) * (m : ℝ) ^ 2 +
                2 * Real.pi * α * (|y| + 1) * (|m| : ℝ))) := by
            gcongr; exact hG_norm b hb m
        _ = _ := by ring
    · intro m b _
      have h1 : HasDerivAt (fun z : ℂ => (m : ℂ) + Complex.I * z) Complex.I b := by
        simpa using ((hasDerivAt_id b).const_mul Complex.I).const_add (m : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => ((m : ℂ) + Complex.I * z) ^ 2)
          (2 * ((m : ℂ) + Complex.I * b) * Complex.I) b := by
        have hm := h1.mul h1
        have hfn : ((fun z : ℂ => (m : ℂ) + Complex.I * z) * (fun z : ℂ => (m : ℂ) + Complex.I *
          z)) = (fun z : ℂ => ((m : ℂ) + Complex.I * z) ^ 2) := by ext z; simp [sq]
        rw [hfn] at hm; exact hm.congr_deriv (by ring)
      have h3 := (h2.const_mul (-(Real.pi : ℂ) * (α : ℂ))).cexp
      simpa [G, G', mul_assoc, mul_left_comm, mul_comm] using h3
  have hfun : (fun b : ℂ => ∑' k : ℤ, F b k) =
      fun b : ℂ => (Real.sqrt α : ℂ) * ∑' m : ℤ, G b m := by
    ext b
    have hq := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simp [ha]) b
    have hpa : -(Real.pi : ℂ) / (a : ℂ) = -(Real.pi : ℂ) * (α : ℂ) := by
      dsimp [a]; push_cast; field_simp
    have hsq : (1 : ℂ) / (a : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt α : ℂ) := by
      have hc : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, ← Complex.ofReal_cpow ha.le, ← Real.sqrt_eq_rpow]; dsimp [a]; rw [one_div α,
        Real.sqrt_inv, one_div]
      push_cast
      have hs0 : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
      field_simp
    dsimp only [F, G]; rwa [hpa, hsq] at hq
  have heq : (∑' k : ℤ, F' x₀ k) = (Real.sqrt α : ℂ) * (∑' m : ℤ, G' x₀ m) :=
    hdF.unique (hfun ▸ hdG.const_mul (Real.sqrt α : ℂ))
  have hIx : Complex.I * x₀ = (y : ℂ) := by
    dsimp [x₀]; rw [← mul_assoc, Complex.I_mul_I]; ring
  have hlhs : (∑' k : ℤ, F' x₀ k) =
      -2 * (Real.pi : ℂ) *
        (∑' k : ℤ, (k : ℂ) * Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)) *
          eAdd ((k : ℝ) * y)) := by
    rw [← tsum_mul_left]
    conv_lhs => rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun k => ?_
    dsimp [F', F, x₀, a]; change 2 * (Real.pi : ℂ) * ((-k : ℤ) : ℂ) * Complex.exp (-(Real.pi : ℂ) *
      ((1 / α : ℝ) : ℂ) * ((-k : ℤ) : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (Complex.I * -(y : ℂ)) *
      ((-k : ℤ) : ℂ)) = _; unfold eAdd
    have hexp : Complex.exp (-(Real.pi : ℂ) * ((1 / α : ℝ) : ℂ) * ((-k : ℤ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * (Complex.I * -(y : ℂ)) * ((-k : ℤ) : ℂ)) =
        Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * y : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp
    rw [hexp]; push_cast; ring
  have hrhs : (∑' m : ℤ, G' x₀ m) =
      -2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I *
        (∑' m : ℤ, ((m : ℂ) + (y : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + (y : ℂ)) ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp [G', G]; rw [hIx]; ring
  rw [hlhs, hrhs] at heq
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hs0 : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  have hne : -2 * (Real.pi : ℂ) * (α : ℂ) * (Real.sqrt α : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi0) hα0) hs0)
      Complex.I_ne_zero
  apply mul_left_cancel₀ hne
  calc -2 * (Real.pi : ℂ) * (α : ℂ) * (Real.sqrt α : ℂ) * Complex.I *
        (∑' m : ℤ, ((m : ℂ) + (y : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + (y : ℂ)) ^ 2))
      = (Real.sqrt α : ℂ) * (-2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I *
          (∑' m : ℤ, ((m : ℂ) + (y : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((m : ℂ) + (y : ℂ)) ^ 2))) := by ring
    _ = -2 * (Real.pi : ℂ) *
          (∑' k : ℤ, (k : ℂ) * Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)) *
            eAdd ((k : ℝ) * y)) := heq.symm
    _ = -2 * (Real.pi : ℂ) * (α : ℂ) * (Real.sqrt α : ℂ) * Complex.I *
          (-Complex.I / ((α : ℂ) * (Real.sqrt α : ℂ)) *
            (∑' k : ℤ, (k : ℂ) * Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)) *
              eAdd ((k : ℝ) * y))) := by
        set T := ∑' k : ℤ, (k : ℂ) * Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)) *
          eAdd ((k : ℝ) * y)
        calc -2 * (Real.pi : ℂ) * T = (-2 * (Real.pi : ℂ) * T) * (-(Complex.I * Complex.I)) := by
              rw [Complex.I_mul_I]; ring
          _ = _ := by field_simp

/-- Residue decomposition `∑'_{n : ℤ} g n = ∑_{r ∈ range M} ∑'_{q : ℤ} g (r + M * q)`. -/
private lemma tsum_int_mod_split {M : ℕ} (hM : 0 < M) {g : ℤ → ℂ} (hg : Summable g) :
    (∑' n : ℤ, g n) = ∑ r ∈ Finset.range M, ∑' q : ℤ, g ((r : ℤ) + (M : ℤ) * q) := by
  have hMZ : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
  let e : Fin M × ℤ ≃ ℤ :=
    { toFun := fun p => (p.1.1 : ℤ) + (M : ℤ) * p.2
      invFun := fun n => (⟨(n % (M : ℤ)).toNat, by
        have h0 := Int.emod_nonneg n hMZ.ne'
        have h1 := Int.emod_lt_of_pos n hMZ
        omega⟩, n / (M : ℤ))
      left_inv := fun ⟨⟨r, hr⟩, q⟩ => by
        have h1 : ((r : ℤ) + (M : ℤ) * q) % (M : ℤ) = (r : ℤ) := by
          rw [Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr)]
        have h2 : ((r : ℤ) + (M : ℤ) * q) / (M : ℤ) = q := by
          rw [Int.add_mul_ediv_left _ _ hMZ.ne',
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr), zero_add]
        refine Prod.ext (Fin.ext ?_) h2; dsimp; rw [h1]; omega
      right_inv := fun n => by
        dsimp
        rw [Int.toNat_of_nonneg (Int.emod_nonneg n hMZ.ne')]
        exact Int.emod_add_mul_ediv n M }
  rw [← Equiv.tsum_eq e, Summable.tsum_prod (f := fun p : Fin M × ℤ =>
    g (e p)) (hg.comp_injective e.injective), tsum_fintype,
    ← Fin.sum_univ_eq_sum_range (fun r => ∑' q : ℤ, g ((r : ℤ) + (M : ℤ) * q)) M]; rfl

/-- 2D theta functional equation `Θ(1 / t) = t² Θ(t)` for any `M`-periodic weight-1
theta series whose 2D Gauss sum is `M * I * χ(k, l)`. -/
private noncomputable def theta2D (χ : ℤ × ℤ → ℂ) (M : ℕ) (t : ℝ) : ℂ :=
  (1 / 4 : ℂ) * ∑' p : ℤ × ℤ,
    χ p * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) / (M : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))

private lemma summable_theta2D_norm {χ : ℤ × ℤ → ℂ} (hχ : ∀ p, ‖χ p‖ ≤ 1)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ =>
      ‖χ p * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) / (M : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))‖) := by
  have hc : 0 < Real.pi * t / (M : ℝ) := by positivity
  have h1d := summable_int_abs_mul_exp_neg_sq (c := Real.pi * t / (M : ℝ)) (d := 0) hc
  have hprod : Summable (fun p : ℤ × ℤ =>
      (((|p.1| : ℝ) + 1) * Real.exp (-(Real.pi * t / (M : ℝ)) * (p.1 : ℝ) ^ 2)) *
      (((|p.2| : ℝ) + 1) * Real.exp (-(Real.pi * t / (M : ℝ)) * (p.2 : ℝ) ^ 2))) := by
    have h1d0 : Summable (fun n : ℤ => ((|n| : ℝ) + 1) *
        Real.exp (-(Real.pi * t / (M : ℝ)) * (n : ℝ) ^ 2)) := by simpa using h1d
    exact Summable.mul_of_nonneg h1d0 h1d0 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨a, b⟩ => ?_) hprod
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) * (t : ℂ) / (M : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)).re =
      -(Real.pi * t / (M : ℝ)) * (a : ℝ) ^ 2 + -(Real.pi * t / (M : ℝ)) * (b : ℝ) ^ 2 := by
    have : -(Real.pi : ℂ) * (t : ℂ) / (M : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) =
        ((-(Real.pi * t / (M : ℝ)) * (a : ℝ) ^ 2 +
          -(Real.pi * t / (M : ℝ)) * (b : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hre, Real.exp_add]
  have hab : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ ((|a| : ℝ) + 1) * ((|b| : ℝ) + 1) := by
    have h1 : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ (|a| : ℝ) + (|b| : ℝ) := by
      calc ‖(a : ℂ) + Complex.I * (b : ℂ)‖
          ≤ ‖(a : ℂ)‖ + ‖Complex.I * (b : ℂ)‖ := norm_add_le _ _
        _ = (|a| : ℝ) + (|b| : ℝ) := by simp
    nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
  calc ‖χ (a, b)‖ * ‖(a : ℂ) + Complex.I * (b : ℂ)‖ *
        (Real.exp (-(Real.pi * t / (M : ℝ)) * (a : ℝ) ^ 2) *
         Real.exp (-(Real.pi * t / (M : ℝ)) * (b : ℝ) ^ 2))
      ≤ 1 * (((|a| : ℝ) + 1) * ((|b| : ℝ) + 1)) *
        (Real.exp (-(Real.pi * t / (M : ℝ)) * (a : ℝ) ^ 2) *
         Real.exp (-(Real.pi * t / (M : ℝ)) * (b : ℝ) ^ 2)) := by
        gcongr; exact hχ (a, b)
    _ = _ := by ring

private lemma theta2D_functional_eq {χ : ℤ × ℤ → ℂ} {M : ℕ} (hM : 0 < M)
    (hχ : ∀ p, ‖χ p‖ ≤ 1)
    (hper : ∀ a b u v : ℤ, χ (a + (M : ℤ) * u, b + (M : ℤ) * v) = χ (a, b))
    (hgauss : ∀ k l : ℤ,
      (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
        χ ((r : ℤ), (s : ℤ)) *
          eAdd ((((r : ℤ) * k + (s : ℤ) * l : ℤ) : ℝ) / (M : ℝ))) =
      (M : ℂ) * Complex.I * χ (k, l))
    {t : ℝ} (ht : 0 < t) :
    theta2D χ M (1 / t) = (t : ℂ) ^ 2 * theta2D χ M t := by
  have h1t : 0 < 1 / t := one_div_pos.mpr ht
  set u : ℝ := 1 / t
  have hsum : Summable (fun p : ℤ × ℤ =>
      χ p * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))) :=
    (summable_theta2D_norm hχ hM h1t).of_norm
  set α : ℝ := (M : ℝ) * u
  have hα : 0 < α := by positivity
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hsαc : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let E : ℤ → ℂ := fun k => Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ))
  have hE_eq : ∀ k l : ℤ, E k * E l =
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) / (M : ℂ) * ((k : ℂ) ^ 2 + (l : ℂ) ^ 2)) := by
    intro k l; dsimp [E, α, u]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  have hS_lin : ∀ k : ℤ, ‖(k : ℂ) * E k‖ ≤
      ((|k| : ℝ) + 1) * Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2 + 0 * (|k| : ℝ)) := by
    intro k; dsimp [E]; rw [norm_mul, Complex.norm_exp, zero_mul, add_zero]
    have hre : (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)).re = -(Real.pi / α) * (k : ℝ) ^ 2 := by
      rw [show -(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ) =
        ((-(Real.pi / α) * (k : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [hre]
    have hk : ‖(k : ℂ)‖ ≤ (|k| : ℝ) + 1 := by
      have : ‖(k : ℂ)‖ = (|k| : ℝ) := by simp
      linarith
    gcongr
  have hS_exp : ∀ k : ℤ, ‖E k‖ ≤
      ((|k| : ℝ) + 1) * Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2 + 0 * (|k| : ℝ)) := by
    intro k; dsimp [E]; rw [Complex.norm_exp, zero_mul, add_zero]
    have hre : (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ)).re = -(Real.pi / α) * (k : ℝ) ^ 2 := by
      rw [show -(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ) =
        ((-(Real.pi / α) * (k : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [hre]; exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left (abs_nonneg _))
  have h1d_sum := summable_int_abs_mul_exp_neg_sq (c := Real.pi / α) (d := 0) (by positivity)
  have hsum_kl : ∀ r s : ℤ, Summable (fun p : ℤ × ℤ =>
      ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
        eAdd ((((r * p.1 + s * p.2 : ℤ) : ℝ) / (M : ℝ)))) := by
    intro r s
    refine Summable.of_norm ?_
    have hprod : Summable (fun p : ℤ × ℤ =>
        2 * (((|p.1| : ℝ) + 1) * Real.exp (-(Real.pi / α) * (p.1 : ℝ) ^ 2 + 0 * (|p.1| : ℝ))) *
            (((|p.2| : ℝ) + 1) * Real.exp (-(Real.pi / α) * (p.2 : ℝ) ^ 2 + 0 * (|p.2| : ℝ)))) := by
      simpa [mul_assoc] using (Summable.mul_of_nonneg h1d_sum h1d_sum
        (fun _ => by positivity) (fun _ => by positivity)).mul_left 2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨k, l⟩ => ?_) hprod
    have he1 : ‖eAdd ((((r * k + s * l : ℤ) : ℝ) / (M : ℝ)))‖ = 1 := by
      unfold eAdd
      rw [show 2 * (Real.pi : ℂ) * Complex.I * _ =
        (((2 * Real.pi * (((r * k + s * l : ℤ) : ℝ) / (M : ℝ))) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, he1, mul_one, norm_mul, norm_mul]
    have hkl : ‖(k : ℂ) + Complex.I * (l : ℂ)‖ ≤ ((|k| : ℝ) + 1) * ((|l| : ℝ) + 1) := by
      have : ‖(k : ℂ) + Complex.I * (l : ℂ)‖ ≤ (|k| : ℝ) + (|l| : ℝ) := by
        calc _ ≤ ‖(k : ℂ)‖ + ‖Complex.I * (l : ℂ)‖ := norm_add_le _ _
          _ = _ := by simp
      nlinarith [abs_nonneg (k : ℝ), abs_nonneg (l : ℝ)]
    have hkE := hS_exp k; have hlE := hS_exp l
    rw [zero_mul, add_zero] at hkE hlE ⊢
    dsimp [E]
    have hEk : ‖Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ))‖ =
        Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2) := by
      rw [Complex.norm_exp, show -(Real.pi : ℂ) * (k : ℂ) ^ 2 / (α : ℂ) =
        ((-(Real.pi / α) * (k : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have hEl : ‖Complex.exp (-(Real.pi : ℂ) * (l : ℂ) ^ 2 / (α : ℂ))‖ =
        Real.exp (-(Real.pi / α) * (l : ℝ) ^ 2) := by
      rw [Complex.norm_exp, show -(Real.pi : ℂ) * (l : ℂ) ^ 2 / (α : ℂ) =
        ((-(Real.pi / α) * (l : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [hEk, hEl]
    have hpos : 0 ≤ Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2) *
        Real.exp (-(Real.pi / α) * (l : ℝ) ^ 2) := by positivity
    calc ‖(k : ℂ) + Complex.I * (l : ℂ)‖ *
          (Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2) * Real.exp (-(Real.pi / α) * (l : ℝ) ^ 2))
        ≤ 2 * (((|k| : ℝ) + 1) * ((|l| : ℝ) + 1)) *
          (Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2) * Real.exp (-(Real.pi / α) * (l : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ hpos
          nlinarith [abs_nonneg (k : ℝ), abs_nonneg (l : ℝ)]
      _ = _ := by ring
  -- Evaluate the inner `(q₁, q₂)` sum for fixed `(r, s)`!
  have hinner : ∀ r s : ℤ,
      (∑' q₁ : ℤ, ∑' q₂ : ℤ,
        (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) + Complex.I * ((s : ℂ) + (M : ℂ) * (q₂ : ℂ))) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) *
            (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) ^ 2 + ((s : ℂ) + (M : ℂ) * (q₂ : ℂ)) ^ 2))) =
      (-Complex.I * (M : ℂ) / (α : ℂ) ^ 2) *
        (∑' p : ℤ × ℤ, ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
          eAdd ((((r * p.1 + s * p.2 : ℤ) : ℝ) / (M : ℝ)))) := by
    intro r s
    set yr : ℝ := (r : ℝ) / (M : ℝ)
    set ys : ℝ := (s : ℝ) / (M : ℝ)
    let gexp : ℝ → ℤ → ℂ := fun y q =>
      Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((q : ℂ) + (y : ℂ)) ^ 2)
    let glin : ℝ → ℤ → ℂ := fun y q => ((q : ℂ) + (y : ℂ)) * gexp y q
    have hsg_exp : ∀ y : ℝ, Summable (gexp y) := fun y => by
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun q => ?_) ((summable_int_abs_mul_exp_neg_sq (c := Real.pi * α)
          (d := 2 * Real.pi * α * |y|) (by positivity)).mul_left 1)
      dsimp [gexp]; rw [Complex.norm_exp, one_mul]
      have hre : (-(Real.pi : ℂ) * (α : ℂ) * ((q : ℂ) + (y : ℂ)) ^ 2).re =
          -(Real.pi * α) * ((q : ℝ) + y) ^ 2 := by
        rw [show -(Real.pi : ℂ) * (α : ℂ) * ((q : ℂ) + (y : ℂ)) ^ 2 =
          ((-(Real.pi * α) * ((q : ℝ) + y) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      rw [hre]
      have hexp : -(Real.pi * α) * ((q : ℝ) + y) ^ 2 ≤
          -(Real.pi * α) * (q : ℝ) ^ 2 + 2 * Real.pi * α * |y| * (|q| : ℝ) := by
        have hqy : -(|y| * |(q : ℝ)|) ≤ (q : ℝ) * y := by
          have := neg_abs_le ((q : ℝ) * y); rwa [abs_mul, mul_comm] at this
        nlinarith [sq_nonneg y, mul_pos Real.pi_pos hα]
      exact le_trans (Real.exp_le_exp.mpr hexp)
        (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left (abs_nonneg _)))
    have hsg_lin : ∀ y : ℝ, Summable (glin y) := fun y => by
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun q => ?_) ((summable_int_abs_mul_exp_neg_sq (c := Real.pi * α)
          (d := 2 * Real.pi * α * |y|) (by positivity)).mul_left (|y| + 1))
      dsimp [glin, gexp]; rw [norm_mul, Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * (α : ℂ) * ((q : ℂ) + (y : ℂ)) ^ 2).re =
          -(Real.pi * α) * ((q : ℝ) + y) ^ 2 := by
        rw [show -(Real.pi : ℂ) * (α : ℂ) * ((q : ℂ) + (y : ℂ)) ^ 2 =
          ((-(Real.pi * α) * ((q : ℝ) + y) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      rw [hre]
      have hexp : Real.exp (-(Real.pi * α) * ((q : ℝ) + y) ^ 2) ≤
          Real.exp (-(Real.pi * α) * (q : ℝ) ^ 2 + 2 * Real.pi * α * |y| * (|q| : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hqy : -(|y| * |(q : ℝ)|) ≤ (q : ℝ) * y := by
          have := neg_abs_le ((q : ℝ) * y); rwa [abs_mul, mul_comm] at this
        nlinarith [sq_nonneg y, mul_pos Real.pi_pos hα]
      have hqn : ‖(q : ℂ) + (y : ℂ)‖ ≤ (|y| + 1) * ((|q| : ℝ) + 1) := by
        have : ‖(q : ℂ) + (y : ℂ)‖ ≤ (|q| : ℝ) + |y| := by
          calc _ ≤ ‖(q : ℂ)‖ + ‖(y : ℂ)‖ := norm_add_le _ _
            _ = _ := by simp
        nlinarith [abs_nonneg y, abs_nonneg (q : ℝ)]
      calc ‖(q : ℂ) + (y : ℂ)‖ * Real.exp (-(Real.pi * α) * ((q : ℝ) + y) ^ 2)
          ≤ ((|y| + 1) * ((|q| : ℝ) + 1)) *
              Real.exp (-(Real.pi * α) * (q : ℝ) ^ 2 + 2 * Real.pi * α * |y| * (|q| : ℝ)) := by
            gcongr
        _ = _ := by ring
    have hsplit : ∀ q₁ q₂ : ℤ,
        (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) + Complex.I * ((s : ℂ) + (M : ℂ) * (q₂ : ℂ))) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) *
            (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) ^ 2 + ((s : ℂ) + (M : ℂ) * (q₂ : ℂ)) ^ 2)) =
        (M : ℂ) * (glin yr q₁ * gexp ys q₂ + Complex.I * (gexp yr q₁ * glin ys q₂)) := by
      intro q₁ q₂; dsimp [glin, gexp, yr, ys, α]
      have hexp_eq : -(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) *
          (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) ^ 2 + ((s : ℂ) + (M : ℂ) * (q₂ : ℂ)) ^ 2) =
          -(Real.pi : ℂ) * (((M : ℝ) * u : ℝ) : ℂ) * ((q₁ : ℂ) + (((r : ℝ) /
            (M : ℝ) : ℝ) : ℂ)) ^ 2 +
          -(Real.pi : ℂ) * (((M : ℝ) * u : ℝ) : ℂ) * ((q₂ : ℂ) + (((s : ℝ) /
            (M : ℝ) : ℝ) : ℂ)) ^ 2 := by
        push_cast; field_simp; ring
      rw [hexp_eq, Complex.exp_add]; push_cast; field_simp; ring
    simp_rw [hsplit, tsum_mul_left]
    have hq2 : ∀ q₁ : ℤ,
        (∑' q₂ : ℤ, (glin yr q₁ * gexp ys q₂ + Complex.I * (gexp yr q₁ * glin ys q₂))) =
        glin yr q₁ * (∑' q₂ : ℤ, gexp ys q₂) +
          Complex.I * gexp yr q₁ * (∑' q₂ : ℤ, glin ys q₂) := fun q₁ => by
      rw [Summable.tsum_add ((hsg_exp ys).mul_left _) (((hsg_lin ys).mul_left _).mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left]; ring
    simp_rw [hq2]
    rw [Summable.tsum_add ((hsg_lin yr).mul_right _)
      (((hsg_exp yr).mul_left _).mul_right _),
      tsum_mul_right, tsum_mul_right, tsum_mul_left]
    simp only [glin, gexp]
    rw [poisson_1d_shifted_linear hα yr, poisson_1d_shifted_exp hα ys,
      poisson_1d_shifted_exp hα yr, poisson_1d_shifted_linear hα ys]
    have hsq_α : (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) = (α : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hα.le
    have hsk_exp : ∀ y : ℝ, Summable (fun k : ℤ => E k * eAdd ((k : ℝ) * y)) := fun y =>
      Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        have he1 : ‖eAdd ((k : ℝ) * y)‖ = 1 := by
          unfold eAdd
          rw [show 2 * (Real.pi : ℂ) * Complex.I * _ =
            (((2 * Real.pi * ((k : ℝ) * y)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, he1, mul_one]; exact hS_exp k) h1d_sum
    have hsk_lin : ∀ y : ℝ, Summable (fun k : ℤ => (k : ℂ) * E k * eAdd ((k : ℝ) * y)) := fun y =>
      Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        have he1 : ‖eAdd ((k : ℝ) * y)‖ = 1 := by
          unfold eAdd
          rw [show 2 * (Real.pi : ℂ) * Complex.I * _ =
            (((2 * Real.pi * ((k : ℝ) * y)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, he1, mul_one]; exact hS_lin k) h1d_sum
    have hcomb : (∑' p : ℤ × ℤ, ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
        eAdd ((((r * p.1 + s * p.2 : ℤ) : ℝ) / (M : ℝ)))) =
        (∑' k : ℤ, (k : ℂ) * E k * eAdd ((k : ℝ) * yr)) *
          (∑' l : ℤ, E l * eAdd ((l : ℝ) * ys)) +
        Complex.I * ((∑' k : ℤ, E k * eAdd ((k : ℝ) * yr)) *
          (∑' l : ℤ, (l : ℂ) * E l * eAdd ((l : ℝ) * ys))) := by
      rw [(hsum_kl r s).tsum_prod]
      have he_add : ∀ k l : ℤ, eAdd ((((r * k + s * l : ℤ) : ℝ) / (M : ℝ))) =
          eAdd ((k : ℝ) * yr) * eAdd ((l : ℝ) * ys) := by
        intro k l; unfold eAdd; rw [← Complex.exp_add]; congr 1
        dsimp [yr, ys]; push_cast; ring
      have hrow : ∀ k : ℤ, (∑' l : ℤ, ((k : ℂ) + Complex.I * (l : ℂ)) * (E k * E l) *
          eAdd ((((r * k + s * l : ℤ) : ℝ) / (M : ℝ)))) =
          ((k : ℂ) * E k * eAdd ((k : ℝ) * yr)) * (∑' l : ℤ, E l * eAdd ((l : ℝ) * ys)) +
          Complex.I * (E k * eAdd ((k : ℝ) * yr)) *
            (∑' l : ℤ, (l : ℂ) * E l * eAdd ((l : ℝ) * ys)) := fun k => by
        have ht : ∀ l : ℤ, ((k : ℂ) + Complex.I * (l : ℂ)) * (E k * E l) *
            eAdd ((((r * k + s * l : ℤ) : ℝ) / (M : ℝ))) =
            ((k : ℂ) * E k * eAdd ((k : ℝ) * yr)) * (E l * eAdd ((l : ℝ) * ys)) +
            (Complex.I * (E k * eAdd ((k : ℝ) * yr))) * ((l : ℂ) * E l * eAdd ((l : ℝ) * ys)) := by
          intro l; rw [he_add]; ring
        simp_rw [ht]
        rw [Summable.tsum_add ((hsk_exp ys).mul_left _) ((hsk_lin ys).mul_left _),
          tsum_mul_left, tsum_mul_left]
      simp_rw [hrow]
      rw [Summable.tsum_add ((hsk_lin yr).mul_right _)
        (((hsk_exp yr).mul_left _).mul_right _),
        tsum_mul_right, tsum_mul_right, tsum_mul_left, mul_assoc]
    rw [hcomb]
    set S1 := ∑' k : ℤ, (k : ℂ) * E k * eAdd ((k : ℝ) * yr)
    set S2 := ∑' l : ℤ, E l * eAdd ((l : ℝ) * ys)
    set S3 := ∑' k : ℤ, E k * eAdd ((k : ℝ) * yr)
    set S4 := ∑' l : ℤ, (l : ℂ) * E l * eAdd ((l : ℝ) * ys)
    field_simp
    rw [show (Real.sqrt α : ℂ) ^ 2 = (α : ℂ) by rw [sq, hsq_α]]
    ring
  -- Combine over `r, s ∈ range M` and apply `hgauss`!
  unfold theta2D
  rw [hsum.tsum_prod,
    tsum_int_mod_split hM hsum.prod]
  have hstep1 : ∀ r ∈ Finset.range M,
      (∑' q₁ : ℤ, ∑' b : ℤ,
        χ ((r : ℤ) + (M : ℤ) * q₁, b) *
          ((((r : ℤ) + (M : ℤ) * q₁ : ℤ) : ℂ) + Complex.I * (b : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) *
            ((((r : ℤ) + (M : ℤ) * q₁ : ℤ) : ℂ) ^ 2 + (b : ℂ) ^ 2))) =
      ∑ s ∈ Finset.range M, χ ((r : ℤ), (s : ℤ)) *
        ((-Complex.I * (M : ℂ) / (α : ℂ) ^ 2) *
          (∑' p : ℤ × ℤ, ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
            eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) / (M : ℝ))))) := by
    intro r _
    have hq1 : ∀ q₁ : ℤ,
        (∑' b : ℤ, χ ((r : ℤ) + (M : ℤ) * q₁, b) *
          ((((r : ℤ) + (M : ℤ) * q₁ : ℤ) : ℂ) + Complex.I * (b : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) *
            ((((r : ℤ) + (M : ℤ) * q₁ : ℤ) : ℂ) ^ 2 + (b : ℂ) ^ 2))) =
        ∑ s ∈ Finset.range M, χ ((r : ℤ), (s : ℤ)) *
          (∑' q₂ : ℤ,
            (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) + Complex.I * ((s : ℂ) + (M : ℂ) * (q₂ : ℂ))) *
              Complex.exp (-(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) *
                (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) ^ 2 + ((s : ℂ) + (M : ℂ) * (q₂ : ℂ)) ^ 2))) := by
      intro q₁
      rw [tsum_int_mod_split hM (hsum.prod_factor ((r : ℤ) + (M : ℤ) * q₁))]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hps : ∀ q₂ : ℤ, χ ((r : ℤ) + (M : ℤ) * q₁, (s : ℤ) + (M : ℤ) * q₂) = χ ((r : ℤ),
        (s : ℤ)) := fun q₂ => hper (r : ℤ) (s : ℤ) q₁ q₂
      simp_rw [hps, mul_assoc]
      rw [tsum_mul_left]; congr 1; refine tsum_congr fun q₂ => ?_; push_cast; rfl
    simp_rw [hq1]
    have hsum_s : ∀ s ∈ Finset.range M, Summable (fun q₁ : ℤ =>
        χ ((r : ℤ), (s : ℤ)) * ∑' q₂ : ℤ,
          (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) + Complex.I * ((s : ℂ) + (M : ℂ) * (q₂ : ℂ))) *
            Complex.exp (-(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) *
              (((r : ℂ) + (M : ℂ) * (q₁ : ℂ)) ^ 2 + ((s : ℂ) + (M : ℂ) * (q₂ : ℂ)) ^ 2))) := by
      intro s _
      have hinj : Function.Injective (fun q : ℤ × ℤ =>
          ((r : ℤ) + (M : ℤ) * q.1, (s : ℤ) + (M : ℤ) * q.2)) := by
        intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
        have hMZ : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        exact Prod.ext (mul_left_cancel₀ hMZ (by linarith)) (mul_left_cancel₀ hMZ (by linarith))
      have hsc : Summable (fun q : ℤ × ℤ =>
          χ ((r : ℤ) + (M : ℤ) * q.1, (s : ℤ) + (M : ℤ) * q.2) *
            ((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℂ) + Complex.I * (((s : ℤ) + (M : ℤ) *
              q.2 : ℤ) : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * (u : ℂ) / (M : ℂ) *
              ((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℂ) ^ 2 + (((s : ℤ) + (M : ℤ) *
                q.2 : ℤ) : ℂ) ^ 2))) :=
        hsum.comp_injective hinj
      refine hsc.prod.congr fun q₁ => ?_
      have hps : ∀ q₂ : ℤ, χ ((r : ℤ) + (M : ℤ) * q₁, (s : ℤ) + (M : ℤ) * q₂) = χ ((r : ℤ),
        (s : ℤ)) :=
        fun q₂ => hper (r : ℤ) (s : ℤ) q₁ q₂
      simp_rw [hps, mul_assoc]; rw [tsum_mul_left]; congr 1
      refine tsum_congr fun q₂ => ?_; push_cast; rfl
    rw [Summable.tsum_finsetSum hsum_s]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tsum_mul_left]; exact congrArg _ (hinner (r : ℤ) (s : ℤ))
  rw [Finset.sum_congr rfl hstep1]
  have hpull : (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
      χ ((r : ℤ), (s : ℤ)) * ((-Complex.I * (M : ℂ) / (α : ℂ) ^ 2) *
        (∑' p : ℤ × ℤ, ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
          eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) / (M : ℝ)))))) =
      (-Complex.I * (M : ℂ) / (α : ℂ) ^ 2) *
        (∑' p : ℤ × ℤ, ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
          χ ((r : ℤ), (s : ℤ)) * (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
            eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) / (M : ℝ))))) := by
    calc _ = (-Complex.I * (M : ℂ) / (α : ℂ) ^ 2) *
          (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
            ∑' p : ℤ × ℤ, χ ((r : ℤ), (s : ℤ)) *
              (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
                eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) / (M : ℝ))))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
          rw [tsum_mul_left]; ring
      _ = _ := by
          congr 1
          have hsr : ∀ r ∈ Finset.range M,
              (∑ s ∈ Finset.range M, ∑' p : ℤ × ℤ, χ ((r : ℤ), (s : ℤ)) *
                (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
                  eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) / (M : ℝ))))) =
              ∑' p : ℤ × ℤ, ∑ s ∈ Finset.range M, χ ((r : ℤ), (s : ℤ)) *
                (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
                  eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) / (M : ℝ)))) :=
            fun r _ => (Summable.tsum_finsetSum (f := fun (s : ℕ) (p : ℤ × ℤ) => χ ((r : ℤ),
              (s : ℤ)) * (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
              eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) / (M : ℝ))))) fun s _ =>
              (hsum_kl (r : ℤ) (s : ℤ)).mul_left _).symm
          rw [Finset.sum_congr rfl hsr, ← Summable.tsum_finsetSum (f := fun (r : ℕ) (p : ℤ × ℤ) =>
            ∑ s ∈ Finset.range M, χ ((r : ℤ), (s : ℤ)) * (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
            (E p.1 * E p.2) * eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) /
            (M : ℝ))))) (fun r _ => summable_sum fun s _ => (hsum_kl (r : ℤ) (s : ℤ)).mul_left _)]
  rw [hpull]
  have hcollapse : ∀ p : ℤ × ℤ,
      (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
        χ ((r : ℤ), (s : ℤ)) * (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (E p.1 * E p.2) *
          eAdd (((((r : ℤ) * p.1 + (s : ℤ) * p.2 : ℤ) : ℝ) / (M : ℝ))))) =
      (M : ℂ) * Complex.I * (χ p * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) / (M : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))) := by
    intro ⟨k, l⟩
    rw [← hE_eq k l]
    have : ∀ r s : ℤ, χ (r, s) * (((k : ℂ) + Complex.I * (l : ℂ)) * (E k * E l) *
        eAdd ((((r * k + s * l : ℤ) : ℝ) / (M : ℝ)))) =
        (χ (r, s) * eAdd ((((r * k + s * l : ℤ) : ℝ) / (M : ℝ)))) *
          (((k : ℂ) + Complex.I * (l : ℂ)) * (E k * E l)) := fun _ _ => by ring
    simp_rw [this, ← Finset.sum_mul, hgauss k l]; ring
  simp_rw [hcollapse, tsum_mul_left]
  have hmagic : (-Complex.I * (M : ℂ) / (α : ℂ) ^ 2) * ((M : ℂ) * Complex.I) = (t : ℂ) ^ 2 := by
    dsimp [α, u]; push_cast; field_simp; simp [Complex.I_sq]
  set S := ∑' p : ℤ × ℤ, χ p * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * Complex.exp (-(Real.pi : ℂ) *
    (t : ℂ) / (M : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))
  calc (1 / 4 : ℂ) * ((-Complex.I * (M : ℂ) / (α : ℂ) ^ 2) * ((M : ℂ) * Complex.I * S))
      = (1 / 4 : ℂ) * (((-Complex.I * (M : ℂ) / (α : ℂ) ^ 2) * ((M : ℂ) * Complex.I)) * S) := by
        ring
    _ = (t : ℂ) ^ 2 * ((1 / 4 : ℂ) * S) := by rw [hmagic]; ring

private lemma integral_exp_neg_mul_Ioi_one {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ in Set.Ioi 1, Real.exp (-c * t)) = Real.exp (-c) / c := by
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun x : ℝ => -(Real.exp (-c * x) / c)) (Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 := (h1.exp.div_const c).neg
    have hc0 : c ≠ 0 := hc.ne'
    exact h2.congr_deriv (by field_simp)
  have htend : Tendsto (fun x : ℝ => -(Real.exp (-c * x) / c)) atTop (nhds 0) := by
    rw [show (0 : ℝ) = -(0 / c) by simp]
    refine Filter.Tendsto.neg (Filter.Tendsto.div_const ?_ c)
    exact Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 1) htend
  simpa using h

/-- Scaled Gamma integral: for `c > 0` and `0 < s.re`,
`∫ t in Ioi 0, exp(-c * t) * (t : ℂ) ^ (s - 1) = (c : ℂ) ^ (-s) * Gamma s`. -/
private lemma integral_exp_neg_mul_cpow {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    (∫ t : ℝ in Set.Ioi 0, (Real.exp (-c * t) : ℂ) * (t : ℂ) ^ (s - 1)) =
      (c : ℂ) ^ (-s) * Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => (Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1)) 0 hc
  simp only [mul_zero] at hsub
  have hpull : (∫ t : ℝ in Set.Ioi 0,
      (Real.exp (-(c * t)) : ℂ) * (((c * t : ℝ) : ℂ)) ^ (s - 1)) =
      (c : ℂ) ^ (s - 1) *
        (∫ t : ℝ in Set.Ioi 0, (Real.exp (-c * t) : ℂ) * (t : ℂ) ^ (s - 1)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have hpow : (((c * t : ℝ) : ℂ)) ^ (s - 1) = (c : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le ht0.le]
    rw [hpow, show -(c * t) = -c * t by ring]; ring
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hgam : (∫ u : ℝ in Set.Ioi 0, (Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1)) =
      (c : ℂ) * ((c : ℂ) ^ (s - 1) *
        ∫ t : ℝ in Set.Ioi 0, (Real.exp (-c * t) : ℂ) * (t : ℂ) ^ (s - 1)) := by
    rw [hpull, Complex.real_smul, Complex.ofReal_inv] at hsub
    calc (∫ u : ℝ in Set.Ioi 0, (Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1))
        = (c : ℂ) * ((c : ℂ)⁻¹ * ∫ u : ℝ in Set.Ioi 0, (Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1)) :=
          by
            rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      _ = _ := by rw [← hsub]
  rw [hgam]
  have h1 : (c : ℂ) ^ (-s) * ((c : ℂ) * (c : ℂ) ^ (s - 1)) = 1 := by
    have h2 : (c : ℂ) * (c : ℂ) ^ (s - 1) = (c : ℂ) ^ s := by
      have := (Complex.cpow_add (x := (c : ℂ)) 1 (s - 1) hc0).symm
      rwa [Complex.cpow_one, add_sub_cancel] at this
    rw [h2, ← Complex.cpow_add _ _ hc0, neg_add_cancel, Complex.cpow_zero]
  calc (∫ t : ℝ in Set.Ioi 0, (Real.exp (-c * t) : ℂ) * (t : ℂ) ^ (s - 1)) = ((c : ℂ) ^ (-s) *
      ((c : ℂ) * (c : ℂ) ^ (s - 1))) * _ := by rw [h1, one_mul]
    _ = _ := by ring

/-- Generic Mellin transform package: from a real-valued series
`Θ(t) = ∑' n : ℕ, a n * exp(-π n t / M)` (`a 0 = 0`) satisfying `Θ(1 / t) = t² Θ(t)`
and `∑' n, |a n| * n^{-σ} < ∞` for `σ > 3 / 2`, builds the entire completed L-function
`Λ(s) = ∫_{1}^{∞} Θ(t) (t^{s-1} + t^{1-s}) dt` with `Λ(2 - s) = Λ(s)`,
`Λ(s) = ((2 M)²)^{s/2} (2π)^{-s} Γ(s) ∑' n, a n * n^{-s}` on `Re(s) > 3 / 2`, and
`Λ(1) = (2 M / π) ∑' k, (a (k+1) / (k+1)) exp(-π (k+1) / M)`. -/
private noncomputable def mellinTheta (thetaR : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ioi (1 : ℝ),
    (thetaR t : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))

private lemma mellinTheta_func_eq (thetaR : ℝ → ℝ) (s : ℂ) :
    mellinTheta thetaR (2 - s) = (1 : ℂ) * mellinTheta thetaR s := by
  unfold mellinTheta
  rw [one_mul, show (2 : ℂ) - s - 1 = 1 - s by ring, show (1 : ℂ) - (2 - s) = s - 1 by ring]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [add_comm]

private lemma rpow_le_exp_mul {B c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → t ^ B ≤ C * Real.exp (c * t) := by
  let k : ℕ := Nat.ceil (max B 0)
  refine ⟨(Nat.factorial k : ℝ) / c ^ k + 1, by positivity, fun t ht => ?_⟩
  have hB : t ^ B ≤ t ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le ht
    (le_trans (le_max_left B 0) (Nat.le_ceil _))
  rw [Real.rpow_natCast] at hB
  have hct : 0 ≤ c * t := by positivity
  have hterm : (c * t) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * t) :=
    Real.pow_div_factorial_le_exp (c * t) hct k
  have hck : 0 < c ^ k := pow_pos hc k
  have hfac : 0 < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have htk : t ^ k ≤ ((Nat.factorial k : ℝ) / c ^ k) * Real.exp (c * t) := by
    rw [mul_pow] at hterm
    have h1 : c ^ k * t ^ k ≤ Real.exp (c * t) * (Nat.factorial k : ℝ) :=
      (div_le_iff₀ hfac).mp hterm
    rw [div_mul_eq_mul_div, le_div_iff₀ hck]; linarith
  have hexp_pos : 0 < Real.exp (c * t) := Real.exp_pos _
  linarith

private lemma mellinTheta_differentiable {thetaR : ℝ → ℝ} {C₀ α : ℝ}
    (hC₀ : 0 < C₀) (hα : 0 < α)
    (hmeas : ContinuousOn thetaR (Set.Ioi 0))
    (hdecay : ∀ t : ℝ, 1 ≤ t → |thetaR t| ≤ C₀ * Real.exp (-α * t)) :
    Differentiable ℂ (mellinTheta thetaR) := by
  intro s₀
  obtain ⟨C₁, hC₁, hpow_le⟩ := rpow_le_exp_mul (B := |s₀.re| + 3) (c := α / 2) (half_pos hα)
  let F : ℂ → ℝ → ℂ := fun s t =>
    (thetaR t : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    (thetaR t : ℂ) * ((Real.log t : ℂ) * ((t : ℂ) ^ (s - 1) - (t : ℂ) ^ (1 - s)))
  let bound : ℝ → ℝ := fun t => 2 * C₀ * C₁ * Real.exp (-(α / 2) * t)
  have hmeasF : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi 1)) := by
    intro s
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Complex.continuous_ofReal.comp_continuousOn
      (hmeas.mono fun t (ht : t ∈ Set.Ioi (1 : ℝ)) =>
        Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)))).mul ?_
    refine ContinuousOn.add ?_ ?_ <;>
      (intro t ht
       have ht1 : (1 : ℝ) < t := ht
       refine (ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt) continuousAt_const
         (Or.inl ?_)).continuousWithinAt
       rw [Complex.ofReal_re]; linarith [ht1])
  have hmeasF' : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Complex.continuous_ofReal.comp_continuousOn
      (hmeas.mono fun t (ht : t ∈ Set.Ioi (1 : ℝ)) =>
        Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)))).mul ?_
    refine (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Ioi (1 : ℝ)) =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp ht))))).mul
        ?_
    refine ContinuousOn.sub ?_ ?_ <;>
      (intro t ht
       have ht1 : (1 : ℝ) < t := ht
       refine (ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt) continuousAt_const
         (Or.inl ?_)).continuousWithinAt
       rw [Complex.ofReal_re]; linarith [ht1])
  have hcpow_le : ∀ s ∈ Metric.ball s₀ 1, ∀ t : ℝ, 1 < t →
      ‖(t : ℂ) ^ (s - 1)‖ ≤ t ^ (|s₀.re| + 2) ∧ ‖(t : ℂ) ^ (1 - s)‖ ≤ t ^ (|s₀.re| + 2) := by
    intro s hs t ht
    have htp : 0 < t := by linarith
    have hsre : |s.re - s₀.re| ≤ 1 := by
      have : dist s s₀ < 1 := Metric.mem_ball.mp hs
      rw [dist_eq_norm] at this
      exact le_trans (by simpa using Complex.abs_re_le_norm (s - s₀)) this.le
    have h1 : (s - 1).re ≤ |s₀.re| + 2 := by
      simp only [Complex.sub_re, Complex.one_re]
      rcases abs_cases s₀.re with ⟨_, _⟩ <;> rcases abs_cases (s.re - s₀.re) with ⟨_, _⟩ <;>
        linarith
    have h2 : (1 - s).re ≤ |s₀.re| + 2 := by
      simp only [Complex.sub_re, Complex.one_re]
      rcases abs_cases s₀.re with ⟨_, _⟩ <;> rcases abs_cases (s.re - s₀.re) with ⟨_, _⟩ <;>
        linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htp, Complex.norm_cpow_eq_rpow_re_of_pos htp]
    exact ⟨Real.rpow_le_rpow_of_exponent_le ht.le h1, Real.rpow_le_rpow_of_exponent_le ht.le h2⟩
  have hint_bnd : Integrable bound (volume.restrict (Set.Ioi 1)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hα)) 1).const_mul (2 * C₀ * C₁)
  have hintF0 : Integrable (F s₀) (volume.restrict (Set.Ioi 1)) := by
    refine hint_bnd.mono' (hmeasF s₀) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t (ht : 1 < t) => ?_
    dsimp [F, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ⟨ha, hb⟩ := hcpow_le s₀ (Metric.mem_ball_self zero_lt_one) t ht
    have hsum : ‖(t : ℂ) ^ (s₀ - 1) + (t : ℂ) ^ (1 - s₀)‖ ≤ 2 * t ^ (|s₀.re| + 3) := by
      have hle : t ^ (|s₀.re| + 2) ≤ t ^ (|s₀.re| + 3) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      linarith [norm_add_le ((t : ℂ) ^ (s₀ - 1)) ((t : ℂ) ^ (1 - s₀))]
    calc |thetaR t| * ‖(t : ℂ) ^ (s₀ - 1) + (t : ℂ) ^ (1 - s₀)‖
        ≤ (C₀ * Real.exp (-α * t)) * (2 * (C₁ * Real.exp (α / 2 * t))) := by
          exact mul_le_mul (hdecay t ht.le)
            (le_trans hsum (mul_le_mul_of_nonneg_left (hpow_le t ht.le) zero_le_two))
            (norm_nonneg _) (by positivity)
      _ = 2 * C₀ * C₁ * (Real.exp (-α * t) * Real.exp (α / 2 * t)) := by ring
      _ = 2 * C₀ * C₁ * Real.exp (-(α / 2) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have hF'_le : ∀ᵐ t ∂volume.restrict (Set.Ioi 1), ∀ s ∈ Metric.ball s₀ 1, ‖F' s t‖ ≤ bound t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t (ht : 1 < t) s hs => ?_
    dsimp [F', bound]
    have hlog_pos : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlog_le : Real.log t ≤ t :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hlog_pos]
    have ⟨ha, hb⟩ := hcpow_le s hs t ht
    have hsub : Real.log t * ‖(t : ℂ) ^ (s - 1) - (t : ℂ) ^ (1 - s)‖ ≤
        2 * t ^ (|s₀.re| + 3) := by
      have h1 : ‖(t : ℂ) ^ (s - 1) - (t : ℂ) ^ (1 - s)‖ ≤ 2 * t ^ (|s₀.re| + 2) := by
        linarith [norm_sub_le ((t : ℂ) ^ (s - 1)) ((t : ℂ) ^ (1 - s))]
      have h2 : t * t ^ (|s₀.re| + 2) = t ^ (|s₀.re| + 3) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add (by linarith : 0 < t)]
        congr 1; ring
      calc Real.log t * ‖(t : ℂ) ^ (s - 1) - (t : ℂ) ^ (1 - s)‖
          ≤ t * (2 * t ^ (|s₀.re| + 2)) := mul_le_mul hlog_le h1 (norm_nonneg _) (by linarith)
        _ = 2 * (t * t ^ (|s₀.re| + 2)) := by ring
        _ = 2 * t ^ (|s₀.re| + 3) := by rw [h2]
    calc |thetaR t| * (Real.log t * ‖(t : ℂ) ^ (s - 1) - (t : ℂ) ^ (1 - s)‖)
        ≤ (C₀ * Real.exp (-α * t)) * (2 * (C₁ * Real.exp (α / 2 * t))) := by
          exact mul_le_mul (hdecay t ht.le)
            (le_trans hsub (mul_le_mul_of_nonneg_left (hpow_le t ht.le) zero_le_two))
            (by positivity) (by positivity)
      _ = 2 * C₀ * C₁ * Real.exp (-(α / 2) * t) := by
          rw [show C₀ * Real.exp (-α * t) * (2 * (C₁ * Real.exp (α / 2 * t))) =
            2 * C₀ * C₁ * (Real.exp (-α * t) * Real.exp (α / 2 * t)) by ring,
            ← Real.exp_add]; congr 2; ring
  have hF_deriv : ∀ᵐ t ∂volume.restrict (Set.Ioi 1),
      ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun z => F z t) (F' s t) s := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t (ht : 1 < t) s _ => ?_
    have htp : 0 < t := by linarith
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
    have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log htp.le).symm
    have hd1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (z - 1))
        ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ)) s := by
      have := ((hasDerivAt_id s).sub_const (1 : ℂ)).const_cpow (Or.inl ht0)
      simpa [hlog] using this
    have hd2 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (1 - z))
        (-((t : ℂ) ^ (1 - s) * (Real.log t : ℂ))) s := by
      have := ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).const_cpow (Or.inl ht0)
      simpa [hlog] using this
    have hd := (hd1.add hd2).const_mul (thetaR t : ℂ)
    exact hd.congr_deriv (by dsimp [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeasF) hintF0 hmeasF' hF'_le hint_bnd hF_deriv).2.differentiableAt

/-- Change of variables `t ↦ 1 / t` mapping `Ioi 1` to `Ioo 0 1` under `Θ(1/u) = u² Θ(u)`. -/
private lemma mellinTheta_eq_Ioi_zero {thetaR : ℝ → ℝ}
    (hfe : ∀ u : ℝ, 0 < u → thetaR (1 / u) = u ^ 2 * thetaR u)
    {s : ℂ}
    (hint0 : IntegrableOn (fun t : ℝ => (thetaR t : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioi 0))
    (hint1 : IntegrableOn (fun t : ℝ => (thetaR t : ℂ) * (t : ℂ) ^ (1 - s)) (Set.Ioi 1)) :
    mellinTheta thetaR s =
      ∫ t : ℝ in Set.Ioi 0, (thetaR t : ℂ) * (t : ℂ) ^ (s - 1) := by
  unfold mellinTheta
  have hint_gt1 : IntegrableOn (fun t : ℝ => (thetaR t : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioi 1) :=
    hint0.mono_set fun t (ht : t ∈ Set.Ioi (1 : ℝ)) =>
      Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp ht))
  simp_rw [mul_add]
  rw [MeasureTheory.integral_add hint_gt1 hint1]
  have himg : (fun u : ℝ => u⁻¹) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 1 := by
    ext t; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    refine ⟨fun ⟨u, ⟨hu0, hu1⟩, hut⟩ => by rw [← hut]; exact one_lt_inv₀ hu0 |>.mpr hu1,
      fun ht => ⟨t⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩⟩
  have hinj : Set.InjOn (fun u : ℝ => u⁻¹) (Set.Ioo (0 : ℝ) 1) := fun _ _ _ _ h => inv_injective h
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) (Set.Ioo 0 1) u := fun u hu =>
    (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    hinj (fun t : ℝ => (thetaR t : ℂ) * (t : ℂ) ^ (1 - s))
  rw [himg] at hsub
  have hIoo : (∫ t : ℝ in Set.Ioi 1, (thetaR t : ℂ) * (t : ℂ) ^ (1 - s)) =
      ∫ u : ℝ in Set.Ioo 0 1, (thetaR u : ℂ) * (u : ℂ) ^ (s - 1) := by
    rw [hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, _⟩ => ?_
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    rw [abs_neg, abs_of_pos (inv_pos.mpr hu2), Complex.real_smul,
      show u⁻¹ = 1 / u from (one_div u).symm, hfe u hu0, one_div u]
    have hpow : ((u⁻¹ : ℝ) : ℂ) ^ (1 - s) = (u : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
        if_neg (by rw [Complex.arg_ofReal_of_nonneg hu0.le]; exact Real.pi_ne_zero.symm),
        ← Complex.cpow_neg, show -(1 - s) = s - 1 by ring]
    rw [hpow]; push_cast; field_simp
  rw [hIoo]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint0.mono_set (by rw [hsplit]; exact Set.subset_union_left))
    (hint0.mono_set (by rw [hsplit]; exact Set.subset_union_right)),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, add_comm]

/-! ### Exact rational bracket on `exp(-x)` (`x ≥ 0`) -/

private lemma exp_neg_one_bounds :
    (36787 : ℝ) / 100000 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ (36788 : ℝ) / 100000 := by
  have h := Real.exp_bound (x := (-1 : ℝ)) (by norm_num) (n := 10) (by norm_num)
  rw [abs_le] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h
  norm_num at h
  exact ⟨by linarith, by linarith⟩

private lemma exp_neg_unit_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 - r ^ 5 / 120 ≤ Real.exp (-r) ∧
      Real.exp (-r) ≤ 1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 := by
  -- Alternating Taylor remainder proved directly via derivative on `[0, 1]`!
  have hstep : ∀ (P Q : ℝ → ℝ),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt P (-Q x) x) →
      P 0 = 0 → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, P x ≤ 0 := by
    intro P Q hd h0 hQ x hx
    by_cases hx0 : x = 0
    · rw [hx0, h0]
    · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope P (fun t => -Q t) hxp
        (fun t ht => (hd t ⟨ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => hd t ⟨ht.1.le, le_trans ht.2.le hx.2⟩)
      rw [h0, sub_zero, sub_zero, eq_div_iff hxp.ne'] at hmv
      have hQc : 0 ≤ Q c := hQ c ⟨hc.1.le, le_trans hc.2.le hx.2⟩
      nlinarith
  have hd0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.exp (-x) - (1 - x) := fun x hx => by
    linarith [Real.add_one_le_exp (-x)]
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - x + x ^ 2 / 2) - Real.exp (-x) := by
    intro x hx
    have := hstep (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2))
      (fun t => Real.exp (-t) - (1 - t))
      (fun t _ => by
        have h := (((hasDerivAt_id t).neg).exp).sub
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            (((hasDerivAt_pow 2 t).div_const 2)))
        exact h.congr_deriv (by norm_num; ring))
      (by norm_num) hd0 x hx
    linarith
  have hd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) := by
    intro x hx
    have := hstep (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6) - Real.exp (-t))
      (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
      (fun t _ => by
        have he := ((hasDerivAt_id t).neg).exp
        have hp := ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6))
        exact (hp.sub he).congr_deriv (by norm_num; ring))
      (by norm_num) hd1 x hx
    linarith
  have hd3 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x) := by
    intro x hx
    have := hstep (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24))
      (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t _ => by
        have he := ((hasDerivAt_id t).neg).exp
        have hp := (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24))
        exact (he.sub hp).congr_deriv (by norm_num; ring))
      (by norm_num) hd2 x hx
    linarith
  have hd4 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) := by
    intro x hx
    have := hstep
      (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) - Real.exp (-t))
      (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (fun t _ => by
        have he := ((hasDerivAt_id t).neg).exp
        have hp := ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120))
        exact (hp.sub he).congr_deriv (by norm_num; ring))
      (by norm_num) hd3 x hx
    linarith
  exact ⟨by linarith [hd4 r ⟨hr0, hr1⟩], by linarith [hd3 r ⟨hr0, hr1⟩]⟩

private def expNegLoQ (k : ℕ) (r : ℚ) : ℚ :=
  (36787 / 100000) ^ k * (1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 - r ^ 5 / 120)

private def expNegHiQ (k : ℕ) (r : ℚ) : ℚ :=
  (36788 / 100000) ^ k * (1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24)

private lemma expNegLoQ_le {x : ℝ} (k : ℕ) (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : x ≤ (k : ℝ) + (r : ℝ)) : (expNegLoQ k r : ℝ) ≤ Real.exp (-x) := by
  have hmono : Real.exp (-((k : ℝ) + (r : ℝ))) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (by linarith)
  refine le_trans ?_ hmono
  rw [show -((k : ℝ) + (r : ℝ)) = (k : ℝ) * (-1) + -(r : ℝ) by ring,
    Real.exp_add, Real.exp_nat_mul]
  have he := exp_neg_one_bounds.1
  have hr := (exp_neg_unit_bounds (r := (r : ℝ)) (by exact_mod_cast hr0) (by exact_mod_cast hr1)).1
  have hpoly_nn : 0 ≤ 1 - (r : ℝ) + (r : ℝ) ^ 2 / 2 - (r : ℝ) ^ 3 / 6 +
      (r : ℝ) ^ 4 / 24 - (r : ℝ) ^ 5 / 120 := by
    have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    have hr1' : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
    have h02 : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg _
    have h04 : 0 ≤ (r : ℝ) ^ 4 := pow_nonneg hr0' 4
    have h1 : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 2 := by
      have := mul_nonneg h02 (sub_nonneg.mpr hr1')
      linarith [show (r : ℝ) ^ 2 * (1 - (r : ℝ)) = (r : ℝ) ^ 2 - (r : ℝ) ^ 3 by ring]
    have h2 : (r : ℝ) ^ 5 ≤ (r : ℝ) ^ 4 := by
      have := mul_nonneg h04 (sub_nonneg.mpr hr1')
      linarith [show (r : ℝ) ^ 4 * (1 - (r : ℝ)) = (r : ℝ) ^ 4 - (r : ℝ) ^ 5 by ring]
    linarith
  unfold expNegLoQ; push_cast
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) he k) hr hpoly_nn (pow_nonneg (Real.exp_pos
    _).le k)

private lemma le_expNegHiQ {x : ℝ} (k : ℕ) (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : (k : ℝ) + (r : ℝ) ≤ x) : Real.exp (-x) ≤ (expNegHiQ k r : ℝ) := by
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg hx)) ?_
  rw [show -((k : ℝ) + (r : ℝ)) = (k : ℝ) * (-1) + -(r : ℝ) by ring,
    Real.exp_add, Real.exp_nat_mul]
  have he := exp_neg_one_bounds.2
  have hr := (exp_neg_unit_bounds (r := (r : ℝ)) (by exact_mod_cast hr0) (by exact_mod_cast hr1)).2
  unfold expNegHiQ; push_cast
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he k) hr (Real.exp_pos _).le (pow_nonneg
    (by norm_num) k)

/-- Gaussian lattice sum upper bound via Poisson summation: for any `M ≥ 8`,
`(∑' n : ℤ, exp(-π n² / (5 M)))² ≤ (101 / 100) * (5 M)`. -/
private lemma tsum_exp_neg_pi_div_five_mul_sq {M : ℕ} (hM : 8 ≤ M) :
    (∑' n : ℤ, Real.exp (-(Real.pi * (n : ℝ) ^ 2 / (5 * (M : ℝ))))) ^ 2 ≤
      (101 / 100 : ℝ) * (5 * (M : ℝ)) := by
  set L : ℝ := 5 * (M : ℝ)
  have hM8 : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hL : 40 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := by linarith
  have hq := Complex.tsum_exp_neg_quadratic (a := ((1 / L : ℝ) : ℂ)) (by
    rw [Complex.ofReal_re]; exact one_div_pos.mpr hLp) 0
  simp only [mul_zero, zero_mul, add_zero] at hq
  have hsq : (1 : ℂ) / ((1 / L : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt L : ℂ) := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, one_div L, Real.sqrt_inv, one_div]
    push_cast
    have hs : (Real.sqrt L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hLp).ne'
    field_simp
  have hlhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * ((1 / L : ℝ) : ℂ) * (n : ℂ) ^ 2)) =
      (((∑' n : ℤ, Real.exp (-(Real.pi * (n : ℝ) ^ 2 / L))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hrhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / ((1 / L : ℝ) : ℂ) * (n : ℂ) ^ 2)) =
      (((∑' n : ℤ, Real.exp (-(Real.pi * L * (n : ℝ) ^ 2))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp
  rw [hsq, hlhs, hrhs, ← Complex.ofReal_mul] at hq
  have hR : (∑' n : ℤ, Real.exp (-(Real.pi * (n : ℝ) ^ 2 / L))) =
      Real.sqrt L * (∑' n : ℤ, Real.exp (-(Real.pi * L * (n : ℝ) ^ 2))) :=
    Complex.ofReal_injective hq
  have htail : (∑' n : ℤ, Real.exp (-(Real.pi * L * (n : ℝ) ^ 2))) ≤ 1004 / 1000 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hPL : 120 ≤ Real.pi * L := by nlinarith
    have hle_geom : ∀ k : ℕ, Real.exp (-(Real.pi * L * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        (Real.exp (-10)) ^ (k + 1) := by
      intro k
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      nlinarith
    have hre1 : Real.exp (-10) < 1 / 1000 := by
      have h10 : Real.exp (-10) = (Real.exp (-1)) ^ 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      have h10b : (Real.exp (-1)) ^ 10 ≤ (1 / 2 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (le_trans exp_neg_one_bounds.2 (by norm_num)) 10
      have h10c : (1 / 2 : ℝ) ^ 10 < 1 / 1000 := by norm_num
      linarith
    have hsnat : Summable (fun k : ℕ => Real.exp (-(Real.pi * L * ((k + 1 : ℕ) : ℝ) ^ 2))) :=
      Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle_geom
        (by simpa [pow_succ] using (summable_geometric_of_lt_one (Real.exp_pos _).le (lt_trans hre1
          (by norm_num))).mul_right (Real.exp (-10)))
    have hs0 : Summable (fun k : ℕ => Real.exp (-(Real.pi * L * (k : ℝ) ^ 2))) := by
      rw [← summable_nat_add_iff 1]; exact hsnat
    have hZsplit : (∑' n : ℤ, Real.exp (-(Real.pi * L * (n : ℝ) ^ 2))) =
        1 + (∑' k : ℕ, Real.exp (-(Real.pi * L * ((k + 1 : ℕ) : ℝ) ^ 2))) +
          (∑' k : ℕ, Real.exp (-(Real.pi * L * ((k + 1 : ℕ) : ℝ) ^ 2))) := by
      let g : ℤ → ℝ := fun n => Real.exp (-(Real.pi * L * (n : ℝ) ^ 2))
      have hg0 : Summable (fun k : ℕ => g (k : ℤ)) := hs0.congr fun k => by
        dsimp [g]; rw [Int.cast_natCast]
      have hg1 : Summable (fun k : ℕ => g (-((k : ℤ) + 1))) := hsnat.congr fun k => by
        dsimp [g]; congr 1; push_cast; ring
      have h1 := tsum_of_nat_of_neg_add_one hg0 hg1
      have h2 : (∑' k : ℕ, g (k : ℤ)) =
          1 + ∑' k : ℕ, Real.exp (-(Real.pi * L * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [hg0.tsum_eq_zero_add]
        have hz : g (0 : ℤ) = 1 := by simp [g]
        rw [Nat.cast_zero, hz]
        exact congrArg (1 + ·) (tsum_congr fun k => by
          dsimp only [g]; congr 1)
      have h3 : (∑' k : ℕ, g (-((k : ℤ) + 1))) = ∑' k : ℕ, Real.exp (-(Real.pi * L * ((k +
        1 : ℕ) : ℝ) ^ 2)) :=
        tsum_congr fun k => by dsimp [g]; congr 1; push_cast; ring
      change (∑' n : ℤ, g n) = _; rw [h1, h2, h3, add_assoc]
    rw [hZsplit]
    have hnat_le : (∑' k : ℕ, Real.exp (-(Real.pi * L * ((k + 1 : ℕ) : ℝ) ^ 2))) ≤ 2 / 1000 := by
      have hg : Summable (fun k : ℕ => (1 / 1000 : ℝ) ^ (k + 1)) := by
        simpa [pow_succ] using (summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 1000 : ℝ) < 1)).mul_right (1 / 1000 : ℝ)
      refine le_trans (hsnat.tsum_le_tsum (fun k => le_trans (hle_geom k)
        (pow_le_pow_left₀ (Real.exp_pos _).le hre1.le (k + 1))) hg) ?_
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 1000 : ℝ) < 1)]
      norm_num
    linarith
  have hnn : 0 ≤ ∑' n : ℤ, Real.exp (-(Real.pi * (n : ℝ) ^ 2 / L)) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have hnn' : 0 ≤ ∑' n : ℤ, Real.exp (-(Real.pi * L * (n : ℝ) ^ 2)) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  rw [hR, mul_pow, Real.sq_sqrt hLp.le]
  have hsq1 : (∑' n : ℤ, Real.exp (-(Real.pi * L * (n : ℝ) ^ 2))) ^ 2 ≤ 101 / 100 :=
    le_trans (pow_le_pow_left₀ hnn' htail 2) (by norm_num)
  nlinarith

private def leg5Z (n : ℤ) : ℤ :=
  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

private def leg13Z (n : ℤ) : ℤ :=
  if n % 13 = 0 then 0
  else if n % 13 = 1 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 12 then 1
  else -1

private def gPrimZ (m : ℕ) (c d : ℤ) : ℤ :=
  (if 5 ∣ m then leg5Z (c ^ 2 + d ^ 2) else 1) *
    (if 13 ∣ m then leg13Z (c ^ 2 + d ^ 2) else 1) *
    (if d % 8 = 0 then c else if d % 8 = 2 then d else if d % 8 = 4 then -c else -d)

private noncomputable def halfTerm (m R : ℕ) (c d : ℤ) : ℝ :=
  if (c + d) % 4 = 1 ∧ c ^ 2 + d ^ 2 ≤ (R : ℤ) ^ 2 then
    (((if d = 0 then 1 else 2) * gPrimZ m c d : ℤ) : ℝ) / ((c ^ 2 + d ^ 2 : ℤ) : ℝ) *
      Real.exp (-(Real.pi * ((c ^ 2 + d ^ 2 : ℤ) : ℝ) / ((8 * m : ℕ) : ℝ)))
  else 0

private lemma pi_bracket : (31415 : ℝ) / 10000 < Real.pi ∧ Real.pi < (31416 : ℝ) / 10000 :=
  ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

private noncomputable def rowSum (m R : ℕ) (d : ℤ) : ℝ :=
  ∑ i ∈ Finset.range (R + 1), halfTerm m R (2 * (i : ℤ) - (R : ℤ)) d

private noncomputable def headSum (m R : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (R / 2 + 1), rowSum m R (2 * (j : ℤ))

private lemma halfTerm_zero {m R : ℕ} {c d : ℤ}
    (h : ¬ ((c + d) % 4 = 1 ∧ c ^ 2 + d ^ 2 ≤ (R : ℤ) ^ 2) ∨ gPrimZ m c d = 0) :
    halfTerm m R c d = 0 := by
  unfold halfTerm
  rcases h with h1 | h2
  · rw [if_neg h1]
  · rw [h2]; split_ifs <;> simp

private lemma ht_pos {m R : ℕ} {c d : ℤ} {w n : ℤ} {k : ℕ} {r : ℚ} {qi : ℤ}
    (hexp : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hm : 0 < m) (hc : (c + d) % 4 = 1 ∧ c ^ 2 + d ^ 2 ≤ (R : ℤ) ^ 2)
    (hn : c ^ 2 + d ^ 2 = n) (hnp : 0 < n)
    (hw : (if d = 0 then 1 else 2) * gPrimZ m c d = w) (hwp : 0 < w)
    (hr : 0 ≤ r ∧ r ≤ 1)
    (hx : (31416 : ℚ) * (n : ℚ) / (10000 * (8 * (m : ℚ))) ≤ (k : ℚ) + r)
    (hq : (qi : ℚ) / 100000 ≤ (w : ℚ) / (n : ℚ) * expNegLoQ k r) :
    (qi : ℝ) / 100000 ≤ halfTerm m R c d := by
  unfold halfTerm; rw [if_pos hc, hn, hw]
  have hpi : Real.pi * (n : ℝ) / ((8 * m : ℕ) : ℝ) ≤ (k : ℝ) + (r : ℝ) := by
    have h1 : Real.pi * (n : ℝ) / ((8 * m : ℕ) : ℝ) ≤
        ((31416 : ℝ) / 10000) * (n : ℝ) / ((8 * m : ℕ) : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnp
      have : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by positivity
      gcongr; exact pi_bracket.2.le
    have h2 : ((31416 : ℝ) / 10000) * (n : ℝ) / ((8 * m : ℕ) : ℝ) ≤ (k : ℝ) + (r : ℝ) := by
      have hx' : (((31416 : ℚ) * (n : ℚ) / (10000 * (8 * (m : ℚ))) : ℚ) : ℝ) ≤
          (((k : ℚ) + r : ℚ) : ℝ) := by exact_mod_cast hx
      have heq : ((31416 : ℝ) / 10000) * (n : ℝ) / ((8 * m : ℕ) : ℝ) = (((31416 : ℚ) * (n : ℚ) /
        (10000 * (8 * (m : ℚ))) : ℚ) : ℝ) := by push_cast; ring
      have hkr : (((k : ℚ) + r : ℚ) : ℝ) = (k : ℝ) + (r : ℝ) := by push_cast; rfl
      linarith
    exact le_trans h1 h2
  have he := hexp k r hr.1 hr.2 hpi
  have hwn : (0 : ℝ) ≤ (w : ℝ) / (n : ℝ) :=
    div_nonneg (by exact_mod_cast hwp.le) (by exact_mod_cast hnp.le)
  have hq' : (qi : ℝ) / 100000 ≤ (w : ℝ) / (n : ℝ) * (expNegLoQ k r : ℝ) := by exact_mod_cast hq
  exact le_trans hq' (mul_le_mul_of_nonneg_left he hwn)

private lemma ht_neg {m R : ℕ} {c d : ℤ} {w n : ℤ} {k : ℕ} {r : ℚ} {qi : ℤ}
    (hexp : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ))
    (hm : 0 < m) (hc : (c + d) % 4 = 1 ∧ c ^ 2 + d ^ 2 ≤ (R : ℤ) ^ 2)
    (hn : c ^ 2 + d ^ 2 = n) (hnp : 0 < n)
    (hw : (if d = 0 then 1 else 2) * gPrimZ m c d = w) (hwn : w < 0)
    (hr : 0 ≤ r ∧ r ≤ 1)
    (hx : (k : ℚ) + r ≤ (31415 : ℚ) * (n : ℚ) / (10000 * (8 * (m : ℚ))))
    (hq : (qi : ℚ) / 100000 ≤ (w : ℚ) / (n : ℚ) * expNegHiQ k r) :
    (qi : ℝ) / 100000 ≤ halfTerm m R c d := by
  unfold halfTerm; rw [if_pos hc, hn, hw]
  have hpi : (k : ℝ) + (r : ℝ) ≤ Real.pi * (n : ℝ) / ((8 * m : ℕ) : ℝ) := by
    have h1 : ((31415 : ℝ) / 10000) * (n : ℝ) / ((8 * m : ℕ) : ℝ) ≤
        Real.pi * (n : ℝ) / ((8 * m : ℕ) : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnp
      have : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by positivity
      gcongr; exact pi_bracket.1.le
    have h2 : (k : ℝ) + (r : ℝ) ≤ ((31415 : ℝ) / 10000) * (n : ℝ) / ((8 * m : ℕ) : ℝ) := by
      have hx' : (((k : ℚ) + r : ℚ) : ℝ) ≤
          (((31415 : ℚ) * (n : ℚ) / (10000 * (8 * (m : ℚ))) : ℚ) : ℝ) := by exact_mod_cast hx
      have heq : ((31415 : ℝ) / 10000) * (n : ℝ) / ((8 * m : ℕ) : ℝ) = (((31415 : ℚ) * (n : ℚ) /
        (10000 * (8 * (m : ℚ))) : ℚ) : ℝ) := by push_cast; ring
      have hkr : (((k : ℚ) + r : ℚ) : ℝ) = (k : ℝ) + (r : ℝ) := by push_cast; rfl
      linarith
    exact le_trans h2 h1
  have he := hexp k r hr.1 hr.2 hpi
  have hwdiv : (w : ℝ) / (n : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwn.le) (by exact_mod_cast hnp.le)
  have hq' : (qi : ℝ) / 100000 ≤ (w : ℝ) / (n : ℝ) * (expNegHiQ k r : ℝ) := by exact_mod_cast hq
  exact le_trans hq' (mul_le_mul_of_nonpos_left he hwdiv)

private def expPowLoZ : ℕ → ℤ
  | 0 => 100000 | 1 => 36787 | 2 => 13532 | 3 => 4978
  | 4 => 1831 | 5 => 673 | 6 => 247 | _ => 0

private def expPowHiZ : ℕ → ℤ
  | 0 => 100000 | 1 => 36788 | 2 => 13534 | 3 => 4979
  | 4 => 1832 | 5 => 674 | _ => 248

private def polyLoZ (a : ℤ) : ℤ :=
  37500000000 - 750000000 * a + 7500000 * a ^ 2 - 50000 * a ^ 3 + 250 * a ^ 4 - a ^ 5

private def polyHiZ (a : ℤ) : ℤ :=
  150000000 - 3000000 * a + 30000 * a ^ 2 - 200 * a ^ 3 + a ^ 4

private lemma expPowLoZ_le (k : ℕ) :
    (expPowLoZ k : ℚ) / 100000 ≤ (36787 / 100000 : ℚ) ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => norm_num [expPowLoZ]
  | k + 7 => simp only [expPowLoZ, Int.cast_zero, zero_div]; positivity

private lemma le_expPowHiZ {k : ℕ} (hk : k ≤ 6) :
    (36788 / 100000 : ℚ) ^ k ≤ (expPowHiZ k : ℚ) / 100000 := by
  interval_cases k <;> norm_num [expPowHiZ]

private lemma fast_lo_le_expNegLoQ {w n qi a : ℤ} {k : ℕ}
    (hwp : 0 < w) (hnp : 0 < n) (ha0 : 0 ≤ a) (ha1 : a ≤ 50)
    (hq : qi * n * 37500000000 ≤ w * expPowLoZ k * polyLoZ a) :
    (qi : ℚ) / 100000 ≤ (w : ℚ) / (n : ℚ) * expNegLoQ k ((a : ℚ) / 50) := by
  have hpoly : (polyLoZ a : ℚ) / 37500000000 =
      1 - ((a : ℚ) / 50) + ((a : ℚ) / 50) ^ 2 / 2 - ((a : ℚ) / 50) ^ 3 / 6 +
        ((a : ℚ) / 50) ^ 4 / 24 - ((a : ℚ) / 50) ^ 5 / 120 := by
    unfold polyLoZ; push_cast; ring
  have hpnn : (0 : ℚ) ≤ (polyLoZ a : ℚ) / 37500000000 := by
    rw [hpoly]
    set r : ℚ := (a : ℚ) / 50
    have hr0 : 0 ≤ r := div_nonneg (by exact_mod_cast ha0) (by norm_num)
    have hr1 : r ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast ha1)
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr1),
      mul_nonneg (pow_nonneg hr0 4) (sub_nonneg.mpr hr1)]
  have hq' : ((qi * n * 37500000000 : ℤ) : ℚ) ≤ ((w * expPowLoZ k * polyLoZ a : ℤ) : ℚ) := by
    exact_mod_cast hq
  push_cast at hq'
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnp
  have hwq : (0 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwp.le
  have h1 : (qi : ℚ) / 100000 ≤
      (w : ℚ) / (n : ℚ) * (((expPowLoZ k : ℚ) / 100000) * ((polyLoZ a : ℚ) / 37500000000)) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 100000)]
    have hden : (0 : ℚ) < (n : ℚ) * 37500000000 := by positivity
    rw [show (w : ℚ) / (n : ℚ) * ((expPowLoZ k : ℚ) / 100000 * ((polyLoZ a : ℚ) / 37500000000)) *
      100000 = ((w : ℚ) * (expPowLoZ k : ℚ) * (polyLoZ a : ℚ)) / ((n : ℚ) * 37500000000) by
        field_simp, le_div_iff₀ hden]
    linarith
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (div_nonneg hwq hnq.le))
  unfold expNegLoQ; rw [← hpoly]
  exact mul_le_mul_of_nonneg_right (expPowLoZ_le k) hpnn

private lemma fast_hi_le_expNegHiQ {w n qi a : ℤ} {k : ℕ}
    (hwn : w < 0) (hnp : 0 < n) (hk : k ≤ 6)
    (hq : qi * n * 150000000 ≤ w * expPowHiZ k * polyHiZ a) :
    (qi : ℚ) / 100000 ≤ (w : ℚ) / (n : ℚ) * expNegHiQ k ((a : ℚ) / 50) := by
  have hpoly : (polyHiZ a : ℚ) / 150000000 =
      1 - ((a : ℚ) / 50) + ((a : ℚ) / 50) ^ 2 / 2 - ((a : ℚ) / 50) ^ 3 / 6 +
        ((a : ℚ) / 50) ^ 4 / 24 := by
    unfold polyHiZ; push_cast; ring
  have hpnn : (0 : ℚ) ≤ (polyHiZ a : ℚ) / 150000000 := by
    rw [hpoly]; set r : ℚ := (a : ℚ) / 50
    nlinarith [sq_nonneg (1 - r / 2), sq_nonneg (r - r ^ 2 / 2)]
  have hq' : ((qi * n * 150000000 : ℤ) : ℚ) ≤ ((w * expPowHiZ k * polyHiZ a : ℤ) : ℚ) := by
    exact_mod_cast hq
  push_cast at hq'
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnp
  have hwq : (w : ℚ) ≤ 0 := by exact_mod_cast hwn.le
  have h1 : (qi : ℚ) / 100000 ≤
      (w : ℚ) / (n : ℚ) * (((expPowHiZ k : ℚ) / 100000) * ((polyHiZ a : ℚ) / 150000000)) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 100000)]
    have hden : (0 : ℚ) < (n : ℚ) * 150000000 := by positivity
    rw [show (w : ℚ) / (n : ℚ) * ((expPowHiZ k : ℚ) / 100000 * ((polyHiZ a : ℚ) / 150000000)) *
      100000 = ((w : ℚ) * (expPowHiZ k : ℚ) * (polyHiZ a : ℚ)) / ((n : ℚ) * 150000000) by
        field_simp, le_div_iff₀ hden]
    linarith
  refine le_trans h1 (mul_le_mul_of_nonpos_left ?_ (div_nonpos_of_nonpos_of_nonneg hwq hnq.le))
  unfold expNegHiQ; rw [← hpoly]
  exact mul_le_mul_of_nonneg_right (le_expPowHiZ hk) hpnn

private lemma ht_posI {m R : ℕ} {c d w n qi a : ℤ} {k : ℕ}
    (hexp : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hw : (if d = 0 then 1 else 2) * gPrimZ m c d = w)
    (hall : 0 < m ∧ (c + d) % 4 = 1 ∧ c ^ 2 + d ^ 2 = n ∧ n ≤ (R : ℤ) ^ 2 ∧
      0 < n ∧ 0 < w ∧ 0 ≤ a ∧ a ≤ 50 ∧
      31416 * n ≤ (50 * (k : ℤ) + a) * (1600 * (m : ℤ)) ∧
      qi * n * 37500000000 ≤ w * expPowLoZ k * polyLoZ a) :
    (qi : ℝ) / 100000 ≤ halfTerm m R c d := by
  rcases hall with ⟨hm, hmod, hn, hle, hnp, hwp, ha0, ha1, hx, hq⟩
  refine ht_pos hexp hm ⟨hmod, by linarith⟩ hn hnp hw hwp
    ⟨div_nonneg (by exact_mod_cast ha0) (by norm_num),
     (div_le_one (by norm_num)).mpr (by exact_mod_cast ha1)⟩ ?_
    (fast_lo_le_expNegLoQ hwp hnp ha0 ha1 hq)
  have hm0 : (0 : ℚ) < 10000 * (8 * (m : ℚ)) := by positivity
  rw [div_le_iff₀ hm0]
  have hx' : ((31416 * n : ℤ) : ℚ) ≤ (((50 * (k : ℤ) + a) * (1600 * (m : ℤ)) : ℤ) : ℚ) := by
    exact_mod_cast hx
  push_cast at hx'; linarith

private lemma ht_negI {m R : ℕ} {c d w n qi a : ℤ} {k : ℕ}
    (hexp : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ))
    (hw : (if d = 0 then 1 else 2) * gPrimZ m c d = w)
    (hall : 0 < m ∧ (c + d) % 4 = 1 ∧ c ^ 2 + d ^ 2 = n ∧ n ≤ (R : ℤ) ^ 2 ∧
      0 < n ∧ w < 0 ∧ k ≤ 6 ∧ 0 ≤ a ∧ a ≤ 50 ∧
      (50 * (k : ℤ) + a) * (1600 * (m : ℤ)) ≤ 31415 * n ∧
      qi * n * 150000000 ≤ w * expPowHiZ k * polyHiZ a) :
    (qi : ℝ) / 100000 ≤ halfTerm m R c d := by
  rcases hall with ⟨hm, hmod, hn, hle, hnp, hwn, hk, ha0, ha1, hx, hq⟩
  refine ht_neg hexp hm ⟨hmod, by linarith⟩ hn hnp hw hwn
    ⟨div_nonneg (by exact_mod_cast ha0) (by norm_num),
     (div_le_one (by norm_num)).mpr (by exact_mod_cast ha1)⟩ ?_
    (fast_hi_le_expNegHiQ hwn hnp hk hq)
  have hm0 : (0 : ℚ) < 10000 * (8 * (m : ℚ)) := by positivity
  rw [le_div_iff₀ hm0]
  have hx' : ((((50 * (k : ℤ) + a) * (1600 * (m : ℤ)) : ℤ) : ℚ)) ≤ ((31415 * n : ℤ) : ℚ) := by
    exact_mod_cast hx
  push_cast at hx'; linarith

private lemma gPrimZ_zero_of_dvd {m : ℕ} {c d : ℤ}
    (h : (5 ∣ m ∧ (c ^ 2 + d ^ 2) % 5 = 0) ∨ (13 ∣ m ∧ (c ^ 2 + d ^ 2) % 13 = 0)) :
    gPrimZ m c d = 0 := by
  unfold gPrimZ leg5Z leg13Z
  rcases h with ⟨h5, hm5⟩ | ⟨h13, hm13⟩
  · simp [h5, hm5]
  · simp [h13, hm13]

private lemma row_ge_1_0
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((66043 : ℤ) : ℝ) / 100000) ≤ rowSum 1 3 0 := by
  let S : Finset ℕ := {0, 2}
  have hsub : S ⊆ Finset.range 4 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 4, i ∉ S →
      halfTerm 1 3 (2 * (i : ℤ) - 3) 0 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 0 ∨ 3 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 3 ≤ -5 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (5 : ℤ) ≤ 2 * (i : ℤ) - 3 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-988 : ℤ) : ℝ) / 100000) ≤ halfTerm 1 3 (-3) 0 :=
    ht_negI @hhi (w := -3) (n := 9) (k := 3) (a := 26) (qi := -988)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((67031 : ℤ) : ℝ) / 100000) ≤ halfTerm 1 3 (1) 0 :=
    ht_posI @hlo (w := 1) (n := 1) (k := 0) (a := 20) (qi := 67031)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_zero]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1]

private lemma row_ge_1_1
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((11013 : ℤ) : ℝ) / 100000) ≤ rowSum 1 3 2 := by
  have _ := @hhi
  let S : Finset ℕ := {1}
  have hsub : S ⊆ Finset.range 4 := by
    intro i hi; simp only [S, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 4, i ∉ S →
      halfTerm 1 3 (2 * (i : ℤ) - 3) 2 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 2 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 3 ≤ -3 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (3 : ℤ) ≤ 2 * (i : ℤ) - 3 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · exfalso; simp only [S, Finset.mem_singleton] at hni; omega
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((11013 : ℤ) : ℝ) / 100000) ≤ halfTerm 1 3 (-1) 2 :=
    ht_posI @hlo (w := 4) (n := 5) (k := 1) (a := 49) (qi := 11013)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_singleton, Nat.cast_one]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0]

private lemma headSum_gt_1
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    ((202 : ℝ) / 1000) < headSum 1 3 := by
  have r0 := row_ge_1_0 hlo hhi
  have r1 := row_ge_1_1 hlo hhi
  unfold headSum
  simp only [Nat.reduceDiv, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num at *
  linarith [r0, r1]

private lemma row_ge_5_0
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((75406 : ℤ) : ℝ) / 100000) ≤ rowSum 5 7 0 := by
  let S : Finset ℕ := {0, 2, 4}
  have hsub : S ⊆ Finset.range 8 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 8, i ∉ S →
      halfTerm 5 7 (2 * (i : ℤ) - 7) 0 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 0 ∨ 7 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 7 ≤ -9 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (9 : ℤ) ≤ 2 * (i : ℤ) - 7 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 6 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-310 : ℤ) : ℝ) / 100000) ≤ halfTerm 5 7 (-7) 0 :=
    ht_negI @hhi (w := -7) (n := 49) (k := 3) (a := 42) (qi := -310)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-16595 : ℤ) : ℝ) / 100000) ≤ halfTerm 5 7 (-3) 0 :=
    ht_negI @hhi (w := -3) (n := 9) (k := 0) (a := 35) (qi := -16595)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((92311 : ℤ) : ℝ) / 100000) ≤ halfTerm 5 7 (1) 0 :=
    ht_posI @hlo (w := 1) (n := 1) (k := 0) (a := 4) (qi := 92311)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_zero]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2]

private lemma row_ge_5_1
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-9686 : ℤ) : ℝ) / 100000) ≤ rowSum 5 7 2 := by
  let S : Finset ℕ := {1, 5}
  have hsub : S ⊆ Finset.range 8 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 8, i ∉ S →
      halfTerm 5 7 (2 * (i : ℤ) - 7) 2 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 6 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 7 ≤ -7 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (7 : ℤ) ≤ 2 * (i : ℤ) - 7 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 3 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((1410 : ℤ) : ℝ) / 100000) ≤ halfTerm 5 7 (-5) 2 :=
    ht_posI @hlo (w := 4) (n := 29) (k := 2) (a := 14) (qi := 1410)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t1 : (((-11096 : ℤ) : ℝ) / 100000) ≤ halfTerm 5 7 (3) 2 :=
    ht_negI @hhi (w := -4) (n := 13) (k := 1) (a := 1) (qi := -11096)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1]

private lemma row_ge_5_2
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((2105 : ℤ) : ℝ) / 100000) ≤ rowSum 5 7 4 := by
  let S : Finset ℕ := {4, 6}
  have hsub : S ⊆ Finset.range 8 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 8, i ∉ S →
      halfTerm 5 7 (2 * (i : ℤ) - 7) 4 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 6 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 7 ≤ -7 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (7 : ℤ) ≤ 2 * (i : ℤ) - 7 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 2 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((3080 : ℤ) : ℝ) / 100000) ≤ halfTerm 5 7 (1) 4 :=
    ht_posI @hlo (w := 2) (n := 17) (k := 1) (a := 17) (qi := 3080)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t1 : (((-975 : ℤ) : ℝ) / 100000) ≤ halfTerm 5 7 (5) 4 :=
    ht_negI @hhi (w := -10) (n := 41) (k := 3) (a := 11) (qi := -975)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1]

private lemma row_ge_5_3
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((1745 : ℤ) : ℝ) / 100000) ≤ rowSum 5 7 6 := by
  have _ := @hhi
  let S : Finset ℕ := {3}
  have hsub : S ⊆ Finset.range 8 := by
    intro i hi; simp only [S, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 8, i ∉ S →
      halfTerm 5 7 (2 * (i : ℤ) - 7) 6 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 2 ∨ 5 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 7 ≤ -5 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (5 : ℤ) ≤ 2 * (i : ℤ) - 7 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 5 := by
          simp only [S, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((1745 : ℤ) : ℝ) / 100000) ≤ halfTerm 5 7 (-1) 6 :=
    ht_posI @hlo (w := 12) (n := 37) (k := 2) (a := 46) (qi := 1745)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0]

private lemma headSum_gt_5
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    ((335 : ℝ) / 1000) < headSum 5 7 := by
  have r0 := row_ge_5_0 hlo hhi
  have r1 := row_ge_5_1 hlo hhi
  have r2 := row_ge_5_2 hlo hhi
  have r3 := row_ge_5_3 hlo hhi
  unfold headSum
  simp only [Nat.reduceDiv, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num at *
  linarith [r0, r1, r2, r3]

private lemma row_ge_13_0
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((77178 : ℤ) : ℝ) / 100000) ≤ rowSum 13 13 0 := by
  let S : Finset ℕ := {1, 3, 5, 7, 9, 11}
  have hsub : S ⊆ Finset.range 14 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 14, i ∉ S →
      halfTerm 13 13 (2 * (i : ℤ) - 13) 0 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 0 ∨ 13 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 13 ≤ -15 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (15 : ℤ) ≤ 2 * (i : ℤ) - 13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 13 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-240 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-11) 0 :=
    ht_negI @hhi (w := -11) (n := 121) (k := 3) (a := 32) (qi := -240)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-3254 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-7) 0 :=
    ht_negI @hhi (w := -7) (n := 49) (k := 1) (a := 24) (qi := -3254)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((-25703 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-3) 0 :=
    ht_negI @hhi (w := -3) (n := 9) (k := 0) (a := 13) (qi := -25703)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((96078 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (1) 0 :=
    ht_posI @hlo (w := 1) (n := 1) (k := 0) (a := 2) (qi := 96078)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((9348 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (5) 0 :=
    ht_posI @hlo (w := 5) (n := 25) (k := 0) (a := 38) (qi := 9348)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t5 : (((949 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (9) 0 :=
    ht_posI @hlo (w := 9) (n := 81) (k := 2) (a := 23) (qi := 949)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5]

private lemma row_ge_13_1
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-62783 : ℤ) : ℝ) / 100000) ≤ rowSum 13 13 2 := by
  let S : Finset ℕ := {2, 4, 6, 10, 12}
  have hsub : S ⊆ Finset.range 14 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 14, i ∉ S →
      halfTerm 13 13 (2 * (i : ℤ) - 13) 2 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 12 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 13 ≤ -13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (13 : ℤ) ≤ 2 * (i : ℤ) - 13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 8 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-365 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-9) 2 :=
    ht_negI @hhi (w := -4) (n := 85) (k := 2) (a := 28) (qi := -365)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((5713 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-5) 2 :=
    ht_posI @hlo (w := 4) (n := 29) (k := 0) (a := 44) (qi := 5713)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((-69549 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-1) 2 :=
    ht_negI @hhi (w := -4) (n := 5) (k := 0) (a := 7) (qi := -69549)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((1493 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (7) 2 :=
    ht_posI @hlo (w := 4) (n := 53) (k := 1) (a := 31) (qi := 1493)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((-75 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (11) 2 :=
    ht_negI @hhi (w := -4) (n := 125) (k := 3) (a := 38) (qi := -75)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4]

private lemma row_ge_13_2
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((11853 : ℤ) : ℝ) / 100000) ≤ rowSum 13 13 4 := by
  let S : Finset ℕ := {1, 5, 7, 9, 11}
  have hsub : S ⊆ Finset.range 14 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 14, i ∉ S →
      halfTerm 13 13 (2 * (i : ℤ) - 13) 4 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 12 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 13 ≤ -13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (13 : ℤ) ≤ 2 * (i : ℤ) - 13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 3 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-261 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-11) 4 :=
    ht_negI @hhi (w := -22) (n := 137) (k := 4) (a := 6) (qi := -261)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((11218 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-3) 4 :=
    ht_posI @hlo (w := 6) (n := 25) (k := 0) (a := 38) (qi := 11218)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((-7139 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (1) 4 :=
    ht_negI @hhi (w := -2) (n := 17) (k := 0) (a := 25) (qi := -7139)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((7057 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (5) 4 :=
    ht_posI @hlo (w := 10) (n := 41) (k := 1) (a := 12) (qi := 7057)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((978 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (9) 4 :=
    ht_posI @hlo (w := 18) (n := 97) (k := 2) (a := 47) (qi := 978)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4]

private lemma row_ge_13_3
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((15279 : ℤ) : ℝ) / 100000) ≤ rowSum 13 13 6 := by
  let S : Finset ℕ := {4, 6, 8, 10, 12}
  have hsub : S ⊆ Finset.range 14 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 14, i ∉ S →
      halfTerm 13 13 (2 * (i : ℤ) - 13) 6 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 12 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 13 ≤ -13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (13 : ℤ) ≤ 2 * (i : ℤ) - 13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 2 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-3147 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-5) 6 :=
    ht_negI @hhi (w := -12) (n := 61) (k := 1) (a := 42) (qi := -3147)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((10581 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-1) 6 :=
    ht_posI @hlo (w := 12) (n := 37) (k := 1) (a := 6) (qi := 10581)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((6844 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (3) 6 :=
    ht_posI @hlo (w := 12) (n := 45) (k := 1) (a := 18) (qi := 6844)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t3 : (((1069 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (7) 6 :=
    ht_posI @hlo (w := 12) (n := 85) (k := 2) (a := 29) (qi := 1069)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((-68 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (11) 6 :=
    ht_negI @hhi (w := -12) (n := 157) (k := 4) (a := 37) (qi := -68)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4]

private lemma row_ge_13_4
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-454 : ℤ) : ℝ) / 100000) ≤ rowSum 13 13 8 := by
  let S : Finset ℕ := {3, 5, 9, 11}
  have hsub : S ⊆ Finset.range 14 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 14, i ∉ S →
      halfTerm 13 13 (2 * (i : ℤ) - 13) 8 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 2 ∨ 11 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 13 ≤ -11 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (11 : ℤ) ≤ 2 * (i : ℤ) - 13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 7 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-414 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-7) 8 :=
    ht_negI @hhi (w := -14) (n := 113) (k := 3) (a := 20) (qi := -414)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((892 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-3) 8 :=
    ht_posI @hlo (w := 6) (n := 73) (k := 2) (a := 11) (qi := 892)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((-773 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (5) 8 :=
    ht_negI @hhi (w := -10) (n := 89) (k := 2) (a := 34) (qi := -773)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((-159 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (9) 8 :=
    ht_negI @hhi (w := -18) (n := 145) (k := 4) (a := 18) (qi := -159)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3]

private lemma row_ge_13_5
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-288 : ℤ) : ℝ) / 100000) ≤ rowSum 13 13 10 := by
  let S : Finset ℕ := {4, 6, 8, 10}
  have hsub : S ⊆ Finset.range 14 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 14, i ∉ S →
      halfTerm 13 13 (2 * (i : ℤ) - 13) 10 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 3 ∨ 10 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 13 ≤ -9 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (9 : ℤ) ≤ 2 * (i : ℤ) - 13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-375 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-5) 10 :=
    ht_negI @hhi (w := -20) (n := 125) (k := 3) (a := 38) (qi := -375)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((928 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-1) 10 :=
    ht_posI @hlo (w := 20) (n := 101) (k := 3) (a := 3) (qi := 928)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((-691 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (3) 10 :=
    ht_negI @hhi (w := -20) (n := 109) (k := 3) (a := 14) (qi := -691)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((-150 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (7) 10 :=
    ht_negI @hhi (w := -20) (n := 149) (k := 4) (a := 25) (qi := -150)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3]

private lemma row_ge_13_6
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((53 : ℤ) : ℝ) / 100000) ≤ rowSum 13 13 12 := by
  have _ := @hhi
  let S : Finset ℕ := {5, 7}
  have hsub : S ⊆ Finset.range 14 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 14, i ∉ S →
      halfTerm 13 13 (2 * (i : ℤ) - 13) 12 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 4 ∨ 9 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 13 ≤ -7 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (7 : ℤ) ≤ 2 * (i : ℤ) - 13 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 9 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl; omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((37 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (-3) 12 :=
    ht_posI @hlo (w := 6) (n := 153) (k := 4) (a := 32) (qi := 37)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t1 : (((16 : ℤ) : ℝ) / 100000) ≤ halfTerm 13 13 (1) 12 :=
    ht_posI @hlo (w := 2) (n := 145) (k := 4) (a := 20) (qi := 16)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1]

private lemma headSum_gt_13
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    ((171 : ℝ) / 1000) < headSum 13 13 := by
  have r0 := row_ge_13_0 hlo hhi
  have r1 := row_ge_13_1 hlo hhi
  have r2 := row_ge_13_2 hlo hhi
  have r3 := row_ge_13_3 hlo hhi
  have r4 := row_ge_13_4 hlo hhi
  have r5 := row_ge_13_5 hlo hhi
  have r6 := row_ge_13_6 hlo hhi
  unfold headSum
  simp only [Nat.reduceDiv, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num at *
  linarith [r0, r1, r2, r3, r4, r5, r6]

private lemma row_ge_65_0
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((58019 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 0 := by
  let S : Finset ℕ := {0, 2, 4, 6, 10, 12, 14, 16, 20, 24, 26, 30}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 0 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 0 ∨ 31 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -33 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (33 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 8 ∨ i = 18 ∨ i = 22 ∨ i = 28 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-10 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-31) 0 :=
    ht_negI @hhi (w := -31) (n := 961) (k := 5) (a := 40) (qi := -10)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-46 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-27) 0 :=
    ht_negI @hhi (w := -27) (n := 729) (k := 4) (a := 20) (qi := -46)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((-181 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-23) 0 :=
    ht_negI @hhi (w := -23) (n := 529) (k := 3) (a := 9) (qi := -181)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((-595 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-19) 0 :=
    ht_negI @hhi (w := -19) (n := 361) (k := 2) (a := 9) (qi := -595)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t4 : (((-4439 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-11) 0 :=
    ht_negI @hhi (w := -11) (n := 121) (k := 0) (a := 36) (qi := -4439)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t5 : (((-10798 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-7) 0 :=
    ht_negI @hhi (w := -7) (n := 49) (k := 0) (a := 14) (qi := -10798)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t6 : (((-32027 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-3) 0 :=
    ht_negI @hhi (w := -3) (n := 9) (k := 0) (a := 2) (qi := -32027)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t7 : (((98019 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (1) 0 :=
    ht_posI @hlo (w := 1) (n := 1) (k := 0) (a := 1) (qi := 98019)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t8 : (((6739 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (9) 0 :=
    ht_posI @hlo (w := 9) (n := 81) (k := 0) (a := 25) (qi := 6739)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t9 : (((1011 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (17) 0 :=
    ht_posI @hlo (w := 17) (n := 289) (k := 1) (a := 38) (qi := 1011)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t10 : (((326 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (21) 0 :=
    ht_posI @hlo (w := 21) (n := 441) (k := 2) (a := 34) (qi := 326)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t11 : (((20 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (29) 0 :=
    ht_posI @hlo (w := 29) (n := 841) (k := 5) (a := 5) (qi := 20)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_zero]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]

private lemma row_ge_65_1
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((5002 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 2 := by
  let S : Finset ℕ := {3, 7, 9, 13, 19, 23, 29}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 2 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 30 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (31 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 1 ∨ i = 5 ∨ i = 11 ∨ i = 15 ∨ i = 17 ∨ i = 21 ∨ i = 25 ∨ i = 27 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-15 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-25) 2 :=
    ht_negI @hhi (w := -4) (n := 629) (k := 3) (a := 40) (qi := -15)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((230 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-17) 2 :=
    ht_posI @hlo (w := 4) (n := 293) (k := 1) (a := 39) (qi := 230)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((-818 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-13) 2 :=
    ht_negI @hhi (w := -4) (n := 173) (k := 1) (a := 2) (qi := -818)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((11520 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-5) 2 :=
    ht_posI @hlo (w := 4) (n := 29) (k := 0) (a := 9) (qi := 11520)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((-5481 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (7) 2 :=
    ht_negI @hhi (w := -4) (n := 53) (k := 0) (a := 16) (qi := -5481)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t5 : (((-440 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (15) 2 :=
    ht_negI @hhi (w := -4) (n := 229) (k := 1) (a := 19) (qi := -440)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t6 : (((6 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (27) 2 :=
    ht_posI @hlo (w := 4) (n := 733) (k := 4) (a := 22) (qi := 6)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6]

private lemma row_ge_65_2
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((22102 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 4 := by
  let S : Finset ℕ := {8, 10, 16, 18, 20, 26, 28, 30}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 4 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 30 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (31 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 12 ∨ i = 14 ∨ i = 22 ∨ i = 24 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-2950 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-15) 4 :=
    ht_negI @hhi (w := -30) (n := 241) (k := 1) (a := 22) (qi := -2950)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((6925 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-11) 4 :=
    ht_posI @hlo (w := 22) (n := 137) (k := 0) (a := 42) (qi := 6925)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((10434 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (1) 4 :=
    ht_posI @hlo (w := 2) (n := 17) (k := 0) (a := 6) (qi := 10434)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t3 : (((18806 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (5) 4 :=
    ht_posI @hlo (w := 10) (n := 41) (k := 0) (a := 13) (qi := 18806)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((-10400 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (9) 4 :=
    ht_negI @hhi (w := -18) (n := 97) (k := 0) (a := 29) (qi := -10400)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t5 : (((-585 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (21) 4 :=
    ht_negI @hhi (w := -42) (n := 457) (k := 2) (a := 38) (qi := -585)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t6 : (((-166 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (25) 4 :=
    ht_negI @hhi (w := -50) (n := 641) (k := 3) (a := 43) (qi := -166)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t7 : (((38 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (29) 4 :=
    ht_posI @hlo (w := 58) (n := 857) (k := 5) (a := 9) (qi := 38)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

private lemma row_ge_65_3
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-37918 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 6 := by
  let S : Finset ℕ := {1, 3, 5, 13, 15, 21, 23, 25}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 6 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 30 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (31 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 7 ∨ i = 9 ∨ i = 11 ∨ i = 17 ∨ i = 19 ∨ i = 27 ∨ i = 29 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-7 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-29) 6 :=
    ht_negI @hhi (w := -12) (n := 877) (k := 5) (a := 14) (qi := -7)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((33 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-25) 6 :=
    ht_posI @hlo (w := 12) (n := 661) (k := 4) (a := 0) (qi := 33)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((138 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-21) 6 :=
    ht_posI @hlo (w := 12) (n := 477) (k := 2) (a := 45) (qi := 138)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t3 : (((-13726 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-5) 6 :=
    ht_negI @hhi (w := -12) (n := 61) (k := 0) (a := 18) (qi := -13726)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t4 : (((-26028 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-1) 6 :=
    ht_negI @hhi (w := -12) (n := 37) (k := 0) (a := 11) (qi := -26028)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t5 : (((2919 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (11) 6 :=
    ht_posI @hlo (w := 12) (n := 157) (k := 0) (a := 48) (qi := 2919)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t6 : (((-967 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (15) 6 :=
    ht_negI @hhi (w := -12) (n := 261) (k := 1) (a := 28) (qi := -967)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t7 : (((-280 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (19) 6 :=
    ht_negI @hhi (w := -12) (n := 397) (k := 2) (a := 19) (qi := -280)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

private lemma row_ge_65_4
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-9495 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 8 := by
  let S : Finset ℕ := {4, 8, 12, 14, 18, 22, 24}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 8 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 30 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (31 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 2 ∨ i = 6 ∨ i = 10 ∨ i = 16 ∨ i = 20 ∨ i = 26 ∨ i = 28 ∨ i = 30 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-217 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-23) 8 :=
    ht_negI @hhi (w := -46) (n := 593) (k := 3) (a := 29) (qi := -217)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-1829 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-15) 8 :=
    ht_negI @hhi (w := -30) (n := 289) (k := 1) (a := 37) (qi := -1829)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((6150 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-7) 8 :=
    ht_posI @hlo (w := 14) (n := 113) (k := 0) (a := 35) (qi := 6150)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t3 : (((-5295 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-3) 8 :=
    ht_negI @hhi (w := -6) (n := 73) (k := 0) (a := 22) (qi := -5295)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t4 : (((-6684 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (5) 8 :=
    ht_negI @hhi (w := -10) (n := 89) (k := 0) (a := 26) (qi := -6684)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t5 : (((-2753 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (13) 8 :=
    ht_negI @hhi (w := -26) (n := 233) (k := 1) (a := 20) (qi := -2753)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t6 : (((1133 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (17) 8 :=
    ht_posI @hlo (w := 34) (n := 353) (k := 2) (a := 7) (qi := 1133)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6]

private lemma row_ge_65_5
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((571 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 10 := by
  let S : Finset ℕ := {1, 5, 7, 9, 11, 15, 17, 19, 25, 27, 29}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 10 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 1 ∨ 30 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (31 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 3 ∨ i = 13 ∨ i = 21 ∨ i = 23 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-8 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-29) 10 :=
    ht_negI @hhi (w := -20) (n := 941) (k := 5) (a := 34) (qi := -8)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-142 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-21) 10 :=
    ht_negI @hhi (w := -20) (n := 541) (k := 3) (a := 13) (qi := -142)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((485 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-17) 10 :=
    ht_posI @hlo (w := 20) (n := 389) (k := 2) (a := 18) (qi := 485)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t3 : (((1441 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-13) 10 :=
    ht_posI @hlo (w := 20) (n := 269) (k := 1) (a := 32) (qi := 1441)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((3678 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-9) 10 :=
    ht_posI @hlo (w := 20) (n := 181) (k := 1) (a := 5) (qi := 3678)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t5 : (((10650 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-1) 10 :=
    ht_posI @hlo (w := 20) (n := 101) (k := 0) (a := 31) (qi := 10650)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t6 : (((-9690 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (3) 10 :=
    ht_negI @hhi (w := -20) (n := 109) (k := 0) (a := 32) (qi := -9690)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t7 : (((-5515 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (7) 10 :=
    ht_negI @hhi (w := -20) (n := 149) (k := 0) (a := 45) (qi := -5515)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t8 : (((-271 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (19) 10 :=
    ht_negI @hhi (w := -20) (n := 461) (k := 2) (a := 39) (qi := -271)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t9 : (((-72 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (23) 10 :=
    ht_negI @hhi (w := -20) (n := 629) (k := 3) (a := 40) (qi := -72)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t10 : (((15 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (27) 10 :=
    ht_posI @hlo (w := 20) (n := 829) (k := 5) (a := 1) (qi := 15)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

private lemma row_ge_65_6
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((1547 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 12 := by
  let S : Finset ℕ := {2, 4, 8, 12, 14, 22, 24, 28}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 12 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 2 ∨ 29 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -29 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (29 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 6 ∨ i = 10 ∨ i = 16 ∨ i = 18 ∨ i = 20 ∨ i = 26 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((31 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-27) 12 :=
    ht_posI @hlo (w := 54) (n := 873) (k := 5) (a := 14) (qi := 31)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t1 : (((-118 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-23) 12 :=
    ht_negI @hhi (w := -46) (n := 673) (k := 4) (a := 3) (qi := -118)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((-884 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-15) 12 :=
    ht_negI @hhi (w := -30) (n := 369) (k := 2) (a := 11) (qi := -884)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((2228 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-7) 12 :=
    ht_posI @hlo (w := 14) (n := 193) (k := 1) (a := 9) (qi := 2228)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((-1582 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-3) 12 :=
    ht_negI @hhi (w := -6) (n := 153) (k := 0) (a := 46) (qi := -1582)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t5 : (((1240 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (13) 12 :=
    ht_posI @hlo (w := 26) (n := 313) (k := 1) (a := 45) (qi := 1240)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t6 : (((571 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (17) 12 :=
    ht_posI @hlo (w := 34) (n := 433) (k := 2) (a := 31) (qi := 571)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t7 : (((61 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (25) 12 :=
    ht_posI @hlo (w := 50) (n := 769) (k := 4) (a := 33) (qi := 61)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

private lemma row_ge_65_7
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-3458 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 14 := by
  let S : Finset ℕ := {3, 11, 15, 21, 23, 25}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 14 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 2 ∨ 29 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -29 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (29 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 5 ∨ i = 7 ∨ i = 9 ∨ i = 13 ∨ i = 17 ∨ i = 19 ∨ i = 27 ∨ i = 29 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((23 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-25) 14 :=
    ht_posI @hlo (w := 28) (n := 821) (k := 4) (a := 49) (qi := 23)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t1 : (((1883 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-9) 14 :=
    ht_posI @hlo (w := 28) (n := 277) (k := 1) (a := 34) (qi := 1883)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((-4368 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-1) 14 :=
    ht_negI @hhi (w := -28) (n := 197) (k := 1) (a := 9) (qi := -4368)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((-1335 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (11) 14 :=
    ht_negI @hhi (w := -28) (n := 317) (k := 1) (a := 45) (qi := -1335)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t4 : (((514 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (15) 14 :=
    ht_posI @hlo (w := 28) (n := 421) (k := 2) (a := 28) (qi := 514)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t5 : (((-175 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (19) 14 :=
    ht_negI @hhi (w := -28) (n := 557) (k := 3) (a := 18) (qi := -175)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5]

private lemma row_ge_65_8
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-1576 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 16 := by
  let S : Finset ℕ := {6, 16, 18, 20, 26, 28}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 16 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 3 ∨ 28 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -27 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (27 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 4 ∨ i = 8 ∨ i = 10 ∨ i = 12 ∨ i = 14 ∨ i = 22 ∨ i = 24 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-150 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-19) 16 :=
    ht_negI @hhi (w := -38) (n := 617) (k := 3) (a := 36) (qi := -150)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-167 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (1) 16 :=
    ht_negI @hhi (w := -2) (n := 257) (k := 1) (a := 27) (qi := -167)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((-665 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (5) 16 :=
    ht_negI @hhi (w := -10) (n := 281) (k := 1) (a := 34) (qi := -665)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((-709 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (9) 16 :=
    ht_negI @hhi (w := -18) (n := 337) (k := 2) (a := 1) (qi := -709)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t4 : (((88 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (21) 16 :=
    ht_posI @hlo (w := 42) (n := 697) (k := 4) (a := 11) (qi := 88)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t5 : (((27 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (25) 16 :=
    ht_posI @hlo (w := 50) (n := 881) (k := 5) (a := 17) (qi := 27)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5]

private lemma row_ge_65_9
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-841 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 18 := by
  let S : Finset ℕ := {7, 9, 13, 17, 19, 23, 27}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 18 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 3 ∨ 28 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -27 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (27 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 3 ∨ i = 5 ∨ i = 11 ∨ i = 15 ∨ i = 21 ∨ i = 25 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((142 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-17) 18 :=
    ht_posI @hlo (w := 36) (n := 613) (k := 3) (a := 36) (qi := 142)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t1 : (((-385 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-13) 18 :=
    ht_negI @hhi (w := -36) (n := 493) (k := 2) (a := 48) (qi := -385)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((-1264 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-5) 18 :=
    ht_negI @hhi (w := -36) (n := 349) (k := 2) (a := 5) (qi := -1264)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((1433 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (3) 18 :=
    ht_posI @hlo (w := 36) (n := 333) (k := 2) (a := 1) (qi := 1433)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((-1028 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (7) 18 :=
    ht_negI @hhi (w := -36) (n := 373) (k := 2) (a := 12) (qi := -1028)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t5 : (((237 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (15) 18 :=
    ht_posI @hlo (w := 36) (n := 549) (k := 3) (a := 16) (qi := 237)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t6 : (((24 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (23) 18 :=
    ht_posI @hlo (w := 36) (n := 853) (k := 5) (a := 8) (qi := 24)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6]

private lemma row_ge_65_10
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-368 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 20 := by
  let S : Finset ℕ := {4, 6, 10, 12, 14, 16, 22, 26}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 20 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 4 ∨ 27 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -25 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (25 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 8 ∨ i = 18 ∨ i = 20 ∨ i = 24 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-19 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-23) 20 :=
    ht_negI @hhi (w := -46) (n := 929) (k := 5) (a := 30) (qi := -19)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-52 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-19) 20 :=
    ht_negI @hhi (w := -38) (n := 761) (k := 4) (a := 29) (qi := -52)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((179 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-11) 20 :=
    ht_posI @hlo (w := 22) (n := 521) (k := 3) (a := 8) (qi := 179)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t3 : (((-211 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-7) 20 :=
    ht_negI @hhi (w := -14) (n := 449) (k := 2) (a := 35) (qi := -211)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t4 : (((-126 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-3) 20 :=
    ht_negI @hhi (w := -6) (n := 409) (k := 2) (a := 23) (qi := -126)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t5 : (((43 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (1) 20 :=
    ht_posI @hlo (w := 2) (n := 401) (k := 2) (a := 22) (qi := 43)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t6 : (((-150 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (13) 20 :=
    ht_negI @hhi (w := -26) (n := 569) (k := 3) (a := 21) (qi := -150)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t7 : (((-32 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (21) 20 :=
    ht_negI @hhi (w := -42) (n := 841) (k := 5) (a := 4) (qi := -32)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

private lemma row_ge_65_11
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((1006 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 22 := by
  let S : Finset ℕ := {7, 9, 13, 17, 23}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 22 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 5 ∨ 26 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -23 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (23 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 5 ∨ i = 11 ∨ i = 15 ∨ i = 19 ∨ i = 21 ∨ i = 25 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-54 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-17) 22 :=
    ht_negI @hhi (w := -44) (n := 773) (k := 4) (a := 33) (qi := -54)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((128 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-13) 22 :=
    ht_posI @hlo (w := 44) (n := 653) (k := 3) (a := 48) (qi := 128)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((397 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-5) 22 :=
    ht_posI @hlo (w := 44) (n := 509) (k := 3) (a := 4) (qi := 397)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t3 : (((451 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (3) 22 :=
    ht_posI @hlo (w := 44) (n := 493) (k := 2) (a := 49) (qi := 451)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((84 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (15) 22 :=
    ht_posI @hlo (w := 44) (n := 709) (k := 4) (a := 15) (qi := 84)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4]

private lemma row_ge_65_12
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((98 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 24 := by
  let S : Finset ℕ := {6, 8, 10, 16, 18, 20}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 24 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 6 ∨ 25 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -21 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (21 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 12 ∨ i = 14 ∨ i = 22 ∨ i = 24 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((13 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-19) 24 :=
    ht_posI @hlo (w := 38) (n := 937) (k := 5) (a := 34) (qi := 13)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t1 : (((29 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-15) 24 :=
    ht_posI @hlo (w := 30) (n := 801) (k := 4) (a := 42) (qi := 29)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((-48 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-11) 24 :=
    ht_negI @hhi (w := -22) (n := 697) (k := 4) (a := 10) (qi := -48)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((10 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (1) 24 :=
    ht_posI @hlo (w := 2) (n := 577) (k := 3) (a := 25) (qi := 10)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t4 : (((43 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (5) 24 :=
    ht_posI @hlo (w := 10) (n := 601) (k := 3) (a := 32) (qi := 43)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t5 : (((51 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (9) 24 :=
    ht_posI @hlo (w := 18) (n := 657) (k := 3) (a := 49) (qi := 51)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4, t5]

private lemma row_ge_65_13
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-126 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 26 := by
  let S : Finset ℕ := {11, 13, 15, 21, 23}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 26 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 8 ∨ 23 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -17 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (17 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 9 ∨ i = 17 ∨ i = 19 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-72 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-9) 26 :=
    ht_negI @hhi (w := -52) (n := 757) (k := 4) (a := 28) (qi := -72)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((106 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-5) 26 :=
    ht_posI @hlo (w := 52) (n := 701) (k := 4) (a := 12) (qi := 106)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  have t2 : (((-130 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-1) 26 :=
    ht_negI @hhi (w := -52) (n := 677) (k := 4) (a := 4) (qi := -130)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t3 : (((-54 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (11) 26 :=
    ht_negI @hhi (w := -52) (n := 797) (k := 4) (a := 40) (qi := -54)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t4 : (((24 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (15) 26 :=
    ht_posI @hlo (w := 52) (n := 901) (k := 5) (a := 23) (qi := 24)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2, t3, t4]

private lemma row_ge_65_14
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-14 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 28 := by
  let S : Finset ℕ := {12, 18, 22}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 28 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 0
    · exact Or.inl (by omega)
    · by_cases hb : i < 9 ∨ 22 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -15 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (15 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 10 ∨ i = 14 ∨ i = 16 ∨ i = 20 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl | rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-12 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-7) 28 :=
    ht_negI @hhi (w := -14) (n := 833) (k := 5) (a := 1) (qi := -12)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-10 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (5) 28 :=
    ht_negI @hhi (w := -10) (n := 809) (k := 4) (a := 44) (qi := -10)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t2 : (((8 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (13) 28 :=
    ht_posI @hlo (w := 26) (n := 953) (k := 5) (a := 38) (qi := 8)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowLoZ, polyLoZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1, t2]

private lemma row_ge_65_15
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    (((-57 : ℤ) : ℝ) / 100000) ≤ rowSum 65 31 30 := by
  have _ := @hlo
  let S : Finset ℕ := {15, 17}
  have hsub : S ⊆ Finset.range 32 := by
    intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range 32, i ∉ S →
      halfTerm 65 31 (2 * (i : ℤ) - 31) 30 = 0 := by
    intro i hi hni; rw [Finset.mem_range] at hi; apply halfTerm_zero
    by_cases hp : i % 2 ≠ 1
    · exact Or.inl (by omega)
    · by_cases hb : i < 12 ∨ 19 < i
      · refine Or.inl fun ⟨_, hle⟩ => ?_
        rcases hb with hb | hb
        · have hc : 2 * (i : ℤ) - 31 ≤ -9 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
        · have hc : (9 : ℤ) ≤ 2 * (i : ℤ) - 31 := by omega
          norm_num only [Nat.cast_ofNat] at hle; nlinarith
      · have hd : i = 13 ∨ i = 19 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hni; omega
        refine Or.inr (gPrimZ_zero_of_dvd (by rcases hd with rfl | rfl <;> omega))
  unfold rowSum; norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [    ← Finset.sum_subset (s₁ := S) hsub hzero]
  have t0 : (((-29 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (-1) 30 :=
    ht_negI @hhi (w := -60) (n := 901) (k := 5) (a := 22) (qi := -29)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  have t1 : (((-28 : ℤ) : ℝ) / 100000) ≤ halfTerm 65 31 (3) 30 :=
    ht_negI @hhi (w := -60) (n := 909) (k := 5) (a := 24) (qi := -28)
      (by norm_num [gPrimZ, leg5Z, leg13Z]) (by norm_num [expPowHiZ, polyHiZ])
  dsimp only [S]
  simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    Finset.sum_singleton, Nat.cast_ofNat]
  norm_num only [Int.reduceNeg, Int.reduceMul, Int.reduceSub] at *
  linarith [t0, t1]

private lemma headSum_gt_65
    (hlo : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → x ≤ (k : ℝ) + (r : ℝ) →
      (expNegLoQ k r : ℝ) ≤ Real.exp (-x))
    (hhi : ∀ {x : ℝ} (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → (k : ℝ) + (r : ℝ) ≤ x →
      Real.exp (-x) ≤ (expNegHiQ k r : ℝ)) :
    ((205 : ℝ) / 1000) < headSum 65 31 := by
  have r0 := row_ge_65_0 hlo hhi
  have r1 := row_ge_65_1 hlo hhi
  have r2 := row_ge_65_2 hlo hhi
  have r3 := row_ge_65_3 hlo hhi
  have r4 := row_ge_65_4 hlo hhi
  have r5 := row_ge_65_5 hlo hhi
  have r6 := row_ge_65_6 hlo hhi
  have r7 := row_ge_65_7 hlo hhi
  have r8 := row_ge_65_8 hlo hhi
  have r9 := row_ge_65_9 hlo hhi
  have r10 := row_ge_65_10 hlo hhi
  have r11 := row_ge_65_11 hlo hhi
  have r12 := row_ge_65_12 hlo hhi
  have r13 := row_ge_65_13 hlo hhi
  have r14 := row_ge_65_14 hlo hhi
  have r15 := row_ge_65_15 hlo hhi
  unfold headSum
  simp only [Nat.reduceDiv, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num at *
  linarith [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]

/-! ### Section 7: Deuring L-series identity, completed L-function, nonvanishing, and disproof -/

private lemma norm_chiM_le_one (m : ℕ) (z : GaussianInt) : ‖chiM m z‖ ≤ 1 := by
  have hjp : ∀ p : ℕ, ‖etaP p z‖ ≤ 1 := fun p => by
    unfold etaP
    rcases jacobiSym.trichotomy (z.re ^ 2 + z.im ^ 2) p with h | h | h <;> simp [h]
  unfold chiM etaM
  have hc0 : ‖chi0 z‖ ≤ 1 := by
    by_cases ho : gNormNat z % 2 = 1
    · rw [norm_chi0_of_odd ho]
    · rw [chi0_eq_zero_of_even (by omega), norm_zero]; norm_num
  have h5 : ‖if 5 ∣ m then etaP 5 z else (1 : ℂ)‖ ≤ 1 := by split_ifs; exact hjp 5; simp
  have h13 : ‖if 13 ∣ m then etaP 13 z else (1 : ℂ)‖ ≤ 1 := by split_ifs; exact hjp 13; simp
  rw [norm_mul, norm_mul]
  exact mul_le_one₀ hc0 (by positivity) (mul_le_one₀ h5 (norm_nonneg _) h13)

private lemma norm_gToC (z : GaussianInt) : ‖gToC z‖ = Real.sqrt (gNormNat z : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_gToC_sq]

private lemma norm_psiM_le (m : ℕ) (z : GaussianInt) :
    ‖psiM m z‖ ≤ Real.sqrt (gNormNat z : ℝ) := by
  unfold psiM; rw [norm_mul, norm_gToC]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (norm_chiM_le_one m z)

private noncomputable def anCoeff (m n : ℕ) : ℝ :=
  ∑ z ∈ primFinset n, (psiM m z).re

private lemma anCoeff_zero (m : ℕ) : anCoeff m 0 = 0 := by
  simp [anCoeff, primFinset_zero]

private lemma anCoeff_one (m : ℕ) : anCoeff m 1 = 1 := by
  simp [anCoeff, primFinset_one, psiM_one]

private lemma anCoeff_of_even (m : ℕ) {n : ℕ} (hn : n % 2 = 0) : anCoeff m n = 0 := by
  simp [anCoeff, primFinset_of_even hn]

private lemma anCoeff_cast_eq_sum (m n : ℕ) :
    (anCoeff m n : ℂ) = ∑ z ∈ primFinset n, psiM m z := by
  let S : ℂ := ∑ z ∈ primFinset n, psiM m z
  have hstar : star S = S := by
    change star (∑ z ∈ primFinset n, psiM m z) = ∑ z ∈ primFinset n, psiM m z
    rw [show star (∑ z ∈ primFinset n, psiM m z) = ∑ z ∈ primFinset n, star (psiM m z) from
      star_sum _ _]
    simp_rw [← psiM_star]
    refine Finset.sum_bij (fun z _ => star z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz; rw [mem_primFinset] at hz ⊢
      exact ⟨by rw [← hz.1]; simp [gNormNat], isPrimary_star hz.2⟩
    · intro _ _ _ _ h; exact star_injective h
    · intro z hz; rw [mem_primFinset] at hz
      exact ⟨star z, mem_primFinset.mpr ⟨by rw [← hz.1]; simp [gNormNat], isPrimary_star hz.2⟩,
        star_star z⟩
  have him : S.im = 0 := by
    have := congrArg Complex.im hstar; simp at this; linarith
  apply Complex.ext
  · unfold anCoeff; dsimp [S]; simp
  · rw [Complex.ofReal_im, him]

private lemma anCoeff_mul_coprime (m : ℕ) {n₁ n₂ : ℕ} (hcop : Nat.Coprime n₁ n₂) :
    anCoeff m (n₁ * n₂) = anCoeff m n₁ * anCoeff m n₂ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, anCoeff_cast_eq_sum, anCoeff_cast_eq_sum, anCoeff_cast_eq_sum]
  exact sum_primFinset_mul_coprime (psiM_mul m) hcop

private lemma sum_normFinset_psiM (m n : ℕ) :
    (∑ z ∈ normFinset n, psiM m z) = 4 * (anCoeff m n : ℂ) := by
  by_cases he : n % 2 = 0
  · rw [anCoeff_of_even m he, Complex.ofReal_zero, mul_zero]
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [mem_normFinset] at hz
    simp [psiM, chiM, chi0_eq_zero_of_even (hz ▸ he)]
  · have ho : n % 2 = 1 := by omega
    rw [anCoeff_cast_eq_sum,
      show (4 : ℂ) * ∑ z ∈ primFinset n, psiM m z =
        ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ primFinset n, psiM m (gI ^ (p.1 : ℕ) * p.2) by
        simp_rw [psiM_mul_gI_pow, Finset.sum_product, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]]
    symm
    refine Finset.sum_bij (fun p _ => gI ^ (p.1 : ℕ) * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨k, z⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_primFinset] at hp
      rw [mem_normFinset, gNormNat_mul, (gNormNat_eq_one_iff _).mpr ⟨k, rfl⟩, one_mul, hp.1]
    · intro ⟨k₁, z₁⟩ h₁ ⟨k₂, z₂⟩ h₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_primFinset] at h₁ h₂
      dsimp at heq
      have hk : k₁ = k₂ := by
        let d : Fin 4 := ⟨(4 + (k₁ : ℕ) - (k₂ : ℕ)) % 4, Nat.mod_lt _ (by norm_num)⟩
        have hmul : gI ^ (d : ℕ) * z₁ = z₂ := by
          have hgI4 : gI ^ 4 = 1 := by ext <;> simp [gI, pow_succ]
          have h1 : gI ^ ((4 - (k₂ : ℕ)) + (k₁ : ℕ)) * z₁ = z₂ := by
            rw [pow_add, mul_assoc, heq, ← mul_assoc, ← pow_add,
              show 4 - (k₂ : ℕ) + (k₂ : ℕ) = 4 by omega, hgI4, one_mul]
          have hmod : ∀ t : ℕ, gI ^ t = gI ^ (t % 4) := fun t => by
            conv_lhs => rw [← Nat.mod_add_div t 4, pow_add, pow_mul, hgI4, one_pow, mul_one]
          rw [hmod] at h1
          simpa [d, show (4 - (k₂ : ℕ) + (k₁ : ℕ)) % 4 = (4 + (k₁ : ℕ) - (k₂ : ℕ)) % 4 by
            omega] using h1
        have hd0 : d = 0 := primary_gI_pow_unique h₁.2 (hmul ▸ h₂.2)
        have hdv : (4 + (k₁ : ℕ) - (k₂ : ℕ)) % 4 = 0 := congrArg Fin.val hd0
        exact Fin.ext (by omega)
      subst hk
      have hgI0 : gI ^ (k₁ : ℕ) ≠ 0 := pow_ne_zero _ (by
        intro h; have := congrArg Zsqrtd.im h; simp [gI] at this)
      exact Prod.ext rfl (mul_left_cancel₀ hgI0 heq)
    · intro z hz
      rw [mem_normFinset] at hz
      obtain ⟨j, hj⟩ := exists_primary_assoc (hz ▸ ho)
      let k : Fin 4 := ⟨(4 - (j : ℕ)) % 4, Nat.mod_lt _ (by norm_num)⟩
      refine ⟨(k, gI ^ (j : ℕ) * z), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_primFinset]
        exact ⟨by rw [gNormNat_mul, (gNormNat_eq_one_iff _).mpr ⟨j, rfl⟩, one_mul, hz], hj⟩
      · dsimp
        have hgI4 : gI ^ 4 = 1 := by ext <;> simp [gI, pow_succ]
        rw [← mul_assoc, ← pow_add]
        have : ((k : ℕ) + (j : ℕ)) % 4 = 0 := by dsimp [k]; omega
        rw [← Nat.mod_add_div ((k : ℕ) + (j : ℕ)) 4, this, zero_add, pow_mul, hgI4, one_pow,
          one_mul]

private lemma abs_anCoeff_le (m n : ℕ) :
    |anCoeff m n| ≤ (1 / 4 : ℝ) * ((normFinset n).card : ℝ) * Real.sqrt (n : ℝ) := by
  have h1 : ‖(4 : ℂ) * (anCoeff m n : ℂ)‖ = 4 * |anCoeff m n| := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∑ z ∈ normFinset n, psiM m z‖ ≤ ((normFinset n).card : ℝ) * Real.sqrt (n : ℝ) := by
    calc ‖∑ z ∈ normFinset n, psiM m z‖
        ≤ ∑ z ∈ normFinset n, ‖psiM m z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ normFinset n, Real.sqrt (n : ℝ) := Finset.sum_le_sum fun z hz => by
          rw [← (mem_normFinset.mp hz)]; exact norm_psiM_le m z
      _ = ((normFinset n).card : ℝ) * Real.sqrt (n : ℝ) := by simp [nsmul_eq_mul]
  rw [sum_normFinset_psiM, h1] at h2; linarith

/-- Summability of `(a² + b²)^(-α)` over nonzero `(a, b) : ℤ × ℤ` for `α > 1`. -/
private lemma summable_lattice_rpow {α : ℝ} (hα : 1 < α) :
    Summable (fun p : ℤ × ℤ =>
      if p = (0, 0) then (0 : ℝ) else ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) ^ (-α)) := by
  have hshell : Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else (8 : ℝ) * (k : ℝ) ^ (1 - 2 * α)) := by
    have hs : Summable (fun k : ℕ => (8 : ℝ) * (k : ℝ) ^ (1 - 2 * α)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left 8
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [positivity; exact le_rfl]) hs
  refine summable_of_sum_le (c := ∑' k : ℕ, if k = 0 then (0 : ℝ) else (8 : ℝ) * (k : ℝ) ^ (1 - 2 *
    α)) (fun p => by split_ifs <;> positivity) fun F => ?_
  let K : ℕ := F.sup fun p => max p.1.natAbs p.2.natAbs
  have hfib : (∑ p ∈ F, if p = (0, 0) then (0 : ℝ)
      else ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) ^ (-α)) ≤
      ∑ k ∈ Finset.range (K + 1), if k = 0 then (0 : ℝ)
        else (8 : ℝ) * (k : ℝ) ^ (1 - 2 * α) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs)
      (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℤ × ℤ =>
        max p.1.natAbs p.2.natAbs) hp)))]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
      rw [Finset.mem_filter] at hp
      have hp0 : p = (0, 0) := by
        rcases p with ⟨a, b⟩; dsimp at hp
        have : a.natAbs = 0 ∧ b.natAbs = 0 := ⟨by omega, by omega⟩
        exact Prod.ext (Int.natAbs_eq_zero.mp this.1) (Int.natAbs_eq_zero.mp this.2)
      simp [hp0]
    · simp only [hk, ↓reduceIte]
      have hkp : 0 < k := Nat.pos_of_ne_zero hk
      have hsub : (F.filter fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k) ⊆
          (Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)) ∪
          (({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
        intro ⟨a, b⟩ h
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_insert, Finset.mem_singleton] at h ⊢
        have ha : -(k : ℤ) ≤ a ∧ a ≤ (k : ℤ) := abs_le.mp (by
          have : a.natAbs ≤ k := by omega
          rw [← Int.natCast_natAbs]; exact_mod_cast this)
        have hb : -(k : ℤ) ≤ b ∧ b ≤ (k : ℤ) := abs_le.mp (by
          have : b.natAbs ≤ k := by omega
          rw [← Int.natCast_natAbs]; exact_mod_cast this)
        have hor : a.natAbs = k ∨ b.natAbs = k := by omega
        rcases hor with hak | hbk
        · refine Or.inr ⟨?_, hb⟩
          rcases Int.natAbs_eq a with h1 | h1 <;> [exact Or.inr (by rw [h1, hak]);
            exact Or.inl (by rw [h1, hak])]
        · refine Or.inl ⟨ha, ?_⟩
          rcases Int.natAbs_eq b with h1 | h1 <;> [exact Or.inr (by rw [h1, hbk]);
            exact Or.inl (by rw [h1, hbk])]
      have hcard : ((F.filter fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k).card : ℝ) ≤
          8 * (k : ℝ) := by
        have hc : (F.filter fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k).card ≤
            2 * ((2 * k + 1) * 2) := by
          refine le_trans (Finset.card_le_card hsub) ?_
          refine le_trans (Finset.card_union_le _ _) ?_
          simp only [Finset.card_product, Int.card_Icc]
          have hp2 : ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
          have hI : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
          rw [hI]; nlinarith
        have hk1 : 2 * ((2 * k + 1) * 2) ≤ 8 * k + 4 := by omega
        have _ := hk1
        have hsub' : (F.filter fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k).card ≤ 8 * k := by
          have hne : (-(k : ℤ)) ≠ (k : ℤ) := by omega
          have hI : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
            rw [Int.card_Icc]; omega
          have hP : ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card = 2 := Finset.card_pair hne
          let A := Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)
          let B := ({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)
          have hAB : A ∩ B = ({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ ({-(k : ℤ),
            (k : ℤ)} : Finset ℤ) := by
            ext ⟨u, v⟩
            simp only [A, B, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hv⟩, ⟨hu, _⟩⟩; exact ⟨hu, hv⟩
            · rintro ⟨hu, hv⟩
              exact ⟨⟨by rcases hu with rfl | rfl <;> omega, hv⟩,
                ⟨hu, by rcases hv with rfl | rfl <;> omega⟩⟩
          have hunion : (A ∪ B).card = 8 * k := by
            have := Finset.card_union_add_card_inter A B
            rw [hAB] at this
            have hAc : A.card = (2 * k + 1) * 2 := by dsimp [A]; rw [Finset.card_product, hI, hP]
            have hBc : B.card = 2 * (2 * k + 1) := by dsimp [B]; rw [Finset.card_product, hP, hI]
            have hIc : (({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)).card =
                2 * 2 := by rw [Finset.card_product, hP]
            rw [hAc, hBc, hIc] at this
            omega
          rw [← hunion]; exact Finset.card_le_card hsub
        exact_mod_cast hsub'
      have hterm : ∀ p ∈ F.filter (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k),
          (if p = (0, 0) then (0 : ℝ) else ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) ^ (-α)) ≤
          (k : ℝ) ^ (-2 * α) := by
        intro ⟨a, b⟩ hp
        rw [Finset.mem_filter] at hp
        have hk2 : k ^ 2 ≤ a.natAbs ^ 2 + b.natAbs ^ 2 := by
          have : a.natAbs = k ∨ b.natAbs = k := by dsimp at hp; omega
          rcases this with rfl | rfl <;> nlinarith
        split_ifs
        · positivity
        · have h1 : ((k ^ 2 : ℕ) : ℝ) ^ (-α) = (k : ℝ) ^ (-2 * α) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 2,
              ← Real.rpow_mul (Nat.cast_nonneg k)]; congr 1; push_cast; ring
          rw [← h1]
          exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pow_pos hkp)
            (by exact_mod_cast hk2) (by linarith)
      calc _ ≤ ∑ _p ∈ F.filter (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k),
              (k : ℝ) ^ (-2 * α) := Finset.sum_le_sum hterm
        _ = ((F.filter fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k).card : ℝ) *
              (k : ℝ) ^ (-2 * α) := by simp [nsmul_eq_mul]
        _ ≤ (8 * (k : ℝ)) * (k : ℝ) ^ (-2 * α) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 8 * (k : ℝ) ^ (1 - 2 * α) := by
              rw [mul_assoc]; congr 1
              conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
              rw [← Real.rpow_add (Nat.cast_pos.mpr hkp)]; congr 1; ring
  exact le_trans hfib (hshell.sum_le_tsum _ fun k _ => by split_ifs <;> positivity)

private lemma summable_normFinset_rpow {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ)
      else ((normFinset n).card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by
  have hlat := summable_lattice_rpow (α := σ - 1 / 2) (by linarith)
  refine summable_of_sum_le (c := ∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else ((p.1.natAbs ^ 2 +
    p.2.natAbs ^ 2 : ℕ) : ℝ) ^ (-(σ - 1 / 2))) (fun n => by split_ifs <;> positivity) fun F => ?_
  let S : Finset (ℤ × ℤ) := (F.erase 0).biUnion fun n =>
    (normFinset n).map ⟨fun z => (z.re, z.im), fun z₁ z₂ h => by
      ext; exact congrArg Prod.fst h; exact congrArg Prod.snd h⟩
  have hEq : (∑ n ∈ F, if n = 0 then (0 : ℝ)
      else ((normFinset n).card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - σ)) =
      ∑ p ∈ S, if p = (0, 0) then (0 : ℝ)
        else ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) ^ (-(σ - 1 / 2)) := by
    have hdisj : Set.PairwiseDisjoint (↑(F.erase 0) : Set ℕ) fun n =>
        (normFinset n).map ⟨fun z : GaussianInt => (z.re, z.im), fun z₁ z₂ h => by
          ext; exact congrArg Prod.fst h; exact congrArg Prod.snd h⟩ := by
      intro n₁ _ n₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      simp only [Finset.mem_map, mem_normFinset] at hp1 hp2
      rcases hp1 with ⟨z₁, rfl, h1⟩; rcases hp2 with ⟨z₂, h2n, h2⟩
      have : z₁ = z₂ := by
        ext
        · exact congrArg Prod.fst (h1.trans h2.symm)
        · exact congrArg Prod.snd (h1.trans h2.symm)
      rw [this, h2n]
    rw [Finset.sum_biUnion hdisj]
    have hF : (∑ n ∈ F, if n = 0 then (0 : ℝ)
        else ((normFinset n).card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - σ)) =
        ∑ n ∈ F.erase 0, ((normFinset n).card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
      by_cases h0 : 0 ∈ F
      · rw [← Finset.add_sum_erase _ _ h0, if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun n hn => if_neg (Finset.ne_of_mem_erase hn)
      · rw [Finset.erase_eq_of_notMem h0]
        exact Finset.sum_congr rfl fun n hn => if_neg (fun h => h0 (by rwa [h] at hn))
    rw [hF]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hn
    rw [Finset.sum_map]
    have ht : ∀ z ∈ normFinset n,
        (if (z.re, z.im) = (0, 0) then (0 : ℝ)
          else ((z.re.natAbs ^ 2 + z.im.natAbs ^ 2 : ℕ) : ℝ) ^ (-(σ - 1 / 2))) =
        (n : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
      intro z hz
      have hzn : gNormNat z = n := mem_normFinset.mp hz
      have hne : (z.re, z.im) ≠ (0, 0) := fun h => hn0 (by
        have h1 : z.re = 0 := congrArg Prod.fst h; have h2 : z.im = 0 := congrArg Prod.snd h
        rw [← hzn, gNormNat, h1, h2]; simp)
      rw [if_neg hne, show z.re.natAbs ^ 2 + z.im.natAbs ^ 2 = n from hzn,
        show -(σ - (1 : ℝ) / 2) = 1 / 2 - σ by ring]
    symm
    refine (Finset.sum_congr rfl fun z hz => ht z hz).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hEq]
  exact hlat.sum_le_tsum S fun p _ => by split_ifs <;> positivity

private lemma summable_anCoeff_rpow (m : ℕ) {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable (fun n : ℕ => |anCoeff m n| * (n : ℝ) ^ (-σ)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (fun n => ?_)
    ((summable_normFinset_rpow hσ).mul_left (1 / 4 : ℝ))
  by_cases hn : n = 0
  · subst hn; simp [anCoeff_zero]
  · have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [hn, ↓reduceIte]
    calc |anCoeff m n| * (n : ℝ) ^ (-σ)
        ≤ (1 / 4 : ℝ) * ((normFinset n).card : ℝ) * Real.sqrt (n : ℝ) * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right (abs_anCoeff_le m n) (by positivity)
      _ = (1 / 4 : ℝ) * (((normFinset n).card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by
          rw [Real.sqrt_eq_rpow, mul_assoc ((1 / 4 : ℝ) * _), ← Real.rpow_add hnp]; ring

/-- Exact Deuring Euler product identity `hasseWeilL (2 m²) s = ∑' n, anCoeff m n * n^(-s)`. -/
private lemma hasseWeilL_eq_tsum {m : ℕ} (hm : IsTwistParam m) {s : ℂ} (hs : 3 / 2 < s.re) :
    hasseWeilL (2 * (m : ℤ) ^ 2) s = ∑' n : ℕ, (anCoeff m n : ℂ) * (n : ℂ) ^ (-s) := by
  let f : ℕ → ℂ := fun n => (anCoeff m n : ℂ) * (n : ℂ) ^ (-s)
  have hf0 : f 0 = 0 := by simp [f, anCoeff_zero]
  have hf1 : f 1 = 1 := by simp [f, anCoeff_one]
  have hfmul : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hcop
    by_cases ha : a = 0
    · subst ha; simp [hf0]
    · by_cases hb : b = 0
      · subst hb; simp [hf0]
      · dsimp [f]
        rw [anCoeff_mul_coprime m hcop, Complex.ofReal_mul, Nat.cast_mul,
          show ((a : ℂ) * (b : ℂ)) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) by
            rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]]
        ring
  have hfsum : Summable (fun n : ℕ => ‖f n‖) := by
    refine (summable_anCoeff_rpow m hs).congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [f, anCoeff_zero]
    · dsimp [f]
      have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hnp, Complex.neg_re]
  have heuler := EulerProduct.eulerProduct_tprod hf1 hfmul hfsum hf0
  rw [← heuler]; unfold hasseWeilL
  congr 1; ext ⟨p, hp⟩
  have _hfp : Fact (Nat.Prime p) := ⟨hp⟩
  have hbad_iff : (p : ℤ) ∣ 2 * (2 * (m : ℤ) ^ 2) ↔ p = 2 ∨ p ∣ m := by
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · intro hd
      rcases hpi.dvd_or_dvd hd with h2 | h2m
      · left; exact (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2) |>.resolve_left hp.ne_one
      · rcases hpi.dvd_or_dvd h2m with h2 | hm2
        · left
          exact (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2) |>.resolve_left hp.ne_one
        · right; exact Int.ofNat_dvd.mp (hpi.dvd_of_dvd_pow hm2)
    · rintro (rfl | hpm)
      · exact ⟨2 * (m : ℤ) ^ 2, by ring⟩
      · rcases hpm with ⟨t, rfl⟩; exact ⟨4 * (p : ℤ) * (t : ℤ) ^ 2, by push_cast; ring⟩
  unfold localEulerFactor
  by_cases hbad : (p : ℤ) ∣ 2 * (2 * (m : ℤ) ^ 2)
  · rw [if_pos hbad]
    have hzero : ∀ e : ℕ, f (p ^ (e + 1)) = 0 := by
      intro e; dsimp [f]
      rcases hbad_iff.mp hbad with rfl | hpm
      · rw [anCoeff_of_even m (by rw [pow_succ']; simp), Complex.ofReal_zero, zero_mul]
      · have han0 : (anCoeff m (p ^ (e + 1)) : ℂ) = 0 := by
          rw [anCoeff_cast_eq_sum]
          refine Finset.sum_eq_zero fun z hz => ?_
          have hzn : gNormNat z = p ^ (e + 1) := (mem_primFinset.mp hz).1
          have hpd : (p : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := by
            rw [← gNormNat_cast, hzn, pow_succ']; exact ⟨((p ^ e : ℕ) : ℤ), by push_cast; rfl⟩
          have hp513 : (p = 5 ∧ 5 ∣ m) ∨ (p = 13 ∧ 13 ∣ m) := by
            rcases hm with rfl | rfl | rfl | rfl
            · exfalso; exact hp.not_dvd_one hpm
            · exact Or.inl ⟨(Nat.dvd_prime prime_five).mp hpm |>.resolve_left hp.ne_one, dvd_rfl⟩
            · exact Or.inr ⟨(Nat.dvd_prime prime_thirteen).mp hpm |>.resolve_left hp.ne_one,
                dvd_rfl⟩
            · have : p = 5 ∨ p = 13 := by
                have h65 : (p : ℤ) ∣ (5 : ℤ) * 13 := by
                  simpa using Int.ofNat_dvd.mpr hpm
                rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h65 with h5 | h13
                · exact Or.inl ((Nat.dvd_prime prime_five).mp (Int.ofNat_dvd.mp h5) |>.resolve_left
                    hp.ne_one)
                · exact Or.inr ((Nat.dvd_prime prime_thirteen).mp (Int.ofNat_dvd.mp h13)
                    |>.resolve_left hp.ne_one)
              rcases this with rfl | rfl <;> [exact Or.inl ⟨rfl, by norm_num⟩;
                exact Or.inr ⟨rfl, by norm_num⟩]
          have heta0 : etaM m z = 0 := by
            unfold etaM
            rcases hp513 with ⟨rfl, h5m⟩ | ⟨rfl, h13m⟩
            · rw [if_pos h5m]; unfold etaP
              rcases hpd with ⟨t, ht⟩
              have h0 : jacobiSym (z.re ^ 2 + z.im ^ 2) 5 = 0 := by rw [ht, jacobiSym.mod_left,
                Int.mul_emod_right, jacobiSym.zero_left (by norm_num)]
              rw [h0]; simp
            · rw [if_pos h13m]; unfold etaP
              rcases hpd with ⟨t, ht⟩
              have h0 : jacobiSym (z.re ^ 2 + z.im ^ 2) 13 = 0 := by rw [ht, jacobiSym.mod_left,
                Int.mul_emod_right, jacobiSym.zero_left (by norm_num)]
              rw [h0]; simp
          simp [psiM, chiM, heta0]
        rw [han0, zero_mul]
    rw [tsum_eq_single 0 (fun e he => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      exact hzero k),
      pow_zero, hf1]
  · rw [if_neg hbad]
    have hp2 : p ≠ 2 := fun h => hbad (hbad_iff.mpr (Or.inl h))
    have hpm : ¬ p ∣ m := fun h => hbad (hbad_iff.mpr (Or.inr h))
    have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hpc0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpow_ps : ∀ e : ℕ, ((p ^ e : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ e := fun e => by
      rw [← Complex.cpow_nat_mul]
      -- Better: via exp/log for positive real p!
      rw [Complex.cpow_nat_mul]
      rw [Nat.cast_pow, Complex.cpow_def_of_ne_zero (pow_ne_zero e hpc0),
        Complex.cpow_def_of_ne_zero hpc0, ← Complex.exp_nat_mul,
        ← Complex.ofReal_natCast p, ← Complex.ofReal_pow, ← Complex.ofReal_log hpp.le,
        ← Complex.ofReal_log (by positivity), Real.log_pow]
      congr 1; push_cast; ring
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩; omega
    rcases hmod4 with hp4 | hp4
    · -- Split prime `p % 4 = 1`
      obtain ⟨a₀, b₀, hab₀⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
      let z₀ : GaussianInt := ⟨(a₀ : ℤ), (b₀ : ℤ)⟩
      have hz₀n : gNormNat z₀ = p := by simp [gNormNat, z₀, hab₀]
      obtain ⟨k₀, hk₀⟩ := exists_primary_assoc (z := z₀) (by rw [hz₀n]; omega)
      let π : GaussianInt := gI ^ (k₀ : ℕ) * z₀
      have hπn : gNormNat π = p := by
        dsimp [π]; rw [gNormNat_mul, (gNormNat_eq_one_iff _).mpr ⟨k₀, rfl⟩, one_mul, hz₀n]
      let α : ℂ := psiM m π * (p : ℂ) ^ (-s)
      let β : ℂ := psiM m (star π) * (p : ℂ) ^ (-s)
      have hα_lt : ‖α‖ < 1 := by
        dsimp [α]; rw [norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hpp, Complex.neg_re]
        calc ‖psiM m π‖ * (p : ℝ) ^ (-s.re)
            ≤ Real.sqrt (p : ℝ) * (p : ℝ) ^ (-s.re) := by
              gcongr; rw [← hπn]; exact norm_psiM_le m π
          _ = (p : ℝ) ^ ((1 : ℝ) / 2 - s.re) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpp]; ring_nf
          _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
      have hβ_lt : ‖β‖ < 1 := by
        have : β = psiM m (star π) * (p : ℂ) ^ (-s) := rfl
        have hn : ‖psiM m (star π)‖ = ‖psiM m π‖ := by rw [psiM_star, norm_star]
        dsimp [α, β] at hα_lt ⊢; rwa [norm_mul, hn, ← norm_mul]
      have hfe : ∀ e : ℕ, f (p ^ e) = ∑ j ∈ Finset.range (e + 1), α ^ j * β ^ (e - j) := by
        intro e; dsimp [f]
        rw [anCoeff_cast_eq_sum, primFinset_prime_pow_split hp hp2 hk₀ hπn e, Finset.sum_map,
          Finset.sum_mul, hpow_ps]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj; change psiM m (π ^ j * (star π) ^ (e - j)) * _ = _
        have hpm_pow : ∀ (w : GaussianInt) (t : ℕ), psiM m (w ^ t) = (psiM m w) ^ t := fun w t => by
          induction t with
          | zero => simp [psiM_one]
          | succ t ih => rw [pow_succ, psiM_mul, ih, pow_succ]
        dsimp [α, β]
        rw [psiM_mul, hpm_pow, hpm_pow, mul_pow, mul_pow,
          show ((p : ℂ) ^ (-s)) ^ e = ((p : ℂ) ^ (-s)) ^ j * ((p : ℂ) ^ (-s)) ^ (e - j) by
            rw [← pow_add, show j + (e - j) = e by omega]]
        ring
      simp_rw [hfe]
      have hprod_geom : (∑' e : ℕ, ∑ j ∈ Finset.range (e + 1), α ^ j * β ^ (e - j)) =
          (1 - α)⁻¹ * (1 - β)⁻¹ := by
        rw [← tsum_geometric_of_norm_lt_one hα_lt, ← tsum_geometric_of_norm_lt_one hβ_lt,
          ← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
            (summable_geometric_of_lt_one (norm_nonneg _) hα_lt |>.congr fun k =>
              (norm_pow α k).symm)
            (summable_geometric_of_lt_one (norm_nonneg _) hβ_lt |>.congr fun k =>
              (norm_pow β k).symm)]
      rw [hprod_geom, ← mul_inv]
      congr 1
      -- Verify `(1 - α) * (1 - β) = 1 - frobeniusTrace (2 m²) p * p^(-s) + p^(1 - 2s)`!
      have hsum_psi : psiM m π + psiM m (star π) = (frobeniusTrace (2 * (m : ℤ) ^ 2) p : ℂ) := by
        have hpmZ : ¬ (p : ℤ) ∣ (m : ℤ) := fun h => hpm (Int.ofNat_dvd.mp h)
        rw [frobeniusTrace_quad_twist hp2 hpmZ, Int.cast_mul,
          frobeniusTrace_two_mod_four_one hp4 hk₀ (by rw [← gNormNat_cast, hπn])]
        have heta_eq : etaM m π = (jacobiSym (m : ℤ) p : ℂ) := by
          have hqr : ∀ q : ℕ, Nat.Prime q → q % 4 = 1 → ¬ p ∣ q →
              etaP q π = (jacobiSym (q : ℤ) p : ℂ) := by
            intro q hqp hq4 _
            unfold etaP
            rw [← gNormNat_cast, hπn,
              jacobiSym.quadratic_reciprocity (hp.odd_of_ne_two hp2)
                (hqp.odd_of_ne_two (by omega)),
              Even.neg_one_pow (Even.mul_right ⟨p / 4, by omega⟩ _), one_mul]
          unfold etaM
          rcases hm with rfl | rfl | rfl | rfl
          · norm_num
          · norm_num; exact hqr 5 prime_five (by norm_num) hpm
          · norm_num; exact hqr 13 prime_thirteen (by norm_num) hpm
          · norm_num
            rw [hqr 5 prime_five (by norm_num) (fun h => hpm (dvd_trans h (by norm_num))),
              hqr 13 prime_thirteen (by norm_num) (fun h => hpm (dvd_trans h (by norm_num))),
              ← Int.cast_mul, ← jacobiSym.mul_left]; norm_num
        rw [psiM_star]
        have hadd_star : ∀ w : ℂ, w + star w = 2 * (w.re : ℂ) := fun w => by
          apply Complex.ext
          · simp; ring
          · simp
        rw [hadd_star]
        unfold psiM chiM
        rw [chi0_of_primary hk₀, heta_eq]
        have hre_mul : ∀ (k : ℤ) (w : ℂ), (((k : ℂ) * w).re : ℂ) = (k : ℂ) * (w.re : ℂ) := by
          intro k w; rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
          push_cast; rfl
        rw [show negIPow (π.im / 2) * (jacobiSym (m : ℤ) p : ℂ) * gToC π =
          (jacobiSym (m : ℤ) p : ℂ) * (negIPow (π.im / 2) * gToC π) by ring, hre_mul]; ring
      have hprod_psi : psiM m π * psiM m (star π) = (p : ℂ) := by
        unfold psiM chiM
        have hc01 : chi0 π * chi0 (star π) = 1 := by
          rw [chi0_star, show star (chi0 π) = (starRingEnd ℂ) (chi0 π) from rfl,
            Complex.mul_conj, Complex.normSq_eq_norm_sq,
            norm_chi0_of_odd (by rw [hπn]; omega)]; simp
        have heta1 : etaM m π * etaM m (star π) = 1 := by
          have hjp1 : ∀ q : ℕ, Nat.Prime q → ¬ p ∣ q → etaP q π * etaP q (star π) = 1 := by
            intro q hqp hpq; unfold etaP
            have hst : (star π).re ^ 2 + (star π).im ^ 2 = (p : ℤ) := by
              simp [← gNormNat_cast, hπn]
            have hst1 : π.re ^ 2 + π.im ^ 2 = (p : ℤ) := by rw [← gNormNat_cast, hπn]
            have hcop : (p : ℤ).gcd (q : ℤ) = 1 := (hp.coprime_iff_not_dvd.mpr hpq).gcd_eq_one
            have h1 : jacobiSym ((p : ℤ) ^ 2) q = 1 := jacobiSym.sq_one' hcop
            rw [hst1, hst, ← Int.cast_mul, ← jacobiSym.mul_left, ← sq, h1, Int.cast_one]
          unfold etaM
          rcases hm with rfl | rfl | rfl | rfl
          · norm_num
          · norm_num; exact hjp1 5 prime_five hpm
          · norm_num; exact hjp1 13 prime_thirteen hpm
          · norm_num
            calc etaP 5 π * etaP 13 π * (etaP 5 (star π) * etaP 13 (star π))
                = (etaP 5 π * etaP 5 (star π)) * (etaP 13 π * etaP 13 (star π)) := by ring
              _ = 1 := by
                  rw [hjp1 5 prime_five (fun h => hpm (dvd_trans h (by norm_num))),
                    hjp1 13 prime_thirteen (fun h => hpm (dvd_trans h (by norm_num))), mul_one]
        calc chi0 π * etaM m π * gToC π * (chi0 (star π) * etaM m (star π) * gToC (star π))
            = (chi0 π * chi0 (star π)) * (etaM m π * etaM m (star π)) *
                (gToC π * gToC (star π)) := by ring
          _ = (p : ℂ) := by rw [hc01, heta1, gToC_mul_star, hπn]; ring
      have hp12s : (p : ℂ) * ((p : ℂ) ^ (-s) * (p : ℂ) ^ (-s)) = (p : ℂ) ^ (1 - 2 * s) := by
        conv_lhs => arg 1; rw [← Complex.cpow_one (p : ℂ)]
        rw [← Complex.cpow_add _ _ hpc0, ← Complex.cpow_add _ _ hpc0]
        congr 1; ring
      dsimp only [α, β]; symm
      calc (1 - psiM m π * (p : ℂ) ^ (-s)) * (1 - psiM m (star π) * (p : ℂ) ^ (-s))
          = 1 - (psiM m π + psiM m (star π)) * (p : ℂ) ^ (-s) +
              (psiM m π * psiM m (star π)) * ((p : ℂ) ^ (-s) * (p : ℂ) ^ (-s)) := by ring
        _ = 1 - (frobeniusTrace (2 * (m : ℤ) ^ 2) p : ℂ) * (p : ℂ) ^ (-s) +
              (p : ℂ) ^ (1 - 2 * s) := by rw [hsum_psi, hprod_psi, hp12s]
    · -- Inert prime `p % 4 = 3`
      rw [frobeniusTrace_mod_four_three hp4, Int.cast_zero, zero_mul, sub_zero]
      let γ : ℂ := -((p : ℂ) ^ (1 - 2 * s))
      have hγ_eq : -(p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2 = γ := by
        dsimp [γ]; rw [sq, neg_mul]; congr 1
        conv_lhs => arg 1; rw [← Complex.cpow_one (p : ℂ)]
        rw [← Complex.cpow_add _ _ hpc0, ← Complex.cpow_add _ _ hpc0]; congr 1; ring
      have hγ_lt : ‖γ‖ < 1 := by
        dsimp [γ]; rw [norm_neg, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hpp]
        have hre : ((1 : ℂ) - 2 * s).re < 0 := by
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
            Complex.im_ofNat, zero_mul, sub_zero]; linarith
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hre
      have hpsi_mp : psiM m ⟨-(p : ℤ), 0⟩ = -(p : ℂ) := by
        have hmp_prim : IsPrimary ⟨-(p : ℤ), 0⟩ := ⟨by dsimp; omega, by dsimp, by dsimp; omega⟩
        have hc0 : chi0 ⟨-(p : ℤ), 0⟩ = 1 := by
          rw [chi0_of_primary hmp_prim]; simp [negIPow]
        have hjp : ∀ q : ℕ, Nat.Prime q → ¬ p ∣ q → etaP q ⟨-(p : ℤ), 0⟩ = 1 := by
          intro q _ hpq; unfold etaP
          have hcop : (p : ℤ).gcd (q : ℤ) = 1 := (hp.coprime_iff_not_dvd.mpr hpq).gcd_eq_one
          have h1 : jacobiSym ((p : ℤ) ^ 2) q = 1 := jacobiSym.sq_one' hcop
          have hre : (⟨-(p : ℤ), 0⟩ : GaussianInt).re ^ 2 + (⟨-(p : ℤ), 0⟩ : GaussianInt).im ^ 2 =
              (p : ℤ) ^ 2 := by simp
          rw [hre, h1, Int.cast_one]
        have heta : etaM m ⟨-(p : ℤ), 0⟩ = 1 := by
          unfold etaM
          rcases hm with rfl | rfl | rfl | rfl
          · norm_num
          · norm_num; exact hjp 5 prime_five hpm
          · norm_num; exact hjp 13 prime_thirteen hpm
          · norm_num
            rw [hjp 5 prime_five (fun h => hpm (dvd_trans h (by norm_num))),
              hjp 13 prime_thirteen (fun h => hpm (dvd_trans h (by norm_num))), mul_one]
        unfold psiM chiM; rw [hc0, heta]
        have hg : gToC ⟨-(p : ℤ), 0⟩ = -(p : ℂ) := by apply Complex.ext <;> simp [gToC]
        rw [hg]; ring
      have hfe : ∀ e : ℕ, f (p ^ e) = if e % 2 = 0 then γ ^ (e / 2) else 0 := by
        intro e; dsimp [f]
        rw [anCoeff_cast_eq_sum, primFinset_prime_pow_inert hp4 e]
        split_ifs with he
        · rw [Finset.sum_singleton, hpow_ps]
          obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
          rw [Nat.mul_div_cancel_left k (by norm_num), pow_mul]
          have hpm_pow : ∀ t : ℕ, psiM m ((⟨-(p : ℤ), 0⟩ : GaussianInt) ^ t) = (-(p : ℂ)) ^ t := by
            intro t; induction t with
            | zero => simp [psiM_one]
            | succ t ih => rw [pow_succ, psiM_mul, ih, hpsi_mp, pow_succ]
          rw [hpm_pow, ← mul_pow, hγ_eq]
        · simp
      simp_rw [hfe]
      have hgeom := (hasSum_geometric_of_norm_lt_one hγ_lt).tsum_eq
      rw [show (1 + (p : ℂ) ^ (1 - 2 * s))⁻¹ = (1 - γ)⁻¹ by dsimp [γ]; ring, ← hgeom]
      have hsum_even : HasSum (fun e : ℕ => if e % 2 = 0 then γ ^ (e / 2) else 0)
          (∑' k : ℕ, γ ^ k) := by
        let ge : ℕ → ℂ := fun e => if e % 2 = 0 then γ ^ (e / 2) else 0
        have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
        have hsupp : ∀ e ∉ Set.range (fun k : ℕ => 2 * k), ge e = 0 := fun e he => by
          have hne : e % 2 ≠ 0 := fun h0 => he ⟨e / 2, by dsimp; omega⟩
          exact if_neg hne
        have hgi : HasSum (ge ∘ fun k : ℕ => 2 * k) (∑' k : ℕ, γ ^ k) := by
          rw [hgeom]
          refine (hasSum_geometric_of_norm_lt_one hγ_lt).congr_fun fun k => ?_
          dsimp [ge]; simp
        exact (hinj.hasSum_iff hsupp).mp hgi
      exact hsum_even.tsum_eq.symm

/-- Nonvanishing `hasseWeilL (2 m²) 2 ≠ 0` by absolute convergence of the inverse Euler product. -/
private lemma hasseWeilL_two_ne_zero {m : ℕ} (_hm : IsTwistParam m) :
    hasseWeilL (2 * (m : ℤ) ^ 2) 2 ≠ 0 := by
  set A : ℤ := 2 * (m : ℤ) ^ 2
  have htrace_le : ∀ p : ℕ, Nat.Prime p → ¬ (p : ℤ) ∣ 2 * A →
      |(frobeniusTrace A p : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
    intro p hp hbad
    have _hfp : Fact (Nat.Prime p) := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h => hbad (by subst h; exact dvd_mul_right 2 A)
    have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := fun ⟨t, ht⟩ => hbad ⟨4 * (m : ℤ) * t, by
      dsimp [A]; rw [ht]; ring⟩
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩; omega) with
      hp4 | hp4
    · obtain ⟨a₀, b₀, hab₀⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
      obtain ⟨k₀, hk₀⟩ := exists_primary_assoc (z := ⟨(a₀ : ℤ), (b₀ : ℤ)⟩) (by
        simp [gNormNat, hab₀]; omega)
      let π : GaussianInt := gI ^ (k₀ : ℕ) * ⟨(a₀ : ℤ), (b₀ : ℤ)⟩
      have hπn : gNormNat π = p := by
        dsimp [π]; rw [gNormNat_mul, (gNormNat_eq_one_iff _).mpr ⟨k₀, rfl⟩, one_mul]
        simp [gNormNat, hab₀]
      have hftC := frobeniusTrace_two_mod_four_one hp4 hk₀ (by rw [← gNormNat_cast, hπn])
      have hftR : (frobeniusTrace 2 p : ℝ) = 2 * (negIPow (π.im / 2) * gToC π).re := by
        exact_mod_cast hftC
      have h2le : |(frobeniusTrace 2 p : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
        rw [hftR, abs_mul, abs_of_pos zero_lt_two]
        have : |(negIPow (π.im / 2) * gToC π).re| ≤ Real.sqrt (p : ℝ) :=
          le_trans (Complex.abs_re_le_norm _) (by
            rw [norm_mul, norm_negIPow, one_mul, norm_gToC, hπn])
        linarith
      rw [frobeniusTrace_quad_twist hp2 hpm, Int.cast_mul, abs_mul]
      have hj : |(jacobiSym (m : ℤ) p : ℝ)| ≤ 1 := by
        rcases jacobiSym.trichotomy (m : ℤ) p with h | h | h <;> simp [h]
      exact le_trans (mul_le_mul_of_nonneg_right hj (abs_nonneg _)) (by linarith)
    · rw [frobeniusTrace_mod_four_three hp4, Int.cast_zero, abs_zero]; positivity
  let u : Nat.Primes → ℂ := fun p =>
    if (p.1 : ℤ) ∣ 2 * A then 0
    else -(frobeniusTrace A p.1 : ℂ) * (p.1 : ℂ) ^ (-(2 : ℂ)) + (p.1 : ℂ) ^ ((1 : ℂ) - 2 * 2)
  have hu_norm : ∀ p : Nat.Primes, ‖u p‖ ≤ 3 * (p.1 : ℝ) ^ (-(3 : ℝ) / 2) := by
    intro ⟨p, hp⟩; dsimp [u]
    split_ifs with hb
    · rw [norm_zero]; positivity
    · have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have h1 : ‖-(frobeniusTrace A p : ℂ) * (p : ℂ) ^ (-(2 : ℂ))‖ ≤
          2 * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [norm_mul, norm_neg, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpp]
        calc |(frobeniusTrace A p : ℝ)| * (p : ℝ) ^ ((-(2 : ℂ)).re)
            ≤ 2 * Real.sqrt (p : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := by
              have : (-(2 : ℂ)).re = -2 := by norm_num
              rw [this]; exact mul_le_mul_of_nonneg_right (htrace_le p hp hb) (by positivity)
          _ = 2 * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hpp]; congr 2; ring
      have h2 : ‖(p : ℂ) ^ ((1 : ℂ) - 2 * 2)‖ ≤ (p : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpp]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by norm_num)
      exact le_trans (norm_add_le _ _) (by linarith)
  have hu_lt1 : ∀ p : Nat.Primes, ‖u p‖ < 1 := by
    intro ⟨p, hp⟩
    by_cases hp2 : p = 2
    · subst hp2; dsimp [u]; rw [if_pos (dvd_mul_right 2 A), norm_zero]; norm_num
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (show 3 ≤ p by omega)
      refine lt_of_le_of_lt (hu_norm ⟨p, hp⟩) ?_
      have hle : (p : ℝ) ^ (-(3 : ℝ) / 2) ≤ (3 : ℝ) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_three hp3 (by norm_num)
      have hlt : 3 * (3 : ℝ) ^ (-(3 : ℝ) / 2) < 1 := by
        have hsq : (3 * (3 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = (1 : ℝ) / 3 := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [show 0 ≤ 3 * (3 : ℝ) ^ (-(3 : ℝ) / 2) by positivity]
      linarith
  have hu_sum : Summable (fun p : Nat.Primes => ‖u p‖) := by
    have hnat : Summable (fun n : ℕ => (3 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2)) :=
      (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 3
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu_norm
      (hnat.comp_injective Subtype.val_injective)
  have hinv_ne : ∀ p : Nat.Primes, 1 + u p ≠ 0 := fun p h => by
    have : ‖u p‖ = 1 := by
      have heq : u p = -1 := by linear_combination h
      rw [heq, norm_neg, norm_one]
    linarith [hu_lt1 p]
  have hlog : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := fun z hz => by
    have h1 := Complex.norm_log_one_add_sub_self_le (z := z) (lt_of_le_of_lt hz (by norm_num))
    have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    nlinarith [norm_nonneg z, norm_sub_norm_le (Complex.log (1 + z)) z]
  have hs_log : Summable (fun p : Nat.Primes => Complex.log (1 + u p)) :=
    Summable.of_norm_bounded_eventually (hu_sum.mul_left 2)
      ((hu_sum.tendsto_cofinite_zero.eventually (ge_mem_nhds (by norm_num))).mono
        fun p hp => hlog (u p) hp)
  have hprod_inv : HasProd (fun p : Nat.Primes => localEulerFactor A p.1 2)
      (Complex.exp (-(∑' p : Nat.Primes, Complex.log (1 + u p)))) := by
    have hce : HasProd (Complex.exp ∘ fun p : Nat.Primes => -Complex.log (1 + u p))
        (Complex.exp (-(∑' p : Nat.Primes, Complex.log (1 + u p)))) :=
      hs_log.hasSum.neg.cexp
    have hfun : (Complex.exp ∘ fun p : Nat.Primes => -Complex.log (1 + u p)) =
        (fun p : Nat.Primes => localEulerFactor A p.1 2) := by
      funext ⟨p, hp⟩
      change Complex.exp (-Complex.log (1 + u ⟨p, hp⟩)) = localEulerFactor A p 2
      rw [Complex.exp_neg, Complex.exp_log (hinv_ne ⟨p, hp⟩)]
      unfold localEulerFactor; dsimp [u]
      split_ifs
      · simp
      · congr 1; ring
    rwa [hfun] at hce
  unfold hasseWeilL; change (∏' p : Nat.Primes, localEulerFactor A p.1 2) ≠ 0
  rw [hprod_inv.tprod_eq]
  exact Complex.exp_ne_zero _

/-- Real theta series `thetaR m t = ∑' n, anCoeff m n * exp(-π n t / (8 m))` and its
completed L-function `HasCompletedLFunction (2 m²) ((16 m)²) 1 (mellinTheta (thetaR m))`. -/
private noncomputable def thetaR (m : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, anCoeff m n * Real.exp (-(Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ)))

private lemma summable_anCoeff_exp (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => |anCoeff m n| * Real.exp (-(c * (n : ℝ)))) := by
  obtain ⟨C, _, hpow⟩ := rpow_le_exp_mul (B := 2) (c := c) hc
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_anCoeff_rpow m (σ := 2) (by norm_num)).mul_left C)
  by_cases hn : n = 0
  · subst hn; simp [anCoeff_zero]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1 := hpow (n : ℝ) hn1
    have hexp : Real.exp (-(c * (n : ℝ))) ≤ C * (n : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.exp_neg, Real.rpow_neg (by linarith)]
      have hp1 : 0 < (n : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos (by linarith) 2
      have hp2 : 0 < Real.exp (c * (n : ℝ)) := Real.exp_pos _
      have hmul : 1 ≤ (C * ((n : ℝ) ^ (2 : ℝ))⁻¹) * Real.exp (c * (n : ℝ)) :=
        calc (1 : ℝ) = (n : ℝ) ^ (2 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := (mul_inv_cancel₀ hp1.ne').symm
          _ ≤ (C * Real.exp (c * (n : ℝ))) * ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hp1.le)
          _ = (C * ((n : ℝ) ^ (2 : ℝ))⁻¹) * Real.exp (c * (n : ℝ)) := by ring
      exact (inv_le_iff_one_le_mul₀ hp2).mpr hmul
    calc |anCoeff m n| * Real.exp (-(c * (n : ℝ)))
        ≤ |anCoeff m n| * (C * (n : ℝ) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = C * (|anCoeff m n| * (n : ℝ) ^ (-(2 : ℝ))) := by ring

private lemma thetaR_eq_theta2D {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (thetaR m t : ℂ) = theta2D (fun p => chiM m ⟨p.1, p.2⟩) (8 * m) t := by
  set M : ℕ := 8 * m
  have hM : 0 < M := by dsimp [M]; omega
  unfold thetaR theta2D
  rw [Complex.ofReal_tsum]
  have hsum := summable_theta2D_norm (χ := fun p => chiM m ⟨p.1, p.2⟩)
    (fun p => norm_chiM_le_one m ⟨p.1, p.2⟩) hM ht
  let term2D : ℤ × ℤ → ℂ := fun p =>
    chiM m ⟨p.1, p.2⟩ * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) / (M : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))
  let fibE := Equiv.sigmaFiberEquiv (fun p : ℤ × ℤ => gNormNat ⟨p.1, p.2⟩)
  have hfib : (∑' p : ℤ × ℤ, term2D p) =
      ∑' n : ℕ, ∑' p : {p : ℤ × ℤ // gNormNat ⟨p.1, p.2⟩ = n}, term2D p.1 := by
    rw [← fibE.tsum_eq]
    exact Summable.tsum_sigma (hsum.of_norm.comp_injective fibE.injective)
  change (∑' n : ℕ, _) = (1 / 4 : ℂ) * ∑' p : ℤ × ℤ, term2D p
  rw [hfib, ← tsum_mul_left]
  dsimp only [term2D]
  refine tsum_congr fun n => ?_
  have hfin : (∑' p : {p : ℤ × ℤ // gNormNat ⟨p.1, p.2⟩ = n},
      chiM m ⟨p.1.1, p.1.2⟩ * ((p.1.1 : ℂ) + Complex.I * (p.1.2 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) / (M : ℂ) *
          ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2))) =
      (∑ z ∈ normFinset n, psiM m z) *
        Complex.exp ((-(Real.pi * (n : ℝ) * t / (M : ℝ)) : ℝ)) := by
    rw [Finset.sum_mul]
    let e : {p : ℤ × ℤ // gNormNat ⟨p.1, p.2⟩ = n} ≃ {z : GaussianInt // z ∈ normFinset n} :=
      { toFun := fun ⟨p, hp⟩ => ⟨⟨p.1, p.2⟩, mem_normFinset.mpr hp⟩
        invFun := fun ⟨z, hz⟩ => ⟨(z.re, z.im), mem_normFinset.mp hz⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [← Finset.tsum_subtype (normFinset n), ← e.tsum_eq]
    refine tsum_congr fun ⟨⟨a, b⟩, hab⟩ => ?_
    dsimp [e]; congr 1
    · unfold psiM; congr 1
      apply Complex.ext <;> simp [gToC]
    · congr 1
      have hsq : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = (n : ℂ) := by
        have : a ^ 2 + b ^ 2 = (n : ℤ) := by rw [← gNormNat_cast ⟨a, b⟩, hab]
        exact_mod_cast this
      rw [hsq]; push_cast; ring
  rw [hfin, sum_normFinset_psiM, Complex.ofReal_mul, Complex.ofReal_exp]; ring

private lemma thetaR_func_eq {m : ℕ} (hm : IsTwistParam m) {t : ℝ} (ht : 0 < t) :
    thetaR m (1 / t) = t ^ 2 * thetaR m t := by
  have hmp : 0 < m := by rcases hm with rfl | rfl | rfl | rfl <;> norm_num
  apply Complex.ofReal_injective
  rw [thetaR_eq_theta2D hmp (one_div_pos.mpr ht), Complex.ofReal_mul, Complex.ofReal_pow,
    thetaR_eq_theta2D hmp ht]
  exact theta2D_functional_eq (by omega) (fun p => norm_chiM_le_one m ⟨p.1, p.2⟩)
    (fun a b u v => chiM_periodic hm ⟨a, b⟩ u v) (gauss_chiM hm) ht

private lemma thetaR_continuousOn {m : ℕ} (hmp : 0 < m) :
    ContinuousOn (thetaR m) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht0p : 0 < t₀ := ht₀
  let c : ℝ := Real.pi * (t₀ / 2) / ((8 * m : ℕ) : ℝ)
  have hc : 0 < c := by positivity
  refine (continuousOn_tsum (u := fun n => |anCoeff m n| * Real.exp (-(c * (n : ℝ))))
    (fun n => (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul continuous_id).div_const _).neg))).continuousOn)
    (summable_anCoeff_exp m hc) fun n t ht => ?_).continuousAt
      (isOpen_Ioi.mem_nhds (half_lt_self ht0p)) |>.continuousWithinAt
  change ‖anCoeff m n * Real.exp (-(Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ)))‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  dsimp [c]
  have hle : Real.pi * (t₀ / 2) * (n : ℝ) / ((8 * m : ℕ) : ℝ) ≤
      Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : Real.pi * (t₀ / 2) * (n : ℝ) = (Real.pi * (n : ℝ)) * (t₀ / 2) := by ring
    rw [this]; have ht' : t₀ / 2 < t := ht; exact mul_le_mul_of_nonneg_left ht'.le (by positivity)
  linarith [show c * (n : ℝ) = Real.pi * (t₀ / 2) * (n : ℝ) / ((8 * m : ℕ) : ℝ) by
    dsimp [c]; ring]

private lemma thetaR_decay {m : ℕ} (hmp : 0 < m) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ t : ℝ, 1 ≤ t →
      |thetaR m t| ≤ C₀ * Real.exp (-(Real.pi / (2 * ((8 * m : ℕ) : ℝ))) * t) := by
  set α : ℝ := Real.pi / (2 * ((8 * m : ℕ) : ℝ))
  have hα : 0 < α := by positivity
  have hs := summable_anCoeff_exp m hα
  refine ⟨(∑' n : ℕ, |anCoeff m n| * Real.exp (-(α * (n : ℝ)))) + 1,
    add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => by positivity) zero_lt_one, fun t ht => ?_⟩
  have hterm : ∀ n : ℕ, |anCoeff m n * Real.exp (-(Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ)))| ≤
      (|anCoeff m n| * Real.exp (-(α * (n : ℝ)))) * Real.exp (-α * t) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [anCoeff_zero]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc |anCoeff m n|, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have h1 : α * (n : ℝ) + α * t ≤ 2 * α * ((n : ℝ) * t) := by
        have : (n : ℝ) + t ≤ 2 * ((n : ℝ) * t) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr ht)]
        nlinarith
      have h2 : 2 * α * ((n : ℝ) * t) = Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ) := by
        dsimp [α]; field_simp
      linarith
  have hs1 : Summable (fun n : ℕ =>
      |anCoeff m n * Real.exp (-(Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ)))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm (hs.mul_right _)
  unfold thetaR
  calc |∑' n : ℕ, anCoeff m n * Real.exp (-(Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ)))|
      ≤ ∑' n : ℕ, |anCoeff m n * Real.exp (-(Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ)))| := by
        have hnb := norm_tsum_le_tsum_norm (f := fun n : ℕ => anCoeff m n * Real.exp (-(Real.pi *
          (n : ℝ) * t / ((8 * m : ℕ) : ℝ)))) (by simpa [Real.norm_eq_abs] using hs1)
        simpa only [Real.norm_eq_abs] using hnb
    _ ≤ (∑' n : ℕ, |anCoeff m n| * Real.exp (-(α * (n : ℝ)))) * Real.exp (-α * t) := by
        rw [← tsum_mul_right]; exact hs1.tsum_le_tsum hterm (hs.mul_right _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma hasCompletedLFunction_twist {m : ℕ} (hm : IsTwistParam m) :
    HasCompletedLFunction (2 * (m : ℤ) ^ 2) ((16 * m) ^ 2) 1 (mellinTheta (thetaR m)) := by
  have hmp : 0 < m := by rcases hm with rfl | rfl | rfl | rfl <;> norm_num
  set M : ℕ := 8 * m
  have hMp : 0 < M := by dsimp [M]; omega
  obtain ⟨C₀, hC₀, hdec⟩ := thetaR_decay hmp
  have hα : 0 < Real.pi / (2 * (M : ℝ)) := by positivity
  refine ⟨by positivity, Or.inl rfl,
    mellinTheta_differentiable hC₀ hα (thetaR_continuousOn hmp) (fun t ht => hdec t ht),
    fun s hs => ?_, fun s => by simpa using mellinTheta_func_eq (thetaR m) s⟩
  have hs0 : 0 < s.re := by linarith
  let g : ℕ → ℝ → ℂ := fun n t =>
    (anCoeff m n : ℂ) * ((Real.exp (-(Real.pi * (n : ℝ) / (M : ℝ)) * t) : ℂ) * (t : ℂ) ^ (s - 1))
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi 0)) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_const.mul ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul ?_)
    intro t (ht : 0 < t)
    exact (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
      (Or.inl (by rw [Complex.ofReal_re]; exact ht))).continuousWithinAt
  have hg_int_norm : ∀ n : ℕ,
      (∫ t : ℝ in Set.Ioi 0, ‖g n t‖) =
        |anCoeff m n| * ((M : ℝ) / Real.pi) ^ s.re * Real.Gamma s.re * (n : ℝ) ^ (-s.re) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [g, anCoeff_zero]
    · have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      set cn : ℝ := Real.pi * (n : ℝ) / (M : ℝ)
      have hcn : 0 < cn := by positivity
      have hnorm : ∀ t ∈ Set.Ioi (0 : ℝ),
          ‖g n t‖ = |anCoeff m n| * (Real.exp (-cn * t) * t ^ (s.re - 1)) := by
        intro t (ht : 0 < t); dsimp [g, cn]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos ht,
          Complex.sub_re, Complex.one_re]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnorm,
        MeasureTheory.integral_const_mul]
      have hgamC := integral_exp_neg_mul_cpow hcn (s := (s.re : ℂ)) (by simpa using hs0)
      have hgamR : (∫ t : ℝ in Set.Ioi 0, Real.exp (-cn * t) * t ^ (s.re - 1)) =
          cn ^ (-s.re) * Real.Gamma s.re := by
        apply Complex.ofReal_injective
        have hiof : (∫ t : ℝ in Set.Ioi 0,
            ((Real.exp (-cn * t) * t ^ (s.re - 1) : ℝ) : ℂ)) =
            (((∫ t : ℝ in Set.Ioi 0, Real.exp (-cn * t) * t ^ (s.re - 1)) : ℝ) : ℂ) :=
          integral_ofReal (𝕜 := ℂ) (f := fun t : ℝ => Real.exp (-cn * t) * t ^ (s.re - 1))
        rw [Complex.ofReal_mul, Complex.ofReal_cpow hcn.le, ← Complex.Gamma_ofReal,
          Complex.ofReal_neg, ← hgamC, ← hiof]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.le]; push_cast; rfl
      rw [hgamR]
      have hcn_pow : cn ^ (-s.re) = ((M : ℝ) / Real.pi) ^ s.re * (n : ℝ) ^ (-s.re) := by
        have : cn = (Real.pi / (M : ℝ)) * (n : ℝ) := by dsimp [cn]; ring
        rw [this, Real.mul_rpow (by positivity) hnp.le,
          Real.div_rpow Real.pi_pos.le (by positivity),
          Real.div_rpow (by positivity) Real.pi_pos.le,
          Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (by positivity)]; field_simp
      rw [hcn_pow]; ring
  have hg_int : ∀ n : ℕ, Integrable (g n) (volume.restrict (Set.Ioi 0)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [g, anCoeff_zero]
    · have hcn : 0 < Real.pi * (n : ℝ) / (M : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); positivity
      have hreal : IntegrableOn (fun t : ℝ =>
          Real.exp (-(Real.pi * (n : ℝ) / (M : ℝ)) * t) * t ^ (s.re - 1)) (Set.Ioi 0) := by
        have hsubI : IntegrableOn (fun t : ℝ => Real.exp (-(Real.pi * (n : ℝ) / (M : ℝ) * t)) *
          (Real.pi * (n : ℝ) / (M : ℝ) * t) ^ (s.re - 1)) (Set.Ioi 0) := by
          have hgi : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (s.re - 1))
              (Set.Ioi (Real.pi * (n : ℝ) / (M : ℝ) * 0)) := by
            simpa only [mul_zero] using Real.GammaIntegral_convergent hs0
          exact (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
            (fun u : ℝ => Real.exp (-u) * u ^ (s.re - 1)) 0 hcn).mpr hgi
        have hcne : (Real.pi * (n : ℝ) / (M : ℝ)) ^ (s.re - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos hcn _).ne'
        refine Integrable.congr (hsubI.const_mul ((Real.pi * (n : ℝ) / (M : ℝ)) ^ (s.re -
          1))⁻¹) ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
          ?_))
        have htp : 0 < t := ht
        dsimp; rw [Real.mul_rpow hcn.le htp.le, show -(Real.pi * (n : ℝ) / (M : ℝ) * t) =
          -(Real.pi * (n : ℝ) / (M : ℝ)) * t by ring]
        field_simp
      refine (hreal.const_mul |anCoeff m n|).mono' (hg_meas n) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t (ht : 0 < t) => ?_
      dsimp [g]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.sub_re, Complex.one_re]
  have hsum_lint : (∑' n : ℕ, ∫⁻ t : ℝ in Set.Ioi 0, ‖g n t‖₊) ≠ ⊤ := by
    have hsumR : Summable (fun n : ℕ => ∫ t : ℝ in Set.Ioi 0, ‖g n t‖) := by
      simp_rw [hg_int_norm]
      refine ((summable_anCoeff_rpow m hs).mul_left
        (((M : ℝ) / Real.pi) ^ s.re * Real.Gamma s.re)).congr fun n => by ring
    have heq : ∀ n : ℕ, (∫⁻ t : ℝ in Set.Ioi 0, ‖g n t‖₊) =
        ENNReal.ofReal (∫ t : ℝ in Set.Ioi 0, ‖g n t‖) := fun n => by
      rw [MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hg_int n)]; rfl
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ =>
      MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hsumR]
    exact ENNReal.ofReal_ne_top
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      (thetaR m t : ℂ) * (t : ℂ) ^ (s - 1) = ∑' n : ℕ, g n t := by
    intro t (ht : 0 < t)
    unfold thetaR
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    dsimp [g, M]; rw [Complex.ofReal_mul]
    have hex : (Real.exp (-(Real.pi * (n : ℝ) * t / ((8 * m : ℕ) : ℝ))) : ℂ) =
        (Real.exp (-(Real.pi * (n : ℝ) / ((8 * m : ℕ) : ℝ)) * t) : ℂ) := by
      congr 2; ring
    rw [hex, mul_assoc]
  have hint0 : IntegrableOn (fun t : ℝ => (thetaR m t : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioi 0) := by
    have hsum_norm : Summable (fun n : ℕ => ∫ t : ℝ in Set.Ioi 0, ‖g n t‖) := by
      simp_rw [hg_int_norm]
      exact ((summable_anCoeff_rpow m hs).mul_left
        (((M : ℝ) / Real.pi) ^ s.re * Real.Gamma s.re)).congr fun n => by ring
    refine ⟨AEStronglyMeasurable.congr (aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun (N : ℕ) t => ∑ n ∈ Finset.range N, g n t)
        (fun N => Finset.aestronglyMeasurable_fun_sum _ fun n _ => hg_meas n)
        (by
          rw [ae_restrict_iff' measurableSet_Ioi]
          refine Filter.Eventually.of_forall fun t (ht : 0 < t) => ?_
          have hst : Summable (fun n : ℕ => g n t) := by
            refine Summable.of_norm <| ((summable_anCoeff_exp m
              (c := Real.pi * t / (M : ℝ)) (by positivity)).mul_right (t ^ (s.re -
                1))).congr fun n => ?_
            dsimp [g]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos ht,
              Complex.sub_re, Complex.one_re, show -(Real.pi * (n : ℝ) / (M : ℝ)) * t = -(Real.pi *
                t / (M : ℝ) * (n : ℝ)) by ring]; ring
          exact hst.hasSum.tendsto_sum_nat))
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using (hpoint t
          ht).symm), ?_⟩
    rw [hasFiniteIntegral_def]
    have hle_ae : ∀ t ∈ Set.Ioi (0 : ℝ), ‖(thetaR m t : ℂ) * (t : ℂ) ^ (s - 1)‖ₑ ≤ ∑' n : ℕ,
      ‖g n t‖ₑ := by
      intro t (ht : 0 < t); rw [hpoint t ht]
      have hst : Summable (fun n : ℕ => ‖g n t‖) :=
        ((summable_anCoeff_exp m (c := Real.pi * t / (M : ℝ)) (by positivity)).mul_right
          (t ^ (s.re - 1))).congr fun n => by
          dsimp [g]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos ht,
            Complex.sub_re, Complex.one_re,
            show -(Real.pi * (n : ℝ) / (M : ℝ)) * t = -(Real.pi * t / (M : ℝ) * (n : ℝ)) by ring]
          ring
      have hle := norm_tsum_le_tsum_norm hst
      rw [← ofReal_norm]
      calc ENNReal.ofReal ‖∑' n : ℕ, g n t‖ ≤ ENNReal.ofReal (∑' n : ℕ, ‖g n t‖) :=
          ENNReal.ofReal_le_ofReal hle
        _ = ∑' n : ℕ, ENNReal.ofReal ‖g n t‖ := ENNReal.ofReal_tsum_of_nonneg (fun _ =>
            norm_nonneg _) hst
        _ = ∑' n : ℕ, ‖g n t‖ₑ := tsum_congr fun n => ofReal_norm (g n t)
    refine lt_of_le_of_lt (MeasureTheory.setLIntegral_mono' measurableSet_Ioi hle_ae) ?_
    rw [MeasureTheory.lintegral_tsum fun n => (hg_meas n).enorm]
    exact hsum_lint.lt_top
  have hint1 : IntegrableOn (fun t : ℝ => (thetaR m t : ℂ) * (t : ℂ) ^ (1 - s)) (Set.Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 1).const_mul C₀).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (Complex.continuous_ofReal.comp_continuousOn
        ((thetaR_continuousOn hmp).mono fun t (ht : t ∈ Set.Ioi 1) =>
          Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)))).mul ?_
      intro t ht; have ht1 : (1 : ℝ) < t := ht
      exact (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by rw [Complex.ofReal_re]; linarith))).continuousWithinAt
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t (ht : 1 < t) => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hpow1 : t ^ ((1 - s).re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht.le (by simp [Complex.sub_re]; linarith)
      calc |thetaR m t| * t ^ ((1 - s).re) ≤ |thetaR m t| * 1 :=
            mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _)
        _ ≤ C₀ * Real.exp (-(Real.pi / (2 * (M : ℝ))) * t) := by rw [mul_one]; exact hdec t ht.le
  rw [mellinTheta_eq_Ioi_zero (fun u hu => thetaR_func_eq hm hu) hint0 hint1,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_tsum hg_meas hsum_lint]
  have hterm_eval : ∀ n : ℕ, (∫ t : ℝ in Set.Ioi 0, g n t) =
      (((16 * m) ^ 2 : ℕ) : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
        Complex.Gamma s * ((anCoeff m n : ℂ) * (n : ℂ) ^ (-s)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [g, anCoeff_zero]
    · have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcn : 0 < Real.pi * (n : ℝ) / (M : ℝ) := by positivity
      dsimp [g]
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_cpow hcn hs0]
      have hcfac : ((Real.pi * (n : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ (-s) =
          (((16 * m) ^ 2 : ℕ) : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * (n : ℂ) ^ (-s) := by
        have h16 : (0 : ℝ) < ((16 * m : ℕ) : ℝ) := by positivity
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hN_eq : (((16 * m) ^ 2 : ℕ) : ℂ) ^ (s / 2) = ((16 * m : ℕ) : ℂ) ^ s := by
          rw [Nat.cast_pow, Complex.cpow_def_of_ne_zero (pow_ne_zero 2 (by exact_mod_cast h16.ne')),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast h16.ne'),
            ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_log h16.le,
            ← Complex.ofReal_log (by positivity), Real.log_pow]
          congr 1; push_cast; ring
        have hprod : Real.pi * (n : ℝ) / (M : ℝ) =
            (2 * Real.pi / ((16 * m : ℕ) : ℝ)) * (n : ℝ) := by
          dsimp [M]; push_cast; field_simp; ring
        rw [hN_eq, hprod, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (by positivity) hnp.le, Complex.ofReal_natCast]
        congr 1
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (div_pos h2pi h16).ne'),
          Complex.cpow_def_of_ne_zero (by exact_mod_cast h16.ne'),
          Complex.cpow_def_of_ne_zero (by exact_mod_cast h2pi.ne'),
          ← Complex.exp_add, ← Complex.ofReal_log (div_pos h2pi h16).le,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log h16.le,
          show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log h2pi.le, Real.log_div h2pi.ne' h16.ne']
        congr 1; push_cast; ring
      rw [hcfac]; ring
  simp_rw [hterm_eval, tsum_mul_left, hasseWeilL_eq_tsum hm hs]

/-- Nonvanishing `mellinTheta (thetaR m) 1 ≠ 0` for all four `m ∈ {1, 5, 13, 65}`. -/
private lemma legendreSym_eval_of_pow (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2)
    (a v : ℤ) (hv : v = 0 ∨ v = 1 ∨ v = -1)
    (hpow : (a : ZMod p) ^ (p / 2) = (v : ZMod p)) : legendreSym p a = v := by
  have hep : (legendreSym p a : ZMod p) = (v : ZMod p) := (legendreSym.eq_pow p a).trans hpow
  have htri : legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
    by_cases h0 : (a : ZMod p) = 0
    · exact Or.inl (by simp [legendreSym, h0])
    · exact Or.inr (quadraticChar_dichotomy h0)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h; have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hge := (Fact.out : Nat.Prime p).two_le; omega
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  rcases htri with h | h <;> rcases hv with g | g
  · rw [h, g]
  · exfalso; rcases g with rfl | rfl <;> (rw [h] at hep; simp at hep)
  · exfalso; rcases h with h | h <;> (rw [h, g] at hep; simp at hep)
  · rcases h with h | h <;> rcases g with rfl | rfl
    · exact h
    · exfalso; rw [h] at hep
      exact h2 (by linear_combination hep)
    · exfalso; rw [h] at hep
      exact h2 (by linear_combination -hep)
    · exact h

private lemma leg5Z_eq (n : ℤ) : leg5Z n = jacobiSym n 5 := by
  have _hp : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hpow : ∀ (a v : ℤ), (a ^ 2 - v) % 5 = 0 →
      (a : ZMod 5) ^ (5 / 2) = (v : ZMod 5) := by
    intro a v hm
    rw [show (5 / 2 : ℕ) = 2 by norm_num, ← sub_eq_zero]
    have h0 : ((a ^ 2 - v : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (Int.dvd_of_emod_eq_zero hm)
    push_cast at h0; exact h0
  rw [jacobiSym.mod_left n 5, Nat.cast_ofNat]; unfold leg5Z
  have hm : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hm with h | h | h | h | h
  · simp only [h, jacobiSym_eq_legendre]; norm_num
  · simp only [h, jacobiSym_eq_legendre]; norm_num
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 5 (by norm_num) 2 (-1) (by norm_num)
      (hpow 2 (-1) (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 5 (by norm_num) 3 (-1) (by norm_num)
      (hpow 3 (-1) (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 5 (by norm_num) 4 1 (by norm_num)
      (hpow 4 1 (by norm_num))).symm

private lemma leg13Z_eq (n : ℤ) : leg13Z n = jacobiSym n 13 := by
  have _hp : Fact (Nat.Prime 13) := ⟨prime_thirteen⟩
  have hpow : ∀ (a v : ℤ), (a ^ 6 - v) % 13 = 0 →
      (a : ZMod 13) ^ (13 / 2) = (v : ZMod 13) := by
    intro a v hm
    rw [show (13 / 2 : ℕ) = 6 by norm_num, ← sub_eq_zero]
    have h0 : ((a ^ 6 - v : ℤ) : ZMod 13) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr (Int.dvd_of_emod_eq_zero hm)
    push_cast at h0; exact h0
  rw [jacobiSym.mod_left n 13, Nat.cast_ofNat]; unfold leg13Z
  have hm : n % 13 = 0 ∨ n % 13 = 1 ∨ n % 13 = 2 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 5 ∨ n % 13 =
    6 ∨ n % 13 = 7 ∨ n % 13 = 8 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 11 ∨ n % 13 = 12 := by omega
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp only [h, jacobiSym_eq_legendre]; norm_num
  · simp only [h, jacobiSym_eq_legendre]; norm_num
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 2 (-1) (by norm_num)
      (hpow 2 (-1) (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 3 1 (by norm_num)
      (hpow 3 1 (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 4 1 (by norm_num)
      (hpow 4 1 (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 5 (-1) (by norm_num)
      (hpow 5 (-1) (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 6 (-1) (by norm_num)
      (hpow 6 (-1) (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 7 (-1) (by norm_num)
      (hpow 7 (-1) (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 8 (-1) (by norm_num)
      (hpow 8 (-1) (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 9 1 (by norm_num)
      (hpow 9 1 (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 10 1 (by norm_num)
      (hpow 10 1 (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 11 (-1) (by norm_num)
      (hpow 11 (-1) (by norm_num))).symm
  · simp only [h, jacobiSym_eq_legendre]; norm_num
    exact (legendreSym_eval_of_pow 13 (by norm_num) 12 1 (by norm_num)
      (hpow 12 1 (by norm_num))).symm

private lemma psiM_re_of_primary (m : ℕ) {z : GaussianInt} (hz : IsPrimary z) :
    (psiM m z).re = (gPrimZ m z.re z.im : ℝ) := by
  unfold psiM chiM etaM gPrimZ
  rw [chi0_of_primary hz, leg5Z_eq, leg13Z_eq]
  have hval : (negIPow (z.im / 2) * gToC z).re =
      ((if z.im % 8 = 0 then z.re else if z.im % 8 = 2 then z.im
        else if z.im % 8 = 4 then -z.re else -z.im : ℤ) : ℝ) := by
    have hev := hz.2.1
    have h4 : (z.im / 2) % 4 = 0 ∨ (z.im / 2) % 4 = 1 ∨
        (z.im / 2) % 4 = 2 ∨ (z.im / 2) % 4 = 3 := by omega
    unfold negIPow
    rcases h4 with h | h | h | h <;>
      (have h8 : z.im % 8 = 2 * ((z.im / 2) % 4) := by omega
       rw [h] at h8; simp [h, h8, gToC])
  have heta : ((if 5 ∣ m then etaP 5 z else 1) * (if 13 ∣ m then etaP 13 z else 1)) =
      ((((if 5 ∣ m then jacobiSym (z.re ^ 2 + z.im ^ 2) 5 else 1) *
         (if 13 ∣ m then jacobiSym (z.re ^ 2 + z.im ^ 2) 13 else 1) : ℤ) : ℝ) : ℂ) := by
    unfold etaP; by_cases h5 : 5 ∣ m <;> by_cases h13 : 13 ∣ m <;> simp [h5, h13]
  set eR : ℝ := (((if 5 ∣ m then jacobiSym (z.re ^ 2 + z.im ^ 2) 5 else 1) *
    (if 13 ∣ m then jacobiSym (z.re ^ 2 + z.im ^ 2) 13 else 1) : ℤ) : ℝ)
  rw [heta, show negIPow (z.im / 2) * (eR : ℂ) * gToC z =
    (eR : ℂ) * (negIPow (z.im / 2) * gToC z) by ring, Complex.re_ofReal_mul, hval]
  dsimp only [eR]; push_cast; ring

private lemma headSum_eq_partial (m : ℕ) {R : ℕ} (hR : R % 2 = 1) :
    (∑ k ∈ Finset.range (R ^ 2),
      anCoeff m (k + 1) / ((k + 1 : ℕ) : ℝ) *
        Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ)))) =
    headSum m R := by
  let term : GaussianInt → ℝ := fun z =>
    (gPrimZ m z.re z.im : ℝ) / ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) *
      Real.exp (-(Real.pi * ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) / ((8 * m : ℕ) : ℝ)))
  have hlhs : (∑ k ∈ Finset.range (R ^ 2),
      anCoeff m (k + 1) / ((k + 1 : ℕ) : ℝ) *
        Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ)))) =
      ∑ z ∈ (Finset.range (R ^ 2)).biUnion (fun k => primFinset (k + 1)), term z := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (R ^ 2)) : Set ℕ)
        (fun k => primFinset (k + 1)) := fun k₁ _ k₂ _ hne =>
      Finset.disjoint_left.mpr fun z h1 h2 => hne <|
        Nat.succ.inj ((mem_primFinset.mp h1).1.symm.trans (mem_primFinset.mp h2).1)
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold anCoeff; rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases mem_primFinset.mp hz with ⟨hzn, hzp⟩
    have hnc : ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      rw [← gNormNat_cast, hzn]; norm_cast
    dsimp [term]; rw [psiM_re_of_primary m hzp, hnc]
  rw [hlhs]
  set U := (Finset.range (R ^ 2)).biUnion fun k => primFinset (k + 1)
  have hmemU : ∀ z : GaussianInt, z ∈ U ↔ IsPrimary z ∧ z.re ^ 2 + z.im ^ 2 ≤ (R : ℤ) ^ 2 := by
    intro z
    simp only [U, Finset.mem_biUnion, Finset.mem_range, mem_primFinset]
    constructor
    · rintro ⟨k, hk, hzn, hzp⟩
      refine ⟨hzp, ?_⟩
      rw [← gNormNat_cast, hzn]; exact_mod_cast (show k + 1 ≤ R ^ 2 by omega)
    · rintro ⟨hzp, hle⟩
      have hn0 : 0 < gNormNat z := Nat.pos_of_ne_zero fun h0 => by
        rw [gNormNat_eq_zero.mp h0] at hzp; have := hzp.1; simp at this
      have hnle : gNormNat z ≤ R ^ 2 := by
        have : (gNormNat z : ℤ) ≤ ((R ^ 2 : ℕ) : ℤ) := by rw [gNormNat_cast]; simpa using hle
        exact_mod_cast this
      exact ⟨gNormNat z - 1, by omega, by omega, hzp⟩
  -- Fold `U` onto `0 ≤ z.im` via `(z.re, z.im) ↔ (z.re, -z.im)`!
  have hterm_star : ∀ z : GaussianInt, z.im % 2 = 0 → term (star z) = term z := by
    intro z hze; dsimp [term]
    have hg : gPrimZ m (star z).re (star z).im = gPrimZ m z.re z.im := by
      unfold gPrimZ; simp only [Zsqrtd.re_star, Zsqrtd.im_star, neg_sq]
      congr 1
      have h8 : z.im % 8 = 0 ∨ z.im % 8 = 2 ∨ z.im % 8 = 4 ∨ z.im % 8 = 6 := by omega
      rcases h8 with h | h | h | h <;>
        (have hn : (-z.im) % 8 = (8 - z.im % 8) % 8 := by omega
         rw [h] at hn; simp [h, hn])
    simp only [Zsqrtd.re_star, Zsqrtd.im_star] at hg
    rw [congrArg ((↑) : ℤ → ℝ) hg]; simp only [neg_sq]
  unfold headSum rowSum
  rw [← Finset.sum_product']
  have hfold : (∑ z ∈ U, term z) =
      ∑ z ∈ U.filter (fun z => 0 ≤ z.im), (if z.im = 0 then 1 else 2 : ℝ) * term z := by
    have hpart := (Finset.sum_filter_add_sum_filter_not U (fun z : GaussianInt => 0 ≤
      z.im) term).symm
    rw [hpart]
    have hneg : (∑ z ∈ U.filter (fun z => ¬ 0 ≤ z.im), term z) =
        ∑ z ∈ U.filter (fun z => 0 ≤ z.im), (if z.im = 0 then 0 else 1 : ℝ) * term z := by
      simp_rw [ite_mul, zero_mul, one_mul]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_filter]
      refine Finset.sum_bij (fun z _ => star z) ?_ (fun _ _ _ _ h => star_injective h) ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, hmemU] at hz ⊢
        exact ⟨⟨isPrimary_star hz.1.1,
          by simp only [Zsqrtd.re_star, Zsqrtd.im_star, neg_sq]; exact hz.1.2⟩,
          by simp only [Zsqrtd.im_star]; omega,
          by simp only [Zsqrtd.im_star]; omega⟩
      · intro z hz
        simp only [Finset.mem_filter, hmemU] at hz
        exact ⟨star z, Finset.mem_filter.mpr ⟨(hmemU _).mpr ⟨isPrimary_star hz.1.1,
          by simp only [Zsqrtd.re_star, Zsqrtd.im_star, neg_sq]; exact hz.1.2⟩,
          by simp only [Zsqrtd.im_star]; omega⟩, star_star z⟩
      · intro z hz
        simp only [Finset.mem_filter, hmemU] at hz
        exact (hterm_star z hz.1.1.2.1).symm
    rw [hneg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [hfold]
  let P := (Finset.range (R / 2 + 1) ×ˢ Finset.range (R + 1)).filter fun ji : ℕ × ℕ =>
    ((2 * (ji.2 : ℤ) - (R : ℤ)) + 2 * (ji.1 : ℤ)) % 4 = 1 ∧
      (2 * (ji.2 : ℤ) - (R : ℤ)) ^ 2 + (2 * (ji.1 : ℤ)) ^ 2 ≤ (R : ℤ) ^ 2
  have hP : (∑ ji ∈ Finset.range (R / 2 + 1) ×ˢ Finset.range (R + 1),
      halfTerm m R (2 * (ji.2 : ℤ) - (R : ℤ)) (2 * (ji.1 : ℤ))) =
      ∑ ji ∈ P, halfTerm m R (2 * (ji.2 : ℤ) - (R : ℤ)) (2 * (ji.1 : ℤ)) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ji hji hnp => ?_
    have hc : ¬ (((2 * (ji.2 : ℤ) - (R : ℤ)) + 2 * (ji.1 : ℤ)) % 4 = 1 ∧
        (2 * (ji.2 : ℤ) - (R : ℤ)) ^ 2 + (2 * (ji.1 : ℤ)) ^ 2 ≤ (R : ℤ) ^ 2) := fun h =>
      hnp (Finset.mem_filter.mpr ⟨hji, h⟩)
    unfold halfTerm; rw [if_neg hc]
  rw [hP]; symm
  refine Finset.sum_bij (fun ji _ => (⟨2 * (ji.2 : ℤ) - (R : ℤ), 2 * (ji.1 : ℤ)⟩ : GaussianInt))
    ?_ ?_ ?_ ?_
  · intro ⟨j, i⟩ h
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    rw [Finset.mem_filter, hmemU]
    have hRZ : (R : ℤ) % 2 = 1 := by exact_mod_cast hR
    exact ⟨⟨⟨by dsimp; omega, by dsimp; omega, h.2.1⟩, h.2.2⟩, by dsimp; omega⟩
  · intro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
    have hr := congrArg Zsqrtd.re h; have hi := congrArg Zsqrtd.im h; dsimp at hr hi
    exact Prod.ext (by omega) (by omega)
  · intro z hz
    rw [Finset.mem_filter, hmemU] at hz
    rcases hz with ⟨⟨⟨h1, h2, h3⟩, hle⟩, him0⟩
    have hRZ : (R : ℤ) % 2 = 1 := by exact_mod_cast hR
    have habs_re : -(R : ℤ) ≤ z.re ∧ z.re ≤ (R : ℤ) := by
      exact ⟨by nlinarith [sq_nonneg z.im, sq_nonneg (z.re + (R : ℤ))],
        by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - (R : ℤ))]⟩
    have him_le : z.im ≤ (R : ℤ) := by nlinarith [sq_nonneg z.re]
    let i : ℕ := ((z.re + (R : ℤ)) / 2).toNat
    let j : ℕ := (z.im / 2).toNat
    have hi_eq : 2 * (i : ℤ) - (R : ℤ) = z.re := by dsimp [i]; omega
    have hj_eq : 2 * (j : ℤ) = z.im := by dsimp [j]; omega
    refine ⟨(j, i), ?_, by ext <;> simp [hi_eq, hj_eq]⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by rwa [hi_eq, hj_eq], by rwa [hi_eq, hj_eq]⟩
  · intro ⟨j, i⟩ h
    simp only [P, Finset.mem_filter] at h
    unfold halfTerm; rw [if_pos h.2]; dsimp [term]
    split_ifs <;> push_cast <;> ring

private lemma tail_le_bound {m R : ℕ} (hm : 1 ≤ m) (hR : 0 < R) :
    |∑' k : ℕ, anCoeff m (k + R ^ 2 + 1) / ((k + R ^ 2 + 1 : ℕ) : ℝ) *
        Real.exp (-(Real.pi * ((k + R ^ 2 + 1 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ)))| ≤
      (1 / (4 * (R : ℝ))) *
        Real.exp (-((4 : ℝ) / 5 * Real.pi * ((R ^ 2 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ))) *
        ((101 / 100 : ℝ) * (5 * ((8 * m : ℕ) : ℝ))) := by
  set M : ℕ := 8 * m
  have hM8 : 8 ≤ M := by dsimp [M]; omega
  set K : ℕ := R ^ 2
  have hKp : (0 : ℝ) < (K : ℝ) := by dsimp [K]; exact_mod_cast Nat.pow_pos hR
  let u : ℕ → ℝ := fun k =>
    anCoeff m (k + K + 1) / ((k + K + 1 : ℕ) : ℝ) *
      Real.exp (-(Real.pi * ((k + K + 1 : ℕ) : ℝ) / (M : ℝ)))
  let v : ℕ → ℝ := fun k =>
    (1 / (4 * (R : ℝ))) * Real.exp (-((4 : ℝ) / 5 * Real.pi * (K : ℝ) / (M : ℝ))) *
      (((normFinset (k + K + 1)).card : ℝ) *
        Real.exp (-(Real.pi * ((k + K + 1 : ℕ) : ℝ) / (5 * (M : ℝ)))))
  have huv : ∀ k : ℕ, |u k| ≤ v k := by
    intro k; dsimp [u, v]
    set n : ℕ := k + K + 1
    have hnK : (K : ℝ) ≤ (n : ℝ) := by dsimp [n]; exact_mod_cast (show K ≤ k + K + 1 by omega)
    have hnp : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hKp hnK
    rw [abs_mul, abs_div, abs_of_pos hnp, abs_of_pos (Real.exp_pos _)]
    have h1 : |anCoeff m n| / (n : ℝ) ≤ (1 / (4 * (R : ℝ))) * ((normFinset n).card : ℝ) := by
      have hsq : (R : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg R)]
        exact Real.sqrt_le_sqrt (by dsimp [K] at hnK; exact_mod_cast (show R ^ 2 ≤ n by omega))
      have hdiv : Real.sqrt (n : ℝ) / (n : ℝ) ≤ 1 / (R : ℝ) := by
        have : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
          have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnp).ne'
          rw [div_eq_div_iff hnp.ne' hs0, one_mul, Real.mul_self_sqrt hnp.le]
        rw [this]; exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hR) hsq
      calc |anCoeff m n| / (n : ℝ)
          ≤ ((1 / 4 : ℝ) * ((normFinset n).card : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (abs_anCoeff_le m n) hnp.le
        _ = (1 / 4 : ℝ) * ((normFinset n).card : ℝ) * (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * ((normFinset n).card : ℝ) * (1 / (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (1 / (4 * (R : ℝ))) * ((normFinset n).card : ℝ) := by ring
    have h2 : Real.exp (-(Real.pi * (n : ℝ) / (M : ℝ))) ≤
        Real.exp (-((4 : ℝ) / 5 * Real.pi * (K : ℝ) / (M : ℝ))) *
          Real.exp (-(Real.pi * (n : ℝ) / (5 * (M : ℝ)))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : (4 : ℝ) / 5 * Real.pi * (K : ℝ) / (M : ℝ) ≤
          (4 : ℝ) / 5 * Real.pi * (n : ℝ) / (M : ℝ) := by gcongr
      have hsp : Real.pi * (n : ℝ) / (M : ℝ) =
          (4 : ℝ) / 5 * Real.pi * (n : ℝ) / (M : ℝ) +
            Real.pi * (n : ℝ) / (5 * (M : ℝ)) := by ring
      linarith
    calc |anCoeff m n| / (n : ℝ) * Real.exp (-(Real.pi * (n : ℝ) / (M : ℝ)))
        ≤ ((1 / (4 * (R : ℝ))) * ((normFinset n).card : ℝ)) *
            (Real.exp (-((4 : ℝ) / 5 * Real.pi * (K : ℝ) / (M : ℝ))) *
              Real.exp (-(Real.pi * (n : ℝ) / (5 * (M : ℝ))))) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  -- Bound `∑' k, (normFinset (k+K+1)).card * exp(-π(k+K+1)/(5M)) ≤ (∑' a : ℤ, exp(-π a²/(5M)))²`!
  have h1d : Summable (fun a : ℤ => Real.exp (-(Real.pi * (a : ℝ) ^ 2 / (5 * (M : ℝ))))) := by
    have hs := summable_int_abs_mul_exp_neg_sq (c := Real.pi / (5 * (M : ℝ))) (d := 0)
      (by positivity)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun a => ?_) hs
    simp only [zero_mul, add_zero, show -(Real.pi * (a : ℝ) ^ 2 / (5 * (M : ℝ))) =
      -(Real.pi / (5 * (M : ℝ))) * (a : ℝ) ^ 2 by ring]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left (abs_nonneg _))
  have h2d : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(Real.pi * (p.1 : ℝ) ^ 2 / (5 * (M : ℝ)))) *
        Real.exp (-(Real.pi * (p.2 : ℝ) ^ 2 / (5 * (M : ℝ))))) :=
    Summable.mul_of_nonneg h1d h1d (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hcard_sum : ∀ F : Finset ℕ,
      (∑ k ∈ F, ((normFinset (k + K + 1)).card : ℝ) *
        Real.exp (-(Real.pi * ((k + K + 1 : ℕ) : ℝ) / (5 * (M : ℝ))))) ≤
      (101 / 100 : ℝ) * (5 * (M : ℝ)) := by
    intro F
    let emb : GaussianInt ↪ ℤ × ℤ := ⟨fun z => (z.re, z.im), fun z₁ z₂ h => by
      ext; exact congrArg Prod.fst h; exact congrArg Prod.snd h⟩
    have hdisj : Set.PairwiseDisjoint (↑F : Set ℕ)
        (fun k => (normFinset (k + K + 1)).map emb) := fun k₁ _ k₂ _ hne =>
      Finset.disjoint_left.mpr fun p h1 h2 => hne <| by
        simp only [Finset.mem_map, mem_normFinset] at h1 h2
        rcases h1 with ⟨z₁, hz₁, he₁⟩; rcases h2 with ⟨z₂, hz₂, he₂⟩
        have : z₁ = z₂ := emb.injective (he₁.trans he₂.symm)
        rw [this, hz₂] at hz₁; omega
    have hEq : (∑ k ∈ F, ((normFinset (k + K + 1)).card : ℝ) *
        Real.exp (-(Real.pi * ((k + K + 1 : ℕ) : ℝ) / (5 * (M : ℝ))))) =
        ∑ p ∈ F.biUnion (fun k => (normFinset (k + K + 1)).map emb),
          Real.exp (-(Real.pi * (p.1 : ℝ) ^ 2 / (5 * (M : ℝ)))) *
            Real.exp (-(Real.pi * (p.2 : ℝ) ^ 2 / (5 * (M : ℝ)))) := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_map]
      have ht : ∀ z ∈ normFinset (k + K + 1),
          Real.exp (-(Real.pi * (z.re : ℝ) ^ 2 / (5 * (M : ℝ)))) *
            Real.exp (-(Real.pi * (z.im : ℝ) ^ 2 / (5 * (M : ℝ)))) =
          Real.exp (-(Real.pi * ((k + K + 1 : ℕ) : ℝ) / (5 * (M : ℝ)))) := fun z hz => by
        rw [← Real.exp_add]; congr 1
        have hsq : (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 = ((k + K + 1 : ℕ) : ℝ) := by
          have : z.re ^ 2 + z.im ^ 2 = ((k + K + 1 : ℕ) : ℤ) := by
            rw [← gNormNat_cast, mem_normFinset.mp hz]
          exact_mod_cast this
        rw [← hsq]; ring
      symm
      refine (Finset.sum_congr rfl fun z hz => ht z hz).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hEq]
    refine le_trans (h2d.sum_le_tsum _ fun _ _ => by positivity) ?_
    rw [h2d.tsum_prod]
    simp_rw [tsum_mul_left]; rw [tsum_mul_right, ← sq]
    exact tsum_exp_neg_pi_div_five_mul_sq hM8
  have hsv_inner : Summable (fun k : ℕ => ((normFinset (k + K + 1)).card : ℝ) *
      Real.exp (-(Real.pi * ((k + K + 1 : ℕ) : ℝ) / (5 * (M : ℝ))))) :=
    summable_of_sum_le (fun _ => by positivity) hcard_sum
  have hsv : Summable v := hsv_inner.mul_left _
  have hsu : Summable (fun k : ℕ => |u k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) huv hsv
  calc |∑' k : ℕ, u k| ≤ ∑' k : ℕ, |u k| := by
        have hnb := norm_tsum_le_tsum_norm (f := u) (by simpa only [Real.norm_eq_abs] using hsu)
        simpa only [Real.norm_eq_abs] using hnb
    _ ≤ ∑' k : ℕ, v k := hsu.tsum_le_tsum huv hsv
    _ = (1 / (4 * (R : ℝ))) * Real.exp (-((4 : ℝ) / 5 * Real.pi * (K : ℝ) / (M : ℝ))) *
          (∑' k : ℕ, ((normFinset (k + K + 1)).card : ℝ) *
            Real.exp (-(Real.pi * ((k + K + 1 : ℕ) : ℝ) / (5 * (M : ℝ))))) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsv_inner.tsum_le_of_sum_le hcard_sum) (by positivity)

private lemma mellinTheta_one_eq {m : ℕ} (hmp : 0 < m) :
    mellinTheta (thetaR m) 1 =
      (((2 * ((8 * m : ℕ) : ℝ) / Real.pi) *
        ∑' k : ℕ, anCoeff m (k + 1) / ((k + 1 : ℕ) : ℝ) *
          Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ)))) : ℂ) := by
  set M : ℕ := 8 * m
  have hMp : 0 < M := by dsimp [M]; omega
  unfold mellinTheta
  have hone : ∀ t ∈ Set.Ioi (1 : ℝ),
      (thetaR m t : ℂ) * ((t : ℂ) ^ ((1 : ℂ) - 1) + (t : ℂ) ^ ((1 : ℂ) - 1)) =
      (2 : ℂ) * ((thetaR m t : ℝ) : ℂ) := fun t _ => by simp [sub_self]; ring
  have hiof : (∫ t : ℝ in Set.Ioi 1, (thetaR m t : ℂ)) =
      (((∫ t : ℝ in Set.Ioi 1, thetaR m t) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := thetaR m)
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hone,
    MeasureTheory.integral_const_mul, hiof]
  let g : ℕ → ℝ → ℝ := fun k t =>
    anCoeff m (k + 1) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ)) * t)
  have hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Set.Ioi 1)) := fun k =>
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hg_int : ∀ k : ℕ, Integrable (g k) (volume.restrict (Set.Ioi 1)) := fun k =>
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 1).const_mul _
  have hsum_norm : Summable (fun k : ℕ => ∫ t : ℝ in Set.Ioi 1, ‖g k t‖) := by
    have hev : ∀ k : ℕ, (∫ t : ℝ in Set.Ioi 1, ‖g k t‖) =
        ((M : ℝ) / Real.pi) * (|anCoeff m (k + 1)| / ((k + 1 : ℕ) : ℝ) *
          Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ)))) := fun k => by
      have hck : 0 < Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
      have hn : ∀ t : ℝ, ‖g k t‖ =
          |anCoeff m (k + 1)| * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ)) * t) :=
        fun t => by dsimp [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      simp_rw [hn]
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ioi_one hck]
      field_simp
    simp_rw [hev]
    refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_nat_add_iff 1).mpr (summable_anCoeff_exp m
        (c := Real.pi / (M : ℝ)) (by positivity))))
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hd : |anCoeff m (k + 1)| / ((k + 1 : ℕ) : ℝ) ≤ |anCoeff m (k + 1)| :=
      div_le_self (abs_nonneg _) h1
    rw [show -(Real.pi / (M : ℝ) * ((k + 1 : ℕ) : ℝ)) =
      -(Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
  have hsum_lint : (∑' k : ℕ, ∫⁻ t : ℝ in Set.Ioi 1, ‖g k t‖₊) ≠ ⊤ := by
    have heq : ∀ k : ℕ, (∫⁻ t : ℝ in Set.Ioi 1, ‖g k t‖₊) =
        ENNReal.ofReal (∫ t : ℝ in Set.Ioi 1, ‖g k t‖) := fun k => by
      rw [MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hg_int k)]; rfl
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ =>
      MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_ne_top
  have hpt : ∀ t ∈ Set.Ioi (1 : ℝ), thetaR m t = ∑' k : ℕ, g k t := by
    intro t (ht : 1 < t)
    unfold thetaR
    have hs : Summable (fun n : ℕ => anCoeff m n * Real.exp (-(Real.pi * (n : ℝ) * t / (M : ℝ)))) :=
      Summable.of_norm <| (summable_anCoeff_exp m
        (c := Real.pi * t / (M : ℝ)) (by positivity)).congr fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; congr 2; ring
    rw [hs.tsum_eq_zero_add, anCoeff_zero, zero_mul, zero_add]
    refine tsum_congr fun k => ?_; dsimp [g]; congr 2; ring
  have hIeq : (∫ t : ℝ in Set.Ioi 1, thetaR m t) = ((M : ℝ) / Real.pi) * ∑' k : ℕ, anCoeff m (k +
    1) / ((k + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ))) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt,
      MeasureTheory.integral_tsum hg_meas hsum_lint]
    have hev : ∀ k : ℕ, (∫ t : ℝ in Set.Ioi 1, g k t) = ((M : ℝ) / Real.pi) * (anCoeff m (k + 1) /
      ((k + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ)))) := fun k => by
      dsimp [g]; rw [MeasureTheory.integral_const_mul,
        integral_exp_neg_mul_Ioi_one (by positivity : 0 < Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ))]
      field_simp
    simp_rw [hev, tsum_mul_left]
  rw [hIeq]; push_cast; ring

private lemma mellinTheta_one_ne_zero_of_cert {m R : ℕ} {B : ℝ} {kt : ℕ} {rt : ℚ}
    (hm : 1 ≤ m) (hR : R % 2 = 1)
    (hhead : B < headSum m R)
    (hrt : 0 ≤ rt ∧ rt ≤ 1)
    (hxt : (kt : ℚ) + rt ≤ (4 : ℚ) / 5 * (31415 / 10000) * ((R ^ 2 : ℕ) : ℚ) / (8 * (m : ℚ)))
    (htail : (1 / (4 * (R : ℝ))) * (expNegHiQ kt rt : ℝ) *
        ((101 / 100 : ℝ) * (5 * ((8 * m : ℕ) : ℝ))) ≤ B) :
    mellinTheta (thetaR m) 1 ≠ 0 := by
  have hmp : 0 < m := by omega
  have hRp : 0 < R := by omega
  rw [mellinTheta_one_eq hmp]
  intro h0
  have hR0 : (2 * ((8 * m : ℕ) : ℝ) / Real.pi) *
      (∑' k : ℕ, anCoeff m (k + 1) / ((k + 1 : ℕ) : ℝ) *
        Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ)))) = 0 :=
    Complex.ofReal_injective (by simpa using h0)
  have hfac : 0 < 2 * ((8 * m : ℕ) : ℝ) / Real.pi := by positivity
  let f : ℕ → ℝ := fun k =>
    anCoeff m (k + 1) / ((k + 1 : ℕ) : ℝ) *
      Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ)))
  have hsf : Summable f := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_nat_add_iff 1).mpr (summable_anCoeff_exp m
        (c := Real.pi / ((8 * m : ℕ) : ℝ)) (by positivity)))
    simp only [f, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k) : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    rw [show -(Real.pi / ((8 * m : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) = -(Real.pi * ((k + 1 : ℕ) : ℝ) /
      ((8 * m : ℕ) : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_pos k)) (Real.exp_pos _).le
  have hsplit : (∑' k : ℕ, f k) =
      (∑ k ∈ Finset.range (R ^ 2), f k) + ∑' k : ℕ, f (k + R ^ 2) :=
    (hsf.sum_add_tsum_nat_add (R ^ 2)).symm
  have hhd : B < ∑ k ∈ Finset.range (R ^ 2), f k := by
    dsimp [f]; rwa [headSum_eq_partial m hR]
  have hexp_le : Real.exp (-((4 : ℝ) / 5 * Real.pi * ((R ^ 2 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ))) ≤
      (expNegHiQ kt rt : ℝ) := by
    refine le_expNegHiQ kt rt hrt.1 hrt.2 ?_
    have h1 : (kt : ℝ) + (rt : ℝ) ≤
        (4 : ℝ) / 5 * (31415 / 10000) * ((R ^ 2 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ) := by
      have hx' : (((kt : ℚ) + rt : ℚ) : ℝ) ≤
          (((4 : ℚ) / 5 * (31415 / 10000) * ((R ^ 2 : ℕ) : ℚ) / (8 * (m : ℚ)) : ℚ) : ℝ) := by
        exact_mod_cast hxt
      convert hx' using 1 <;> (push_cast; ring)
    have h2 : (4 : ℝ) / 5 * (31415 / 10000) * ((R ^ 2 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ) ≤
        (4 : ℝ) / 5 * Real.pi * ((R ^ 2 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ) := by
      gcongr; exact pi_bracket.1.le
    exact le_trans h1 h2
  have htl : |∑' k : ℕ, f (k + R ^ 2)| ≤ B := by
    refine le_trans (by simpa only [f, add_assoc] using tail_le_bound hm hRp) ?_
    have hRnn : (0 : ℝ) ≤ 1 / (4 * (R : ℝ)) := by positivity
    have hMnn : (0 : ℝ) ≤ (101 / 100 : ℝ) * (5 * ((8 * m : ℕ) : ℝ)) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hRnn) hMnn) htail
  have hpos : 0 < ∑' k : ℕ, f k := by
    rw [hsplit]; linarith [(abs_le.mp htl).1]
  nlinarith [show (2 * ((8 * m : ℕ) : ℝ) / Real.pi) * (∑' k : ℕ, f k) = 0 from hR0]

private lemma mellinTheta_one_ne_zero {m : ℕ} (hm : IsTwistParam m) :
    mellinTheta (thetaR m) 1 ≠ 0 := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact mellinTheta_one_ne_zero_of_cert (R := 3) (B := 202 / 1000) (kt := 2) (rt := 41 / 50)
      (by norm_num) (by norm_num) (headSum_gt_1 expNegLoQ_le le_expNegHiQ)
      (by norm_num) (by norm_num) (by norm_num [expNegHiQ])
  · exact mellinTheta_one_ne_zero_of_cert (R := 7) (B := 335 / 1000) (kt := 3) (rt := 7 / 100)
      (by norm_num) (by norm_num) (headSum_gt_5 expNegLoQ_le le_expNegHiQ)
      (by norm_num) (by norm_num) (by norm_num [expNegHiQ])
  · exact mellinTheta_one_ne_zero_of_cert (R := 13) (B := 171 / 1000) (kt := 4) (rt := 2 / 25)
      (by norm_num) (by norm_num) (headSum_gt_13 expNegLoQ_le le_expNegHiQ)
      (by norm_num) (by norm_num) (by norm_num [expNegHiQ])
  · exact mellinTheta_one_ne_zero_of_cert (R := 31) (B := 205 / 1000) (kt := 4) (rt := 16 / 25)
      (by norm_num) (by norm_num) (headSum_gt_65 expNegLoQ_le le_expNegHiQ)
      (by norm_num) (by norm_num) (by norm_num [expNegHiQ])

private lemma quadruple_2_5_13_all_root_pos_rank_zero (i : Fin 4) :
    ¬ HasRootNumber (quadrupleCoeff 2 5 13 i) (-1) ∧
      ∀ r : ℕ, HasAnalyticRank (quadrupleCoeff 2 5 13 i) r → r = 0 := by
  have hcurve : ∀ {m : ℕ}, IsTwistParam m →
      ¬ HasRootNumber (2 * (m : ℤ) ^ 2) (-1) ∧
        ∀ r : ℕ, HasAnalyticRank (2 * (m : ℤ) ^ 2) r → r = 0 := fun hm =>
    no_neg_root_no_pos_rank (hasCompletedLFunction_twist hm)
      (hasseWeilL_two_ne_zero hm) (mellinTheta_one_ne_zero hm)
  fin_cases i
  · simpa [quadrupleCoeff] using hcurve (m := 1) (Or.inl rfl)
  · simpa [quadrupleCoeff] using hcurve (m := 5) (Or.inr (Or.inl rfl))
  · simpa [quadrupleCoeff] using hcurve (m := 13) (Or.inr (Or.inr (Or.inl rfl)))
  · convert hcurve (m := 65) (Or.inr (Or.inr (Or.inr rfl))) using 2 <;> norm_num [quadrupleCoeff]

end MO476863Proof

/-- Unconditional disproof of all three conjectures (1), (2), and (3) of MO 476863:
for the admissible triple `(k, k₁, k₂) = (2, 5, 13)`, all four elliptic curves
`E₀ : y² = x³ + 2 x`, `E₁ : y² = x³ + 50 x`, `E₂ : y² = x³ + 338 x`, and
`E₃ : y² = x³ + 8450 x` have global root number `+1` and analytic rank `0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476863.main) := by
  rintro (h1 | h2 | h3)
  · obtain ⟨i, hi⟩ := h1 2 5 13 MO476863Proof.validTriple_2_5_13
    exact (MO476863Proof.quadruple_2_5_13_all_root_pos_rank_zero i).1 hi
  · obtain ⟨i, r, hr, hodd⟩ := h2 2 5 13 MO476863Proof.validTriple_2_5_13
    rw [(MO476863Proof.quadruple_2_5_13_all_root_pos_rank_zero i).2 r hr] at hodd
    rcases hodd with ⟨k, hk⟩; omega
  · obtain ⟨i, r, hr, hpos⟩ := h3 2 5 13 MO476863Proof.validTriple_2_5_13
    rw [(MO476863Proof.quadruple_2_5_13_all_root_pos_rank_zero i).2 r hr] at hpos
    exact Nat.lt_irrefl 0 hpos
