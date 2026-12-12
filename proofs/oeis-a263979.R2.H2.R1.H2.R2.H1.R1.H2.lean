import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
Between close endpoints on the critical line (`0 ≤ l < r ≤ 8192`, `r - l ≤ 1 / 16`),
a negative real part of `P(1/2 + i l) * conj(P(1/2 + i r))` implies a zero of
`P(s) = ζ(s) * L(s, χ₄)` on `(l, r)`.

We form the completed product `F(t) = Λ(1/2 + i t) * 4^(i t / 2) * Λ(1/2 + i t, χ₄)`,
which is continuous and real-valued on `ℝ` by the functional equations and Schwarz reflection.
Legendre's duplication formula collapses the Gamma factor to a positive real scalar times
`π^(-i t) * Γ(1/2 + i t)`, whose phase shift over `[l, r]` lies strictly inside `(-π/2, π/2)`
by shifting `Γ` up by `N = 10^13` via `Gamma_add_one` and bounding the integral remainder.
Thus `F(l)` and `F(r)` have opposite signs, giving a zero in `(l, r)` by IVT.
-/

namespace OMA.A

open Complex Real Finset MeasureTheory Filter Topology

noncomputable abbrev d : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma q1 (x : ZMod 4) : d x = ((ZMod.χ₄ x : ℤ) : ℂ) := rfl

lemma q2 : d.Odd := by
  change d (-1 : ZMod 4) = -1
  have h : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  rw [h, q1]
  norm_num [ZMod.χ₄]

lemma q117 : d⁻¹ = d := by
  symm
  refine eq_inv_of_mul_eq_one_left ?_
  ext x
  rw [MulChar.mul_apply, MulChar.one_apply x.isUnit]
  fin_cases x
  · change d (1 : ZMod 4) * d (1 : ZMod 4) = 1
    rw [q1]; norm_num [ZMod.χ₄]
  · change d (3 : ZMod 4) * d (3 : ZMod 4) = 1
    rw [q1]; norm_num [ZMod.χ₄]

lemma q106 (x : ZMod 4) : starRingEnd ℂ (d x) = d x := by
  rw [q1, map_intCast]

lemma q92 : d.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have q172 : d.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level d
  have q246 : d.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero d
  have q212 : d.conductor ≤ 4 := Nat.le_of_dvd (by decide) q172
  have q247 : d.conductor ≠ 1 := by
    intro h1
    have q167 : d = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
    have q3 : d (-1 : ZMod 4) = 1 := by
      rw [q167]
      exact MulChar.one_apply (isUnit_one.neg)
    have j : d (-1 : ZMod 4) = -1 := q2
    rw [q3] at j
    norm_num at j
  have q248 : d.conductor ≠ 2 := by
    intro h2
    have q209 : d.FactorsThrough 2 := h2 ▸ DirichletCharacter.factorsThrough_conductor d
    obtain ⟨q254, ψ, hψ⟩ := q209
    have q222 : ψ = 1 := by
      ext x
      have hx : x = 1 := Subsingleton.elim x 1
      subst hx
      simp
    rw [q222, map_one] at hψ
    have q3 : d (-1 : ZMod 4) = 1 := by
      rw [hψ]
      exact MulChar.one_apply isUnit_one.neg
    have j : d (-1 : ZMod 4) = -1 := q2
    rw [q3] at j
    norm_num at j
  interval_cases h : d.conductor <;> simp_all

lemma q94 : DirichletCharacter.rootNumber d = 1 := by
  rw [DirichletCharacter.rootNumber, if_neg q2.not_even, pow_one]
  have q144 : gaussSum d ZMod.stdAddChar = 2 * I := by
    rw [gaussSum, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    have h0 : d (0 : ZMod 4) = 0 := by simp [q1, ZMod.χ₄]
    have h1 : d (1 : ZMod 4) = 1 := by simp [q1, ZMod.χ₄]
    have h2 : d (2 : ZMod 4) = 0 := by simp [q1, ZMod.χ₄]
    have h3 : d (3 : ZMod 4) = -1 := by simp [q1, ZMod.χ₄]
    have q4 : ZMod.stdAddChar (1 : ZMod 4) = I := by
      have := ZMod.stdAddChar_coe (N := 4) 1
      simpa [show (1 : ℤ) = 1 from rfl] using
        this.trans (by
          rw [show (2 : ℂ) * π * I * (1 : ℤ) / (4 : ℕ) = (π / 2 : ℂ) * I by push_cast; ring]
          exact Complex.exp_pi_div_two_mul_I)
    have q215 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
      have := ZMod.stdAddChar_coe (N := 4) 3
      simpa [show ((3 : ℤ) : ZMod 4) = (3 : ZMod 4) by decide] using
        this.trans (by
          rw [show (2 : ℂ) * π * I * (3 : ℤ) / (4 : ℕ) = (π : ℂ) * I + (π / 2 : ℂ) * I by
            push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
          ring)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [h0, h1, h2, h3, q4, q215]
    ring
  have h4 : ((4 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.sqrt_eq_rpow]
    norm_num
  rw [q144, h4]
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

lemma q51 {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ s)) :
    DifferentiableAt ℂ (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) s := by
  have hc := hf.hasDerivAt
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv f (starRingEnd ℂ s))) ?_
  rw [hasDerivAt_iff_tendsto_slope_zero] at hc ⊢
  have q69 : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have q179 : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (q69.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have q49 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      simp [Set.mem_compl_singleton_iff, q49]
  have q158 := (q69.continuousAt.tendsto.comp (hc.comp q179))
  refine q158.congr (fun t => ?_)
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  have q20 : starRingEnd ℂ (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  congr 1
  · have q214 : (π : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_pos.ne
    have q79 := Complex.cpow_conj (π : ℂ) (-s / 2) q214
    rw [Complex.conj_ofReal] at q79
    simpa [map_div₀, map_neg, q20] using q79
  · rw [show (starRingEnd ℂ s) / 2 = starRingEnd ℂ (s / 2) by simp [map_div₀, q20],
      Complex.Gamma_conj]

lemma q87 {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have q50 : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow q50, zeta_eq_tsum_one_div_nat_cpow hs]
  change (∑' n : ℕ, 1 / (n : ℂ) ^ (starRingEnd ℂ s)) = Complex.conjCLE (∑' n : ℕ, 1 / (n : ℂ) ^ s)
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr (fun n => ?_)
  change 1 / (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ (1 / (n : ℂ) ^ s)
  rw [map_div₀, map_one]
  congr 1
  by_cases hn : n = 0
  · subst hn
    have q9 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
    have q184 : starRingEnd ℂ s ≠ 0 := by intro h0; apply q9; exact (map_eq_zero _).mp h0
    simp [Complex.zero_cpow q9, Complex.zero_cpow q184]
  · have q37 : ((n : ℂ)).arg ≠ π := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_pos.ne
    simpa [map_natCast] using Complex.cpow_conj (n : ℂ) s q37

lemma LFunction_chi_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction d (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction d s) := by
  have q50 : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [DirichletCharacter.LFunction_eq_LSeries d q50, DirichletCharacter.LFunction_eq_LSeries d hs,
    LSeries, LSeries]
  change (∑' n : ℕ, LSeries.term (fun k => d k) (starRingEnd ℂ s) n) =
    Complex.conjCLE (∑' n : ℕ, LSeries.term (fun k => d k) s n)
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, ↓reduceIte]
    change d n / (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ (d n / (n : ℂ) ^ s)
    rw [map_div₀, q106]
    congr 1
    have q37 : ((n : ℂ)).arg ≠ π := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_pos.ne
    simpa [map_natCast] using Complex.cpow_conj (n : ℂ) s q37

lemma q86 :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have q157 : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have q213 : IsPathConnected U := ⟨(2 : ℂ), q157, fun x hx => by
    suffices JoinedIn U x 2 from this.symm
    have q42 : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
        JoinedIn U a b := by
      intro a b q46
      refine ⟨⟨⟨fun t => (1 - (t : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b, by fun_prop⟩,
        by simp, by simp⟩, fun t => q46 t.1 t.2⟩
    by_cases q48 : x.im = 0
    · let y : ℂ := x + I
      have q219 : JoinedIn U x y := q42 x y (fun t ht => by
        refine ⟨?_, ?_⟩
        · show 0 < ((1 - (t : ℂ)) * x + (t : ℂ) * y).re
          have : ((1 - (t : ℂ)) * x + (t : ℂ) * y).re = x.re := by simp [y]; ring
          rw [this]; exact hx.1
        · intro h1
          have q24 : ((1 - (t : ℂ)) * x + (t : ℂ) * y).re = 1 := by rw [h1]; simp
          have q75 : ((1 - (t : ℂ)) * x + (t : ℂ) * y).im = 0 := by rw [h1]; simp
          have q190 : x.re = 1 := by
            have : ((1 - (t : ℂ)) * x + (t : ℂ) * y).re = x.re := by simp [y]; ring
            linarith
          exact hx.2 (Complex.ext q190 q48))
      have q220 : JoinedIn U y 2 := q42 y 2 (fun t ht => by
        refine ⟨?_, ?_⟩
        · show 0 < ((1 - (t : ℂ)) * y + (t : ℂ) * 2).re
          have q24 : ((1 - (t : ℂ)) * y + (t : ℂ) * 2).re = (1 - t) * x.re + 2 * t := by
            simp [y]; ring
          rw [q24]
          have i : 0 < x.re := hx.1
          have h1 : 0 ≤ (1 - t) * x.re := mul_nonneg (by linarith [ht.2]) i.le
          by_cases q : t = 0
          · subst q; linarith
          · have : 0 < 2 * t := by
              have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm q)
              linarith
            linarith
        · intro h1
          have q75 : ((1 - (t : ℂ)) * y + (t : ℂ) * 2).im = 0 := by rw [h1]; simp
          have q10 : t = 1 := by
            have : ((1 - (t : ℂ)) * y + (t : ℂ) * 2).im = 1 - t := by simp [y, q48]
            linarith
          subst q10
          simp at h1)
      exact q219.trans q220
    · exact q42 x 2 (fun t ht => by
        refine ⟨?_, ?_⟩
        · show 0 < ((1 - (t : ℂ)) * x + (t : ℂ) * 2).re
          have q24 : ((1 - (t : ℂ)) * x + (t : ℂ) * 2).re = (1 - t) * x.re + 2 * t := by
            simp; ring
          rw [q24]
          have i : 0 < x.re := hx.1
          have h1 : 0 ≤ (1 - t) * x.re := mul_nonneg (by linarith [ht.2]) i.le
          by_cases q : t = 0
          · subst q; linarith
          · have : 0 < 2 * t := by
              have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm q)
              linarith
            linarith
        · intro h1
          have q75 : ((1 - (t : ℂ)) * x + (t : ℂ) * 2).im = 0 := by rw [h1]; simp
          have q33 : (1 - t) * x.im = 0 := by
            have : ((1 - (t : ℂ)) * x + (t : ℂ) * 2).im = (1 - t) * x.im := by simp
            linarith
          rcases mul_eq_zero.mp q33 with q10 | hxim
          · have : t = 1 := by linarith
            subst this
            simp at h1
          · exact q48 hxim)⟩
  exact q213.isConnected.isPreconnected

lemma q89 {s : ℂ} (hs : 0 < s.re) (q4 : s ≠ 1) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have q61 : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf : AnalyticOnNhd ℂ completedRiemannZeta U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) q61
    have q45 : 0 < z.re := hz.1
    have q15 : z ≠ 0 := by intro h0; rw [h0] at q45; norm_num at q45
    exact (differentiableAt_completedZeta q15 hz.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (completedRiemannZeta (starRingEnd ℂ z))) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) q61
    have q45 : 0 < z.re := hz.1
    have q15 : starRingEnd ℂ z ≠ 0 := by
      intro h0
      have : z.re = 0 := by simpa using congrArg Complex.re h0
      linarith
    have q221 : starRingEnd ℂ z ≠ 1 := by
      intro h1
      apply hz.2
      have := congrArg (starRingEnd ℂ) h1
      simpa using this
    exact (q51 (differentiableAt_completedZeta q15 q221)).differentiableWithinAt
  have q47 : (fun z => starRingEnd ℂ (completedRiemannZeta (starRingEnd ℂ z))) =ᶠ[𝓝 (2 : ℂ)]
      completedRiemannZeta := by
    have q32 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [q32.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have q15 : z ≠ 0 := by intro h0; rw [h0] at hz; norm_num at hz
    have q191 : starRingEnd ℂ z ≠ 0 := by
      intro h0
      have : z.re = 0 := by simpa using congrArg Complex.re h0
      linarith
    have q21 : Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have q39 : Gammaℝ (starRingEnd ℂ z) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using (by linarith : (0 : ℝ) < z.re))
    have h1 := riemannZeta_def_of_ne_zero q15
    have h2 := riemannZeta_def_of_ne_zero q191
    have h3 := q87 hz
    have q12 : completedRiemannZeta z = riemannZeta z * Gammaℝ z := by
      rw [h1, div_mul_cancel₀ _ q21]
    have q13 : completedRiemannZeta (starRingEnd ℂ z) =
        riemannZeta (starRingEnd ℂ z) * Gammaℝ (starRingEnd ℂ z) := by
      rw [h2, div_mul_cancel₀ _ q39]
    rw [q13, h3, Gammaℝ_conj, ← map_mul, ← q12, Complex.conj_conj]
  have o := hg.eqOn_of_preconnected_of_eventuallyEq hf q86
    ⟨by norm_num, by norm_num⟩ q47
  have q180 : s ∈ U := ⟨hs, q4⟩
  have q41 := congrArg (starRingEnd ℂ) (o q180)
  simpa using q41

lemma q88 (s : ℂ) :
    DirichletCharacter.completedLFunction d (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.completedLFunction d s) := by
  have q16 : d ≠ 1 := by
    intro h1
    have q3 : d (-1 : ZMod 4) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
    have j : d (-1 : ZMod 4) = -1 := q2
    rw [q3] at j
    norm_num at j
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction d) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (DirichletCharacter.differentiableAt_completedLFunction d z
        (Or.inr (by decide)) (Or.inr q16)).differentiableWithinAt) isOpen_univ
  have hg : AnalyticOnNhd ℂ
      (fun z => starRingEnd ℂ (DirichletCharacter.completedLFunction d (starRingEnd ℂ z)))
      Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (q51
        (DirichletCharacter.differentiableAt_completedLFunction d (starRingEnd ℂ z)
          (Or.inr (by decide)) (Or.inr q16))).differentiableWithinAt) isOpen_univ
  have q47 : (fun z => starRingEnd ℂ (DirichletCharacter.completedLFunction d (starRingEnd ℂ z))) =ᶠ[𝓝 (2 : ℂ)]
      DirichletCharacter.completedLFunction d := by
    have q32 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [q32.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have q210 : DirichletCharacter.gammaFactor d z = Gammaℝ (z + 1) := q2.gammaFactor_def z
    have q174 : DirichletCharacter.gammaFactor d (starRingEnd ℂ z) =
        Gammaℝ (starRingEnd ℂ z + 1) := q2.gammaFactor_def (starRingEnd ℂ z)
    have q21 : Gammaℝ (z + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have q39 : Gammaℝ (starRingEnd ℂ z + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor d z (Or.inr (by decide))
    have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor d (starRingEnd ℂ z)
      (Or.inr (by decide))
    rw [q210] at h1
    rw [q174] at h2
    have q12 : DirichletCharacter.completedLFunction d z =
        DirichletCharacter.LFunction d z * Gammaℝ (z + 1) := by
      rw [h1, div_mul_cancel₀ _ q21]
    have q13 : DirichletCharacter.completedLFunction d (starRingEnd ℂ z) =
        DirichletCharacter.LFunction d (starRingEnd ℂ z) * Gammaℝ (starRingEnd ℂ z + 1) := by
      rw [h2, div_mul_cancel₀ _ q39]
    have q145 : Gammaℝ (starRingEnd ℂ z + 1) = starRingEnd ℂ (Gammaℝ (z + 1)) := by
      have : starRingEnd ℂ z + 1 = starRingEnd ℂ (z + 1) := by simp
      rw [this, Gammaℝ_conj]
    rw [q13, LFunction_chi_conj_of_one_lt_re hz, q145, ← map_mul, ← q12, Complex.conj_conj]
  have o := hg.eqOn_of_preconnected_of_eventuallyEq hf isPreconnected_univ (Set.mem_univ 2) q47
  have q41 := congrArg (starRingEnd ℂ) (o (Set.mem_univ s))
  simpa using q41

noncomputable def F (t : ℝ) : ℂ :=
  completedRiemannZeta ⟨1 / 2, t⟩ *
    ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction d ⟨1 / 2, t⟩)

lemma F_im_eq_zero (t : ℝ) : (F t).im = 0 := by
  let s : ℂ := ⟨1 / 2, t⟩
  have q77 : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext <;> simp [s]; norm_num
  have q44 : 0 < s.re := by simp [s]
  have q4 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num [s] at this
  have q99 : starRingEnd ℂ (completedRiemannZeta s) = completedRiemannZeta s := by
    rw [← q89 q44 q4, ← q77, completedRiemannZeta_one_sub]
  have q150 : (4 : ℂ).arg ≠ π := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.pi_pos.ne
  have q136 : starRingEnd ℂ ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2)) =
      (4 : ℂ) ^ (-(⟨0, t⟩ : ℂ) / 2) := by
    have hc := Complex.cpow_conj (4 : ℂ) ((⟨0, t⟩ : ℂ) / 2) q150
    have q195 : starRingEnd ℂ (4 : ℂ) = (4 : ℂ) := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have q20 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [q195] at hc
    rw [← hc]
    congr 1
    rw [map_div₀, q20]
    congr 1
    apply Complex.ext <;> simp
  have q148 : s - 1 / 2 = (⟨0, t⟩ : ℂ) := by
    apply Complex.ext <;> simp [s]
  have q124 :
      starRingEnd ℂ ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction d s) =
        (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction d s := by
    rw [map_mul, q136, ← q88 s, ← q77,
      q92.completedLFunction_one_sub s, q94, q117, mul_one, q148,
      show ((4 : ℕ) : ℂ) = (4 : ℂ) by norm_num, ← mul_assoc,
      ← Complex.cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0)]
    congr 2
    ring
  have q119 : starRingEnd ℂ (F t) = F t := by
    unfold F
    change starRingEnd ℂ (completedRiemannZeta s *
      ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction d s)) = _
    rw [map_mul, q99, q124]
  exact Complex.conj_eq_iff_im.mp q119

lemma q95 : Continuous F := by
  have q16 : d ≠ 1 := by
    intro h1
    have q3 : d (-1 : ZMod 4) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
    have j : d (-1 : ZMod 4) = -1 := q2
    rw [q3] at j
    norm_num at j
  have q70 : Continuous (fun t : ℝ => (⟨1 / 2, t⟩ : ℂ)) := by
    have o : (fun t : ℝ => (⟨1 / 2, t⟩ : ℂ)) = fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I := by
      ext t; apply Complex.ext <;> simp
    rw [o]; fun_prop
  have q146 : Continuous (fun t : ℝ => (⟨0, t⟩ : ℂ)) := by
    have o : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) * I := by
      ext t; apply Complex.ext <;> simp
    rw [o]; fun_prop
  have h1 : Continuous (fun t : ℝ => completedRiemannZeta ⟨1 / 2, t⟩) := by
    rw [continuous_iff_continuousAt]
    intro t
    have q9 : (⟨1 / 2, t⟩ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have q4 : (⟨1 / 2, t⟩ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    exact (differentiableAt_completedZeta q9 q4).continuousAt.comp q70.continuousAt
  have h2 : Continuous (fun t : ℝ => (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2)) :=
    Continuous.cpow continuous_const (q146.div_const 2) (fun _ => Or.inl (by norm_num))
  have h3 : Continuous (fun t : ℝ => DirichletCharacter.completedLFunction d ⟨1 / 2, t⟩) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (DirichletCharacter.differentiableAt_completedLFunction d ⟨1 / 2, t⟩
      (Or.inr (by decide)) (Or.inr q16)).continuousAt.comp q70.continuousAt
  exact h1.mul (h2.mul h3)

noncomputable def G (t : ℝ) : ℂ :=
  (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma ⟨1 / 2, t⟩

lemma P_eq_F_div_G (t : ℝ) :
    riemannZeta ⟨1 / 2, t⟩ * DirichletCharacter.LFunction d ⟨1 / 2, t⟩ =
      F t / (((Real.sqrt 2 / Real.sqrt π : ℝ) : ℂ) * G t) := by
  let s : ℂ := ⟨1 / 2, t⟩
  have q9 : s ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [s] at this
  rw [riemannZeta_def_of_ne_zero q9,
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor d s (Or.inr (by decide)),
    q2.gammaFactor_def s]
  have q151 : (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) = (2 : ℂ) ^ (⟨0, t⟩ : ℂ) := by
    rw [show (4 : ℂ) = ((2 : ℝ) : ℂ) ^ (2 : ℕ) by norm_num,
      Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℝ) : ℂ) ^ (2 : ℕ) ≠ 0),
      Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    have w : Complex.log (((2 : ℝ) : ℂ) ^ (2 : ℕ)) = 2 * Complex.log (2 : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)),
        Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [w]
    ring
  have q168 : (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have q38 : (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * (Gammaℝ s * Gammaℝ (s + 1)) =
      ((Real.sqrt 2 / Real.sqrt π : ℝ) : ℂ) * G t := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def,
      show (s + 1) / 2 = s / 2 + 1 / 2 by ring,
      show -(s + 1) / 2 = -(s / 2 + 1 / 2) by ring]
    have q72 := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show 2 * (s / 2) = s by ring] at q72
    have q31 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have q149 : (2 : ℂ) ≠ 0 := by norm_num
    have q114 : (π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s / 2 + 1 / 2)) * (Real.sqrt π : ℂ) =
        ((Real.sqrt π)⁻¹ : ℝ) * (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) := by
      have q116 : (Real.sqrt π : ℂ) = (π : ℂ) ^ (1 / 2 : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
        norm_num
      have q102 : (((Real.sqrt π)⁻¹ : ℝ) : ℂ) = (π : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le,
          Complex.ofReal_cpow Real.pi_pos.le]
        norm_num
      rw [q116, q102, ← Complex.cpow_add _ _ q31, ← Complex.cpow_add _ _ q31,
        ← Complex.cpow_add _ _ q31]
      congr 1
      apply Complex.ext <;> simp [s] <;> ring
    have q118 : (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * (2 : ℂ) ^ (1 - s) = (Real.sqrt 2 : ℂ) := by
      rw [q151, ← Complex.cpow_add _ _ q149]
      have q173 : (⟨0, t⟩ : ℂ) + (1 - s) = (1 / 2 : ℂ) := by
        apply Complex.ext <;> simp [s] <;> ring
      rw [q173, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) *
          ((π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
            ((π : ℂ) ^ (-(s / 2 + 1 / 2)) * Complex.Gamma (s / 2 + 1 / 2)))
        = ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * (2 : ℂ) ^ (1 - s)) *
          ((π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s / 2 + 1 / 2)) * (Real.sqrt π : ℂ)) *
          Complex.Gamma s := by
            have : Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2) =
                Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt π : ℂ) := q72
            calc _ = (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) *
                ((π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s / 2 + 1 / 2))) *
                (Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) := by ring
              _ = (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) *
                ((π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s / 2 + 1 / 2))) *
                (Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt π : ℂ)) := by rw [this]
              _ = _ := by ring
      _ = (Real.sqrt 2 : ℂ) * ((((Real.sqrt π)⁻¹ : ℝ) : ℂ) * (π : ℂ) ^ (-(⟨0, t⟩ : ℂ))) *
          Complex.Gamma s := by rw [q118, q114]
      _ = ((Real.sqrt 2 / Real.sqrt π : ℝ) : ℂ) * G t := by
          unfold G
          dsimp [s]
          push_cast [div_eq_mul_inv]
          ring
  rw [← q38, F]
  change completedRiemannZeta s / Gammaℝ s * (DirichletCharacter.completedLFunction d s / Gammaℝ (s + 1)) =
    completedRiemannZeta s * ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction d s) /
      ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * (Gammaℝ s * Gammaℝ (s + 1)))
  have q177 : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have q178 : Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s]; norm_num)
  field_simp [q168, q177, q178]

lemma Gamma_add_nat_eq (s : ℂ) (hs : 0 < s.re) :
    ∀ n : ℕ, Complex.Gamma (s + n) = (∏ k ∈ Finset.range n, (s + k)) * Complex.Gamma s
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Complex.Gamma_add_one _ (by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith),
      Gamma_add_nat_eq s hs n, Finset.prod_range_succ]
    ring

lemma q96 {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (⟨a, t⟩ : ℂ) = (Real.sqrt (a ^ 2 + t ^ 2) : ℂ) *
      Complex.exp (I * (Real.arctan (t / a) : ℂ)) := by
  have q71 := Real.cos_arctan (t / a)
  have q43 := Real.sin_arctan (t / a)
  have q76 : 0 < a ^ 2 + t ^ 2 := by positivity
  have q14 : Real.sqrt (1 + (t / a) ^ 2) = Real.sqrt (a ^ 2 + t ^ 2) / a := by
    rw [show 1 + (t / a) ^ 2 = (a ^ 2 + t ^ 2) / a ^ 2 by field_simp,
      Real.sqrt_div q76.le, Real.sqrt_sq ha.le]
  rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    q71, q43, q14]
  have q17 : Real.sqrt (a ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr q76).ne'
  have q192 : 1 / (Real.sqrt (a ^ 2 + t ^ 2) / a) = a / Real.sqrt (a ^ 2 + t ^ 2) := by
    field_simp [ha.ne', q17]
  have q193 : t / a / (Real.sqrt (a ^ 2 + t ^ 2) / a) = t / Real.sqrt (a ^ 2 + t ^ 2) := by
    field_simp [ha.ne', q17]
  rw [q192, q193]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [q17]
  · simp [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [q17]

lemma q91 (y : ℝ) :
    ‖Complex.exp (I * (y : ℂ)) - 1‖ ≤ |y| := by
  have h1 : Complex.exp (I * (y : ℂ)) - 1 =
      Complex.exp (I * ((y / 2 : ℝ) : ℂ)) * (2 * I * (Real.sin (y / 2) : ℂ)) := by
    have q207 : Complex.exp (I * (y : ℂ)) =
        Complex.exp (I * ((y / 2 : ℝ) : ℂ)) * Complex.exp (I * ((y / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have q80 : (1 : ℂ) =
        Complex.exp (I * ((y / 2 : ℝ) : ℂ)) * Complex.exp (-(I * ((y / 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [q207]
    nth_rw 1 [q80]
    rw [← mul_sub]
    congr 1
    rw [mul_comm I, Complex.exp_mul_I, show -(↑(y / 2) * I) = (-(y / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [h1, norm_mul, norm_mul, norm_mul,
    show I * ((y / 2 : ℝ) : ℂ) = ((y / 2 : ℝ) : ℂ) * I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have q43 := Real.abs_sin_le_abs (x := y / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at q43
  linarith

lemma q90 {u : ℝ} (hu : 0 < u) :
    |Real.log u| ≤ |u - 1| + |u⁻¹ - 1| := by
  by_cases h1 : 1 ≤ u
  · have w : 0 ≤ Real.log u := Real.log_nonneg h1
    rw [abs_of_nonneg w, abs_of_nonneg (by linarith)]
    linarith [Real.log_le_sub_one_of_pos hu, abs_nonneg (u⁻¹ - 1)]
  · push_neg at h1
    have w : Real.log u ≤ 0 := Real.log_nonpos hu.le h1.le
    rw [abs_of_nonpos w, ← Real.log_inv]
    have q19 : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr h1.le
    have q212 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [abs_of_nonneg (by linarith : 0 ≤ u⁻¹ - 1)]
    linarith [abs_nonneg (u - 1)]

lemma q53 {y ε : ℝ} (hε : 0 < ε) :
    |y| ≤ ε / 2 + y ^ 2 / (2 * ε) := by
  have q14 : 0 ≤ (|y| - ε) ^ 2 := sq_nonneg _
  have q36 : |y| ^ 2 = y ^ 2 := sq_abs y
  have q194 : 0 < 2 * ε := by linarith
  have q164 : 2 * ε * |y| ≤ ε ^ 2 + y ^ 2 := by nlinarith
  have := (div_le_div_iff_of_pos_right q194).mpr q164
  have hl : 2 * ε * |y| / (2 * ε) = |y| := by field_simp [hε.ne']
  have hr : (ε ^ 2 + y ^ 2) / (2 * ε) = ε / 2 + y ^ 2 / (2 * ε) := by field_simp [hε.ne']
  linarith

lemma q6 (s : ℝ) (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (s - 1) = Real.Gamma s := by
  rw [Real.Gamma_eq_integral hs]

lemma q5 (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) :=
  Real.GammaIntegral_convergent hs

lemma q97 {N_r ε : ℝ} (hN : 10 ^ 13 ≤ N_r) (hε : 0 < ε) :
    ε + 1 / (2 * ε * N_r ^ 2) * ((N_r + 1 / 2 + 1) * (N_r + 1 / 2)) -
        1 / (ε * N_r) * (N_r + 1 / 2) + 1 / (2 * ε) +
        N_r ^ 2 / (2 * ε) / ((N_r - 1 / 2) * (N_r - 3 / 2)) -
        N_r / ε / (N_r - 1 / 2) + 1 / (2 * ε) =
    ε + (N_r + 3 / 4) / (2 * ε * N_r ^ 2) +
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) := by
  have h1 : 1 / (2 * ε * N_r ^ 2) * ((N_r + 1 / 2 + 1) * (N_r + 1 / 2)) -
      1 / (ε * N_r) * (N_r + 1 / 2) + 1 / (2 * ε) =
      (N_r + 3 / 4) / (2 * ε * N_r ^ 2) := by
    have q201 : N_r ≠ 0 := by linarith
    field_simp [q201, hε.ne']
    ring
  have h2 : N_r ^ 2 / (2 * ε) / ((N_r - 1 / 2) * (N_r - 3 / 2)) -
      N_r / ε / (N_r - 1 / 2) + 1 / (2 * ε) =
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) := by
    have ha : N_r - 1 / 2 ≠ 0 := by linarith
    have hb : N_r - 3 / 2 ≠ 0 := by linarith
    have hD : 2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2) ≠ 0 := by
      have : 0 < N_r - 1 / 2 := by linarith
      have : 0 < N_r - 3 / 2 := by linarith
      positivity
    apply mul_right_cancel₀ hD
    have q197 : N_r ^ 2 / (2 * ε) / ((N_r - 1 / 2) * (N_r - 3 / 2)) *
        (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) = N_r ^ 2 := by
      rw [div_div, show 2 * ε * ((N_r - 1 / 2) * (N_r - 3 / 2)) =
          2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2) by ring, div_mul_cancel₀ _ hD]
    have q198 : N_r / ε / (N_r - 1 / 2) *
        (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) = 2 * N_r * (N_r - 3 / 2) := by
      rw [div_div, show 2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2) =
          (ε * (N_r - 1 / 2)) * (2 * (N_r - 3 / 2)) by ring, ← mul_assoc,
          div_mul_cancel₀ _ (mul_ne_zero hε.ne' ha)]
      ring
    have q199 : 1 / (2 * ε) * (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) =
        (N_r - 1 / 2) * (N_r - 3 / 2) := by
      rw [show 2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2) =
          (2 * ε) * ((N_r - 1 / 2) * (N_r - 3 / 2)) by ring, ← mul_assoc,
          one_div_mul_cancel (mul_ne_zero (by norm_num) hε.ne'), one_mul]
    rw [add_mul, sub_mul, q197, q198, q199, div_mul_cancel₀ _ hD]
    ring
  linarith

lemma q93 {N_r t : ℝ} (hN : 10 ^ 13 ≤ N_r) (q : 0 ≤ t) (q10 : t ≤ 8192) :
    let ε : ℝ := 1 / 200000
    t * (ε + (N_r + 3 / 4) / (2 * ε * N_r ^ 2) +
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2))) ≤ 1 / 10 := by
  intro ε
  have hε : 0 < ε := by norm_num [ε]
  have e : 0 < N_r := by linarith
  have q234 : (N_r + 3 / 4) / (2 * ε * N_r ^ 2) ≤ 2 / (2 * ε * N_r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have q235 : (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) ≤
      2 / (2 * ε * N_r) := by
    have : 0 < N_r - 1 / 2 := by linarith
    have : 0 < N_r - 3 / 2 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have q134 : ε + (N_r + 3 / 4) / (2 * ε * N_r ^ 2) +
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) ≤ ε + 2 / (ε * N_r) := by
    have : 2 / (2 * ε * N_r) + 2 / (2 * ε * N_r) = 2 / (ε * N_r) := by
      field_simp [hε.ne', e.ne']; ring
    linarith
  have q241 : 2 / (ε * N_r) ≤ 2 / (ε * (10 ^ 13 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have q132 : 0 ≤ ε + (N_r + 3 / 4) / (2 * ε * N_r ^ 2) +
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) := by
    have : 0 < N_r - 1 / 2 := by linarith
    have : 0 < N_r - 3 / 2 := by linarith
    positivity
  calc t * _ ≤ 8192 * _ := mul_le_mul_of_nonneg_right q10 q132
    _ ≤ 8192 * (ε + 2 / (ε * (10 ^ 13 : ℝ))) :=
      mul_le_mul_of_nonneg_left (q134.trans (by linarith)) (by norm_num)
    _ ≤ 1 / 10 := by dsimp [ε]; norm_num

noncomputable def gN (N : ℕ) (t : ℝ) : ℂ :=
  ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ /
    (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ)

lemma q52 {N : ℕ} (hN : (10 ^ 13 : ℕ) ≤ N) {t : ℝ}
    (q : 0 ≤ t) (q10 : t ≤ 8192) :
    ‖gN N t - 1‖ ≤ 1 / 10 := by
  have q11 : (10 ^ 13 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have e : (0 : ℝ) < N := by linarith
  have q7 : 0 < Real.Gamma ((N : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have q27 : (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr q7.ne'
  have q59 : (0 : ℝ) < (⟨(N : ℝ) + 1 / 2, t⟩ : ℂ).re := by simp; linarith
  have q169 : Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ =
      ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) *
        ((x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1)) := by
    rw [Complex.Gamma_eq_integral q59, Complex.GammaIntegral]
  have q155 : (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) := by
    rw [← q6 ((N : ℝ) + 1 / 2) (by linarith)]
    exact (integral_ofReal (f := fun x : ℝ => Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1))).symm
  have q182 : ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ -
      (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ),
        ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) *
          (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1) := by
    rw [q169, ← integral_const_mul, q155]
    have q162 : IntegrableOn
        (fun x : ℝ => ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) *
          (((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1)))
        (Set.Ioi 0) :=
      (Complex.GammaIntegral_convergent q59).const_mul _
    have q163 : IntegrableOn
        (fun x : ℝ => ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ)) (Set.Ioi 0) :=
      (q5 ((N : ℝ) + 1 / 2) (by linarith)).ofReal
    rw [← integral_sub q162 q163]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have i : 0 < x := hx
    have q183 : ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * (x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1) =
        ((x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) *
          Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) := by
      have q18 : (⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1 =
          (((N : ℝ) + 1 / 2 - 1 : ℝ) : ℂ) + (⟨0, t⟩ : ℂ) := by
        apply Complex.ext <;> simp
      rw [q18, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr i.ne'),
        ← Complex.ofReal_cpow i.le,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr e.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr i.ne'),
        ← Complex.ofReal_log e.le, ← Complex.ofReal_log i.le]
      have q128 : Complex.exp ((Real.log N : ℂ) * -(⟨0, t⟩ : ℂ)) *
          Complex.exp ((Real.log x : ℂ) * (⟨0, t⟩ : ℂ)) =
          Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, Real.log_div i.ne' e.ne']
        congr 1
        apply Complex.ext <;> simp <;> ring
      calc Complex.exp ((Real.log N : ℂ) * -(⟨0, t⟩ : ℂ)) *
            (((x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) * Complex.exp ((Real.log x : ℂ) * (⟨0, t⟩ : ℂ)))
          = ((x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) *
              (Complex.exp ((Real.log N : ℂ) * -(⟨0, t⟩ : ℂ)) *
                Complex.exp ((Real.log x : ℂ) * (⟨0, t⟩ : ℂ))) := by ring
        _ = _ := by rw [q128]
    calc ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) *
          (((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1)) -
          ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ)
        = ((Real.exp (-x) : ℝ) : ℂ) *
            (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * (x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1)) -
          ((Real.exp (-x) : ℝ) : ℂ) * ((x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) *
            (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1) := by
            rw [q183]; push_cast; ring
  have q161 : gN N t - 1 =
      (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ -
        (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ)) / (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) := by
    unfold gN
    rw [sub_div, div_self q27]
  rw [q161, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q7, q182]
  rw [div_le_iff₀ q7]
  -- Pointwise upper bound using ε = 1 / 200000
  let ε : ℝ := 1 / 200000
  have hε : 0 < ε := by positivity
  let a0 : ℝ := (N : ℝ) + 1 / 2
  let v : ℝ → ℝ := fun x =>
    t * (ε * (Real.exp (-x) * x ^ (a0 - 1)) +
      (1 / (2 * ε * (N : ℝ) ^ 2)) * (Real.exp (-x) * x ^ (a0 + 2 - 1)) -
      (1 / (ε * (N : ℝ))) * (Real.exp (-x) * x ^ (a0 + 1 - 1)) +
      (1 / (2 * ε)) * (Real.exp (-x) * x ^ (a0 - 1)) +
      ((N : ℝ) ^ 2 / (2 * ε)) * (Real.exp (-x) * x ^ (a0 - 2 - 1)) -
      ((N : ℝ) / ε) * (Real.exp (-x) * x ^ (a0 - 1 - 1)) +
      (1 / (2 * ε)) * (Real.exp (-x) * x ^ (a0 - 1)))
  have q8 := q5 a0 (by dsimp [a0]; linarith)
  have q66 := q5 (a0 + 1) (by dsimp [a0]; linarith)
  have q67 := q5 (a0 + 2) (by dsimp [a0]; linarith)
  have q64 := q5 (a0 - 1) (by dsimp [a0]; linarith)
  have q65 := q5 (a0 - 2) (by dsimp [a0]; linarith)
  have q56 : IntegrableOn v (Set.Ioi 0) := by
    dsimp [v]
    exact ((((((q8.const_mul _).add (q67.const_mul _)).sub
      (q66.const_mul _)).add (q8.const_mul _)).add
      (q65.const_mul _)).sub (q64.const_mul _)).add (q8.const_mul _) |>.const_mul t
  have q81 : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖((Real.exp (-x) * x ^ (a0 - 1) : ℝ) : ℂ) *
        (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1)‖ ≤ v x := by
    intro x hx
    have i : 0 < x := hx
    have q57 : 0 ≤ Real.exp (-x) * x ^ (a0 - 1) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q57]
    have h1 := q91 (t * Real.log (x / N))
    rw [abs_mul, abs_of_nonneg q] at h1
    have h2 := q90 (div_pos i e)
    have h3 := q53 (y := x / N - 1) hε
    have h4 := q53 (y := (x / N)⁻¹ - 1) hε
    have q68 : |Real.log (x / N)| ≤
        ε + (x / N - 1) ^ 2 / (2 * ε) + ((N : ℝ) / x - 1) ^ 2 / (2 * ε) := by
      rw [inv_div] at h2 h4
      linarith
    have q188 : x ^ (a0 + 1 - 1) = x ^ (a0 - 1) * x := by
      rw [show a0 + 1 - 1 = (a0 - 1) + 1 by ring, Real.rpow_add i, Real.rpow_one]
    have q189 : x ^ (a0 + 2 - 1) = x ^ (a0 - 1) * x ^ 2 := by
      rw [show a0 + 2 - 1 = (a0 - 1) + 2 by ring, Real.rpow_add i, Real.rpow_two]
    have q186 : x ^ (a0 - 1 - 1) = x ^ (a0 - 1) / x := by
      rw [show a0 - 1 - 1 = (a0 - 1) - 1 by ring, Real.rpow_sub i, Real.rpow_one]
    have q187 : x ^ (a0 - 2 - 1) = x ^ (a0 - 1) / x ^ 2 := by
      rw [show a0 - 2 - 1 = (a0 - 1) - 2 by ring, Real.rpow_sub i, Real.rpow_two]
    have q206 : v x = Real.exp (-x) * x ^ (a0 - 1) *
        (t * (ε + (x / N - 1) ^ 2 / (2 * ε) + ((N : ℝ) / x - 1) ^ 2 / (2 * ε))) := by
      dsimp [v]
      rw [q188, q189, q186, q187]
      field_simp [e.ne', i.ne', hε.ne']
      ring
    rw [q206]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left q68 q)) q57
  have q113 : ‖∫ x in Set.Ioi (0 : ℝ),
      ((Real.exp (-x) * x ^ (a0 - 1) : ℝ) : ℂ) *
        (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1)‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), v x := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ q56 measurableSet_Ioi q81
    have q111 : IntegrableOn
        (fun x : ℝ => ((Real.exp (-x) * x ^ (a0 - 1) : ℝ) : ℂ) *
          (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1)) (Set.Ioi 0) := by
      refine q56.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_exp.measurable.comp measurable_neg).mul
            ((continuous_id.rpow_const fun _ => Or.inr (by dsimp [a0]; linarith)).measurable))).mul
          ((Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul (Real.measurable_log.comp (measurable_id.div_const _)))))).sub
            measurable_const)).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact q81 x hx
    exact q111.norm
  have q112 : ∫ x in Set.Ioi (0 : ℝ), v x =
      t * (ε * Real.Gamma a0 +
        (1 / (2 * ε * (N : ℝ) ^ 2)) * Real.Gamma (a0 + 2) -
        (1 / (ε * (N : ℝ))) * Real.Gamma (a0 + 1) +
        (1 / (2 * ε)) * Real.Gamma a0 +
        ((N : ℝ) ^ 2 / (2 * ε)) * Real.Gamma (a0 - 2) -
        ((N : ℝ) / ε) * Real.Gamma (a0 - 1) +
        (1 / (2 * ε)) * Real.Gamma a0) := by
    dsimp [v]
    rw [integral_const_mul]
    congr 1
    have i1 := q8.const_mul ε
    have i2 := q67.const_mul (1 / (2 * ε * (N : ℝ) ^ 2))
    have i3 := q66.const_mul (1 / (ε * (N : ℝ)))
    have i4 := q8.const_mul (1 / (2 * ε))
    have i5 := q65.const_mul ((N : ℝ) ^ 2 / (2 * ε))
    have i6 := q64.const_mul ((N : ℝ) / ε)
    have i7 := q8.const_mul (1 / (2 * ε))
    have q82 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)))
        (volume.restrict (Set.Ioi 0)) := i1.add i2
    have q83 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)) -
        1 / (ε * (N : ℝ)) * (Real.exp (-a) * a ^ (a0 + 1 - 1)))
        (volume.restrict (Set.Ioi 0)) := q82.sub i3
    have q84 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)) -
        1 / (ε * (N : ℝ)) * (Real.exp (-a) * a ^ (a0 + 1 - 1)) +
        1 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 1)))
        (volume.restrict (Set.Ioi 0)) := q83.add i4
    have q85 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)) -
        1 / (ε * (N : ℝ)) * (Real.exp (-a) * a ^ (a0 + 1 - 1)) +
        1 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 1)) +
        (N : ℝ) ^ 2 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 2 - 1)))
        (volume.restrict (Set.Ioi 0)) := q84.add i5
    have q223 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)) -
        1 / (ε * (N : ℝ)) * (Real.exp (-a) * a ^ (a0 + 1 - 1)) +
        1 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 1)) +
        (N : ℝ) ^ 2 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 2 - 1)) -
        (N : ℝ) / ε * (Real.exp (-a) * a ^ (a0 - 1 - 1)))
        (volume.restrict (Set.Ioi 0)) := q85.sub i6
    rw [integral_add q223 i7, integral_sub q85 i6, integral_add q84 i5,
      integral_add q83 i4, integral_sub q82 i3, integral_add i1 i2]
    simp only [integral_const_mul,
      q6 a0 (by dsimp [a0]; linarith),
      q6 (a0 + 1) (by dsimp [a0]; linarith),
      q6 (a0 + 2) (by dsimp [a0]; linarith),
      q6 (a0 - 1) (by dsimp [a0]; linarith),
      q6 (a0 - 2) (by dsimp [a0]; linarith)]
  have q74 : Real.Gamma (a0 + 1) = a0 * Real.Gamma a0 :=
    Real.Gamma_add_one (by dsimp [a0]; linarith)
  have q176 : Real.Gamma (a0 + 2) = (a0 + 1) * a0 * Real.Gamma a0 := by
    rw [show a0 + 2 = (a0 + 1) + 1 by ring, Real.Gamma_add_one (by dsimp [a0]; linarith),
      q74]; ring
  have q73 : Real.Gamma (a0 - 1) = Real.Gamma a0 / (a0 - 1) := by
    have h := Real.Gamma_add_one (s := a0 - 1) (by dsimp [a0]; linarith)
    rw [sub_add_cancel] at h
    rw [h, mul_div_cancel_left₀ _ (by dsimp [a0]; linarith)]
  have q175 : Real.Gamma (a0 - 2) = Real.Gamma a0 / ((a0 - 1) * (a0 - 2)) := by
    have h := Real.Gamma_add_one (s := a0 - 2) (by dsimp [a0]; linarith)
    rw [show a0 - 2 + 1 = a0 - 1 by ring, q73] at h
    have q204 : a0 - 1 ≠ 0 := by dsimp [a0]; linarith
    have q205 : a0 - 2 ≠ 0 := by dsimp [a0]; linarith
    field_simp [q204, q205] at h ⊢
    linarith
  have q156 : ∫ x in Set.Ioi (0 : ℝ), v x =
      t * (ε + ((N : ℝ) + 3 / 4) / (2 * ε * (N : ℝ) ^ 2) +
        ((N : ℝ) + 3 / 4) / (2 * ε * ((N : ℝ) - 1 / 2) * ((N : ℝ) - 3 / 2))) *
      Real.Gamma a0 := by
    rw [q112, q74, q176, q73, q175]
    have q203 : a0 = (N : ℝ) + 1 / 2 := rfl
    rw [q203, show (N : ℝ) + 1 / 2 - 1 = (N : ℝ) - 1 / 2 by ring,
      show (N : ℝ) + 1 / 2 - 2 = (N : ℝ) - 3 / 2 by ring]
    have q143 := q97 q11 hε
    calc t * (ε * Real.Gamma ((N : ℝ) + 1 / 2) +
            1 / (2 * ε * (N : ℝ) ^ 2) * (((N : ℝ) + 1 / 2 + 1) * ((N : ℝ) + 1 / 2) * Real.Gamma ((N : ℝ) + 1 / 2)) -
            1 / (ε * (N : ℝ)) * (((N : ℝ) + 1 / 2) * Real.Gamma ((N : ℝ) + 1 / 2)) +
            1 / (2 * ε) * Real.Gamma ((N : ℝ) + 1 / 2) +
            (N : ℝ) ^ 2 / (2 * ε) * (Real.Gamma ((N : ℝ) + 1 / 2) / (((N : ℝ) - 1 / 2) * ((N : ℝ) - 3 / 2))) -
            (N : ℝ) / ε * (Real.Gamma ((N : ℝ) + 1 / 2) / ((N : ℝ) - 1 / 2)) +
            1 / (2 * ε) * Real.Gamma ((N : ℝ) + 1 / 2))
        = t * (ε + 1 / (2 * ε * (N : ℝ) ^ 2) * (((N : ℝ) + 1 / 2 + 1) * ((N : ℝ) + 1 / 2)) -
            1 / (ε * (N : ℝ)) * ((N : ℝ) + 1 / 2) + 1 / (2 * ε) +
            (N : ℝ) ^ 2 / (2 * ε) / (((N : ℝ) - 1 / 2) * ((N : ℝ) - 3 / 2)) -
            (N : ℝ) / ε / ((N : ℝ) - 1 / 2) + 1 / (2 * ε)) *
          Real.Gamma ((N : ℝ) + 1 / 2) := by ring
      _ = _ := by rw [q143]
  refine q113.trans ?_
  rw [q156]
  exact mul_le_mul_of_nonneg_right (q93 q11 q q10) q7.le

lemma q26 {a l r : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (p : l ≤ r) :
    (r - l) / (a * (1 + (r / a) ^ 2)) ≤ Real.arctan (r / a) - Real.arctan (l / a) ∧
    Real.arctan (r / a) - Real.arctan (l / a) ≤ (r - l) / a := by
  by_cases o : l = r
  · subst o; simp
  · have q23 : l / a < r / a := div_lt_div_of_pos_right (lt_of_le_of_ne p o) ha
    have q181 := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) q23
      (Real.continuous_arctan.continuousOn) (fun x _ => Real.hasDerivAt_arctan x)
    obtain ⟨c, ⟨q12, q13⟩, hslope⟩ := q181
    have q159 : Real.arctan (r / a) - Real.arctan (l / a) =
        (r - l) / a * (1 / (1 + c ^ 2)) := by
      have q49 : r / a - l / a ≠ 0 := sub_ne_zero.mpr q23.ne'
      have h1 : (Real.arctan (r / a) - Real.arctan (l / a)) =
          (r / a - l / a) * (1 / (1 + c ^ 2)) := by
        rw [hslope]; field_simp [q49]
      rw [h1, ← sub_div]
    rw [q159]
    constructor
    · have q225 : 0 ≤ c := le_trans (div_nonneg hl ha.le) q12.le
      have q243 : c ^ 2 ≤ (r / a) ^ 2 := sq_le_sq' (by linarith) q13.le
      have q19 : 1 / (1 + (r / a) ^ 2) ≤ 1 / (1 + c ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left q19 (div_nonneg (sub_nonneg.mpr p) ha.le)
      calc (r - l) / (a * (1 + (r / a) ^ 2)) = (r - l) / a * (1 / (1 + (r / a) ^ 2)) := by
            field_simp [ha.ne']
        _ ≤ _ := this
    · have q19 : 1 / (1 + c ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [sq_nonneg c]
      calc (r - l) / a * (1 / (1 + c ^ 2)) ≤ (r - l) / a * 1 :=
            mul_le_mul_of_nonneg_left q19 (div_nonneg (by linarith) ha.le)
        _ = (r - l) / a := mul_one _

lemma q55 {x : ℝ} (hx : 1 < x) :
    Real.log ((x + 1) / x) ≤ 1 / x ∧ 1 / x ≤ Real.log (x / (x - 1)) := by
  have q25 : 0 < x := by linarith
  have q218 : 0 < x - 1 := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) q25)
    have : (x + 1) / x - 1 = 1 / x := by field_simp [q25.ne']; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos q218 q25)
    have w : Real.log ((x - 1) / x) = -Real.log (x / (x - 1)) := by
      rw [← Real.log_inv, inv_div]
    have : (x - 1) / x - 1 = -(1 / x) := by field_simp [q25.ne']; ring
    linarith

lemma q54 (f : ℕ → ℝ) {a b : ℕ} (q46 : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, q46 using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

lemma G_mul_conj_re_pos {l r : ℝ} (hl : 0 ≤ l) (p : l < r) (hr : r ≤ 8192)
    (hw : r - l ≤ 1 / 16) :
    0 < (G l * starRingEnd ℂ (G r)).re := by
  obtain ⟨N, q154⟩ : ∃ N : ℕ, N = 10 ^ 13 := ⟨10 ^ 13, rfl⟩
  obtain ⟨M, q153⟩ : ∃ M : ℕ, M = 10 ^ 5 := ⟨10 ^ 5, rfl⟩
  have q63 : (10 ^ 13 : ℕ) ≤ N := by omega
  have q200 : M ≤ N := by omega
  have q202 : 1 ≤ N := by omega
  have q11 : (N : ℝ) = (10 : ℝ) ^ (13 : ℕ) := by rw [q154]; norm_num
  have q78 : (M : ℝ) = (10 : ℝ) ^ (5 : ℕ) := by rw [q153]; norm_num
  have e : (0 : ℝ) < N := by rw [q11]; positivity
  have q60 : ∀ t : ℝ,
      G t = ((Real.Gamma ((N : ℝ) + 1 / 2) /
          ∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) *
        Complex.exp (I * ((t * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) *
        gN N t := by
    intro t
    let s : ℂ := ⟨1 / 2, t⟩
    have q44 : 0 < s.re := by simp [s]
    have q62 := Gamma_add_nat_eq s q44 N
    have q217 : s + (N : ℂ) = ⟨(N : ℝ) + 1 / 2, t⟩ := by
      apply Complex.ext <;> simp [s] <;> ring
    rw [q217] at q62
    have q115 : (∏ k ∈ Finset.range N, (s + (k : ℂ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k _ h0
      have := congrArg Complex.re h0
      simp [s] at this
      linarith
    have q100 : Complex.Gamma s =
        Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ / ∏ k ∈ Finset.range N, (s + (k : ℂ)) := by
      rw [q62, mul_div_cancel_left₀ _ q115]
    have q105 : ∏ k ∈ Finset.range N, (s + (k : ℂ)) =
        ((∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) *
          Complex.exp (I * ((∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) := by
      have h1 : ∀ k ∈ Finset.range N,
          s + (k : ℂ) = (Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℂ) *
            Complex.exp (I * (Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℂ)) := by
        intro k _
        have q216 : s + (k : ℂ) = ⟨(k : ℝ) + 1 / 2, t⟩ := by
          apply Complex.ext <;> simp [s] <;> ring
        rw [q216]
        exact q96 (by positivity) t
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      · push_cast; rfl
      · push_cast; rw [Finset.mul_sum]
    have q7 : 0 < Real.Gamma ((N : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have q27 : (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr q7.ne'
    have q107 : ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr e.ne')]
      exact Complex.exp_ne_zero _
    have q166 : (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)))⁻¹ =
        Complex.exp (I * ((t * Real.log ((N : ℝ) / π) : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr e.ne'),
        ← Complex.exp_neg, ← Complex.exp_add, ← Complex.ofReal_log Real.pi_pos.le,
        ← Complex.ofReal_log e.le, Real.log_div e.ne' Real.pi_pos.ne']
      congr 1
      apply Complex.ext <;> simp <;> ring
    have q130 : Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ =
        (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) * (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)))⁻¹ * gN N t := by
      unfold gN
      set a : ℂ := (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ)
      set b : ℂ := ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ))
      set g : ℂ := Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩
      field_simp [q27, q107]
    unfold G
    change (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma s = _
    rw [q100, q130, q105]
    have q242 : ((∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff]
      intro k _
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have q110 : Complex.exp (I * ((t * Real.log ((N : ℝ) / π) : ℝ) : ℂ)) /
        Complex.exp (I * ((∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) =
        Complex.exp (I * ((t * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) := by
      rw [← Complex.exp_sub]
      congr 1
      rw [Complex.ofReal_sub]
      ring
    calc (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) *
          ((Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) * (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)))⁻¹ * gN N t /
            (((∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) *
              Complex.exp (I * ((∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ))))
        = ((Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) /
            ((∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ)) *
          (((π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)))⁻¹) /
            Complex.exp (I * ((∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ))) *
          gN N t := by ring
      _ = _ := by
          rw [q166, q110]
          push_cast
          rfl
  let Rl : ℝ := Real.Gamma ((N : ℝ) + 1 / 2) /
    ∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + l ^ 2)
  let Rr : ℝ := Real.Gamma ((N : ℝ) + 1 / 2) /
    ∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + r ^ 2)
  have q125 : 0 < Rl := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (by positivity))
  have q126 : 0 < Rr := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (by positivity))
  let θ : ℝ := -(r - l) * Real.log ((N : ℝ) / π) +
    ∑ k ∈ Finset.range N, (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2)))
  have q33 : G l * starRingEnd ℂ (G r) =
      ((Rl * Rr : ℝ) : ℂ) * (Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r))) := by
    rw [q60 l, q60 r, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have q101 : starRingEnd ℂ (I * ((r * Real.log ((N : ℝ) / π) -
        ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) =
        -(I * ((r * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [q101]
    have q109 :
        Complex.exp (I * ((l * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (l / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) *
        Complex.exp (-(I * ((r * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ))) =
        Complex.exp (I * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [θ]
      rw [Finset.sum_sub_distrib]
      push_cast; ring
    calc (Rl : ℂ) * Complex.exp (I * ((l * Real.log ((N : ℝ) / π) -
            ∑ k ∈ Finset.range N, Real.arctan (l / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) * gN N l *
          ((Rr : ℂ) * Complex.exp (-(I * ((r * Real.log ((N : ℝ) / π) -
            ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ))) *
            starRingEnd ℂ (gN N r))
        = ((Rl * Rr : ℝ) : ℂ) *
          ((Complex.exp (I * ((l * Real.log ((N : ℝ) / π) -
            ∑ k ∈ Finset.range N, Real.arctan (l / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) *
            Complex.exp (-(I * ((r * Real.log ((N : ℝ) / π) -
            ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)))) *
            (gN N l * starRingEnd ℂ (gN N r))) := by push_cast; ring
      _ = _ := by rw [q109]
  rw [q33, Complex.re_ofReal_mul]
  refine mul_pos (mul_pos q125 q126) ?_
  -- Bound θ ∈ [-4/5, 4/5]
  have q135 : ∑ k ∈ Finset.range N,
      (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) ≤
      (r - l) * (2 + Real.log (2 * (N : ℝ))) := by
    have h1 : ∑ k ∈ Finset.range N,
        (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) ≤
        ∑ k ∈ Finset.range N, (r - l) / ((k : ℝ) + 1 / 2) :=
      Finset.sum_le_sum fun k _ => (q26 (by positivity) hl p.le).2
    have h2 : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤ 2 + Real.log (2 * (N : ℝ)) := by
      have q18 : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) =
          2 + ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
        have : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext k; simp; omega
        rw [this, Finset.sum_insert (by simp)]
        norm_num
      have q253 : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤
          Real.log (2 * (N : ℝ) - 1) := by
        have q34 : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤
            ∑ k ∈ Finset.Ico 1 N,
              (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have q256 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
          have q22 := (q55 (x := (k : ℝ) + 1 / 2) (by linarith)).2
          rw [show (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 / 2 by ring,
            Real.log_div (by linarith) (by linarith)] at q22
          exact q22
        have q35 : ∑ k ∈ Finset.Ico 1 N,
            (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
            Real.log ((N : ℝ) - 1 / 2) - Real.log (1 / 2) := by
          have := q54 (fun k : ℕ => Real.log ((k : ℝ) - 1 / 2)) q202
          have q30 : ∑ k ∈ Finset.Ico 1 N,
              (Real.log (((k + 1 : ℕ) : ℝ) - 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
              ∑ k ∈ Finset.Ico 1 N, (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast; ring_nf
          rw [← q30, this]
          norm_num
        rw [q35, ← Real.log_div (by linarith) (by norm_num)] at q34
        have : ((N : ℝ) - 1 / 2) / (1 / 2) = 2 * (N : ℝ) - 1 := by ring
        rw [this] at q34
        exact q34
      have q237 : Real.log (2 * (N : ℝ) - 1) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have q129 : ∑ k ∈ Finset.range N, (r - l) / ((k : ℝ) + 1 / 2) =
        (r - l) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    exact h1.trans (by rw [q129]; exact mul_le_mul_of_nonneg_left h2 (by linarith))
  have q236 : (100 / 101 : ℝ) * (r - l) * Real.log (((N : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) ≤
      ∑ k ∈ Finset.range N,
        (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) := by
    have q185 : Finset.Ico M N ⊆ Finset.range N := fun k hk =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have h1 : ∑ k ∈ Finset.Ico M N,
        (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) ≤
        ∑ k ∈ Finset.range N,
          (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) :=
      Finset.sum_le_sum_of_subset_of_nonneg q185 (fun k _ _ => by
        have := (q26 (a := (k : ℝ) + 1 / 2) (by positivity) hl p.le).1
        exact le_trans (by positivity) this)
    have h2 : ∑ k ∈ Finset.Ico M N,
        (100 / 101 : ℝ) * (r - l) * (Real.log ((k : ℝ) + 3 / 2) - Real.log ((k : ℝ) + 1 / 2)) ≤
        ∑ k ∈ Finset.Ico M N,
          (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have q257 : (10 ^ 5 : ℝ) ≤ (k : ℝ) := by
        rw [← q78]; exact_mod_cast (Finset.mem_Ico.mp hk).1
      have q211 : (10 ^ 5 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
      have q22 := (q26 (a := (k : ℝ) + 1 / 2) (by positivity) hl p.le).1
      have q14 : (r / ((k : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 100 := by
        have q171 : r / ((k : ℝ) + 1 / 2) ≤ 8192 / 10 ^ 5 := by
          have : r / ((k : ℝ) + 1 / 2) ≤ 8192 / ((k : ℝ) + 1 / 2) :=
            div_le_div_of_nonneg_right hr (by positivity)
          exact this.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) q211.le)
        have q258 : 0 ≤ r / ((k : ℝ) + 1 / 2) := div_nonneg (by linarith) (by positivity)
        have q251 : (r / ((k : ℝ) + 1 / 2)) ^ 2 ≤ (8192 / (10 ^ 5 : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) q171
        linarith [show (8192 / (10 ^ 5 : ℝ)) ^ 2 ≤ 1 / 100 by norm_num]
      have q38 : 1 + (r / ((k : ℝ) + 1 / 2)) ^ 2 ≤ 101 / 100 := by linarith
      have w := (q55 (x := (k : ℝ) + 1 / 2) (by linarith)).1
      rw [show (k : ℝ) + 1 / 2 + 1 = (k : ℝ) + 3 / 2 by ring,
        Real.log_div (by positivity) (by positivity)] at w
      have q160 : (100 / 101 : ℝ) * (r - l) * (1 / ((k : ℝ) + 1 / 2)) ≤
          (r - l) / (((k : ℝ) + 1 / 2) * (1 + (r / ((k : ℝ) + 1 / 2)) ^ 2)) := by
        rw [show (100 / 101 : ℝ) * (r - l) * (1 / ((k : ℝ) + 1 / 2)) =
            (r - l) / (((k : ℝ) + 1 / 2) * (101 / 100)) by field_simp]
        exact div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_left q38 (by positivity))
      exact (mul_le_mul_of_nonneg_left w (by linarith)).trans (q160.trans q22)
    have q35 : ∑ k ∈ Finset.Ico M N,
        (Real.log ((k : ℝ) + 3 / 2) - Real.log ((k : ℝ) + 1 / 2)) =
        Real.log (((N : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) := by
      have := q54 (fun k : ℕ => Real.log ((k : ℝ) + 1 / 2)) q200
      have q30 : ∑ k ∈ Finset.Ico M N,
          (Real.log (((k + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((k : ℝ) + 1 / 2)) =
          ∑ k ∈ Finset.Ico M N, (Real.log ((k : ℝ) + 3 / 2) - Real.log ((k : ℝ) + 1 / 2)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring_nf
      rw [← q30, this, Real.log_div (by positivity) (by positivity)]
    rw [← Finset.mul_sum, q35] at h2
    exact h2.trans h1
  -- Numeric bounds on log(2), log(π), log(N), log(M + 1/2)
  have q238 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have q224 : 1 < Real.log π := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    linarith [Real.exp_one_lt_d9, Real.pi_gt_d2]
  have q227 : Real.log π < 2 := by
    rw [Real.log_lt_iff_lt_exp Real.pi_pos]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have q80 : (2.71 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
      nlinarith
    linarith [Real.pi_lt_d2]
  have q226 : Real.log 10 < 5 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have q14 : (10 : ℝ) ^ 2 < Real.exp 5 := by
      have : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have h1 : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
      norm_num at h1 ⊢
      linarith
    have q252 : (Real.exp (5 / 2)) ^ 2 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (5 / 2)]
  have q233 : Real.log (N : ℝ) < 33 := by
    rw [q11, Real.log_pow]
    push_cast
    linarith
  have q232 : Real.log ((M : ℝ) + 1 / 2) < 27 / 2 := by
    have h1 : (M : ℝ) + 1 / 2 < (10 : ℝ) ^ (5 : ℕ) * 2 := by rw [q78]; norm_num
    have h2 : Real.log ((M : ℝ) + 1 / 2) < Real.log ((10 : ℝ) ^ (5 : ℕ) * 2) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h2
    push_cast at h2
    linarith
  have q240 : θ ≤ 4 / 5 := by
    dsimp [θ]
    rw [Real.log_div e.ne' Real.pi_pos.ne']
    have q147 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) e.ne'
    rw [q147] at q135
    have h1 : -(r - l) * (Real.log (N : ℝ) - Real.log π) +
        (r - l) * (2 + (Real.log 2 + Real.log (N : ℝ))) =
        (r - l) * (2 + Real.log 2 + Real.log π) := by ring
    have h2 : (r - l) * (2 + Real.log 2 + Real.log π) ≤ (1 / 16) * 5 := by
      have : 2 + Real.log 2 + Real.log π ≤ 5 := by linarith
      have : (r - l) * (2 + Real.log 2 + Real.log π) ≤ (r - l) * 5 :=
        mul_le_mul_of_nonneg_left this (by linarith)
      linarith
    linarith
  have q239 : -(4 / 5 : ℝ) ≤ θ := by
    dsimp [θ]
    rw [Real.log_div e.ne' Real.pi_pos.ne']
    have q131 : Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2) ≤
        Real.log (((N : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      linarith [Real.log_le_log e (by linarith : (N : ℝ) ≤ (N : ℝ) + 1 / 2)]
    have q244 : (100 / 101 : ℝ) * (r - l) * (Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2)) ≤
        (100 / 101 : ℝ) * (r - l) * Real.log (((N : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) :=
      mul_le_mul_of_nonneg_left q131 (by linarith)
    have q68 : -(r - l) * (Real.log (N : ℝ) - Real.log π) +
        (100 / 101 : ℝ) * (r - l) * (Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2)) =
        -(r - l) * ((1 / 101 : ℝ) * Real.log (N : ℝ) +
          (100 / 101 : ℝ) * Real.log ((M : ℝ) + 1 / 2) - Real.log π) := by ring
    have q133 : (1 / 101 : ℝ) * Real.log (N : ℝ) +
        (100 / 101 : ℝ) * Real.log ((M : ℝ) + 1 / 2) - Real.log π ≤ 12.8 := by
      linarith
    have q245 : (r - l) * ((1 / 101 : ℝ) * Real.log (N : ℝ) +
        (100 / 101 : ℝ) * Real.log ((M : ℝ) + 1 / 2) - Real.log π) ≤ (1 / 16) * 12.8 := by
      have h1 : (r - l) * ((1 / 101 : ℝ) * Real.log (N : ℝ) +
          (100 / 101 : ℝ) * Real.log ((M : ℝ) + 1 / 2) - Real.log π) ≤ (r - l) * 12.8 :=
        mul_le_mul_of_nonneg_left q133 (by linarith)
      linarith
    linarith
  have q71 : 17 / 25 ≤ Real.cos θ := by
    have q14 : θ ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  -- Bound ‖gN N l * conj(gN N r) - 1‖ ≤ 21 / 100
  have q255 := q52 q63 hl (by linarith)
  have q21 := q52 q63 (by linarith) hr
  have q231 : ‖gN N r‖ ≤ 11 / 10 := by
    have := norm_sub_norm_le (gN N r) 1
    simp only [norm_one] at this
    linarith
  have q103 : ‖gN N l * starRingEnd ℂ (gN N r) - 1‖ ≤ 21 / 100 := by
    have q127 : gN N l * starRingEnd ℂ (gN N r) - 1 =
        (gN N l - 1) * starRingEnd ℂ (gN N r) + starRingEnd ℂ (gN N r - 1) := by
      simp [map_sub, map_one]; ring
    rw [q127]
    calc ‖(gN N l - 1) * starRingEnd ℂ (gN N r) + starRingEnd ℂ (gN N r - 1)‖
        ≤ ‖(gN N l - 1) * starRingEnd ℂ (gN N r)‖ + ‖starRingEnd ℂ (gN N r - 1)‖ :=
          norm_add_le _ _
      _ = ‖gN N l - 1‖ * ‖gN N r‖ + ‖gN N r - 1‖ := by
          rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
      _ ≤ (1 / 10) * (11 / 10) + 1 / 10 := by nlinarith [norm_nonneg (gN N r)]
      _ = 21 / 100 := by norm_num
  have q18 : Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r)) =
      Complex.exp (I * (θ : ℂ)) +
      Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r) - 1) := by ring
  rw [q18, Complex.add_re]
  have q249 : (Complex.exp (I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have q250 : -(21 / 100 : ℝ) ≤
      (Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r) - 1)).re := by
    have q36 := Complex.abs_re_le_norm
      (Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r) - 1))
    have q165 : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, q165, one_mul] at q36
    linarith [(abs_le.mp (q36.trans q103)).1]
  linarith

theorem h2_proof : OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1.H2 := by
  intro l r hl p hr hw q40
  dsimp only at q40 ⊢
  rw [P_eq_F_div_G l, P_eq_F_div_G r] at q40
  let c : ℝ := Real.sqrt 2 / Real.sqrt π
  have q142 : 0 < c := div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr Real.pi_pos)
  have q28 : G l ≠ 0 := by
    unfold G
    apply mul_ne_zero
    · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp)
  have q29 : G r ≠ 0 := by
    unfold G
    apply mul_ne_zero
    · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp)
  have q228 : 0 < ‖G l‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr q28)
  have q229 : 0 < ‖G r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr q29)
  have q137 : F l = ((F l).re : ℂ) := by apply Complex.ext <;> simp [F_im_eq_zero]
  have q138 : F r = ((F r).re : ℂ) := by apply Complex.ext <;> simp [F_im_eq_zero]
  have q98 :
      (F l / ((c : ℂ) * G l) * starRingEnd ℂ (F r / ((c : ℂ) * G r))).re =
        ((F l).re * (F r).re / (c ^ 2 * ‖G l‖ ^ 2 * ‖G r‖ ^ 2)) *
          (G l * starRingEnd ℂ (G r)).re := by
    have h1 : F l / ((c : ℂ) * G l) * starRingEnd ℂ (F r / ((c : ℂ) * G r)) =
        (((F l).re * (F r).re / (c ^ 2 * ‖G l‖ ^ 2 * ‖G r‖ ^ 2) : ℝ) : ℂ) *
          (starRingEnd ℂ (G l) * G r) := by
      have q140 : (‖G l‖ : ℂ) ^ 2 = G l * starRingEnd ℂ (G l) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have q141 : (‖G r‖ : ℂ) ^ 2 = G r * starRingEnd ℂ (G r) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [map_div₀, map_mul, Complex.conj_ofReal]
      conv_lhs => rw [q137, q138, Complex.conj_ofReal]
      have q170 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q142.ne'
      have q123 : starRingEnd ℂ (G r) ≠ 0 := by
        intro h0; exact q29 ((map_eq_zero _).mp h0)
      have q122 : starRingEnd ℂ (G l) ≠ 0 := by
        intro h0; exact q28 ((map_eq_zero _).mp h0)
      push_cast
      rw [q140, q141]
      field_simp [q170, q28, q123, q29, q122]
    have q108 : (starRingEnd ℂ (G l) * G r).re = (G l * starRingEnd ℂ (G r)).re := by
      have : starRingEnd ℂ (G l * starRingEnd ℂ (G r)) = starRingEnd ℂ (G l) * G r := by
        simp [map_mul]
      rw [← this, Complex.conj_re]
    rw [h1, Complex.re_ofReal_mul, q108]
  have q152 := G_mul_conj_re_pos hl p hr hw
  rw [q98] at q40
  have q230 : 0 < c ^ 2 * ‖G l‖ ^ 2 * ‖G r‖ ^ 2 := by positivity
  have q104 : (F l).re * (F r).re < 0 := by
    have h1 : (F l).re * (F r).re / (c ^ 2 * ‖G l‖ ^ 2 * ‖G r‖ ^ 2) < 0 := by
      by_contra! hge
      have := mul_nonneg hge q152.le
      linarith
    exact ((div_neg_iff.mp h1).resolve_left (fun h => by linarith [h.2])).1
  have q58 : ContinuousOn (fun t : ℝ => (F t).re) (Set.Icc l r) :=
    (Complex.continuous_re.comp q95).continuousOn
  have q208 : ∃ t ∈ Set.Ioo l r, (F t).re = 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul q104.ne) with q23 | hgt
    · have q121 : 0 < (F r).re := by nlinarith
      exact intermediate_value_Ioo p.le q58 ⟨q23, q121⟩
    · have q120 : (F r).re < 0 := by nlinarith
      exact intermediate_value_Ioo' p.le q58 ⟨q120, hgt⟩
  obtain ⟨t, ht, q139⟩ := q208
  refine ⟨t, ht, ?_⟩
  rw [P_eq_F_div_G t]
  have q196 : F t = 0 := by apply Complex.ext <;> simp [q139, F_im_eq_zero]
  simp [q196]

end OMA.A

theorem OMA.solution : OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1.H2 :=
  OMA.A.h2_proof
