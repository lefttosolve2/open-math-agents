import OMAStatements.S_mo_196453

namespace OMA_mo_196453

open OMA.S_mo_196453

section Helpers

private lemma hermForm_re (y : ℝ) (z w : ℂ) :
    (hermForm y z w).re = (z.re * w.re + z.im * w.im) / y := by
  simp [hermForm, Complex.div_ofReal_re]

private lemma riemannForm_eq (y : ℝ) (z w : ℂ) :
    riemannForm y z w = (z.im * w.re - z.re * w.im) / y := by
  simp [riemannForm, hermForm, Complex.div_ofReal_im]
  ring

private lemma hermForm_add_left (y : ℝ) (z₁ z₂ w : ℂ) :
    hermForm y (z₁ + z₂) w = hermForm y z₁ w + hermForm y z₂ w := by
  simp only [hermForm]
  ring

private lemma hermForm_sub_left (y : ℝ) (z₁ z₂ w : ℂ) :
    hermForm y (z₁ - z₂) w = hermForm y z₁ w - hermForm y z₂ w := by
  simp only [hermForm]
  ring

private lemma hermForm_add_right (y : ℝ) (z w₁ w₂ : ℂ) :
    hermForm y z (w₁ + w₂) = hermForm y z w₁ + hermForm y z w₂ := by
  simp only [hermForm, map_add]
  ring

private lemma hermForm_sub_swap (y : ℝ) (z w : ℂ) :
    hermForm y w z - hermForm y z w = -2 * Complex.I * (riemannForm y z w : ℂ) := by
  apply Complex.ext
  · simp [hermForm_re]
    ring
  · have h1 : (hermForm y w z).im = (w.im * z.re - w.re * z.im) / y := riemannForm_eq y w z
    have h2 : (hermForm y z w).im = (z.im * w.re - z.re * w.im) / y := riemannForm_eq y z w
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    rw [h1, h2, riemannForm_eq]
    ring

private lemma riemannForm_add_left (y : ℝ) (z₁ z₂ w : ℂ) :
    riemannForm y (z₁ + z₂) w = riemannForm y z₁ w + riemannForm y z₂ w := by
  simp only [riemannForm_eq, Complex.add_re, Complex.add_im]
  ring

private lemma riemannForm_add_right (y : ℝ) (z w₁ w₂ : ℂ) :
    riemannForm y z (w₁ + w₂) = riemannForm y z w₁ + riemannForm y z w₂ := by
  simp only [riemannForm_eq, Complex.add_re, Complex.add_im]
  ring

private lemma riemannForm_neg_left (y : ℝ) (z w : ℂ) :
    riemannForm y (-z) w = -riemannForm y z w := by
  simp only [riemannForm_eq, Complex.neg_re, Complex.neg_im]
  ring

private lemma riemannForm_self (y : ℝ) (z : ℂ) :
    riemannForm y z z = 0 := by
  simp only [riemannForm_eq]
  ring

private lemma riemannForm_antisymm (y : ℝ) (z w : ℂ) :
    riemannForm y z w = -riemannForm y w z := by
  simp only [riemannForm_eq]
  ring

private lemma riemannForm_nat_mul_left (y : ℝ) (n : ℕ) (z w : ℂ) :
    riemannForm y ((n : ℂ) * z) w = (n : ℝ) * riemannForm y z w := by
  simp only [riemannForm_eq, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im]
  ring

private lemma riemannForm_nat_mul_right (y : ℝ) (n : ℕ) (z w : ℂ) :
    riemannForm y z ((n : ℂ) * w) = (n : ℝ) * riemannForm y z w := by
  simp only [riemannForm_eq, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im]
  ring

private lemma riemannForm_div_nat_left (y : ℝ) (n : ℕ) (z w : ℂ) :
    riemannForm y (z / (n : ℂ)) w = riemannForm y z w / (n : ℝ) := by
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  rw [hcast]
  simp only [riemannForm_eq, Complex.div_ofReal_re, Complex.div_ofReal_im]
  ring

private lemma exp_two_pi_I_int (k : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma exp_neg_two_pi_I_int (k : ℤ) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
      ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma riemannForm_lattice (x y : ℝ) (hy : 0 < y) (m₁ k₁ m₂ k₂ : ℤ) :
    riemannForm y (latticePt ⟨x, y⟩ m₁ k₁) (latticePt ⟨x, y⟩ m₂ k₂) =
      ((k₁ * m₂ - m₁ * k₂ : ℤ) : ℝ) := by
  have hy0 : y ≠ 0 := ne_of_gt hy
  simp only [riemannForm_eq, latticePt, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  push_cast
  field_simp [hy0]
  ring

private lemma riemannForm_isLattice_int (x y : ℝ) (hy : 0 < y) {ω₁ ω₂ : ℂ}
    (h₁ : IsLattice ⟨x, y⟩ ω₁) (h₂ : IsLattice ⟨x, y⟩ ω₂) :
    ∃ d : ℤ, riemannForm y ω₁ ω₂ = (d : ℝ) := by
  rcases h₁ with ⟨m₁, k₁, rfl⟩
  rcases h₂ with ⟨m₂, k₂, rfl⟩
  exact ⟨k₁ * m₂ - m₁ * k₂, riemannForm_lattice x y hy m₁ k₁ m₂ k₂⟩

private lemma ajChar_add_right (τ P w₁ w₂ : ℂ) :
    ajChar τ P (w₁ + w₂) = ajChar τ P w₁ * ajChar τ P w₂ := by
  simp only [ajChar, ← Complex.exp_add]
  congr 1
  rw [riemannForm_add_right]
  push_cast
  ring

private lemma ajChar_add_left (τ P₁ P₂ w : ℂ) :
    ajChar τ (P₁ + P₂) w = ajChar τ P₁ w * ajChar τ P₂ w := by
  simp only [ajChar, ← Complex.exp_add]
  congr 1
  rw [riemannForm_add_left]
  push_cast
  ring

private lemma ajChar_eq_one_of_isLattice (x y : ℝ) (hy : 0 < y) {ω₁ ω₂ : ℂ}
    (h₁ : IsLattice ⟨x, y⟩ ω₁) (h₂ : IsLattice ⟨x, y⟩ ω₂) :
    ajChar ⟨x, y⟩ ω₁ ω₂ = 1 := by
  rcases riemannForm_isLattice_int x y hy h₁ h₂ with ⟨d, hd⟩
  simp only [ajChar]
  change Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (riemannForm y ω₁ ω₂ : ℂ)) = 1
  rw [hd]
  push_cast
  exact exp_neg_two_pi_I_int d

private lemma ajChar_well_defined_left (x y : ℝ) (hy : 0 < y) {P P' ω : ℂ}
    (hP : IsLattice ⟨x, y⟩ (P - P')) (hω : IsLattice ⟨x, y⟩ ω) :
    ajChar ⟨x, y⟩ P ω = ajChar ⟨x, y⟩ P' ω := by
  have hsum : P = (P - P') + P' := by ring
  rw [hsum, ajChar_add_left, ajChar_eq_one_of_isLattice x y hy hP hω, one_mul]

private lemma ajChar_pow_n_eq_one (x y : ℝ) (hy : 0 < y) (n : ℕ) {P ω : ℂ}
    (hP : IsNTorsion ⟨x, y⟩ n P) (hω : IsLattice ⟨x, y⟩ ω) :
    (ajChar ⟨x, y⟩ P ω) ^ n = 1 := by
  simp only [ajChar]
  rw [← Complex.exp_nat_mul]
  have hmul : (n : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (riemannForm y P ω : ℂ)) =
      -2 * (Real.pi : ℂ) * Complex.I * (riemannForm y ((n : ℂ) * P) ω : ℂ) := by
    rw [riemannForm_nat_mul_left]
    push_cast
    ring
  change Complex.exp ((n : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (riemannForm y P ω : ℂ))) = 1
  rw [hmul]
  rcases riemannForm_isLattice_int x y hy hP hω with ⟨d, hd⟩
  rw [hd]
  push_cast
  exact exp_neg_two_pi_I_int d

private lemma char_nat_mul (χ : ℂ → ℂ) (hmul : ∀ w₁ w₂ : ℂ, χ (w₁ + w₂) = χ w₁ * χ w₂)
    (h0 : χ 0 = 1) (k : ℕ) (w : ℂ) :
    χ ((k : ℂ) * w) = (χ w) ^ k := by
  induction k with
  | zero =>
    simp [h0]
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℂ) * w = (k : ℂ) * w + w := by
      push_cast
      ring
    rw [hstep, hmul, ih, pow_succ]

private lemma exp_ofReal_mul_I_eq_one_imp (θ : ℝ)
    (h : Complex.exp ((θ : ℂ) * Complex.I) = 1) :
    ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = θ := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  rcases Real.sin_eq_zero_iff.mp him with ⟨m, hm⟩
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k, ?_⟩
    rw [← hm]
    push_cast
    ring
  · exfalso
    have hcos : Real.cos θ = -1 := by
      rw [← hm]
      have harg : (((2 * k + 1 : ℤ) : ℝ) * Real.pi) = Real.pi + (k : ℝ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    linarith

private lemma exp_neg_two_pi_I_div_eq_one_iff (n : ℕ) (hn : 0 < n) (a : ℤ) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((a : ℤ) : ℂ) / (n : ℂ))) = 1 →
    ∃ k : ℤ, a = k * (n : ℤ) := by
  intro h
  have hrew : -2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (n : ℂ)) =
      (((-2 * Real.pi * ((a : ℝ) / (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrew] at h
  rcases exp_ofReal_mul_I_eq_one_imp _ h with ⟨k, hk⟩
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have haR : (a : ℝ) = ((-k : ℤ) : ℝ) * (n : ℝ) := by
    push_cast
    have h1 : (k : ℝ) * (2 * Real.pi) * (n : ℝ) = -2 * Real.pi * (a : ℝ) := by
      calc (k : ℝ) * (2 * Real.pi) * (n : ℝ)
          = (-2 * Real.pi * ((a : ℝ) / (n : ℝ))) * (n : ℝ) := by rw [hk]
        _ = -2 * Real.pi * (a : ℝ) := by field_simp [hnR]
    have h2 : (2 * Real.pi) * ((a : ℝ) + (k : ℝ) * (n : ℝ)) = 0 := by linarith
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h3 : (a : ℝ) + (k : ℝ) * (n : ℝ) = 0 := (mul_eq_zero.mp h2).resolve_left h2pi
    linarith
  refine ⟨-k, ?_⟩
  exact_mod_cast haR

end Helpers

theorem prove_part1 : Part1 := by
  intro x y hy
  dsimp only
  set τ : ℂ := ⟨x, y⟩
  have hτim : τ.im = y := rfl
  have hy0 : y ≠ 0 := ne_of_gt hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Positive-definite Hermitian form
    intro z hz
    rw [hermForm_re]
    have hpos : 0 < z.re * z.re + z.im * z.im := by
      by_cases hre : z.re = 0
      · have him : z.im ≠ 0 := by
          intro him
          apply hz
          exact Complex.ext hre him
        have hsq : 0 < z.im * z.im := mul_self_pos.mpr him
        rw [hre]
        linarith
      · have hsq1 : 0 < z.re * z.re := mul_self_pos.mpr hre
        have hsq2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
        linarith
    exact div_pos hpos hy
  · -- Integer-valued Riemann form on lattice points
    intro m₁ k₁ m₂ k₂
    exact riemannForm_lattice x y hy m₁ k₁ m₂ k₂
  · -- E(1, τ) = -1
    simp only [riemannForm_eq, τ, Complex.one_re, Complex.one_im]
    field_simp [hy0]
    ring
  · -- E(τ, 1) = 1
    simp only [riemannForm_eq, τ, Complex.one_re, Complex.one_im]
    field_simp [hy0]
    ring
  · -- Appell–Humbert cocycle and translated ratio
    intro χ₀ ⟨hχne, hχmul⟩
    constructor
    · -- IsCocycle τ (ahFactor τ χ₀)
      intro ω₁ ω₂ z hω₁ hω₂
      simp only [ahFactor, hτim]
      rw [hχmul ω₁ ω₂ hω₁ hω₂, hτim]
      rcases riemannForm_isLattice_int x y hy hω₁ hω₂ with ⟨d, hd⟩
      have hhexp :
          (Real.pi : ℂ) * hermForm y z (ω₁ + ω₂) +
            ((Real.pi : ℂ) / 2) * hermForm y (ω₁ + ω₂) (ω₁ + ω₂) +
            (Real.pi : ℂ) * Complex.I * (riemannForm y ω₁ ω₂ : ℂ) =
          ((Real.pi : ℂ) * hermForm y (z + ω₂) ω₁ +
            ((Real.pi : ℂ) / 2) * hermForm y ω₁ ω₁) +
          ((Real.pi : ℂ) * hermForm y z ω₂ +
            ((Real.pi : ℂ) / 2) * hermForm y ω₂ ω₂) +
          2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) := by
        rw [hermForm_add_right, hermForm_add_left, hermForm_add_right, hermForm_add_right,
          hermForm_add_left]
        have hswap : hermForm y ω₁ ω₂ - hermForm y ω₂ ω₁ =
            2 * Complex.I * (riemannForm y ω₁ ω₂ : ℂ) := by
          have hs := hermForm_sub_swap y ω₁ ω₂
          linear_combination -hs
        have hsub : hermForm y ω₁ ω₂ =
            hermForm y ω₂ ω₁ + 2 * Complex.I * (riemannForm y ω₁ ω₂ : ℂ) := by
          linear_combination hswap
        rw [hsub, hd]
        push_cast
        ring
      calc
        χ₀ ω₁ * χ₀ ω₂ *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (riemannForm y ω₁ ω₂ : ℂ)) *
            Complex.exp ((Real.pi : ℂ) * hermForm y z (ω₁ + ω₂) +
              ((Real.pi : ℂ) / 2) * hermForm y (ω₁ + ω₂) (ω₁ + ω₂))
          = χ₀ ω₁ * χ₀ ω₂ *
              Complex.exp ((Real.pi : ℂ) * hermForm y z (ω₁ + ω₂) +
                ((Real.pi : ℂ) / 2) * hermForm y (ω₁ + ω₂) (ω₁ + ω₂) +
                (Real.pi : ℂ) * Complex.I * (riemannForm y ω₁ ω₂ : ℂ)) := by
              rw [mul_assoc, ← Complex.exp_add]
              congr 2
              ring
        _ = χ₀ ω₁ * χ₀ ω₂ *
              (Complex.exp ((Real.pi : ℂ) * hermForm y (z + ω₂) ω₁ +
                ((Real.pi : ℂ) / 2) * hermForm y ω₁ ω₁) *
              Complex.exp ((Real.pi : ℂ) * hermForm y z ω₂ +
                ((Real.pi : ℂ) / 2) * hermForm y ω₂ ω₂) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ))) := by
              rw [hhexp, Complex.exp_add, Complex.exp_add]
        _ = χ₀ ω₁ *
              Complex.exp ((Real.pi : ℂ) * hermForm y (z + ω₂) ω₁ +
                ((Real.pi : ℂ) / 2) * hermForm y ω₁ ω₁) *
            (χ₀ ω₂ *
              Complex.exp ((Real.pi : ℂ) * hermForm y z ω₂ +
                ((Real.pi : ℂ) / 2) * hermForm y ω₂ ω₂)) := by
              rw [exp_two_pi_I_int d, mul_one]
              ring
    · -- Translated ratio equals ajFactor
      intro P ω z hω
      simp only [ahFactor, ajFactor, hτim]
      have hne : χ₀ ω ≠ 0 := hχne ω hω
      rw [mul_div_mul_left _ _ hne, ← Complex.exp_sub]
      congr 1
      rw [hermForm_sub_left]
      ring
  · -- Cohomologous to unitary character ajChar via holomorphic coboundary
    intro P
    refine ⟨fun z => Complex.exp ((Real.pi : ℂ) * hermForm y z P),
      fun z => Complex.exp_ne_zero _, ?_⟩
    intro ω z _
    simp only [ajFactor, ajChar, hτim]
    rw [← Complex.exp_sub, ← Complex.exp_add]
    congr 1
    rw [hermForm_add_left]
    have hswap := hermForm_sub_swap y P ω
    linear_combination -(Real.pi : ℂ) * hswap
  · -- Well-definedness of ajChar in P mod Λ_τ
    intro P P' ω hP hω
    exact ajChar_well_defined_left x y hy hP hω
  · -- n-torsion implies (ajChar τ P ω)^n = 1
    intro n P ω hP hω
    exact ajChar_pow_n_eq_one x y hy n hP hω

theorem prove_part2 : Part2 := by
  intro τ n χ hmul htriv
  have hzero_lat : IsLattice τ 0 := ⟨0, 0, by simp [latticePt]⟩
  have hχ0 : χ 0 = 1 := by
    have h := htriv 0 hzero_lat
    simpa using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Independent of trivialization scalar c
    intro x c s hc
    simp only [odaComposite, odaPairing]
    calc
      c * (χ ((n : ℂ) * x) * (c⁻¹ * s)) = (c * c⁻¹) * (χ ((n : ℂ) * x) * s) := by ring
      _ = 1 * (χ ((n : ℂ) * x) * s) := by rw [mul_inv_cancel₀ hc]
      _ = χ ((n : ℂ) * x) * s := one_mul _
  · -- Independent of lift x mod Λ_τ
    intro x x' hdiff
    simp only [odaPairing]
    have hrew : (n : ℂ) * x = (n : ℂ) * x' + (n : ℂ) * (x - x') := by ring
    rw [hrew, hmul, htriv (x - x') hdiff, mul_one]
  · -- Multiplicative in x
    intro x₁ x₂
    simp only [odaPairing]
    have hrew : (n : ℂ) * (x₁ + x₂) = (n : ℂ) * x₁ + (n : ℂ) * x₂ := by ring
    rw [hrew, hmul]
  · -- Values in μ_n
    intro x hx
    simp only [odaPairing]
    rw [← char_nat_mul χ hmul hχ0 n ((n : ℂ) * x)]
    exact htriv ((n : ℂ) * x) hx

theorem prove_part3 : Part3 := by
  intro x y hy
  dsimp only
  set τ : ℂ := ⟨x, y⟩
  have hτim : τ.im = y := rfl
  intro n hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hgen : ∀ a₁ b₁ a₂ b₂ : ℤ,
      weilPairing τ n
        (((a₁ : ℂ) + (b₁ : ℂ) * τ) / (n : ℂ))
        (((a₂ : ℂ) + (b₂ : ℂ) * τ) / (n : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((a₁ * b₂ - a₂ * b₁ : ℤ) : ℂ) / (n : ℂ))) := by
    intro a₁ b₁ a₂ b₂
    simp only [weilPairing, odaPairing, ajChar, hτim]
    congr 1
    have hmul : (n : ℂ) * (((a₁ : ℂ) + (b₁ : ℂ) * τ) / (n : ℂ)) =
        latticePt τ a₁ b₁ := by
      simp only [latticePt]
      field_simp [hnC]
    rw [hmul, riemannForm_div_nat_left]
    have hlat : riemannForm y ((a₂ : ℂ) + (b₂ : ℂ) * τ) (latticePt τ a₁ b₁) =
        ((a₁ * b₂ - a₂ * b₁ : ℤ) : ℝ) := by
      have h := riemannForm_lattice x y hy a₂ b₂ a₁ b₁
      change riemannForm y (latticePt τ a₂ b₂) (latticePt τ a₁ b₁) = _
      rw [h]
      push_cast
      ring
    rw [hlat]
    push_cast
    ring
  refine ⟨hgen, ?_, ?_⟩
  · -- Basis formula e_n(a/n, (b/n)*τ) = exp(-2πi * a * b / n)
    intro a b
    have h1 : (a : ℂ) / (n : ℂ) = ((a : ℂ) + ((0 : ℤ) : ℂ) * τ) / (n : ℂ) := by
      simp
    have h2 : ((b : ℂ) / (n : ℂ)) * τ = (((0 : ℤ) : ℂ) + (b : ℂ) * τ) / (n : ℂ) := by
      simp [div_mul_eq_mul_div]
    rw [h1, h2, hgen a 0 0 b]
    simp
  · -- Sign diagnosis: T_{+P}* L_0 ⊗ L_0⁻¹ gives complex conjugate
    intro a b
    have hbase : weilPairing τ n ((a : ℂ) / (n : ℂ)) (((b : ℂ) / (n : ℂ)) * τ) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((a * b : ℤ) : ℂ) / (n : ℂ))) := by
      have h1 : (a : ℂ) / (n : ℂ) = ((a : ℂ) + ((0 : ℤ) : ℂ) * τ) / (n : ℂ) := by simp
      have h2 : ((b : ℂ) / (n : ℂ)) * τ = (((0 : ℤ) : ℂ) + (b : ℂ) * τ) / (n : ℂ) := by
        simp [div_mul_eq_mul_div]
      rw [h1, h2, hgen a 0 0 b]
      simp
    have hneg : odaPairing (ajChar τ (-(((b : ℂ) / (n : ℂ)) * τ))) n ((a : ℂ) / (n : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a * b : ℤ) : ℂ) / (n : ℂ))) := by
      simp only [odaPairing, ajChar, hτim]
      rw [riemannForm_neg_left]
      have hmul : (n : ℂ) * ((a : ℂ) / (n : ℂ)) = latticePt τ a 0 := by
        simp only [latticePt]
        push_cast
        field_simp [hnC]
        ring
      have hdiv : ((b : ℂ) / (n : ℂ)) * τ = (latticePt τ 0 b) / (n : ℂ) := by
        simp only [latticePt]
        push_cast
        ring
      rw [hmul, hdiv, riemannForm_div_nat_left, riemannForm_lattice x y hy 0 b a 0]
      congr 1
      push_cast
      ring
    rw [hneg, hbase, ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

theorem prove_part4 : Part4 := by
  intro x y hy
  dsimp only
  set τ : ℂ := ⟨x, y⟩
  have hτim : τ.im = y := rfl
  intro n hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hpart3 := (prove_part3 x y hy n hn).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Bilinearity in first argument
    intro P₁ P₁' P₂
    simp only [weilPairing, odaPairing]
    have hrew : (n : ℂ) * (P₁ + P₁') = (n : ℂ) * P₁ + (n : ℂ) * P₁' := by ring
    rw [hrew, ajChar_add_right]
  · -- Bilinearity in second argument
    intro P₁ P₂ P₂'
    simp only [weilPairing, odaPairing]
    exact ajChar_add_left τ P₂ P₂' ((n : ℂ) * P₁)
  · -- Alternating: e_n(P, P) = 1
    intro P
    simp only [weilPairing, odaPairing, ajChar, hτim, riemannForm_nat_mul_right,
      riemannForm_self]
    simp
  · -- Skew-symmetry: e_n(P₁, P₂) * e_n(P₂, P₁) = 1
    intro P₁ P₂
    simp only [weilPairing, odaPairing, ajChar, hτim, ← Complex.exp_add]
    have hexp :
        -2 * (Real.pi : ℂ) * Complex.I * (riemannForm y P₂ ((n : ℂ) * P₁) : ℂ) +
        -2 * (Real.pi : ℂ) * Complex.I * (riemannForm y P₁ ((n : ℂ) * P₂) : ℂ) = 0 := by
      rw [riemannForm_nat_mul_right, riemannForm_nat_mul_right, riemannForm_antisymm y P₁ P₂]
      push_cast
      ring
    rw [hexp, Complex.exp_zero]
  · -- Well-defined on E_τ[n] × E_τ[n]
    intro P₁ P₁' P₂ P₂' hP₁ hP₂ hdiff₁ hdiff₂
    simp only [weilPairing, odaPairing]
    have hP₁' : IsNTorsion τ n P₁' := by
      rcases hP₁ with ⟨m₁, k₁, hm₁⟩
      rcases hdiff₁ with ⟨m₂, k₂, hm₂⟩
      refine ⟨m₁ - (n : ℤ) * m₂, k₁ - (n : ℤ) * k₂, ?_⟩
      have hrel : (n : ℂ) * P₁' = (n : ℂ) * P₁ - (n : ℂ) * (P₁ - P₁') := by ring
      rw [hrel, hm₁, hm₂]
      simp only [latticePt]
      push_cast
      ring
    have hstep1 : ajChar τ P₂ ((n : ℂ) * P₁) = ajChar τ P₂ ((n : ℂ) * P₁') := by
      have hrew : (n : ℂ) * P₁ = (n : ℂ) * P₁' + (n : ℂ) * (P₁ - P₁') := by ring
      rw [hrew, ajChar_add_right]
      have htriv : ajChar τ P₂ ((n : ℂ) * (P₁ - P₁')) = 1 := by
        have h1 := ajChar_pow_n_eq_one x y hy n hP₂ hdiff₁
        have h2 : ajChar τ P₂ ((n : ℂ) * (P₁ - P₁')) = (ajChar τ P₂ (P₁ - P₁')) ^ n := by
          simp only [ajChar, hτim]
          rw [← Complex.exp_nat_mul, riemannForm_nat_mul_right]
          congr 1
          push_cast
          ring
        rw [h2, h1]
      rw [htriv, mul_one]
    rw [hstep1]
    exact ajChar_well_defined_left x y hy hdiff₂ hP₁'
  · -- n-th root of unity
    intro P₁ P₂ hP₁ hP₂
    simp only [weilPairing, odaPairing]
    exact ajChar_pow_n_eq_one x y hy n hP₂ hP₁
  · -- Nondegeneracy
    intro a b hall
    have hQ1 : IsNTorsion τ n ((((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * τ) / (n : ℂ)) := by
      refine ⟨0, 1, ?_⟩
      simp only [latticePt]
      field_simp [hnC]
    have hQ2 : IsNTorsion τ n ((((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * τ) / (n : ℂ)) := by
      refine ⟨1, 0, ?_⟩
      simp only [latticePt]
      field_simp [hnC]
    have h1 := hall _ hQ1
    rw [hpart3 a b 0 1] at h1
    have h1' : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((a : ℤ) : ℂ) / (n : ℂ))) = 1 := by
      simpa using h1
    rcases exp_neg_two_pi_I_div_eq_one_iff n hn a h1' with ⟨ka, hka⟩
    have h2 := hall _ hQ2
    rw [hpart3 a b 1 0] at h2
    have h2' : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((((-b : ℤ)) : ℂ) / (n : ℂ))) = 1 := by
      simpa using h2
    rcases exp_neg_two_pi_I_div_eq_one_iff n hn (-b) h2' with ⟨kb, hkb⟩
    refine ⟨ka, -kb, ?_⟩
    have hb : b = (-kb) * (n : ℤ) := by linarith
    simp only [latticePt]
    rw [hka, hb]
    push_cast
    field_simp [hnC]

end OMA_mo_196453

theorem OMA.solution : type_of% @OMA.S_mo_196453.main :=
  ⟨OMA_mo_196453.prove_part1, OMA_mo_196453.prove_part2, OMA_mo_196453.prove_part3, OMA_mo_196453.prove_part4⟩
