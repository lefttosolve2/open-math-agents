import OMAStatements.S_mo_468110
import Mathlib

open Complex in
/-- One variation-of-parameters term. -/
noncomputable def OMA.T (h : ℝ → ℂ) (A c : ℂ) (y : ℝ) : ℂ :=
  A * cexp (c * y) * ∫ ξ in (0 : ℝ)..y, cexp (-(c * ξ)) * h ξ

open Complex in
theorem OMA.key (A c : ℂ) (h : ℝ → ℂ) (hh : Continuous h) (x : ℝ) :
    HasDerivAt (OMA.T h A c) (c * OMA.T h A c x + A * h x) x := by
  have hc : HasDerivAt (fun z : ℂ => cexp (c * z)) (cexp (c * x) * c) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul c).cexp
  have h1 : HasDerivAt (fun y : ℝ => cexp (c * y)) (cexp (c * x) * c) x := hc.comp_ofReal
  have hg : Continuous fun ξ : ℝ => cexp (-(c * ξ)) * h ξ := by fun_prop
  have h2 : HasDerivAt (fun y : ℝ => ∫ ξ in (0 : ℝ)..y, cexp (-(c * ξ)) * h ξ)
      (cexp (-(c * x)) * h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have e : cexp (c * x) * cexp (-(c * x)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have h3 : HasDerivAt (fun y : ℝ => A * cexp (c * y) * ∫ ξ in (0 : ℝ)..y, cexp (-(c * ξ)) * h ξ)
      (A * (cexp (c * x) * c) * (∫ ξ in (0 : ℝ)..x, cexp (-(c * ξ)) * h ξ) +
        A * cexp (c * x) * (cexp (-(c * x)) * h x)) x := (h1.const_mul A).mul h2
  refine HasDerivAt.congr_deriv (f := OMA.T h A c) h3 ?_
  unfold OMA.T
  linear_combination (A * h x) * e

open Complex in
theorem OMA.step (h : ℝ → ℂ) (hh : Continuous h) (K d cj e0 e1 e2 A0 A1 A2 c0 c1 c2 : ℂ)
    (x : ℝ) :
    HasDerivAt (fun y : ℝ => d * cexp (cj * y) +
        K * (e0 * OMA.T h A0 c0 y + e1 * OMA.T h A1 c1 y + e2 * OMA.T h A2 c2 y))
      (d * cj * cexp (cj * x) +
        K * (e0 * c0 * OMA.T h A0 c0 x + e1 * c1 * OMA.T h A1 c1 x + e2 * c2 * OMA.T h A2 c2 x)
        + K * (e0 * A0 + e1 * A1 + e2 * A2) * h x) x := by
  have hc : HasDerivAt (fun z : ℂ => cexp (cj * z)) (cexp (cj * x) * cj) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul cj).cexp
  have h1 : HasDerivAt (fun y : ℝ => cexp (cj * y)) (cexp (cj * x) * cj) x := hc.comp_ofReal
  have h3 : HasDerivAt (fun y : ℝ => d * cexp (cj * y) +
        K * (e0 * OMA.T h A0 c0 y + e1 * OMA.T h A1 c1 y + e2 * OMA.T h A2 c2 y))
      (d * (cexp (cj * x) * cj) + K * (e0 * (c0 * OMA.T h A0 c0 x + A0 * h x) +
        e1 * (c1 * OMA.T h A1 c1 x + A1 * h x) + e2 * (c2 * OMA.T h A2 c2 x + A2 * h x))) x :=
    (h1.const_mul d).add
    (((((OMA.key A0 c0 h hh x).const_mul e0).add ((OMA.key A1 c1 h hh x).const_mul e1)).add
      ((OMA.key A2 c2 h hh x).const_mul e2)).const_mul K)
  refine h3.congr_deriv ?_
  ring

open Complex in
theorem OMA.alg1 (K k α : ℂ) (hs : 1 + α + α ^ 2 = 0) (hα3 : α ^ 3 = 1) :
    K * ((I * k) ^ 1 * 1 + (I * α * k) ^ 1 * α + (I * α ^ 2 * k) ^ 1 * α ^ 2) = 0 := by
  linear_combination K * I * k * hs + K * I * k * α * hα3

open Complex in
theorem OMA.alg2 (k α : ℂ) (hk : k ≠ 0) (hα3 : α ^ 3 = 1) :
    1 / (3 * k ^ 2) * ((I * k) ^ 2 * 1 + (I * α * k) ^ 2 * α + (I * α ^ 2 * k) ^ 2 * α ^ 2)
      = -1 := by
  have hk2 : 1 / (3 * k ^ 2) * k ^ 2 = 1 / 3 := by field_simp
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / (3 * k ^ 2) * k ^ 2 * (1 + α ^ 3 + α ^ 6)) * hI
    - (1 / (3 * k ^ 2)) * k ^ 2 * (α ^ 3 + 2) * hα3 - 3 * hk2

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_468110.main := by
  intro u k j ψ hu hk hψ heq x hx
  set α : ℂ := OMA.S_mo_468110.alpha with hα
  have hα3 : α ^ 3 = 1 := by
    rw [hα, OMA.S_mo_468110.alpha, ← Complex.exp_nat_mul]
    have : ((3 : ℕ) : ℂ) * (2 * Real.pi * I / 3) = 2 * Real.pi * I := by
      push_cast
      ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hα1 : α ≠ 1 := by
    rw [hα, OMA.S_mo_468110.alpha]
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h2 : (1 : ℂ) = 3 * n := by
      have h3 : (2 * Real.pi * I : ℂ) * 1 = (2 * Real.pi * I) * (3 * n) := by
        linear_combination 3 * hn
      exact mul_left_cancel₀ hpi h3
    have h4 : (1 : ℤ) = 3 * n := by exact_mod_cast h2
    omega
  have hs : 1 + α + α ^ 2 = 0 := by
    have h1 : (α - 1) * (1 + α + α ^ 2) = 0 := by
      linear_combination hα3
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2) hα1
    · exact h2
  have hαj : (α ^ (j : ℕ)) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hα3, one_pow]
  set h : ℝ → ℂ := fun ξ => (u ξ : ℂ) * ψ ξ with hh
  have hcont : Continuous h := by
    have : Continuous fun ξ : ℝ => (u ξ : ℂ) := Complex.continuous_ofReal.comp hu
    exact this.mul hψ
  set c0 : ℂ := I * k with hc0
  set c1 : ℂ := I * α * k with hc1
  set c2 : ℂ := I * α ^ 2 * k with hc2
  set cj : ℂ := I * α ^ (j : ℕ) * k with hcj
  set K : ℂ := 1 / (3 * k ^ 2) with hK
  -- the functions Psi n
  let Ψ : ℕ → ℝ → ℂ := fun n y => cj ^ n * cexp (cj * y) +
    K * (c0 ^ n * OMA.T h 1 c0 y + c1 ^ n * OMA.T h α c1 y + c2 ^ n * OMA.T h (α ^ 2) c2 y)
  have hint : ∀ y : ℝ, (∫ ξ in (0 : ℝ)..y,
      (cexp (c0 * (y - ξ)) + α * cexp (c1 * (y - ξ)) + α ^ 2 * cexp (c2 * (y - ξ)))
        * (u ξ : ℂ) * ψ ξ) = OMA.T h 1 c0 y + OMA.T h α c1 y + OMA.T h (α ^ 2) c2 y := by
    intro y
    have hpt : ∀ ξ : ℝ, (cexp (c0 * (y - ξ)) + α * cexp (c1 * (y - ξ)) +
        α ^ 2 * cexp (c2 * (y - ξ))) * (u ξ : ℂ) * ψ ξ =
        1 * cexp (c0 * y) * (cexp (-(c0 * ξ)) * h ξ) + α * cexp (c1 * y) * (cexp (-(c1 * ξ)) * h ξ)
          + α ^ 2 * cexp (c2 * y) * (cexp (-(c2 * ξ)) * h ξ) := by
      intro ξ
      have e : ∀ c : ℂ, cexp (c * (y - ξ)) = cexp (c * y) * cexp (-(c * ξ)) := by
        intro c
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [e, e, e, hh]
      ring
    have hg : ∀ c : ℂ, Continuous fun ξ : ℝ => cexp (-(c * ξ)) * h ξ := by
      intro c
      fun_prop
    have hg' : ∀ B c : ℂ, IntervalIntegrable (fun ξ : ℝ => B * (cexp (-(c * ξ)) * h ξ))
        MeasureTheory.volume 0 y := fun B c => (continuous_const.mul (hg c)).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun ξ _ => hpt ξ)]
    rw [intervalIntegral.integral_add ((hg' _ _).add (hg' _ _)) (hg' _ _),
      intervalIntegral.integral_add (hg' _ _) (hg' _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  have hΨ0 : ∀ y : ℝ, 0 ≤ y → ψ y = Ψ 0 y := by
    intro y hy
    have := heq y hy
    rw [hint y] at this
    rw [this]
    simp only [Ψ, pow_zero, one_mul]
  have hstep : ∀ (n : ℕ) (y : ℝ), HasDerivAt (Ψ n)
      (Ψ (n + 1) y + K * (c0 ^ n * 1 + c1 ^ n * α + c2 ^ n * α ^ 2) * h y) y := by
    intro n y
    have := OMA.step h hcont K (cj ^ n) cj (c0 ^ n) (c1 ^ n) (c2 ^ n) 1 α (α ^ 2) c0 c1 c2 y
    convert this using 1
    simp only [Ψ]
    ring
  have hev : ∀ y : ℝ, 0 < y → ∀ᶠ z in nhds y, 0 < z := fun y hy => lt_mem_nhds hy
  have hd1 : ∀ y : ℝ, 0 < y → deriv ψ y = Ψ 1 y := by
    intro y hy
    have h1 : ψ =ᶠ[nhds y] Ψ 0 := (hev y hy).mono fun z hz => hΨ0 z hz.le
    rw [h1.deriv_eq, (hstep 0 y).deriv]
    have : K * (c0 ^ 0 * 1 + c1 ^ 0 * α + c2 ^ 0 * α ^ 2) = 0 := by
      rw [pow_zero, pow_zero, pow_zero]
      linear_combination K * hs
    rw [this]
    simp
  have hd2 : ∀ y : ℝ, 0 < y → deriv (deriv ψ) y = Ψ 2 y := by
    intro y hy
    have h1 : deriv ψ =ᶠ[nhds y] Ψ 1 := (hev y hy).mono fun z hz => hd1 z hz
    rw [h1.deriv_eq, (hstep 1 y).deriv]
    have : K * (c0 ^ 1 * 1 + c1 ^ 1 * α + c2 ^ 1 * α ^ 2) = 0 := OMA.alg1 K k α hs hα3
    rw [this]
    simp
  have hd3 : deriv (deriv (deriv ψ)) x = Ψ 3 x - h x := by
    have h1 : deriv (deriv ψ) =ᶠ[nhds x] Ψ 2 := (hev x hx).mono fun z hz => hd2 z hz
    rw [h1.deriv_eq, (hstep 2 x).deriv]
    have : K * (c0 ^ 2 * 1 + c1 ^ 2 * α + c2 ^ 2 * α ^ 2) = -1 := OMA.alg2 k α hk hα3
    rw [this]
    ring
  have hc3 : ∀ y : ℝ, Ψ 3 y = (I * k) ^ 3 * Ψ 0 y := by
    intro y
    have e0 : c0 ^ 3 = (I * k) ^ 3 := by rw [hc0]
    have e1 : c1 ^ 3 = (I * k) ^ 3 := by
      rw [hc1]
      linear_combination (I * k) ^ 3 * hα3
    have e2 : c2 ^ 3 = (I * k) ^ 3 := by
      rw [hc2]
      linear_combination (I * k) ^ 3 * (α ^ 3 + 1) * hα3
    have ej : cj ^ 3 = (I * k) ^ 3 := by
      rw [hcj]
      linear_combination (I * k) ^ 3 * hαj
    simp only [Ψ, pow_zero, one_mul]
    rw [e0, e1, e2, ej]
    ring
  rw [hd3, hc3 x, ← hΨ0 x hx.le]
  change c0 ^ 3 * ψ x - (u x : ℂ) * ψ x + ((u x : ℂ) - c0 ^ 3) * ψ x = 0
  ring
