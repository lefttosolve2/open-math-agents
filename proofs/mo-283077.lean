import OMAStatements.S_mo_283077
import Mathlib

/-!
# Proof of MO 283077: Derivatives of endpoint values of Schrodinger solutions

Proves `OMA.S_mo_283077.main`: for any continuous 1-periodic potential `V` symmetric
about `1/2`, fundamental solutions `(y₁, z₁)` and `(y₂, z₂)` of `y'' = (V - E) y`,
and any real `α, E` with `|y₁ E 1 + α * y₂ E 1| < 1`, the energy derivative
`deriv (fun e => y₁ e 1 + α * y₂ e 1) E` is nonzero.

Proof outline:
1. Extend the symmetry `V (1 - x) = V x` to all `x ∈ [0, 1]` using continuity and 1-periodicity.
2. Establish an elementary exponential energy bound on `[0, 1]` for forced systems
   `u' = v, v' = (V - E) u + g`, giving uniqueness, uniform boundedness in `e`, and
   Lipschitz convergence `y_e → y_E` on `[0, 1]` as `e → E`.
3. Deduce the Wronskian identity `y₁ E 1 * z₂ E 1 - z₁ E 1 * y₂ E 1 = 1` and time-reversal
   identities `y₂ E (1 - x) = y₂ E 1 * y₁ E x - z₂ E 1 * y₂ E x` and `y₁ E 1 ^ 2 - z₁ E 1 * y₂ E 1 = 1`,
   forcing `y₂ E 1 ≠ 0` and `z₂ E 1 = y₁ E 1`.
4. Use the Lagrange-Wronskian identity and the Fundamental Theorem of Calculus to obtain
   `f e - f E = -(e - E) * ∫ x in 0..1, y_e x * y₂ E (1 - x)` and pass to the limit `e → E`.
5. Multiply by `-y₂ E 1` to get
   `-y₂ E 1 * f'(E) = ∫ x in 0..1, y₂ E (1 - x) ^ 2 + f E * ∫ x in 0..1, y₂ E x * y₂ E (1 - x) > 0`
   by AM-GM and `|f E| < 1`.

Attribution:
- MathOverflow question 283077 (`https://mathoverflow.net/questions/283077`).
- Lean statement formalization: `@Aryan-Poonacha` (`statements/mo-283077.lean`, PR #119461).
- Complete Lean 4 proof: `bdolan02` with Antigravity (Gemini 4 Neon).
-/

namespace OMA.MO283077Proof

open OMA.S_mo_283077 Set Filter

/-- Symmetry `V (1 - x) = V x` on `[0, 1]` from 1-periodicity and symmetry on `(0, 1/2)`. -/
lemma potential_symm {V : ℝ → ℝ} (hper : Function.Periodic V 1)
    (heven : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), V (x + 1 / 2) = V (1 / 2 - x))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : V (1 - x) = V x := by
  rcases hx with ⟨hx0, hx1⟩
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simpa using hper 0
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · simpa using (hper 0).symm
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · have ht : 1 / 2 - x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have h := heven (1 / 2 - x) ht
    have h1 : 1 / 2 - x + 1 / 2 = 1 - x := by ring
    have h2 : 1 / 2 - (1 / 2 - x) = x := by ring
    rwa [h1, h2] at h
  · norm_num
  · have ht : x - 1 / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have h := heven (x - 1 / 2) ht
    have h1 : x - 1 / 2 + 1 / 2 = x := by ring
    have h2 : 1 / 2 - (x - 1 / 2) = 1 - x := by ring
    rw [h1, h2] at h
    exact h.symm

/-- Elementary exponential energy bound for forced linear 2nd-order ODEs on `[0, 1]`. -/
lemma energy_bound {V : ℝ → ℝ} {E M G : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hV : ∀ x ∈ Icc (0 : ℝ) 1, |V x - E| ≤ M)
    {u v g : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v ((V x - E) * u x + g x) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ G) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      u x ^ 2 + v x ^ 2 ≤ Real.exp (2 * M + 3) * (u 0 ^ 2 + v 0 ^ 2 + G ^ 2) := by
  set C : ℝ := 2 * M + 3
  let φ : ℝ → ℝ := fun x => Real.exp (-C * x) * (u x ^ 2 + v x ^ 2 + G ^ 2)
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (Real.exp (-C * x) *
        (2 * u x * v x + 2 * v x * ((V x - E) * u x + g x) - C * (u x ^ 2 + v x ^ 2 + G ^ 2))) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => Real.exp (-C * t)) (-C * Real.exp (-C * x)) x := by
      have := (hasDerivAt_id x).const_mul (-C)
      simpa [mul_comm] using this.exp
    have h2 : HasDerivAt (fun t => u t ^ 2 + v t ^ 2 + G ^ 2)
        (2 * u x * v x + 2 * v x * ((V x - E) * u x + g x)) x := by
      have hu2 : HasDerivAt (fun t => u t ^ 2) (2 * u x * v x) x := by
        have h := (hu x hx).mul (hu x hx)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [pow_two])).congr_deriv (by ring)
      have hv2 : HasDerivAt (fun t => v t ^ 2) (2 * v x * ((V x - E) * u x + g x)) x := by
        have h := (hv x hx).mul (hv x hx)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [pow_two])).congr_deriv (by ring)
      simpa using (hu2.add hv2).add_const (G ^ 2)
    have hprod := h1.mul h2
    exact (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hcont : ContinuousOn φ (Icc 0 1) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hnonpos : ∀ x ∈ interior (Icc (0 : ℝ) 1), deriv φ x ≤ 0 := by
    intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := interior_subset hx
    rw [(hderiv x hxIcc).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hVx : |V x - E| ≤ M := hV x hxIcc
    have hgx : |g x| ≤ G := hg x hxIcc
    have h1 : 2 * u x * v x ≤ u x ^ 2 + v x ^ 2 := by nlinarith [sq_nonneg (u x - v x)]
    have h2 : 2 * v x * ((V x - E) * u x) ≤ M * (u x ^ 2 + v x ^ 2) := by
      have habs : 2 * (v x * ((V x - E) * u x)) ≤ 2 * (|V x - E| * |u x| * |v x|) := by
        have := le_abs_self (v x * ((V x - E) * u x))
        rw [abs_mul, abs_mul] at this
        linarith
      have hmul : |V x - E| * (2 * |u x| * |v x|) ≤ M * (u x ^ 2 + v x ^ 2) := by
        have hsq : 2 * |u x| * |v x| ≤ u x ^ 2 + v x ^ 2 := by
          have := sq_nonneg (|u x| - |v x|)
          rw [sub_sq, sq_abs, sq_abs] at this
          linarith
        nlinarith [abs_nonneg (V x - E), abs_nonneg (u x), abs_nonneg (v x)]
      linarith
    have h3 : 2 * v x * g x ≤ v x ^ 2 + G ^ 2 := by
      have hg2 : g x ^ 2 ≤ G ^ 2 := by
        rw [← sq_abs (g x), ← sq_abs G, abs_of_nonneg hG]
        nlinarith [abs_nonneg (g x)]
      nlinarith [sq_nonneg (v x - g x)]
    have hCeq : C = 2 * M + 3 := rfl
    nlinarith [sq_nonneg (u x), sq_nonneg (v x), sq_nonneg G]
  have hanti : AntitoneOn φ (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      hnonpos
  intro x hx
  have hle : φ x ≤ φ 0 := hanti ⟨le_rfl, zero_le_one⟩ hx hx.1
  dsimp only [φ] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_le : Real.exp (C * x) ≤ Real.exp C := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ C := by linarith
    nlinarith [hx.2]
  have hpos : 0 < Real.exp (C * x) := Real.exp_pos _
  have hstep : u x ^ 2 + v x ^ 2 + G ^ 2 ≤ Real.exp (C * x) * (u 0 ^ 2 + v 0 ^ 2 + G ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hzero : C * x + -C * x = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hnn : 0 ≤ u 0 ^ 2 + v 0 ^ 2 + G ^ 2 := by positivity
  have hstep2 : Real.exp (C * x) * (u 0 ^ 2 + v 0 ^ 2 + G ^ 2) ≤
      Real.exp C * (u 0 ^ 2 + v 0 ^ 2 + G ^ 2) := by
    nlinarith
  nlinarith [sq_nonneg G]

/-- Uniqueness on `[0, 1]` for the homogeneous linear ODE. -/
lemma ode_unique_on {V : ℝ → ℝ} (hVcont : Continuous V) (E : ℝ)
    {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u₁ (v₁ x) x ∧ HasDerivAt v₁ ((V x - E) * u₁ x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u₂ (v₂ x) x ∧ HasDerivAt v₂ ((V x - E) * u₂ x) x)
    (hu0 : u₁ 0 = u₂ 0) (hv0 : v₁ 0 = v₂ 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, u₁ x = u₂ x ∧ v₁ x = v₂ x := by
  have hbdd : ∃ M ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, |V x - E| ≤ M := by
    have hcont : ContinuousOn (fun x => |V x - E|) (Icc 0 1) :=
      (hVcont.sub continuous_const).abs.continuousOn
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont
    exact ⟨|V m - E|, abs_nonneg _, fun x hx => hmax hx⟩
  obtain ⟨M, hM, hVM⟩ := hbdd
  have hbd := energy_bound hM le_rfl hVM
    (u := fun x => u₁ x - u₂ x) (v := fun x => v₁ x - v₂ x) (g := fun _ => 0)
    (fun x hx => (h1 x hx).1.sub (h2 x hx).1)
    (fun x hx => by
      have h := (h1 x hx).2.sub (h2 x hx).2
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring))
    (fun _ _ => by simp)
  intro x hx
  have hle := hbd x hx
  simp only [hu0, hv0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, mul_zero] at hle
  have hu : u₁ x - u₂ x = 0 := by nlinarith [sq_nonneg (u₁ x - u₂ x), sq_nonneg (v₁ x - v₂ x)]
  have hv : v₁ x - v₂ x = 0 := by nlinarith [sq_nonneg (u₁ x - u₂ x), sq_nonneg (v₁ x - v₂ x)]
  exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩

/-- The Wronskian of two solutions is constant. -/
lemma wronskian_eq_one {V : ℝ → ℝ} {E : ℝ} {y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (h1 : ∀ x, SolvesAt V E y₁ z₁ x) (h2 : ∀ x, SolvesAt V E y₂ z₂ x)
    (h0 : y₁ 0 = 1 ∧ z₁ 0 = 0 ∧ y₂ 0 = 0 ∧ z₂ 0 = 1) (x : ℝ) :
    y₁ x * z₂ x - z₁ x * y₂ x = 1 := by
  let W : ℝ → ℝ := fun t => y₁ t * z₂ t - z₁ t * y₂ t
  have hderiv : ∀ t, HasDerivAt W 0 t := by
    intro t
    have ha := (h1 t).1.mul (h2 t).2
    have hb := (h1 t).2.mul (h2 t).1
    exact ((ha.sub hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hconst : ∀ t, W t = W 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
  have hW0 : W 0 = 1 := by simp [W, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
  simpa [W, hW0] using hconst x

/-- Derivative of `t ↦ 1 - t`. -/
lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

/-- Derivative of `t ↦ f (1 - t)`. -/
lemma hasDerivAt_comp_one_sub {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' (1 - x)) :
    HasDerivAt (fun t : ℝ => f (1 - t)) (-f') x := by
  have h := hf.comp x (hasDerivAt_one_sub x)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

/-- Time-reversal identity for `y₂`. -/
lemma y2_rev {V : ℝ → ℝ} (hVcont : Continuous V)
    (hsymm : ∀ x ∈ Icc (0 : ℝ) 1, V (1 - x) = V x)
    {E : ℝ} {y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (h1 : ∀ x, SolvesAt V E y₁ z₁ x) (h2 : ∀ x, SolvesAt V E y₂ z₂ x)
    (h0 : y₁ 0 = 1 ∧ z₁ 0 = 0 ∧ y₂ 0 = 0 ∧ z₂ 0 = 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, y₂ (1 - x) = y₂ 1 * y₁ x - z₂ 1 * y₂ x := by
  have huniq := ode_unique_on hVcont E
    (u₁ := fun x => y₂ (1 - x)) (v₁ := fun x => -z₂ (1 - x))
    (u₂ := fun x => y₂ 1 * y₁ x - z₂ 1 * y₂ x)
    (v₂ := fun x => y₂ 1 * z₁ x - z₂ 1 * z₂ x)
    (fun x hx => by
      constructor
      · exact hasDerivAt_comp_one_sub (h2 (1 - x)).1
      · have h := (hasDerivAt_comp_one_sub (h2 (1 - x)).2).neg
        rw [hsymm x hx] at h
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring))
    (fun x _ => by
      constructor
      · exact ((h1 x).1.const_mul (y₂ 1)).sub ((h2 x).1.const_mul (z₂ 1))
      · have h := ((h1 x).2.const_mul (y₂ 1)).sub ((h2 x).2.const_mul (z₂ 1))
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring))
    (by simp [h0.1, h0.2.2.1])
    (by simp [h0.2.1, h0.2.2.2])
  intro x hx
  exact (huniq x hx).1

/-- Time-reversal identity for `y₁`. -/
lemma y1_rev {V : ℝ → ℝ} (hVcont : Continuous V)
    (hsymm : ∀ x ∈ Icc (0 : ℝ) 1, V (1 - x) = V x)
    {E : ℝ} {y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (h1 : ∀ x, SolvesAt V E y₁ z₁ x) (h2 : ∀ x, SolvesAt V E y₂ z₂ x)
    (h0 : y₁ 0 = 1 ∧ z₁ 0 = 0 ∧ y₂ 0 = 0 ∧ z₂ 0 = 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, y₁ (1 - x) = y₁ 1 * y₁ x - z₁ 1 * y₂ x := by
  have huniq := ode_unique_on hVcont E
    (u₁ := fun x => y₁ (1 - x)) (v₁ := fun x => -z₁ (1 - x))
    (u₂ := fun x => y₁ 1 * y₁ x - z₁ 1 * y₂ x)
    (v₂ := fun x => y₁ 1 * z₁ x - z₁ 1 * z₂ x)
    (fun x hx => by
      constructor
      · exact hasDerivAt_comp_one_sub (h1 (1 - x)).1
      · have h := (hasDerivAt_comp_one_sub (h1 (1 - x)).2).neg
        rw [hsymm x hx] at h
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring))
    (fun x _ => by
      constructor
      · exact ((h1 x).1.const_mul (y₁ 1)).sub ((h2 x).1.const_mul (z₁ 1))
      · have h := ((h1 x).2.const_mul (y₁ 1)).sub ((h2 x).2.const_mul (z₁ 1))
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring))
    (by simp [h0.1, h0.2.2.1])
    (by simp [h0.2.1, h0.2.2.2])
  intro x hx
  exact (huniq x hx).1

/-- Main theorem of MO 283077. -/
theorem main_proof : ∀ (V : ℝ → ℝ), Continuous V → Function.Periodic V 1 →
    (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), V (x + 1 / 2) = V (1 / 2 - x)) →
    ∀ (y₁ z₁ y₂ z₂ : ℝ → ℝ → ℝ),
    (∀ E x, SolvesAt V E (y₁ E) (z₁ E) x) →
    (∀ E x, SolvesAt V E (y₂ E) (z₂ E) x) →
    (∀ E, y₁ E 0 = 1 ∧ z₁ E 0 = 0 ∧ y₂ E 0 = 0 ∧ z₂ E 0 = 1) →
    ∀ α E : ℝ, |y₁ E 1 + α * y₂ E 1| < 1 →
      deriv (fun e => y₁ e 1 + α * y₂ e 1) E ≠ 0 := by
  intro V hVcont hper heven y₁ z₁ y₂ z₂ h1 h2 h0 α E hf_lt
  have hsymm : ∀ x ∈ Icc (0 : ℝ) 1, V (1 - x) = V x :=
    fun x hx => potential_symm hper heven hx
  have hy2_rev := y2_rev hVcont hsymm (h1 E) (h2 E) (h0 E)
  have hy1_rev := y1_rev hVcont hsymm (h1 E) (h2 E) (h0 E)
  -- Show y₂ E 1 ≠ 0 and z₂ E 1 = y₁ E 1
  have hy1_at1 : 1 = y₁ E 1 * y₁ E 1 - z₁ E 1 * y₂ E 1 := by
    have := hy1_rev 1 ⟨zero_le_one, le_rfl⟩
    simpa [(h0 E).1] using this
  have hy2_at1 : 0 = y₂ E 1 * y₁ E 1 - z₂ E 1 * y₂ E 1 := by
    have := hy2_rev 1 ⟨zero_le_one, le_rfl⟩
    simpa [(h0 E).2.2.1] using this
  have hy2_ne : y₂ E 1 ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero, sub_zero] at hy1_at1
    rw [hzero, mul_zero, add_zero] at hf_lt
    have hsq : |y₁ E 1| ^ 2 = 1 := by rw [sq_abs]; linarith
    have hlt2 : |y₁ E 1| ^ 2 < 1 := by nlinarith [abs_nonneg (y₁ E 1)]
    linarith
  have hz2_eq : z₂ E 1 = y₁ E 1 := by
    have : y₂ E 1 * (y₁ E 1 - z₂ E 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact False.elim (hy2_ne h)
    · linarith
  -- Define f, y_e, z_e, w, w'
  let f : ℝ → ℝ := fun e => y₁ e 1 + α * y₂ e 1
  let ye : ℝ → ℝ → ℝ := fun e x => y₁ e x + α * y₂ e x
  let ze : ℝ → ℝ → ℝ := fun e x => z₁ e x + α * z₂ e x
  let w : ℝ → ℝ := fun x => y₂ E (1 - x)
  let w' : ℝ → ℝ := fun x => -z₂ E (1 - x)
  have hye_sol : ∀ e x, SolvesAt V e (ye e) (ze e) x := by
    intro e x
    constructor
    · exact (h1 e x).1.add ((h2 e x).1.const_mul α)
    · have h := (h1 e x).2.add ((h2 e x).2.const_mul α)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hw_cont : Continuous w :=
    (fun x => (h2 E x).1.continuousAt) |> continuous_iff_continuousAt.mpr |>.comp
      (continuous_const.sub continuous_id)
  have hye_cont : ∀ e, Continuous (ye e) := fun e =>
    continuous_iff_continuousAt.mpr fun x => (hye_sol e x).1.continuousAt
  -- Exact difference quotient identity via FTC on [0, 1]
  have hdiff_id : ∀ e : ℝ, f e - f E = -(e - E) * ∫ x in (0 : ℝ)..1, ye e x * w x := by
    intro e
    let H : ℝ → ℝ := fun x => ye e x * w' x - ze e x * w x
    have hHderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt H ((e - E) * (ye e x * w x)) x := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have hw1 : HasDerivAt w (w' x) x :=
        hasDerivAt_comp_one_sub (h2 E (1 - x)).1
      have hw2 : HasDerivAt w' ((V x - E) * w x) x := by
        have h := (hasDerivAt_comp_one_sub (h2 E (1 - x)).2).neg
        rw [hsymm x hx] at h
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
      have ha := (hye_sol e x).1.mul hw2
      have hb := (hye_sol e x).2.mul hw1
      exact ((ha.sub hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x => (e - E) * (ye e x * w x)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((hye_cont e).mul hw_cont)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hHderiv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    have hH1 : H 1 = -f e := by
      simp [H, f, ye, ze, w, w', (h0 E).2.2.1, (h0 E).2.2.2]
    have hH0 : H 0 = -f E := by
      simp [H, f, ye, ze, w, w', (h0 e).1, (h0 e).2.1, (h0 e).2.2.1, (h0 e).2.2.2, hz2_eq]
      ring
    linarith
  -- Uniform bound on |V x - E| on [0, 1]
  have hVbdd : ∃ M ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, |V x - E| ≤ M := by
    have hcont : ContinuousOn (fun x => |V x - E|) (Icc 0 1) :=
      (hVcont.sub continuous_const).abs.continuousOn
    obtain ⟨m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont
    exact ⟨|V m - E|, abs_nonneg _, fun x hx => hmax hx⟩
  obtain ⟨M, hM, hVM⟩ := hVbdd
  -- Uniform bound on |w x| on [0, 1]
  have hwbdd : ∃ W ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ W := by
    obtain ⟨m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      hw_cont.abs.continuousOn
    exact ⟨|w m|, abs_nonneg _, fun x hx => hmax hx⟩
  obtain ⟨W, hW, hwW⟩ := hwbdd
  -- Uniform bound on |ye e x| for |e - E| ≤ 1 and x ∈ [0, 1]
  set B : ℝ := Real.sqrt (Real.exp (2 * (M + 1) + 3) * (1 + α ^ 2))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hye_bdd : ∀ e, |e - E| ≤ 1 → ∀ x ∈ Icc (0 : ℝ) 1, |ye e x| ≤ B := by
    intro e he x hx
    have hVe : ∀ t ∈ Icc (0 : ℝ) 1, |V t - e| ≤ M + 1 := by
      intro t ht
      have htri : |V t - e| ≤ |V t - E| + |E - e| := by
        simpa [sub_add_sub_cancel] using abs_add_le (V t - E) (E - e)
      have hEe : |E - e| = |e - E| := abs_sub_comm E e
      linarith [hVM t ht]
    have hbd := energy_bound (by linarith : 0 ≤ M + 1) le_rfl hVe
      (u := ye e) (v := ze e) (g := fun _ => 0)
      (fun t _ => (hye_sol e t).1)
      (fun t _ => by simpa using (hye_sol e t).2)
      (fun _ _ => by simp) x hx
    have h0ye : ye e 0 = 1 := by simp [ye, (h0 e).1, (h0 e).2.2.1]
    have h0ze : ze e 0 = α := by simp [ze, (h0 e).2.1, (h0 e).2.2.2]
    rw [h0ye, h0ze] at hbd
    have hsq : ye e x ^ 2 ≤ Real.exp (2 * (M + 1) + 3) * (1 + α ^ 2) := by
      nlinarith [sq_nonneg (ze e x)]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  -- Uniform Lipschitz bound |ye e x - ye E x| ≤ K1 * |e - E| for |e - E| ≤ 1
  set K1 : ℝ := Real.sqrt (Real.exp (2 * M + 3)) * B
  have hK1_nn : 0 ≤ K1 := mul_nonneg (Real.sqrt_nonneg _) hB_nn
  have hye_lip : ∀ e, |e - E| ≤ 1 → ∀ x ∈ Icc (0 : ℝ) 1, |ye e x - ye E x| ≤ K1 * |e - E| := by
    intro e he x hx
    have hbd := energy_bound hM (mul_nonneg (abs_nonneg (e - E)) hB_nn) hVM
      (u := fun t => ye e t - ye E t)
      (v := fun t => ze e t - ze E t)
      (g := fun t => -(e - E) * ye e t)
      (fun t _ => (hye_sol e t).1.sub (hye_sol E t).1)
      (fun t _ => by
        have h := (hye_sol e t).2.sub (hye_sol E t).2
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring))
      (fun t ht => by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (hye_bdd e he t ht) (abs_nonneg _))
      x hx
    have hu0 : ye e 0 - ye E 0 = 0 := by
      simp [ye, (h0 e).1, (h0 e).2.2.1, (h0 E).1, (h0 E).2.2.1]
    have hv0 : ze e 0 - ze E 0 = 0 := by
      simp [ze, (h0 e).2.1, (h0 e).2.2.2, (h0 E).2.1, (h0 E).2.2.2]
    rw [hu0, hv0] at hbd
    have hsq : (ye e x - ye E x) ^ 2 ≤ Real.exp (2 * M + 3) * (|e - E| * B) ^ 2 := by
      nlinarith [sq_nonneg (ze e x - ze E x)]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Real.exp_pos _).le,
      Real.sqrt_sq (mul_nonneg (abs_nonneg _) hB_nn)] at hsqrt
    have : Real.sqrt (Real.exp (2 * M + 3)) * (|e - E| * B) = K1 * |e - E| := by
      dsimp only [K1]; ring
    linarith
  -- Compute HasDerivAt f L E
  set L : ℝ := -(∫ x in (0 : ℝ)..1, ye E x * w x)
  have hf_deriv : HasDerivAt f L E := by
    rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero_norm' (a := fun e => (K1 * W) * |e - E|) ?_ ?_
    · filter_upwards [Metric.ball_mem_nhds E zero_lt_one] with e he
      have he1 : |e - E| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at he
        exact he.le
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]
      by_cases hne : e = E
      · subst hne; simp
      · have hne0 : |e - E| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
        have heq : f e - f E - (e - E) * L = -(e - E) * ∫ x in (0 : ℝ)..1, (ye e x - ye E x) * w x := by
          rw [hdiff_id e]
          have hsub_int : ∫ x in (0 : ℝ)..1, (ye e x - ye E x) * w x =
              (∫ x in (0 : ℝ)..1, ye e x * w x) - (∫ x in (0 : ℝ)..1, ye E x * w x) := by
            have h1i : IntervalIntegrable (fun x => ye e x * w x) MeasureTheory.volume 0 1 :=
              ((hye_cont e).mul hw_cont).intervalIntegrable 0 1
            have h2i : IntervalIntegrable (fun x => ye E x * w x) MeasureTheory.volume 0 1 :=
              ((hye_cont E).mul hw_cont).intervalIntegrable 0 1
            have hfun : (fun x => (ye e x - ye E x) * w x) =
                fun x => ye e x * w x - ye E x * w x := by
              funext x; ring
            rw [hfun, intervalIntegral.integral_sub h1i h2i]
          rw [hsub_int]
          dsimp only [L]
          ring
        simp only [Real.norm_eq_abs, smul_eq_mul, abs_abs]
        rw [heq, abs_mul, abs_neg]
        have hinv : |e - E|⁻¹ * (|e - E| * |∫ x in (0 : ℝ)..1, (ye e x - ye E x) * w x|) =
            |∫ x in (0 : ℝ)..1, (ye e x - ye E x) * w x| := by
          rw [← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
        rw [hinv]
        have hbd_int : ‖∫ x in (0 : ℝ)..1, (ye e x - ye E x) * w x‖ ≤
            (K1 * W * |e - E|) * |1 - (0 : ℝ)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
          rw [uIoc_of_le zero_le_one] at hx
          have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          have h1b := hye_lip e he1 x hxIcc
          have h2b := hwW x hxIcc
          calc |ye e x - ye E x| * |w x|
              ≤ (K1 * |e - E|) * W := mul_le_mul h1b h2b (abs_nonneg _) (mul_nonneg hK1_nn (abs_nonneg _))
            _ = K1 * W * |e - E| := by ring
        rw [Real.norm_eq_abs] at hbd_int
        simpa [mul_assoc] using hbd_int
    · have h0t : Tendsto (fun e : ℝ => (K1 * W) * |e - E|) (nhds E) (nhds ((K1 * W) * |E - E|)) :=
        ((continuous_id.sub continuous_const).abs.const_mul (K1 * W)).continuousAt
      simpa using h0t
  -- Prove -y₂ E 1 * L > 0
  rw [hf_deriv.deriv]
  intro hL0
  set I₂ : ℝ := ∫ x in (0 : ℝ)..1, y₂ E x ^ 2
  set I₁₂ : ℝ := ∫ x in (0 : ℝ)..1, y₂ E x * w x
  have hy2_cont : Continuous (y₂ E) :=
    continuous_iff_continuousAt.mpr fun x => (h2 E x).1.continuousAt
  have hIw_eq : ∫ x in (0 : ℝ)..1, w x ^ 2 = I₂ := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun t => y₂ E t ^ 2) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simpa [w, I₂] using hsub
  -- Key algebraic identity: y₂ E 1 * ye E x = w x + f E * y₂ E x on [0, 1]
  have hkey : ∀ x ∈ Icc (0 : ℝ) 1, y₂ E 1 * ye E x = w x + f E * y₂ E x := by
    intro x hx
    have hr := hy2_rev x hx
    rw [hz2_eq] at hr
    dsimp only [ye, w, f]
    linarith
  have hprod_zero : I₂ + f E * I₁₂ = 0 := by
    have h0eq : -y₂ E 1 * L = 0 := by rw [hL0, mul_zero]
    have hL_eq : -y₂ E 1 * L = ∫ x in (0 : ℝ)..1, (y₂ E 1 * ye E x) * w x := by
      dsimp only [L]
      rw [mul_neg, neg_mul, neg_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      ring
    have hcongr : ∫ x in (0 : ℝ)..1, (y₂ E 1 * ye E x) * w x =
        ∫ x in (0 : ℝ)..1, (w x ^ 2 + f E * (y₂ E x * w x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [hkey x hx]; ring
    have hsplit : ∫ x in (0 : ℝ)..1, (w x ^ 2 + f E * (y₂ E x * w x)) = I₂ + f E * I₁₂ := by
      have hi1 : IntervalIntegrable (fun x => w x ^ 2) MeasureTheory.volume 0 1 :=
        (hw_cont.pow 2).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun x => f E * (y₂ E x * w x)) MeasureTheory.volume 0 1 :=
        (continuous_const.mul (hy2_cont.mul hw_cont)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hIw_eq]
    linarith
  -- Strictly positive I₂ > 0
  have hI2_pos : 0 < I₂ := by
    have hderiv0 : HasDerivAt (y₂ E) 1 0 := by
      simpa [(h0 E).2.2.2] using (h2 E 0).1
    have hslope : Tendsto (fun x : ℝ => (y₂ E x - y₂ E 0) / (x - 0)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have := hderiv0.tendsto_slope_zero
      refine (this.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [sub_zero, div_eq_inv_mul]
    have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), (0 : ℝ) < (y₂ E x - y₂ E 0) / (x - 0) :=
      hslope.eventually (Ioi_mem_nhds zero_lt_one)
    have hev_lt : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x < (1 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have hmem : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hall : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0),
        x ∈ Ioi (0 : ℝ) ∧ x < (1 : ℝ) ∧ (0 : ℝ) < (y₂ E x - y₂ E 0) / (x - 0) :=
      hmem.and (hev_lt.and hev)
    obtain ⟨x₀, hx₀_pos, hx₀_lt, hq_pos⟩ := hall.exists
    have hy2_x0_pos : 0 < y₂ E x₀ := by
      rw [(h0 E).2.2.1, sub_zero, sub_zero] at hq_pos
      exact (div_pos_iff_of_pos_right hx₀_pos).mp hq_pos
    exact intervalIntegral.integral_pos zero_lt_one (hy2_cont.pow 2).continuousOn
      (fun x _ => sq_nonneg _) ⟨x₀, ⟨hx₀_pos.le, hx₀_lt.le⟩, sq_pos_of_pos hy2_x0_pos⟩
  -- AM-GM bound |I₁₂| ≤ I₂
  have hI12_le : |I₁₂| ≤ I₂ := by
    have h1 : |I₁₂| ≤ ∫ x in (0 : ℝ)..1, |y₂ E x * w x| := by
      simpa [Real.norm_eq_abs, I₁₂] using
        intervalIntegral.norm_integral_le_integral_norm zero_le_one (f := fun x => y₂ E x * w x)
    have h2 : ∫ x in (0 : ℝ)..1, |y₂ E x * w x| ≤
        ∫ x in (0 : ℝ)..1, ((y₂ E x ^ 2 + w x ^ 2) / 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hy2_cont.mul hw_cont).abs.intervalIntegrable 0 1)
        (((hy2_cont.pow 2).add (hw_cont.pow 2)).div_const 2 |>.intervalIntegrable 0 1)
        fun x _ => ?_
      have hsq : 0 ≤ (|y₂ E x| - |w x|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at hsq
      rw [abs_mul]
      linarith
    have h3 : ∫ x in (0 : ℝ)..1, ((y₂ E x ^ 2 + w x ^ 2) / 2) = I₂ := by
      have hi1 : IntervalIntegrable (fun x => y₂ E x ^ 2) MeasureTheory.volume 0 1 :=
        (hy2_cont.pow 2).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun x => w x ^ 2) MeasureTheory.volume 0 1 :=
        (hw_cont.pow 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2, hIw_eq]
      ring
    linarith
  -- Contradiction: |f E * I₁₂| < I₂ vs I₂ + f E * I₁₂ = 0
  have hstrict : |f E * I₁₂| < I₂ := by
    rw [abs_mul]
    calc |f E| * |I₁₂| ≤ |f E| * I₂ := mul_le_mul_of_nonneg_left hI12_le (abs_nonneg _)
      _ < 1 * I₂ := mul_lt_mul_of_pos_right hf_lt hI2_pos
      _ = I₂ := one_mul _
  have habs_eq : |f E * I₁₂| = I₂ := by
    have : f E * I₁₂ = -I₂ := by linarith
    rw [this, abs_neg, abs_of_pos hI2_pos]
  linarith

end OMA.MO283077Proof

open OMA.MO283077Proof in
theorem OMA.solution : type_of% @OMA.S_mo_283077.main := main_proof
