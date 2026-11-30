import OMAStatements.S_mo_330359
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

-- Problem: an ODE characterization of L(x) = x + exp(x) log(x) (MathOverflow 330359)
-- Proof: L satisfies the equation by direct differentiation. For uniqueness, g = f - L solves
-- x g'' - (2x - 1) g' + (x - 1) g = 0 with g(1) = g'(1) = 0; then w = x (g' - g) e^(-x) has
-- derivative e^(-x) times the left side, so w = w(1) = 0, hence g' = g, and g e^(-x) is
-- constant, equal to 0.

namespace OMA.P330359

open OMA.S_mo_330359 Real Set

noncomputable def Lp (x : ℝ) : ℝ := 1 + (exp x * log x + exp x * x⁻¹)

noncomputable def Lpp (x : ℝ) : ℝ :=
  exp x * log x + exp x * x⁻¹ + (exp x * x⁻¹ + exp x * (-(x ^ 2)⁻¹))

theorem hasDerivAt_L {x : ℝ} (hx : 0 < x) : HasDerivAt L (Lp x) x := by
  have h : HasDerivAt (fun y => y + exp y * log y) (1 + (exp x * log x + exp x * x⁻¹)) x :=
    HasDerivAt.add (hasDerivAt_id' x)
      (HasDerivAt.mul (Real.hasDerivAt_exp x) (Real.hasDerivAt_log hx.ne'))
  exact h

theorem hasDerivAt_Lp {x : ℝ} (hx : 0 < x) : HasDerivAt Lp (Lpp x) x := by
  have h : HasDerivAt (fun y => 1 + (exp y * log y + exp y * y⁻¹))
      (exp x * log x + exp x * x⁻¹ + (exp x * x⁻¹ + exp x * (-(x ^ 2)⁻¹))) x :=
    HasDerivAt.const_add 1
      (HasDerivAt.add (HasDerivAt.mul (Real.hasDerivAt_exp x) (Real.hasDerivAt_log hx.ne'))
        (HasDerivAt.mul (Real.hasDerivAt_exp x) (hasDerivAt_inv hx.ne')))
  exact h

theorem L_ode {x : ℝ} (hx : 0 < x) :
    x * Lpp x - (2 * x - 1) * Lp x + (x - 1) * L x = x ^ 2 - 3 * x + 1 := by
  unfold Lpp Lp L
  field_simp
  ring

theorem L_one : L 1 = 1 := by simp [L]

theorem Lpp_one : Lpp 1 = exp 1 := by simp [Lpp]

theorem const_of (h : ℝ → ℝ) (hd : ∀ x, 0 < x → HasDerivAt h 0 x) :
    ∀ x, 0 < x → h x = h 1 := by
  intro x hx
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) (show x ∈ Ioi (0 : ℝ) from hx)
    (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)

theorem eventually_eq {f g : ℝ → ℝ} (h : ∀ x, 0 < x → f x = g x) {x : ℝ} (hx : 0 < x) :
    f =ᶠ[nhds x] g :=
  Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => h y hy

end OMA.P330359

open OMA.S_mo_330359 OMA.P330359 Real in
theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hd
  constructor
  · rintro ⟨hode, h1, h2⟩
    let g : ℝ → ℝ := fun x => f x - L x
    let g' : ℝ → ℝ := fun x => f' x - Lp x
    let g'' : ℝ → ℝ := fun x => f'' x - Lpp x
    have hg : ∀ x, 0 < x → HasDerivAt g (g' x) x := fun x hx =>
      HasDerivAt.sub (hd x hx).1 (hasDerivAt_L hx)
    have hg' : ∀ x, 0 < x → HasDerivAt g' (g'' x) x := fun x hx =>
      HasDerivAt.sub (hd x hx).2 (hasDerivAt_Lp hx)
    have hom : ∀ x, 0 < x → x * g'' x - (2 * x - 1) * g' x + (x - 1) * g x = 0 := by
      intro x hx
      have e1 := hode x hx
      have e2 := L_ode hx
      simp only [g, g', g'']
      linear_combination e1 - e2
    have hg1 : g 1 = 0 := by simp only [g]; rw [h1, L_one]; ring
    have hg''1 : g'' 1 = 0 := by simp only [g'']; rw [h2, Lpp_one]; ring
    have hg'1 : g' 1 = 0 := by
      have := hom 1 one_pos
      rw [hg1, hg''1] at this
      linarith
    -- w = x (g' - g) e^(-x) is constant
    have hw : ∀ x, 0 < x →
        HasDerivAt (fun y => y * (g' y - g y) * exp (-y)) 0 x := by
      intro x hx
      have h := HasDerivAt.mul (HasDerivAt.mul (hasDerivAt_id' x)
        (HasDerivAt.sub (hg' x hx) (hg x hx))) (HasDerivAt.exp (hasDerivAt_neg' x))
      refine HasDerivAt.congr_deriv h ?_
      have e : (1 * (g' x - g x) + x * (g'' x - g' x)) * exp (-x) +
          x * (g' x - g x) * (exp (-x) * -1) =
          exp (-x) * (x * g'' x - (2 * x - 1) * g' x + (x - 1) * g x) := by ring
      show (1 * (g' x - g x) + x * (g'' x - g' x)) * exp (-x) +
          x * (g' x - g x) * (exp (-x) * -1) = 0
      rw [e, hom x hx, mul_zero]
    have hw0 := const_of _ hw
    have hgg : ∀ x, 0 < x → g' x = g x := by
      intro x hx
      have := hw0 x hx
      simp only [hg1, hg'1, sub_zero, mul_zero, zero_mul] at this
      have hne : x * exp (-x) ≠ 0 := mul_ne_zero hx.ne' (exp_pos _).ne'
      have : (g' x - g x) * (x * exp (-x)) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hne
    have hv : ∀ x, 0 < x → HasDerivAt (fun y => g y * exp (-y)) 0 x := by
      intro x hx
      have h := HasDerivAt.mul (hg x hx) (HasDerivAt.exp (hasDerivAt_neg' x))
      refine HasDerivAt.congr_deriv h ?_
      rw [hgg x hx]
      ring
    have hv0 := const_of _ hv
    intro x hx
    have := hv0 x hx
    simp only [hg1, zero_mul] at this
    have hgx : g x = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (exp_pos _).ne'
    simp only [g] at hgx
    linarith
  · intro hfL
    have hf' : ∀ x, 0 < x → f' x = Lp x := fun x hx =>
      HasDerivAt.unique (hd x hx).1
        (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_L hx) (eventually_eq hfL hx))
    have hf'' : ∀ x, 0 < x → f'' x = Lpp x := fun x hx =>
      HasDerivAt.unique (hd x hx).2
        (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_Lp hx) (eventually_eq hf' hx))
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [hfL x hx, hf' x hx, hf'' x hx]
      exact L_ode hx
    · rw [hfL 1 one_pos, L_one]
    · rw [hf'' 1 one_pos, Lpp_one]
