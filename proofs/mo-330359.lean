import OMAStatements.S_mo_330359
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_330359 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hf
  let L' (x : ℝ) := 1 + Real.exp x * (Real.log x + x⁻¹)
  let L'' (x : ℝ) := Real.exp x * (Real.log x + 2*x⁻¹ - (x^2)⁻¹)
  have dL (x : ℝ) (hx : 0 < x) : HasDerivAt L (L' x) x := by
    have h := (hasDerivAt_id x).add ((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne'))
    convert h using 1 <;> first | rfl | dsimp [L']; ring
  have dL' (x : ℝ) (hx : 0 < x) : HasDerivAt L' (L'' x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add
      ((Real.hasDerivAt_exp x).mul ((Real.hasDerivAt_log hx.ne').add (hasDerivAt_inv hx.ne')))
    convert h using 1 <;> first | rfl | simp only [L'', zero_add, Pi.add_apply]; ring
  have eqL (x : ℝ) (hx : 0 < x) :
      x * L'' x - (2*x - 1)*L' x + (x-1)*L x = x^2 - 3*x + 1 := by
    dsimp [L,L',L'']
    field_simp [hx.ne']
    ring
  have hL₁ : L 1 = 1 := by simp [L]
  have hL₂ : L'' 1 = Real.exp 1 := by norm_num [L'']
  have hI : IsPreconnected (Ioi (0 : ℝ)) := (convex_Ioi (0:ℝ)).isPreconnected
  have hOne : (1 : ℝ) ∈ Ioi 0 := (show (0 : ℝ) < 1 by norm_num)
  constructor
  · rintro ⟨h,h1,h2⟩
    let g (x : ℝ) := f x - L x
    let g' (x : ℝ) := f' x - L' x
    let g'' (x : ℝ) := f'' x - L'' x
    have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g (g' x) x := (hf x hx).1.sub (dL x hx)
    have hg' (x : ℝ) (hx : 0 < x) : HasDerivAt g' (g'' x) x := (hf x hx).2.sub (dL' x hx)
    have hg0 (x : ℝ) (hx : 0 < x) : x*g'' x - (2*x-1)*g' x + (x-1)*g x = 0 := by
      dsimp [g,g',g'']
      linear_combination h x hx - eqL x hx
    have g1 : g 1 = 0 := by simp [g,h1,hL₁]
    have g2 : g'' 1 = 0 := by simp [g'',h2,hL₂]
    have g1' : g' 1 = 0 := by
      have hh := hg0 1 zero_lt_one
      rw [g1,g2] at hh
      norm_num at hh ⊢
      linarith
    let u (x : ℝ) := Real.exp (-x)*g x
    let v (x : ℝ) := Real.exp (-x)*(g' x-g x)
    let W (x : ℝ) := x*v x
    have hE (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      have he := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
      change HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * -1) x at he
      simpa only [mul_neg, mul_one] using he
    have hu (x : ℝ) (hx : 0 < x) : HasDerivAt u (v x) x := by
      convert (hE x).mul (hg x hx) using 1 <;> first | rfl | dsimp [v]; ring
    have hW (x : ℝ) (hx : 0 < x) : HasDerivAt W 0 x := by
      have he := (hasDerivAt_id x).mul ((hE x).mul ((hg' x hx).sub (hg x hx)))
      convert he using 1 <;> first
      | rfl
      | simp only [id_eq, one_mul, Pi.mul_apply, Pi.sub_apply]
        linear_combination -(Real.exp (-x)) * hg0 x hx
    have hW1 : W 1 = 0 := by simp [W,v,g1,g1']
    have hv0 (x : ℝ) (hx : 0 < x) : v x = 0 := by
      have hc : W x = W 1 := isOpen_Ioi.is_const_of_deriv_eq_zero hI
        (fun y hy => (hW y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hW y hy).deriv) (show x ∈ Ioi (0 : ℝ) from hx) hOne
      rw [hW1] at hc
      exact (mul_eq_zero.mp hc).resolve_left hx.ne'
    intro x hx
    have hc : u x = u 1 := isOpen_Ioi.is_const_of_deriv_eq_zero hI
      (fun y hy => (hu y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hu y hy).deriv.trans (hv0 y hy)) (show x ∈ Ioi (0 : ℝ) from hx) hOne
    have hu1 : u 1 = 0 := by simp [u,g1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hc.trans hu1)).resolve_left (Real.exp_ne_zero _))
  · intro h
    have he (x : ℝ) (hx : 0 < x) : f =ᶠ[𝓝 x] L := by
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with y hy
      exact h y hy
    have h' (x : ℝ) (hx : 0 < x) : f' x = L' x :=
      ((hf x hx).1.deriv.symm).trans (((dL x hx).congr_of_eventuallyEq (he x hx)).deriv)
    have h'' (x : ℝ) (hx : 0 < x) : f'' x = L'' x := by
      have he' : f' =ᶠ[𝓝 x] L' := by
        filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with y hy
        exact h' y hy
      exact ((hf x hx).2.deriv.symm).trans (((dL' x hx).congr_of_eventuallyEq he').deriv)
    refine ⟨fun x hx => ?_, (h 1 zero_lt_one).trans hL₁, (h'' 1 zero_lt_one).trans hL₂⟩
    rw [h x hx,h' x hx,h'' x hx]
    exact eqL x hx
