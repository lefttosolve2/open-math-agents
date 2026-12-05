import OMAStatements.S_mo_330359
import Mathlib
open OMA.S_mo_330359
namespace OMAAux_S_mo_330359

theorem main_aux :
    ∀ f f' f'' : ℝ → ℝ, (∀ x, 0 < x → HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x) →
      (((∀ x, 0 < x → x * f'' x - (2 * x - 1) * f' x + (x - 1) * f x = x ^ 2 - 3 * x + 1) ∧
          f 1 = 1 ∧ f'' 1 = Real.exp 1) ↔
        ∀ x, 0 < x → f x = L x)  := by
  intro f f' f'' hf
  have hL1 : ∀ (c x : ℝ), 0 < x → HasDerivAt (fun x => x + c * (Real.exp x * Real.log x))
      (1 + c * (Real.exp x * Real.log x + Real.exp x * x⁻¹)) x := by
    intro c x hx
    exact (hasDerivAt_id x).add (((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne')).const_mul c)
  have hL2 : ∀ (c x : ℝ), 0 < x → HasDerivAt
      (fun x => 1 + c * (Real.exp x * Real.log x + Real.exp x * x⁻¹))
      (c * ((Real.exp x * Real.log x + Real.exp x * x⁻¹) +
        (Real.exp x * x⁻¹ + Real.exp x * (-(x ^ 2)⁻¹)))) x := by
    intro c x hx
    exact ((((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne')).add
      ((Real.hasDerivAt_exp x).mul (hasDerivAt_inv hx.ne'))).const_mul c).const_add 1
  have hder : ∀ c : ℝ, (∀ x, 0 < x → f x = x + c * (Real.exp x * Real.log x)) →
      ∀ x, 0 < x → f' x = 1 + c * (Real.exp x * Real.log x + Real.exp x * x⁻¹) ∧
        f'' x = c * ((Real.exp x * Real.log x + Real.exp x * x⁻¹) +
          (Real.exp x * x⁻¹ + Real.exp x * (-(x ^ 2)⁻¹))) := by
    intro c hc
    have h1 : ∀ x, 0 < x → f' x = 1 + c * (Real.exp x * Real.log x + Real.exp x * x⁻¹) := by
      intro x hx
      have he : f =ᶠ[nhds x] fun x => x + c * (Real.exp x * Real.log x) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy => hc y hy)
      exact (hf x hx).1.unique ((hL1 c x hx).congr_of_eventuallyEq he)
    intro x hx
    refine ⟨h1 x hx, ?_⟩
    have he : f' =ᶠ[nhds x] fun x => 1 + c * (Real.exp x * Real.log x + Real.exp x * x⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy => h1 y hy)
    exact (hf x hx).2.unique ((hL2 c x hx).congr_of_eventuallyEq he)
  constructor
  · rintro ⟨hode, h1, h2⟩
    let k : ℝ → ℝ := fun x => x * (f' x - 1 - (f x - x)) * Real.exp (-x)
    have hk : ∀ x, 0 < x → HasDerivAt k 0 x := by
      intro x hx
      have a1 := (hf x hx).1
      have a2 := (hf x hx).2
      have a3 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_neg x).exp
      have a4 := ((hasDerivAt_id x).mul ((a2.sub_const 1).sub (a1.sub (hasDerivAt_id x)))).mul a3
      refine a4.congr_deriv ?_
      simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
      linear_combination Real.exp (-x) * hode x hx
    have hkc : ∀ x, 0 < x → k x = k 1 := by
      intro x hx
      exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy => (hk y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hk y hy).deriv) hx (show (0:ℝ) < 1 by norm_num)
    let c := k 1
    let m : ℝ → ℝ := fun x => (f x - x) * Real.exp (-x) - c * Real.log x
    have hm : ∀ x, 0 < x → HasDerivAt m 0 x := by
      intro x hx
      have a1 := (hf x hx).1
      have a3 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_neg x).exp
      have a4 := ((a1.sub (hasDerivAt_id x)).mul a3).sub ((Real.hasDerivAt_log hx.ne').const_mul c)
      refine a4.congr_deriv ?_
      have e : x * (f' x - 1 - (f x - x)) * Real.exp (-x) = c := hkc x hx
      rw [← e]
      simp only [id_eq, Pi.sub_apply]
      have := hx.ne'
      field_simp
      ring
    have hmc : ∀ x, 0 < x → m x = m 1 := by
      intro x hx
      exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy => (hm y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hm y hy).deriv) hx (show (0:ℝ) < 1 by norm_num)
    have hm1 : m 1 = 0 := by simp [m, h1]
    have hfx : ∀ x, 0 < x → f x = x + c * (Real.exp x * Real.log x) := by
      intro x hx
      have e := hmc x hx
      rw [hm1] at e
      simp only [m] at e
      have ee : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination Real.exp x * e - (f x - x) * ee
    have hc1 : c = 1 := by
      have e := (hder c hfx 1 one_pos).2
      rw [h2] at e
      simp at e
      first
        | exact e
        | exact e.symm
        | linarith
    intro x hx
    rw [hfx x hx, hc1, one_mul]
    rfl
  · intro h
    have hfx : ∀ x, 0 < x → f x = x + 1 * (Real.exp x * Real.log x) := by
      intro x hx
      rw [h x hx, one_mul]
      rfl
    have hd := hder 1 hfx
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [(hd x hx).1, (hd x hx).2, hfx x hx]
      have := hx.ne'
      field_simp
      ring
    · rw [hfx 1 one_pos]; simp
    · rw [(hd 1 one_pos).2]; simp
end OMAAux_S_mo_330359

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by exact @OMAAux_S_mo_330359.main_aux
