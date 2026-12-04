import OMAStatements.S_arxiv_2201_11146
import Mathlib

/-!
Pull the factor `(x - x₀)^2` inside the inner integral, swap the integrals (Fubini), and compute the
inner integral for fixed `ξ` by translation invariance of Lebesgue measure: it equals
`ω ξ * (-(2 ξ) A + ξ^2 mass)` with `A` the first moment. The outer integral is then
`-(2 A) J1 + mass J2 = mass J2` since `J1 = 0`, and dividing by `mass` gives the claim.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_11146.main := by
  intro c ω t δ mass x₀
  dsimp only
  intro hmass hne hg hgq hgq2 hω1 hω2 hprod hJ1 h
  have inner : ∀ ξ : ℝ, ∫ x, OMA.S_arxiv_2201_11146.interaction (c t) ω x ξ * (x - x₀) ^ 2
      = ω ξ * (-(2 * ξ) * (∫ x, c t x * (x - x₀)) + ξ ^ 2 * mass) := by
    intro ξ
    have hFval : ∫ y, c t y * (y - ξ - x₀) ^ 2 = (∫ x, c t x * (x - x₀) ^ 2)
        - 2 * ξ * (∫ x, c t x * (x - x₀)) + ξ ^ 2 * mass := by
      rw [show (fun y => c t y * (y - ξ - x₀) ^ 2) = fun y => (c t y * (y - x₀) ^ 2
          - 2 * ξ * (c t y * (y - x₀))) + ξ ^ 2 * c t y from funext fun y => by ring]
      have h1 : Integrable (fun y => c t y * (y - x₀) ^ 2 - 2 * ξ * (c t y * (y - x₀))) :=
        hgq2.sub (hgq.const_mul _)
      have h2 : Integrable (fun y => ξ ^ 2 * c t y) := hg.const_mul _
      have h3 : Integrable (fun y => 2 * ξ * (c t y * (y - x₀))) := hgq.const_mul _
      rw [integral_add h1 h2, integral_sub hgq2 h3, integral_const_mul, integral_const_mul, hmass]
    have hF : Integrable (fun y => c t y * (y - ξ - x₀) ^ 2) := by
      refine ((hgq2.sub (hgq.const_mul (2 * ξ))).add (hg.const_mul (ξ ^ 2))).congr
        (ae_of_all _ fun y => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hshiftI : Integrable (fun x => c t (x + ξ) * (x - x₀) ^ 2) := by
      have := hF.comp_add_right ξ
      simpa only [add_sub_cancel_right] using this
    have hshift : ∫ x, c t (x + ξ) * (x - x₀) ^ 2 = ∫ y, c t y * (y - ξ - x₀) ^ 2 := by
      rw [← integral_add_right_eq_self (fun y => c t y * (y - ξ - x₀) ^ 2) ξ]
      simp only [add_sub_cancel_right]
    calc ∫ x, OMA.S_arxiv_2201_11146.interaction (c t) ω x ξ * (x - x₀) ^ 2
        = ∫ x, ω ξ * (c t (x + ξ) * (x - x₀) ^ 2 - c t x * (x - x₀) ^ 2) := by
          congr 1
          funext x
          simp only [OMA.S_arxiv_2201_11146.interaction]
          ring
      _ = ω ξ * (((∫ x, c t x * (x - x₀) ^ 2) - 2 * ξ * (∫ x, c t x * (x - x₀))
            + ξ ^ 2 * mass) - ∫ x, c t x * (x - x₀) ^ 2) := by
          rw [integral_const_mul, integral_sub hshiftI hgq2, hshift, hFval]
      _ = ω ξ * (-(2 * ξ) * (∫ x, c t x * (x - x₀)) + ξ ^ 2 * mass) := by ring
  have outer : ∫ ξ, ω ξ * (-(2 * ξ) * (∫ x, c t x * (x - x₀)) + ξ ^ 2 * mass)
      ∂(volume.restrict (Ioc (-δ) δ)) = mass * ∫ ξ, ω ξ * ξ ^ 2 ∂(volume.restrict (Ioc (-δ) δ)) := by
    calc ∫ ξ, ω ξ * (-(2 * ξ) * (∫ x, c t x * (x - x₀)) + ξ ^ 2 * mass)
          ∂(volume.restrict (Ioc (-δ) δ))
        = ∫ ξ, (-(2 * (∫ x, c t x * (x - x₀)))) * (ω ξ * ξ) + mass * (ω ξ * ξ ^ 2)
          ∂(volume.restrict (Ioc (-δ) δ)) := by
          congr 1
          funext ξ
          ring
      _ = mass * ∫ ξ, ω ξ * ξ ^ 2 ∂(volume.restrict (Ioc (-δ) δ)) := by
          rw [integral_add (hω1.const_mul _) (hω2.const_mul _), integral_const_mul,
            integral_const_mul, hJ1]
          ring
  have key : (∫ x, (∫ ξ, OMA.S_arxiv_2201_11146.interaction (c t) ω x ξ
      ∂(volume.restrict (Ioc (-δ) δ))) * (x - x₀) ^ 2)
      = mass * ∫ ξ, ω ξ * ξ ^ 2 ∂(volume.restrict (Ioc (-δ) δ)) := by
    calc (∫ x, (∫ ξ, OMA.S_arxiv_2201_11146.interaction (c t) ω x ξ
          ∂(volume.restrict (Ioc (-δ) δ))) * (x - x₀) ^ 2)
        = ∫ x, ∫ ξ, OMA.S_arxiv_2201_11146.interaction (c t) ω x ξ * (x - x₀) ^ 2
          ∂(volume.restrict (Ioc (-δ) δ)) := by
          congr 1
          funext x
          exact (integral_mul_const _ _).symm
      _ = ∫ ξ, (∫ x, OMA.S_arxiv_2201_11146.interaction (c t) ω x ξ * (x - x₀) ^ 2)
          ∂(volume.restrict (Ioc (-δ) δ)) :=
          integral_integral_swap
            (f := fun x ξ => OMA.S_arxiv_2201_11146.interaction (c t) ω x ξ * (x - x₀) ^ 2) hprod
      _ = ∫ ξ, ω ξ * (-(2 * ξ) * (∫ x, c t x * (x - x₀)) + ξ ^ 2 * mass)
          ∂(volume.restrict (Ioc (-δ) δ)) := by
          congr 1
          funext ξ
          exact inner ξ
      _ = mass * ∫ ξ, ω ξ * ξ ^ 2 ∂(volume.restrict (Ioc (-δ) δ)) := outer
  rw [key, mul_div_cancel_left₀ _ hne] at h
  exact h
