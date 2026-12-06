import OMAStatements.S_mo_361037
import Mathlib

open MeasureTheory Set

namespace MO361037P

theorem gen (A g q : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, A x * q x = g x) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    g s / ∫ x, g x ∂(volume.restrict (Ioo (0:ℝ) 1)) =
      (A s / Z * q s) / ∫ x, A x / Z * q x ∂(volume.restrict (Ioo (0:ℝ) 1)) := by
  have h' : ∀ x ∈ Ioo (0:ℝ) 1, A x / Z * q x = g x / Z := fun x hx => by
    rw [div_mul_eq_mul_div, h x hx]
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono (fun x hx => h' x hx)),
    integral_div, h' s hs, div_div_div_cancel_right₀ hZ]

end MO361037P

theorem OMA.solution : type_of% @OMA.S_mo_361037.main := by
  intro f
  dsimp only
  refine ⟨?_, ?_⟩
  · intro lam k hlam hZ s hs
    exact MO361037P.gen (fun x => f x * (Real.exp (-lam * x) * x ^ 1))
      (fun x => f x * (Real.exp (-lam * x) * x ^ k)) (fun x => x ^ k / x) _ hZ
      (fun x hx => by
        have hx0 : x ≠ 0 := hx.1.ne'
        simp only [pow_one]
        field_simp) s hs
  · intro n k hn hk hZ s hs
    exact MO361037P.gen (fun x => f x * (x ^ 1 * (1 - x) ^ (n - 1)))
      (fun x => f x * (x ^ k * (1 - x) ^ (n - k)))
      (fun x => x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1))) _ hZ
      (fun x hx => by
        have hx0 : x ≠ 0 := hx.1.ne'
        have hx1 : (1 - x) ≠ 0 := by have := hx.2; intro h; linarith
        simp only [pow_one]
        field_simp) s hs
