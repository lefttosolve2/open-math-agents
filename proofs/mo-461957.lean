import OMAStatements.S_mo_461957
import Mathlib

/-!
# mo-461957: the chord displacement of a rotation of the unit circle is constant

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/461957

Proof sketch. `u x - x = (u - 1) x` and `‖x‖ = 1` almost everywhere, so the integrand is
almost everywhere the constant `‖u - 1‖ ^ 2`, whose integral against a probability measure
is itself.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_461957.main := by
  intro Ω _ μ _ x u hx
  have h : ∀ᵐ ω ∂μ, ‖u * x ω - x ω‖ = ‖u - 1‖ := by
    filter_upwards [hx] with ω hω
    have h1 : u * x ω - x ω = (u - 1) * x ω := by ring
    rw [h1, norm_mul, hω, mul_one]
  refine ⟨h, ?_⟩
  have h2 : (fun ω => ‖u * x ω - x ω‖ ^ 2) =ᵐ[μ] fun _ => ‖u - 1‖ ^ 2 := by
    filter_upwards [h] with ω hω
    rw [hω]
  rw [integral_congr_ae h2]
  simp
