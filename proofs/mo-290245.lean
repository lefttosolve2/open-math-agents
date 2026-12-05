import OMAStatements.S_mo_290245
import Mathlib
open OMA.S_mo_290245
namespace OMAAux_S_mo_290245

theorem main_aux : ¬ (∀ A B C D E F G y₀ : ℝ, B ≠ D →
      B * (B - D) * y₀ + A * E - B * F + F * D + C * (B - D) = 0 →
        ∀ x : ℝ, D * x * line A B D y₀ x + E * line A B D y₀ x + F * x + G ≠ 0 →
          deriv (line A B D y₀) x =
            (A * x * line A B D y₀ x + B * line A B D y₀ x ^ 2 + C * line A B D y₀ x) /
              (D * x * line A B D y₀ x + E * line A B D y₀ x + F * x + G)) := by
  intro h
  have h1 := h 0 1 0 0 0 1 0 1 (by norm_num) (by norm_num) 1 (by norm_num [line])
  have hl : line 0 1 0 1 = fun _ => (1:ℝ) := by
    funext x; simp [line]
  rw [hl, deriv_const] at h1
  norm_num at h1
end OMAAux_S_mo_290245

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by exact @OMAAux_S_mo_290245.main_aux
