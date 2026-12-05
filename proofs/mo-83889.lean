import OMAStatements.S_mo_83889
import Mathlib

namespace OMA.S_mo_83889

private theorem w_disproof :
    ¬ (∀ x z : ℝ, |z| < 1 →
      HasSum (fun n => L n x * z ^ n) ((z - 1)⁻¹ * Real.exp (-(x * z) / (z - 1)))) := by
  intro hmain
  have h0 := hmain 0 0 (by norm_num)
  have hsingle : HasSum (fun n : ℕ => L n 0 * (0 : ℝ) ^ n) 1 := by
    have hfun : (fun n : ℕ => L n 0 * (0 : ℝ) ^ n) = fun n => if n = 0 then (1 : ℝ) else 0 := by
      funext n
      cases n with
      | zero => simp [L]
      | succ n => simp
    rw [hfun]
    exact hasSum_ite_eq 0 (1 : ℝ)
  have heq : (1 : ℝ) = ((0 : ℝ) - 1)⁻¹ * Real.exp (-((0 : ℝ) * 0) / (0 - 1)) :=
    hsingle.unique h0
  norm_num at heq

end OMA.S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := OMA.S_mo_83889.w_disproof
