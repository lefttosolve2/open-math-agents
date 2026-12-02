import OMAStatements.S_mo_333367
import Mathlib

/-!
The statement is false because it allows `q = 1`. For a single coefficient `ε 0 = 1`, the
normalized polynomial is the constant `1` (the only frequency is `k = 0`). So its normalized
`L⁴` norm is exactly `1`, and `1 + c < 1` fails for every `c > 0`. (Erdős's conjecture concerns
large `q`.)
-/

open OMA.S_mo_333367

lemma OMA.P333367.trig_one (θ : ℝ) : trig 1 (fun _ => 1) θ = 1 := by
  simp [trig]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333367.main) := by
  rintro ⟨c, hc, h⟩
  have h1 := h 1 one_pos (fun _ => 1) (fun _ => Or.inl rfl)
  have hl : l4norm 1 (fun _ => 1) = 1 := by
    simp only [l4norm, OMA.P333367.trig_one, norm_one, one_pow, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]
    rw [div_self (by positivity), Real.one_rpow]
  linarith
