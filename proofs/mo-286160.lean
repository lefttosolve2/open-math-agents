import OMAStatements.S_mo_286160

/-!
# Proof of OMA.S_mo_286160.main

Verifies that for all `|h| < 1`, the Newton linearization error of `clip(t) = max (-1) (min 1 t)`
with derivative `clipSlope` vanishes identically at both boundary points `1` and `-1`.
-/

namespace OMA.P_mo_286160

open OMA.S_mo_286160

theorem main : ∀ h : ℝ, |h| < 1 →
    clip (1 + h) - clip 1 - clipSlope (1 + h) * h = 0 ∧
    clip (-1 + h) - clip (-1) - clipSlope (-1 + h) * h = 0 := by
  intro h hh
  rcases abs_lt.mp hh with ⟨hh1, hh2⟩
  constructor <;> simp only [clip, clipSlope, min_def, max_def] <;> split_ifs <;> linarith

end OMA.P_mo_286160

theorem OMA.solution : type_of% @OMA.S_mo_286160.main :=
  OMA.P_mo_286160.main
