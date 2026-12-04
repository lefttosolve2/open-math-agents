import OMAStatements.S_mo_179738
import Mathlib

/-!
Every claim is a finite case analysis on the position of the argument relative to the
thresholds 1/5, 2/5, 3/5, 4/5. Injectivity follows by evaluating at 3/10, 1/2 and 7/10.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨fun a b c h => ?_, fun a b c d e f h h' => ?_, fun a b c h => ?_, ?_⟩
  · unfold OMA.S_mo_179738.Heights at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      unfold OMA.S_mo_179738.plateau
      split_ifs <;> linarith
    · norm_num [OMA.S_mo_179738.plateau]
    · norm_num [OMA.S_mo_179738.plateau]
  · unfold OMA.S_mo_179738.Heights at h h'
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h1', h2', h3', h4'⟩ := h'
    refine ⟨?_, ?_⟩
    · unfold OMA.S_mo_179738.Heights
      exact ⟨mul_nonneg h1 h1', mul_le_mul h2 h2' h1' (by linarith),
        mul_le_mul h3 h3' (by linarith) (by linarith), mul_le_one₀ h4 (by linarith) h4'⟩
    · intro x
      unfold OMA.S_mo_179738.plateau
      split_ifs <;> ring
  · unfold OMA.S_mo_179738.Heights at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    intro x
    unfold OMA.S_mo_179738.plateau
    split_ifs <;> linarith
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    have e1 := congrFun h (3 / 10)
    have e2 := congrFun h (1 / 2)
    have e3 := congrFun h (7 / 10)
    norm_num [OMA.S_mo_179738.plateau] at e1 e2 e3
    rw [e1, e2, e3]
