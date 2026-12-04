import OMAStatements.S_mo_371532
import Mathlib
open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_371532.main := by
  have hepi : Epi (CommRingCat.ofHom (Int.castRingHom ℚ)) := by
    have := IsLocalization.epi (nonZeroDivisors ℤ) ℚ
    rwa [algebraMap_int_eq] at this
  refine ⟨ConcreteCategory.mono_of_injective _ ?_, ?_⟩
  · intro a b h
    have h' : (a : ℚ) = (b : ℚ) := h
    exact_mod_cast h'
  · rintro ⟨h⟩
    have hiso := isIso_of_regularMono_of_epi _ h
    have hb := ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (Int.castRingHom ℚ))
    obtain ⟨n, hn⟩ := hb.2 (1 / 2 : ℚ)
    have hn' : (n : ℚ) = 1 / 2 := hn
    have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn']; norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    have h4 : ((2 : ℤ) * (n : ℤ)) % 2 = 1 % 2 := congrArg (· % 2) h3
    simp at h4
