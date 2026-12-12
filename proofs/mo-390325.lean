import OMAStatements.S_mo_390325
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_390325 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_390325.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro l hl
    unfold jetLen
    split_ifs <;> simp_all
  · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, hd, hp⟩
    simp only [atP] at hp
    obtain ⟨q, hq⟩ := hd
    have c0 := congrArg (fun p => Polynomial.coeff p 0) hq
    have c1 := congrArg (fun p => Polynomial.coeff p 1) hq
    have c2 := congrArg (fun p => Polynomial.coeff p 2) hq
    simp only [onJet, mul_add, add_mul] at c0 c1 c2
    simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_mul_C, Polynomial.coeff_C, Polynomial.coeff_X, ← mul_assoc,
      Polynomial.coeff_X_pow, Polynomial.coeff_mul_X_pow'] at c0 c1 c2
    rcases c0 with rfl | rfl
    · have hb : b ≠ 0 := fun h => hp (by simp [h])
      have ha' : a' = 0 := by simpa [hb] using c1
      subst ha'
      have hb' : b' ≠ 0 := fun h => hp (by simp [h])
      simp_all
    · have hb' : b' ≠ 0 := fun h => hp (by simp [h])
      have ha : a = 0 := by simpa [hb'] using c1
      subst ha
      have hb : b ≠ 0 := fun h => hp (by simp [h])
      simp_all
