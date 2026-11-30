import OMAStatements.S_mo_355623
import Mathlib

-- Argument: direct computation of the determinants (https://mathoverflow.net/questions/355623).
-- det 𝒪 = -f/2 and det(f c) = -f^3/2, so the norm is (f^3/2)/(f/2)/f^2 = 1.

open OMA.S_mo_355623

theorem OMA.solution : type_of% @OMA.S_mo_355623.main := by
  intro p f m hp hk hpm hf hfm hns
  have hf0 : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne_zero
  have fpos : (0 : ℚ) < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · exact absurd h hf.ne_zero
    · exact_mod_cast h
  have key0 : det2 (orderBasis p f).1 (orderBasis p f).2 = -((f : ℚ) / 2) := by
    simp only [det2, orderBasis, smul', omega]; ring
  have h3 : (0 : ℚ) < (f : ℚ) ^ 3 / 2 := div_pos (pow_pos fpos 3) two_pos
  have h1 : (0 : ℚ) < (f : ℚ) / 2 := div_pos fpos two_pos
  constructor
  · intro j _ _
    have key1 : det2 (smul' (f : ℚ) ((f : ℚ), 0))
        (smul' (f : ℚ) ((j : ℚ) - (omega p f).1, -(omega p f).2)) = -((f : ℚ) ^ 3 / 2) := by
      simp only [det2, smul', omega]; ring
    unfold normCk latticeNorm
    rw [key1, key0, abs_neg, abs_neg, abs_of_pos h3, abs_of_pos h1]
    first | (field_simp; done) | (field_simp; ring)
  · have key2 : det2 (smul' (f : ℚ) (1, 0))
        (smul' (f : ℚ) (smul' (-(f : ℚ)) (omega p f))) = -((f : ℚ) ^ 3 / 2) := by
      simp only [det2, smul', omega]; ring
    unfold normCinf latticeNorm
    rw [key2, key0, abs_neg, abs_neg, abs_of_pos h3, abs_of_pos h1]
    first | (field_simp; done) | (field_simp; ring)
