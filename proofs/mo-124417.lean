import OMAStatements.S_mo_124417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨(Int.castAddHom ℚ).range, ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨n, hn⟩
  have h1 : (n : ℚ) = 1 / 2 := hn
  have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    linarith
  have h3 : (2 * n : ℤ) = 1 := Int.cast_injective h2
  omega
