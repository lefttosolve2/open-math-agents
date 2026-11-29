import Mathlib

/-!
# Is there a perfect binary 2-error-correcting code of length 90?

Source: https://mathoverflow.net/questions/263218

Question (MathOverflow 263218, 2017). The sphere-packing count
`1 + 90 + (90 · 89) / 2 = 2^12` suggests a perfect binary code of length `90` that corrects any
two bit errors (`2^78` codewords whose radius-2 Hamming balls tile `{0,1}^90`). The asker asks
whether mathematics can prove or disprove the existence of such a code.

`main` states the answer: no such code exists. There is no set `C` of binary words of length
`90` such that every word lies within Hamming distance `2` of exactly one codeword.

Conventions:
* Words are functions `Fin 90 → Bool`; `hammingDist` is Mathlib's Hamming distance.
* A perfect 2-error-correcting code is a set `C` such that every word `w` has exactly one
  `c ∈ C` with `hammingDist w c ≤ 2`.
-/

namespace OMA.S_mo_263218

/-- There is no perfect binary 2-error-correcting code of length 90. -/
theorem main :
    ¬ ∃ C : Set (Fin 90 → Bool), ∀ w : Fin 90 → Bool, ∃! c, c ∈ C ∧ hammingDist w c ≤ 2 := by
  sorry

end OMA.S_mo_263218
