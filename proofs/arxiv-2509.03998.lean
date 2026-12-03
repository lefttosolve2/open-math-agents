import OMAStatements.S_arxiv_2509_03998

/-!
Integral points on 2y² = x²(2x+1), the whole formal target arxiv-2509.03998.

Source: Zhizhong Huang and Florian Wilsch, "Integral Diophantine approximation
on varieties", Remark 2.6, arXiv:2509.03998v2,
https://doi.org/10.48550/arXiv.2509.03998.
The arXiv v2 metadata reports acceptance in Algebraic Geometry; refereed,
final journal DOI not verified.
Statement formalization: @ignaciobernardo, PR #125833.
Uses: #125833 (statement only).

Own proof: a nonzero x would make 2(2x+1) a rational square and hence an
integer square, contradicting reduction modulo 4. The generic ingredients
Rat.isSquare_intCast_iff and Int.sq_ne_two_mod_four are from Mathlib.
No external proof code is copied. This proves the selected arithmetic example,
not the paper's general integral approximation conjecture.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    by_cases hx : x = 0
    · refine ⟨hx, ?_⟩
      rw [hx] at h
      nlinarith
    · have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
      have hq : 2 * (y : ℚ) ^ 2 = (x : ℚ) ^ 2 * (2 * x + 1) := by
        exact_mod_cast h
      have hs : IsSquare (((2 * (2 * x + 1) : ℤ) : ℚ)) := by
        refine ⟨2 * (y : ℚ) / (x : ℚ), ?_⟩
        push_cast
        field_simp [hxq]
        nlinarith [hq]
      obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hs
      have hm : (2 * (2 * x + 1) : ℤ) % 4 = 2 := by omega
      exact False.elim ((Int.sq_ne_two_mod_four z) (by rw [← hz]; exact hm))
  · rintro ⟨rfl, rfl⟩
    norm_num
