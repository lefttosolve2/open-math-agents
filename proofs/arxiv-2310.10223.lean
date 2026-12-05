import OMAStatements.S_arxiv_2310_10223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz hA hB hC
  have x0 : x 0 = x 12 := by simpa using (hx 0).symm
  have xm1 : x (-1) = x 11 := by simpa using (hx (-1)).symm
  have x13 : x 13 = x 1 := by simpa using hx 1
  have x14 : x 14 = x 2 := by simpa using hx 2
  have x15 : x 15 = x 3 := by simpa using hx 3
  have a0 : a 0 = a 12 := by simpa using (ha 0).symm
  have am1 : a (-1) = a 11 := by simpa using (ha (-1)).symm
  have a13 : a 13 = a 1 := by simpa using ha 1
  have a14 : a 14 = a 2 := by simpa using ha 2
  have a15 : a 15 = a 3 := by simpa using ha 3
  have a16 : a 16 = a 4 := by simpa using ha 4
  have a17 : a 17 = a 5 := by simpa using ha 5
  have a18 : a 18 = a 6 := by simpa using ha 6
  have a19 : a 19 = a 7 := by simpa using ha 7
  have a20 : a 20 = a 8 := by simpa using ha 8
  have z0 : z 0 = z 3 := by simpa using (hz 0).symm
  have z4 : z 4 = z 1 := by simpa using hz 1
  have z5 : z 5 = z 2 := by simpa using hz 2
  have z9 : z 9 = z 3 := by simpa using hz.int_mul 2 3
  have z10 : z 10 = z 1 := by simpa using hz.int_mul 3 1
  have z11 : z 11 = z 2 := by simpa using hz.int_mul 3 2
  have E1 : x 1 * x 5 = x 3 * z 3 - a 3 * x 2 - a 10 * x 4 + a 1 * a 12 := by
    simpa using hB 0
  have E2 : x 12 * x 4 = x 2 * z 2 - a 2 * x 1 - a 9 * x 3 + a 12 * a 11 := by
    simpa [x0, a0] using hB (-1)
  have E3 : x 12 * x 5 = a 5 * x 2 + a 12 * z 1 + a 7 * x 3 + a 2 * a 10 := by
    simpa [x0, a0] using hA (-1)
  have E4 : x 11 * x 3 = x 1 * z 1 - a 1 * x 12 - a 8 * x 2 + a 11 * a 10 := by
    simpa [x0, xm1, am1] using hB (-2)
  have E5 : x 11 * x 4 = a 4 * x 1 + a 11 * z 3 + a 6 * x 2 + a 1 * a 9 := by
    simpa [xm1, am1, z0] using hA (-2)
  have F1 : x 9 * x 2 = a 2 * x 11 + a 9 * z 1 + a 4 * x 12 + a 11 * a 7 := by
    simpa [x14, a14, z10, a16, a19] using hA 8
  have F2 : x 4 * x 9 = a 9 * x 6 + a 4 * z 2 + a 11 * x 7 + a 6 * a 2 := by
    simpa [z5, a14] using hA 3
  have F3 : x 7 * x 11 = x 9 * z 3 - a 9 * x 8 - a 4 * x 10 + a 7 * a 6 := by
    simpa [z9, a16, a18] using hB 6
  have F4 : x 3 * x 8 = a 8 * x 5 + a 3 * z 1 + a 10 * x 6 + a 5 * a 1 := by
    simpa [z4, a13] using hA 2
  have F5 : x 10 * x 3 = a 3 * x 12 + a 10 * z 2 + a 5 * x 1 + a 12 * a 8 := by
    simpa [x15, a15, z11, a17, x13, a20] using hA 9
  have hy2 : OMA.S_arxiv_2310_10223.y a x z 2 = x 2 * z 2 - a 2 * x 1 - a 9 * x 3 := by
    simp [OMA.S_arxiv_2310_10223.y]
  have hy3 : OMA.S_arxiv_2310_10223.y a x z 3 = x 3 * z 3 - a 3 * x 2 - a 10 * x 4 := by
    simp [OMA.S_arxiv_2310_10223.y]
  have hu2 : OMA.S_arxiv_2310_10223.u a x 2 = x 3 * x 7 * x 11 - a 6 * a 7 * x 3
      - a 10 * a 11 * x 7 - a 2 * a 3 * x 11 - a 3 * a 7 * a 11 - a 6 * a 10 * a 2 := by
    simp [OMA.S_arxiv_2310_10223.u, a14]
  have hu0 : OMA.S_arxiv_2310_10223.u a x 0 = x 1 * x 5 * x 9 - a 4 * a 5 * x 1
      - a 8 * a 9 * x 5 - a 12 * a 1 * x 9 - a 1 * a 5 * a 9 - a 4 * a 8 * a 12 := by
    simp [OMA.S_arxiv_2310_10223.u]
  refine ⟨?_, ?_⟩
  · rw [hy2, hy3]
    linear_combination (-(x 2 * z 2 - a 2 * x 1 - a 9 * x 3) - a 12 * a 11) * E1
      - (x 1 * x 5 - a 1 * a 12) * E2 + x 1 * x 4 * E3 - a 12 * x 4 * E4 + a 12 * x 3 * E5
  · rw [hu2, hu0]
    linear_combination x 3 * F3 - a 9 * F4 - a 4 * F5 - x 9 * E1 + a 3 * F1 + a 10 * F2
