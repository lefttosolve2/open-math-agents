import OMAStatements.S_arxiv_2611_37122
import Mathlib

/-!
arxiv-2611.37122: longest-edge bisection of the simplices `E_d(a)` (arXiv 2611.37122, Theorem 2.1,
Korotov and Krizek), cases `d = 3` and `d = 4`.

Every squared distance between the listed points is a polynomial in `a`, `(√a)^2 = a`,
`(√(7a))^2 = 7a` (and the same with `a/2`), so each claim is linear arithmetic in `a` and `a^2`
after expanding the coordinate sums; the strict comparisons only need `0 < a^2 < a`.
The longest squared lengths are `a^2 + 2a` (edge `AD`), then `2a` (edges `BD`, `CD`), and for
`d = 4` finally `a + a^2` (edge `C X₄`).

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2611_37122 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_37122.main := by
  refine ⟨fun a ha ha1 => ?_, fun a ha ha1 => ?_⟩
  · have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have ht : Real.sqrt (7 * a) ^ 2 = 7 * a := Real.sq_sqrt (by linarith)
    have hs' : Real.sqrt (a / 2) ^ 2 = a / 2 := Real.sq_sqrt (by linarith)
    have ht' : Real.sqrt (7 * (a / 2)) ^ 2 = 7 * (a / 2) := Real.sq_sqrt (by linarith)
    have haa : a ^ 2 < a := by nlinarith
    have hpos : 0 < a ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨a ^ 2 + 2 * a, ?_, ?_⟩
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (refine iff_of_true ?_ (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
          | (refine iff_of_false (ne_of_lt ?_) (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
    · refine ⟨2 * a, ?_, ?_⟩
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (refine iff_of_true ?_ (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
          | (refine iff_of_false (ne_of_lt ?_) (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
    · intro k l
      fin_cases k <;> fin_cases l <;> (simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
  · have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have ht : Real.sqrt (7 * a) ^ 2 = 7 * a := Real.sq_sqrt (by linarith)
    have hs' : Real.sqrt (a / 2) ^ 2 = a / 2 := Real.sq_sqrt (by linarith)
    have ht' : Real.sqrt (7 * (a / 2)) ^ 2 = 7 * (a / 2) := Real.sq_sqrt (by linarith)
    have haa : a ^ 2 < a := by nlinarith
    have hpos : 0 < a ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨a ^ 2 + 2 * a, ?_, ?_⟩
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (refine iff_of_true ?_ (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
          | (refine iff_of_false (ne_of_lt ?_) (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
    · refine ⟨2 * a, ?_, ?_⟩
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (refine iff_of_true ?_ (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
          | (refine iff_of_false (ne_of_lt ?_) (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
    · refine ⟨a + a ^ 2, ?_, ?_⟩
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
      · intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd hkl (by decide)
          | (refine iff_of_true ?_ (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
          | (refine iff_of_false (ne_of_lt ?_) (by decide)
             simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
    · intro k l
      fin_cases k <;> fin_cases l <;> (simp [sqd, E3, E4, ptA, ptB, ptC, ptD, ptN, ptM, ptX, ptZ, Fin.sum_univ_succ,
            -Real.sqrt_mul, -Real.sqrt_mul', -Real.sqrt_div, -Real.sqrt_div'] <;> linarith)
