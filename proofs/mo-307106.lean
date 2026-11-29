import OMAStatements.S_mo_307106
import Mathlib

namespace OMA.P_mo_307106
open OMA.S_mo_307106

/-- Sign of an ordered pair of indices mod 3: `1` if `j = i + 1`, `-1` if `i = j + 1`,
`0` if `i = j`. -/
noncomputable def s (i j : Fin 3) : ℝ := if j = i + 1 then 1 else if i = j + 1 then -1 else 0

lemma s_swap (i j : Fin 3) : s j i = -s i j := by
  fin_cases i <;> fin_cases j <;> simp +decide [s]

lemma s_shift (i j t : Fin 3) : s (i + t) (j + t) = s i j := by
  fin_cases i <;> fin_cases j <;> fin_cases t <;> simp +decide [s]

/-- Three complex numbers with zero sum: all the `Im (a_k * conj a_l)` agree up to the sign. -/
lemma three (a : Fin 3 → ℂ) (h : a 0 + a 1 + a 2 = 0) (k l : Fin 3) :
    (a k * (starRingEnd ℂ) (a l)).im = s k l * (a 0 * (starRingEnd ℂ) (a 1)).im := by
  have h2 : a 2 = -(a 0 + a 1) := by linear_combination h
  fin_cases k <;> fin_cases l <;> simp +decide [s, h2, Complex.mul_im] <;> ring

/-- Two distinct rows of a unitary matrix are orthogonal. -/
lemma rows (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (i j : Fin 3) (hij : i ≠ j) :
    U i 0 * (starRingEnd ℂ) (U j 0) + U i 1 * (starRingEnd ℂ) (U j 1)
      + U i 2 * (starRingEnd ℂ) (U j 2) = 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hU) i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, hij] using h

/-- Two distinct columns of a unitary matrix are orthogonal. -/
lemma cols (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (k l : Fin 3) (hkl : k ≠ l) :
    U 0 k * (starRingEnd ℂ) (U 0 l) + U 1 k * (starRingEnd ℂ) (U 1 l)
      + U 2 k * (starRingEnd ℂ) (U 2 l) = 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hU) l) k
  have h' : (starRingEnd ℂ) (U 0 l) * U 0 k + (starRingEnd ℂ) (U 1 l) * U 1 k
      + (starRingEnd ℂ) (U 2 l) * U 2 k = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, hkl.symm] using h
  linear_combination h'

/-- Every `J_{ij,kl}` is the single number `J_{01,01}` times the two signs. -/
lemma key (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l) :
    J U i j k l = s i j * s k l * J U 0 1 0 1 := by
  have h1 : J U i j k l = s k l * J U i j 0 1 := by
    have := three (fun m => U i m * (starRingEnd ℂ) (U j m)) (rows U hU i j hij) k l
    have a : ∀ p q : Fin 3, U i p * U j q * (starRingEnd ℂ) (U i q) * (starRingEnd ℂ) (U j p)
        = U i p * (starRingEnd ℂ) (U j p) * (starRingEnd ℂ) (U i q * (starRingEnd ℂ) (U j q)) := by
      intro p q
      simp only [map_mul, Complex.conj_conj]
      ring
    simp only [J]
    rw [a k l, a 0 1]
    exact this
  have h2 : J U i j 0 1 = s i j * J U 0 1 0 1 := by
    have := three (fun m => U m 0 * (starRingEnd ℂ) (U m 1)) (cols U hU 0 1 (by decide)) i j
    have a : ∀ p q : Fin 3, U p 0 * U q 1 * (starRingEnd ℂ) (U p 1) * (starRingEnd ℂ) (U q 0)
        = U p 0 * (starRingEnd ℂ) (U p 1) * (starRingEnd ℂ) (U q 0 * (starRingEnd ℂ) (U q 1)) := by
      intro p q
      simp only [map_mul, Complex.conj_conj]
      ring
    simp only [J]
    rw [a i j, a 0 1]
    exact this
  rw [h1, h2]
  ring

end OMA.P_mo_307106

open OMA.S_mo_307106 OMA.P_mo_307106 in
theorem OMA.solution : type_of% @OMA.S_mo_307106.main := by
  intro U hU i j k l hij hkl
  have e := key U hU i j k l hij hkl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key U hU j i k l hij.symm hkl, e, s_swap i j]
    ring
  · rw [key U hU i j l k hij hkl.symm, e, s_swap k l]
    ring
  · rw [key U hU k l i j hkl hij, e]
    ring
  · intro t
    rw [key U hU (i + t) (j + t) k l (fun h => hij (add_right_cancel h)) hkl, e, s_shift]
  · intro t
    rw [key U hU i j (k + t) (l + t) hij (fun h => hkl (add_right_cancel h)), e, s_shift]
