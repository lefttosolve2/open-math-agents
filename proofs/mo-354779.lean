import OMAStatements.S_mo_354779
import Mathlib

-- Credit: @Oceanswave

/-!
Equivalence between nonnegativity of a sign-dependent quadratic form on `ℝⁿ` and
copositivity of its lifted quadratic form on `ℝⁿ₊ × ℝⁿ₊` (`mo-354779`).

Forward direction: for `u, v ≥ 0`, setting `x = u - v` gives `(x i)² ≤ (u i)²` when
`0 ≤ x i` and `(x i)² ≤ (v i)²` when `x i < 0`, bounding each diagonal term above by
`aPlus i * (u i)² + aMinus i * (v i)²`.
Backward direction: for any `x`, decomposing `x = u - v` with `u i = max (x i) 0` and
`v i = max (-x i) 0` recovers the diagonal terms identically.
-/

open OMA.S_mo_354779

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aPlus aMinus c ha
  constructor
  · intro hx u v hu hv
    have h1 := hx (u - v)
    have hdiag :
        ∑ i, (if 0 ≤ (u - v) i then aPlus i else aMinus i) * ((u - v) i) ^ 2 ≤
          ∑ i, (aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hap : 0 < aPlus i := (ha i).1
      have ham : 0 < aMinus i := (ha i).2
      have hui : 0 ≤ u i := hu i
      have hvi : 0 ≤ v i := hv i
      change (if 0 ≤ u i - v i then aPlus i else aMinus i) * (u i - v i) ^ 2 ≤
        aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2
      split_ifs with h
      · have hsq : (u i - v i) ^ 2 ≤ (u i) ^ 2 := by nlinarith
        have h1' : aPlus i * (u i - v i) ^ 2 ≤ aPlus i * (u i) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hap.le
        have h2' : 0 ≤ aMinus i * (v i) ^ 2 := mul_nonneg ham.le (sq_nonneg (v i))
        linarith
      · push Not at h
        have hsq : (u i - v i) ^ 2 ≤ (v i) ^ 2 := by nlinarith
        have h1' : aMinus i * (u i - v i) ^ 2 ≤ aMinus i * (v i) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq ham.le
        have h2' : 0 ≤ aPlus i * (u i) ^ 2 := mul_nonneg hap.le (sq_nonneg (u i))
        linarith
    linarith
  · intro huv x
    let u : Fin n → ℝ := fun i => max (x i) 0
    let v : Fin n → ℝ := fun i => max (-x i) 0
    have hsub : u - v = x := by
      ext i
      show max (x i) 0 - max (-x i) 0 = x i
      rcases le_total 0 (x i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
    have h1 := huv u v (fun i => le_max_right (x i) 0) (fun i => le_max_right (-x i) 0)
    rw [hsub] at h1
    have hdiag :
        ∑ i, (aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2) =
          ∑ i, (if 0 ≤ x i then aPlus i else aMinus i) * (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      show aPlus i * (max (x i) 0) ^ 2 + aMinus i * (max (-x i) 0) ^ 2 =
        (if 0 ≤ x i then aPlus i else aMinus i) * (x i) ^ 2
      split_ifs with h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
      · push Not at h
        rw [max_eq_right h.le, max_eq_left (by linarith)]
        ring
    linarith
