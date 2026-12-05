import OMAReductions.R_OeisA160324_conjecture5_R1
import Mathlib

-- Proof of OeisA160324.conjecture5.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `OeisA160324.conjecture5.R1.H1`

Proves that `x * (x - 1)` is always even, giving the exact identity
`2 * polygonalNumber k x = (k - 2) * (x * (x - 1)) + 2 * x` and `x ≤ polygonalNumber k x` for all
$k \ge 2$, establishing the division-free bounded-coordinate equivalence.
-/

namespace OMA.P_OeisA160324_conjecture5_R1_H1

open OeisA160324

private lemma two_mul_polygonalNumber (k x : ℕ) :
    2 * polygonalNumber k x = (k - 2) * (x * (x - 1)) + 2 * x := by
  unfold polygonalNumber
  have heven : 2 ∣ x * (x - 1) := by
    rcases Nat.even_or_odd x with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨q * (x - 1), by rw [hq]; ring⟩
    · cases x with
      | zero => exact ⟨0, by norm_num⟩
      | succ y =>
        have hy : y = 2 * q := by omega
        exact ⟨(y + 1) * q, by rw [Nat.succ_sub_one, hy]; ring⟩
  have hdiv : 2 * (x * (x - 1) / 2) = x * (x - 1) := Nat.mul_div_cancel' heven
  calc 2 * ((k - 2) * (x * (x - 1) / 2) + x)
      = (k - 2) * (2 * (x * (x - 1) / 2)) + 2 * x := by ring
    _ = (k - 2) * (x * (x - 1)) + 2 * x := by rw [hdiv]

private lemma le_polygonalNumber (k x : ℕ) : x ≤ polygonalNumber k x := by
  unfold polygonalNumber
  omega

theorem proof : OMA.R_OeisA160324_conjecture5_R1.H1 := by
  constructor
  · intro h m hm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h m hm)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨x1, x2, x3, heq⟩ := hN n hn
    have hx1 : x1 ≤ n := by have := le_polygonalNumber (m + 1) x1; omega
    have hx2 : x2 ≤ n := by have := le_polygonalNumber (m + 2) x2; omega
    have hx3 : x3 ≤ n := by have := le_polygonalNumber (m + 3) x3; omega
    refine ⟨x1, x2, x3, hx1, hx2, hx3, ?_⟩
    have h1 := two_mul_polygonalNumber (m + 1) x1
    have h2 := two_mul_polygonalNumber (m + 2) x2
    have h3 := two_mul_polygonalNumber (m + 3) x3
    have hm1 : m + 1 - 2 = m - 1 := by omega
    have hm2 : m + 2 - 2 = m := by omega
    have hm3 : m + 3 - 2 = m + 1 := by omega
    rw [hm1] at h1; rw [hm2] at h2; rw [hm3] at h3
    omega
  · intro h m hm
    obtain ⟨N, hN⟩ := h m hm
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨x1, x2, x3, _, _, _, heq⟩ := hN n hn
    refine ⟨x1, x2, x3, ?_⟩
    have h1 := two_mul_polygonalNumber (m + 1) x1
    have h2 := two_mul_polygonalNumber (m + 2) x2
    have h3 := two_mul_polygonalNumber (m + 3) x3
    have hm1 : m + 1 - 2 = m - 1 := by omega
    have hm2 : m + 2 - 2 = m := by omega
    have hm3 : m + 3 - 2 = m + 1 := by omega
    rw [hm1] at h1; rw [hm2] at h2; rw [hm3] at h3
    omega

end OMA.P_OeisA160324_conjecture5_R1_H1

theorem OMA.solution : OMA.R_OeisA160324_conjecture5_R1.H1 :=
  OMA.P_OeisA160324_conjecture5_R1_H1.proof
