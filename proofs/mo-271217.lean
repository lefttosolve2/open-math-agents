import OMAStatements.S_mo_271217
import Mathlib

open OMA.S_mo_271217

namespace OMA.Am49_271217

lemma ffd1 (x : ℚ) (hx : x ≠ 0) : ffd 1 x = 2 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring

lemma ffd2 (x : ℚ) (hx : x ≠ 0) : ffd 2 x = -2 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring

lemma ffd3 (x : ℚ) (hx : x ≠ 0) : ffd 3 x = 2 * x ^ 2 + 4 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring

lemma ffd4 (x : ℚ) (hx : x ≠ 0) : ffd 4 x = -12 * x ^ 2 - 12 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring

lemma ffd5 (x : ℚ) (hx : x ≠ 0) : ffd 5 x = 2 * x ^ 4 + 70 * x ^ 2 + 48 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring

lemma ffd6 (x : ℚ) (hx : x ≠ 0) : ffd 6 x = -30 * x ^ 4 - 450 * x ^ 2 - 240 := by
  unfold ffd; simp [descPochhammer_succ_right]; field_simp; ring

end OMA.Am49_271217

open OMA.Am49_271217 in
theorem OMA.solution : type_of% @OMA.S_mo_271217.main := by
  intro n h1 h3 x hx
  interval_cases n
  · refine ⟨?_, ?_⟩ <;> simp [Matrix.det_unique, ffd1, ffd2, hx]
  · have h0 := hx 0
    have h1 := hx 1
    have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    refine ⟨?_, ?_⟩ <;>
    simp [Matrix.det_fin_two, ffd1, ffd2, ffd3, ffd4, h0, h1, Fin.prod_univ_two, e0, e1,
      Nat.factorial] <;> ring
  · have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have e0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have e1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have e2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    refine ⟨?_, ?_⟩ <;>
    simp [Matrix.det_fin_three, ffd1, ffd2, ffd3, ffd4, ffd5, ffd6, h0, h1, h2, Fin.prod_univ_three,
      e0, e1, e2, Nat.factorial] <;> ring
