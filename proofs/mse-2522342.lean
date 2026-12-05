import OMAStatements.S_mse_2522342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2522342.main := by
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, s, h⟩
    have h0 := h 0
    have h1 := h 1
    have ha : a = r + s := by linarith
    have hz : r * s = 2 * (r + s) := by
      have : (r : ℝ) * s = 2 * (r + s) := by linarith
      exact_mod_cast this
    have hd : (r - 2) * (s - 2) = 4 := by linarith [hz]
    have hr : r - 2 ∣ 4 := ⟨s - 2, hd.symm⟩
    have hs : s - 2 ∣ 4 := ⟨r - 2, by linarith [hd]⟩
    have b1 := Int.le_of_dvd (by norm_num) hr
    have b2 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr hr)
    have b3 := Int.le_of_dvd (by norm_num) hs
    have b4 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr hs)
    have rl : -2 ≤ r := by omega
    have ru : r ≤ 6 := by omega
    have sl : -2 ≤ s := by omega
    have su : s ≤ 6 := by omega
    rw [ha]
    interval_cases r <;> interval_cases s <;> first | (norm_num at hd; done) | norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, -2, fun x => by push_cast; ring⟩
    · exact ⟨0, 0, fun x => by push_cast; ring⟩
    · exact ⟨4, 4, fun x => by push_cast; ring⟩
    · exact ⟨3, 6, fun x => by push_cast; ring⟩
