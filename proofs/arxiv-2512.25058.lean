import OMAStatements.S_arxiv_2512_25058
import Mathlib

namespace OMA.P_arxiv_2512_25058

theorem ceilE (e : ℝ) : e ≤ ((2 * ⌈e / 2⌉ : ℤ) : ℝ) := by
  push_cast; have := Int.le_ceil (e / 2); linarith

theorem ceilE_le (e : ℝ) (k : ℤ) (h : e ≤ ((2 * k : ℤ) : ℝ)) : 2 * ⌈e / 2⌉ ≤ 2 * k := by
  have : ⌈e / 2⌉ ≤ k := Int.ceil_le.mpr (by push_cast at h; linarith)
  omega

theorem ceilO (e : ℝ) : e ≤ ((2 * ⌈(e - 1) / 2⌉ + 1 : ℤ) : ℝ) := by
  push_cast; have := Int.le_ceil ((e - 1) / 2); linarith

theorem ceilO_le (e : ℝ) (k : ℤ) (h : e ≤ ((2 * k + 1 : ℤ) : ℝ)) :
    2 * ⌈(e - 1) / 2⌉ + 1 ≤ 2 * k + 1 := by
  have : ⌈(e - 1) / 2⌉ ≤ k := Int.ceil_le.mpr (by push_cast at h; linarith)
  omega

theorem floorE (e : ℝ) : e < ((2 * ⌊e / 2⌋ + 2 : ℤ) : ℝ) := by
  push_cast; have := Int.lt_floor_add_one (e / 2); linarith

theorem floorE_le (e : ℝ) (k : ℤ) (h : e < ((2 * k : ℤ) : ℝ)) : 2 * ⌊e / 2⌋ + 2 ≤ 2 * k := by
  have : ⌊e / 2⌋ < k := Int.floor_lt.mpr (by push_cast at h; linarith)
  omega

theorem floorO (e : ℝ) : e < ((2 * ⌊(e + 1) / 2⌋ + 1 : ℤ) : ℝ) := by
  push_cast; have := Int.lt_floor_add_one ((e + 1) / 2); linarith

theorem floorO_le (e : ℝ) (k : ℤ) (h : e < ((2 * k + 1 : ℤ) : ℝ)) :
    2 * ⌊(e + 1) / 2⌋ + 1 ≤ 2 * k + 1 := by
  have : ⌊(e + 1) / 2⌋ < k + 1 := Int.floor_lt.mpr (by push_cast at h ⊢; linarith)
  omega

theorem castle {x y : ℤ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := Int.cast_le.mpr h

end OMA.P_arxiv_2512_25058

open OMA.P_arxiv_2512_25058 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_25058.main := by
  intro e₀ e₁ h d _
  obtain ⟨hl, hr⟩ := abs_le.mp h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hmin
    rcases min_le_iff.mp hmin with hA | hB
    · refine ⟨fun _ => (ceilE e₀).trans (castle hA), fun ⟨k, hk⟩ => ?_⟩
      have : 2 * ⌈e₀ / 2⌉ ≤ d - 1 := by omega
      have h1 := (ceilE e₀).trans (castle this)
      push_cast at h1
      linarith
    · refine ⟨fun ⟨k, hk⟩ => ?_, fun _ => (ceilO e₁).trans (castle hB)⟩
      have : 2 * ⌈(e₁ - 1) / 2⌉ + 1 ≤ d - 1 := by omega
      have h1 := (ceilO e₁).trans (castle this)
      push_cast at h1
      linarith
  · rintro ⟨hE, hO⟩
    rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · apply min_le_of_left_le
      have := ceilE_le e₀ k (by
        have := hE ⟨k, hk⟩; rw [hk] at this; push_cast at this ⊢; linarith)
      omega
    · apply min_le_of_right_le
      have := ceilO_le e₁ k (by
        have := hO ⟨k, hk⟩; rw [hk] at this; push_cast at this ⊢; linarith)
      omega
  · intro hmin
    rcases min_le_iff.mp hmin with hA | hB
    · refine ⟨fun _ => (floorE e₀).trans_le (castle hA), fun ⟨k, hk⟩ => ?_⟩
      have : 2 * ⌊e₀ / 2⌋ + 2 ≤ d - 1 := by omega
      have h1 := (floorE e₀).trans_le (castle this)
      push_cast at h1
      linarith
    · refine ⟨fun ⟨k, hk⟩ => ?_, fun _ => (floorO e₁).trans_le (castle hB)⟩
      have : 2 * ⌊(e₁ + 1) / 2⌋ + 1 ≤ d - 1 := by omega
      have h1 := (floorO e₁).trans_le (castle this)
      push_cast at h1
      linarith
  · rintro ⟨hE, hO⟩
    rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · apply min_le_of_left_le
      have := floorE_le e₀ k (by
        have := hE ⟨k, hk⟩; rw [hk] at this; push_cast at this ⊢; linarith)
      omega
    · apply min_le_of_right_le
      have := floorO_le e₁ k (by
        have := hO ⟨k, hk⟩; rw [hk] at this; push_cast at this ⊢; linarith)
      omega
