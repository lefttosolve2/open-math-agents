import OMAStatements.S_mo_102644
import Mathlib

open OMA.S_mo_102644

theorem intlt {a b : ℤ} (h : (a : ℝ) < b) : a < b := by exact_mod_cast h

theorem uniq {x y y' : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (hy' : 0 ≤ y' ∧ y' ≤ 1)
    (h : orbit x y) (h' : orbit x y') : y' = y := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  rcases hk with hk | hk <;> rcases hk' with hk' | hk'
  · have a1 : ((k' - k : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
    have a2 : ((-1 : ℤ) : ℝ) < ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    have b1 := intlt a1
    have b2 := intlt a2
    have : k' = k := by omega
    subst this
    linarith
  · have a1 : ((k' - k : ℤ) : ℝ) < (2 : ℤ) := by push_cast; linarith
    have a2 : ((-1 : ℤ) : ℝ) < ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    have b1 := intlt a1
    have b2 := intlt a2
    rcases (show k' = k ∨ k' = k + 1 by omega) with e | e
    · subst e; linarith
    · subst e; push_cast at hk hk'; linarith
  · have a1 : ((k' - k : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
    have a2 : ((-2 : ℤ) : ℝ) < ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    have b1 := intlt a1
    have b2 := intlt a2
    rcases (show k' = k ∨ k' = k - 1 by omega) with e | e
    · subst e; linarith
    · subst e; push_cast at hk hk'; linarith
  · have a1 : ((k' - k : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
    have a2 : ((-1 : ℤ) : ℝ) < ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    have b1 := intlt a1
    have b2 := intlt a2
    have : k' = k := by omega
    subst this
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨fun x => by simp [reflectZero], fun x => by simp [reflectOne], fun x => by
    simp [reflectZero, reflectOne]; ring, fun x => ?_⟩
  set k := ⌊x / 2⌋ with hk
  have h1 : (k : ℝ) ≤ x / 2 := Int.floor_le _
  have h2 : x / 2 < k + 1 := Int.lt_floor_add_one _
  by_cases hr : x - 2 * k ≤ 1
  · refine ⟨x - 2 * k, ⟨⟨by linarith, hr⟩, k, Or.inl (by ring)⟩, ?_⟩
    intro y' ⟨hy', h'⟩
    exact uniq ⟨by linarith, hr⟩ hy' ⟨k, Or.inl (by ring)⟩ h'
  · push_neg at hr
    refine ⟨2 - (x - 2 * k), ⟨⟨by linarith, by linarith⟩, k + 1, Or.inr (by push_cast; ring)⟩, ?_⟩
    intro y' ⟨hy', h'⟩
    exact uniq ⟨by linarith, by linarith⟩ hy' ⟨k + 1, Or.inr (by push_cast; ring)⟩ h'
