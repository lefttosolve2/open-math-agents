import OMAReductions.R_mo_144208_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.FiniteBox

def fbS (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => fbS t n + (n + 1) ^ t

def fbOK (n b : ℕ) : Bool := (List.range (n * b)).all fun a =>
  (List.range (b - 2)).all fun d => fbS a n ^ b != fbS (a * b + d + 1) n

lemma fb_sum (t n : ℕ) : ∑ k ∈ Finset.Icc 1 n, k ^ t = fbS t n := by
  induction n with
  | zero => simp [fbS]
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, fbS]

lemma fb_use (n b a c : ℕ) (h : fbOK n b = true) (han : a < n * b) (hc : a * b < c)
    (hcb : c + 2 ≤ a * b + b) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
  unfold fbOK at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr han)
  rw [List.all_eq_true] at h1
  have h2 := h1 (c - a * b - 1) (List.mem_range.mpr (by omega))
  rw [show a * b + (c - a * b - 1) + 1 = c by omega] at h2
  rw [fb_sum, fb_sum]
  simpa using h2

end OMA.FiniteBox

open OMA.FiniteBox in
theorem OMA.solution : OMA.R_mo_144208_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro a b c n ha hao hb hb5 hn30 hn han hc hcb
  have hn' : n = 5 ∨ n = 13 ∨ n = 21 ∨ n = 29 := by omega
  have hb' : b = 4 ∨ b = 5 := by omega
  rcases hn' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl <;>
    exact fb_use _ _ a c (by decide +kernel) han hc hcb
