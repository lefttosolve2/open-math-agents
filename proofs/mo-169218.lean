import OMAStatements.S_mo_169218
import Mathlib

namespace OMA.P169218

open OMA.S_mo_169218

def L3 : Finset (ℕ × ℕ × ℕ) := {(2, 3, 6), (2, 4, 4), (3, 3, 3)}

def L4 : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12), (2, 4, 5, 20),
   (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6), (3, 3, 4, 12), (3, 3, 6, 6),
   (3, 4, 4, 6), (4, 4, 4, 4)}

theorem key3 (a b c : ℕ) (h0 : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : (1 : ℚ) / a + 1 / b + 1 / c = 1) : (a, b, c) ∈ L3 := by
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have E : b * c + a * c + a * b = a * b * c := by
    have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp at h
    have : ((b * c + a * c + a * b : ℕ) : ℚ) = ((a * b * c : ℕ) : ℚ) := by
      push_cast
      linarith [h]
    exact_mod_cast this
  have ha : a ≤ 3 := by
    have h1 : a * c ≤ b * c := Nat.mul_le_mul_right c hab
    have h2 : a * b ≤ b * c := by
      calc a * b = b * a := by ring
        _ ≤ b * c := Nat.mul_le_mul_left b (by omega)
    have h3 : (b * c) * a ≤ (b * c) * 3 := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos hb0 hc0)
  have hb : b * a ≤ b + 2 * a := by
    have h1 : a * b ≤ a * c := Nat.mul_le_mul_left a hbc
    have h3 : c * (b * a) ≤ c * (b + 2 * a) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 hc0
  interval_cases a
  · exfalso
    nlinarith
  · have : b ≤ 4 := by omega
    interval_cases b <;> simp only [L3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega
  · have : b ≤ 3 := by omega
    interval_cases b <;> simp only [L3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega

set_option maxHeartbeats 2000000 in
theorem key4 (a b c d : ℕ) (h0 : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h : (1 : ℚ) / a + 1 / b + 1 / c + 1 / d = 1) : (a, b, c, d) ∈ L4 := by
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have E : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
    have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp at h
    have : ((b * c * d + a * c * d + a * b * d + a * b * c : ℕ) : ℚ) =
        ((a * b * c * d : ℕ) : ℚ) := by
      push_cast
      linarith [h]
    exact_mod_cast this
  have ha : a ≤ 4 := by
    have h1 : a * c * d ≤ b * c * d := by
      have := Nat.mul_le_mul_right (c * d) hab
      calc a * c * d = a * (c * d) := by ring
        _ ≤ b * (c * d) := this
        _ = b * c * d := by ring
    have h2 : a * b * d ≤ b * c * d := by
      have := Nat.mul_le_mul_right (b * d) (show a ≤ c by omega)
      calc a * b * d = a * (b * d) := by ring
        _ ≤ c * (b * d) := this
        _ = b * c * d := by ring
    have h3 : a * b * c ≤ b * c * d := by
      have := Nat.mul_le_mul_right (b * c) (show a ≤ d by omega)
      calc a * b * c = a * (b * c) := by ring
        _ ≤ d * (b * c) := this
        _ = b * c * d := by ring
    have h4 : (b * c * d) * a ≤ (b * c * d) * 4 := by nlinarith
    exact Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos (Nat.mul_pos hb0 hc0) hd0)
  have hb : b * a ≤ b + 3 * a := by
    have h1 : b * d ≤ c * d := Nat.mul_le_mul_right d hbc
    have h2 : b * c ≤ c * d := by
      calc b * c = c * b := by ring
        _ ≤ c * d := Nat.mul_le_mul_left c (by omega)
    have h3 : (c * d) * (b * a) ≤ (c * d) * (b + 3 * a) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos hc0 hd0)
  have hc : c * (a * b) ≤ c * (a + b) + 2 * (a * b) := by
    have h1 : (a * b) * c ≤ (a * b) * d := Nat.mul_le_mul_left (a * b) hcd
    have h3 : d * (c * (a * b)) ≤ d * (c * (a + b) + 2 * (a * b)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 hd0
  interval_cases a
  · exfalso
    nlinarith [Nat.mul_pos hc0 hd0]
  · have : b ≤ 6 := by omega
    interval_cases b
    · exfalso
      nlinarith [Nat.mul_pos hc0 hd0]
    · have : c ≤ 12 := by norm_num at hc; omega
      interval_cases c <;> simp only [L4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega
    · have : c ≤ 8 := by norm_num at hc; omega
      interval_cases c <;> simp only [L4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega
    · have : c ≤ 6 := by norm_num at hc; omega
      interval_cases c <;> simp only [L4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega
    · have : c ≤ 6 := by norm_num at hc; omega
      interval_cases c <;> simp only [L4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega
  · have : b ≤ 4 := by omega
    interval_cases b
    · have : c ≤ 6 := by norm_num at hc; omega
      interval_cases c <;> simp only [L4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega
    · have : c ≤ 4 := by norm_num at hc; omega
      interval_cases c <;> simp only [L4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega
  · have : b ≤ 4 := by omega
    interval_cases b
    have : c ≤ 4 := by norm_num at hc; omega
    interval_cases c <;> simp only [L4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> (try simp at E ⊢) <;> omega

end OMA.P169218

theorem OMA.solution : type_of% @OMA.S_mo_169218.main := by
  constructor
  · have e : OMA.S_mo_169218.S3 = ↑OMA.P169218.L3 := by
      ext x
      constructor
      · obtain ⟨a, b, c⟩ := x
        rintro ⟨h0, hab, hbc, h⟩
        exact OMA.P169218.key3 a b c h0 hab hbc h
      · intro hx
        have hx' := Finset.mem_coe.mp hx
        fin_cases hx' <;> norm_num [OMA.S_mo_169218.S3]
    rw [e, Set.ncard_coe_finset]
    rfl
  · have e : OMA.S_mo_169218.S4 = ↑OMA.P169218.L4 := by
      ext x
      constructor
      · obtain ⟨a, b, c, d⟩ := x
        rintro ⟨h0, hab, hbc, hcd, h⟩
        exact OMA.P169218.key4 a b c d h0 hab hbc hcd h
      · intro hx
        have hx' := Finset.mem_coe.mp hx
        fin_cases hx' <;> norm_num [OMA.S_mo_169218.S4]
    rw [e, Set.ncard_coe_finset]
    rfl
