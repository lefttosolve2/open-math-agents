import OMAStatements.S_oeis_a239067
import Mathlib

open OMA.S_oeis_a239067

def T239 : List (ℕ × ℕ × ℕ) :=
  (List.range 16).flatMap fun a => (List.range (a + 1)).flatMap fun b =>
    (List.range (b + 1)).filterMap fun c =>
      if a % 2 = b % 2 ∧ b % 2 = c % 2 then some (a, b, c) else none

def key239 (t : ℕ × ℕ × ℕ) : ℕ :=
  (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2) * 2 ^ 20 + (t.1 ^ 4 + t.2.1 ^ 4 + t.2.2 ^ 4)

lemma nodup239 : (T239.map key239).Nodup := by decide +kernel

lemma mem239 (a b c : ℕ) (ha : a < 16) (hb : b ≤ a) (hc : c ≤ b) (p1 : a % 2 = b % 2)
    (p2 : b % 2 = c % 2) : (a, b, c) ∈ T239 := by
  simp only [T239, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨a, ha, b, by omega, c, by omega, by simp [p1, p2]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a239067.main := by
  intro x y hI hS
  by_contra hcon
  push_neg at hcon
  obtain ⟨hx5, hy5⟩ := hcon
  obtain ⟨mx, my, px, py, hne, _, h2, _, h4, _⟩ := hI
  obtain ⟨s1, s2, s3, s4, s5⟩ := hS
  have a01 : x 0 ≤ x 1 := mx (by decide)
  have a12 : x 1 ≤ x 2 := mx (by decide)
  have a23 : x 2 ≤ x 3 := mx (by decide)
  have a34 : x 3 ≤ x 4 := mx (by decide)
  have a45 : x 4 ≤ x 5 := mx (by decide)
  have b01 : y 0 ≤ y 1 := my (by decide)
  have b12 : y 1 ≤ y 2 := my (by decide)
  have b23 : y 2 ≤ y 3 := my (by decide)
  have b34 : y 3 ≤ y 4 := my (by decide)
  have b45 : y 4 ≤ y 5 := my (by decide)
  have p0 := px 0
  have q0 := py 0
  simp only [psum] at h2 h4
  have h2z : ((x 0 : ℤ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)
      = (y 0 : ℤ) ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 := by exact_mod_cast h2
  have h4z : ((x 0 : ℤ) ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4 + x 4 ^ 4 + x 5 ^ 4)
      = (y 0 : ℤ) ^ 4 + y 1 ^ 4 + y 2 ^ 4 + y 3 ^ 4 + y 4 ^ 4 + y 5 ^ 4 := by exact_mod_cast h4
  have e4 : (x 4 : ℤ) = x 0 + x 5 - x 1 := by omega
  have e3 : (x 3 : ℤ) = x 0 + x 5 - x 2 := by omega
  have f5 : (y 5 : ℤ) = x 0 + x 5 - y 0 := by omega
  have f4 : (y 4 : ℤ) = x 0 + x 5 - y 1 := by omega
  have f3 : (y 3 : ℤ) = x 0 + x 5 - y 2 := by omega
  have k2 : (x 5 - x 0) ^ 2 + (x 4 - x 1) ^ 2 + (x 3 - x 2) ^ 2
      = (y 5 - y 0) ^ 2 + (y 4 - y 1) ^ 2 + (y 3 - y 2) ^ 2 := by
    zify [a01.trans (a12.trans (a23.trans (a34.trans a45))), a12.trans (a23.trans a34), a23,
      b01.trans (b12.trans (b23.trans (b34.trans b45))), b12.trans (b23.trans b34), b23]
    rw [e4, e3, f5, f4, f3] at h2z h4z ⊢
    linear_combination 2 * h2z
  have k4 : (x 5 - x 0) ^ 4 + (x 4 - x 1) ^ 4 + (x 3 - x 2) ^ 4
      = (y 5 - y 0) ^ 4 + (y 4 - y 1) ^ 4 + (y 3 - y 2) ^ 4 := by
    zify [a01.trans (a12.trans (a23.trans (a34.trans a45))), a12.trans (a23.trans a34), a23,
      b01.trans (b12.trans (b23.trans (b34.trans b45))), b12.trans (b23.trans b34), b23]
    rw [e4, e3, f5, f4, f3] at h2z h4z ⊢
    linear_combination 8 * h4z - 12 * ((x 0 : ℤ) + x 5) ^ 2 * h2z
  have mu := mem239 (x 5 - x 0) (x 4 - x 1) (x 3 - x 2) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have mv := mem239 (y 5 - y 0) (y 4 - y 1) (y 3 - y 2) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hk : key239 (x 5 - x 0, x 4 - x 1, x 3 - x 2) = key239 (y 5 - y 0, y 4 - y 1, y 3 - y 2) := by
    simp only [key239]
    rw [k2, k4]
  have heq := List.inj_on_of_nodup_map nodup239 mu mv hk
  simp only [Prod.mk.injEq] at heq
  obtain ⟨u0, u1, u2⟩ := heq
  apply hne
  funext i
  fin_cases i <;> simp <;> omega
