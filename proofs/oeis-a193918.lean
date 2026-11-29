import OMAStatements.S_oeis_a193918
import Mathlib

/-!
Proof of the A193918 factorization: the row entry g[m][t] equals Sum_{s < m+2-t} F(s+1) F(s+t), which has a
closed product form by induction; then the two sides are compared in pairs of terms.
-/

namespace OMA.P_oeis_a193918

open Finset OMA.S_oeis_a193918

/-- Sum_{s < M} F(s+1) F(s+u). -/
def G0 (M u : ℕ) : ℕ := ∑ s ∈ range M, Nat.fib (s + 1) * Nat.fib (s + u)

theorem G0_succ (M u : ℕ) : G0 (M + 1) u = G0 M u + Nat.fib (M + 1) * Nat.fib (M + u) := by
  simp [G0, sum_range_succ]

theorem G0_spec (u q : ℕ) : G0 (2 * q) u = Nat.fib (2 * q + u) * Nat.fib (2 * q) ∧
    G0 (2 * q + 1) u = Nat.fib (2 * q + u) * Nat.fib (2 * q + 2) := by
  induction q with
  | zero => simp [G0]
  | succ q ih =>
    obtain ⟨-, h2⟩ := ih
    have e1 : Nat.fib (2 * q + 2 + u) = Nat.fib (2 * q + u) + Nat.fib (2 * q + 1 + u) := by
      have e : 2 * q + 2 + u = (2 * q + u) + 2 := by ring
      have e' : 2 * q + 1 + u = (2 * q + u) + 1 := by ring
      rw [e, e']
      exact Nat.fib_add_two
    have e2 : Nat.fib (2 * q + 4) = Nat.fib (2 * q + 2) + Nat.fib (2 * q + 3) := Nat.fib_add_two
    have a1 : G0 (2 * (q + 1)) u = Nat.fib (2 * q + 2 + u) * Nat.fib (2 * q + 2) := by
      have e : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
      rw [e, G0_succ, h2, e1]
      ring
    refine ⟨?_, ?_⟩
    · rw [a1]
      have e : 2 * (q + 1) = 2 * q + 2 := by ring
      rw [e]
    · have e : 2 * (q + 1) + 1 = 2 * (q + 1) + 1 := rfl
      rw [G0_succ, a1]
      have e3 : 2 * (q + 1) + u = 2 * q + 2 + u := by ring
      have e4 : 2 * (q + 1) + 1 = 2 * q + 3 := by ring
      have e5 : 2 * (q + 1) + 2 = 2 * q + 4 := by ring
      rw [e3, e4, e5, e2]
      ring

theorem g_reflect (m t : ℕ) : g m t = ∑ j ∈ range (m + 1), Nat.fib (j + 1) * p1 (j + 1) t := by
  unfold g
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' : j < m + 1 := mem_range.mp hj
  have e1 : m + 1 - (m + 1 - 1 - j) = j + 1 := by omega
  have e2 : m - (m + 1 - 1 - j) + 1 = j + 1 := by omega
  have e3 : m + 1 - 1 - j ≤ m := by omega
  rw [e1]
  simp only [p1, if_pos e3, e2]

theorem A_eq (t : ℕ) : ∀ M : ℕ,
    ∑ j ∈ range M, Nat.fib (j + 1) * p1 (j + 1) t = G0 (M + 1 - t) t := by
  intro M
  induction M with
  | zero =>
    rcases t with _ | t
    · simp [G0]
    · simp [G0]
  | succ M ih =>
    rw [sum_range_succ, ih]
    by_cases ht : t ≤ M + 1
    · have e1 : M + 1 + 1 - t = (M + 1 - t) + 1 := by omega
      have e2 : M + 1 - t + t = M + 1 := by omega
      rw [e1, G0_succ, e2]
      simp only [p1, if_pos ht]
      rw [mul_comm (Nat.fib (M + 1))]
    · have e1 : M + 1 + 1 - t = 0 := by omega
      have e2 : M + 1 - t = 0 := by omega
      rw [e1, e2]
      simp [p1, ht]

theorem g_eq (m t : ℕ) : g m t = G0 (m + 2 - t) t := by
  rw [g_reflect, A_eq]

theorem sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem main_proof : ∀ n : ℕ, Even n → 0 < n →
    r (n + 1) = (Polynomial.C (Nat.fib (n + 1) : ℤ) + Polynomial.X * Polynomial.C (Nat.fib (n + 2) : ℤ)) *
      ∑ i ∈ Finset.range (n / 2 + 1), Polynomial.C (Nat.fib (2 * i + 2) : ℤ) * Polynomial.X ^ (2 * i) := by
  intro n hn _
  obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := by
    obtain ⟨q, hq⟩ := hn
    exact ⟨q, by omega⟩
  have e0 : 2 * q / 2 + 1 = q + 1 := by omega
  have e1 : 2 * q + 1 + 1 = 2 * (q + 1) := by ring
  have e2 : 2 * q + 1 - 1 = 2 * q := by omega
  rw [e0]
  unfold r
  rw [e2, ← sum_range_reflect, e1, sum_pairs, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i < q + 1 := mem_range.mp hi
  obtain ⟨e, rfl⟩ : ∃ e, q = i + e := ⟨q - i, by omega⟩
  have a1 : 2 * (i + e + 1) - 1 - (2 * i) = 2 * e + 1 := by omega
  have a2 : 2 * (i + e + 1) - 1 - (2 * i + 1) = 2 * e := by omega
  have a3 : 2 * (i + e) + 1 - (2 * e + 1) = 2 * i := by omega
  have a4 : 2 * (i + e) + 1 - (2 * e) = 2 * i + 1 := by omega
  have b1 : g (2 * (i + e)) (2 * e + 1) = Nat.fib (2 * (i + e) + 1) * Nat.fib (2 * i + 2) := by
    have h1 : 2 * (i + e) + 2 - (2 * e + 1) = 2 * i + 1 := by omega
    rw [g_eq, h1, (G0_spec _ i).2]
    congr 2
    ring
  have b2 : g (2 * (i + e)) (2 * e) = Nat.fib (2 * (i + e) + 2) * Nat.fib (2 * i + 2) := by
    have h1 : 2 * (i + e) + 2 - (2 * e) = 2 * (i + 1) := by omega
    rw [g_eq, h1, (G0_spec _ (i + 1)).1]
    congr 2
    ring
  rw [a1, a2, a3, a4, b1, b2]
  push_cast
  simp only [Polynomial.C_mul]
  ring

end OMA.P_oeis_a193918

theorem OMA.solution : type_of% @OMA.S_oeis_a193918.main := OMA.P_oeis_a193918.main_proof
