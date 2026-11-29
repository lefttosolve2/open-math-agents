import OMAReductions.R_oeis_a229461_R1
import Mathlib

/-!
The range `k ≤ 1848` of A229461, by a bounded search.

If `x ^ 2 = k + y ^ 2 + z ^ 2` with `y, z ≥ 1` and `y + z < x`, then `x ≥ y + z + 1` gives
`2 y z + 2 y + 2 z + 1 ≤ k`, so `y ≤ k / 4` and `z ≤ k / (2 y + 2)`; and `x` is the integer square
root of `k + y ^ 2 + z ^ 2`. Hence representability is decided by a finite search, which the
kernel evaluates for every `k ≤ 1848` in blocks of 50.
-/

namespace A229461Range

private def chk (k y z : ℕ) : Bool :=
  (Nat.sqrt (k + y * y + z * z) * Nat.sqrt (k + y * y + z * z) == k + y * y + z * z) &&
    decide (y + z < Nat.sqrt (k + y * y + z * z))

private def inner (k y : ℕ) : ℕ → Bool
  | 0 => false
  | z + 1 => chk k y (z + 1) || inner k y z

private def outer (k : ℕ) : ℕ → Bool
  | 0 => false
  | y + 1 => inner k (y + 1) (k / (2 * (y + 1) + 2)) || outer k y

private def has (k : ℕ) : Bool := outer k (k / 4)

private theorem inner_spec (k y n : ℕ) :
    inner k y n = true ↔ ∃ z : ℕ, 1 ≤ z ∧ z ≤ n ∧ chk k y z = true := by
  induction n with
  | zero => simp only [inner, Bool.false_eq_true, false_iff]; rintro ⟨z, h1, h2, -⟩; omega
  | succ n ih =>
    simp only [inner, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨z, h1, h2, h3⟩)
      · exact ⟨n + 1, by omega, le_refl _, h⟩
      · exact ⟨z, h1, by omega, h3⟩
    · rintro ⟨z, h1, h2, h3⟩
      by_cases e : z = n + 1
      · left; rw [← e]; exact h3
      · right; exact ⟨z, h1, by omega, h3⟩

private theorem outer_spec (k n : ℕ) :
    outer k n = true ↔ ∃ y : ℕ, 1 ≤ y ∧ y ≤ n ∧ inner k y (k / (2 * y + 2)) = true := by
  induction n with
  | zero => simp only [outer, Bool.false_eq_true, false_iff]; rintro ⟨y, h1, h2, -⟩; omega
  | succ n ih =>
    simp only [outer, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨y, h1, h2, h3⟩)
      · exact ⟨n + 1, by omega, le_refl _, h⟩
      · exact ⟨y, h1, by omega, h3⟩
    · rintro ⟨y, h1, h2, h3⟩
      by_cases e : y = n + 1
      · left; rw [← e]; exact h3
      · right; exact ⟨y, h1, by omega, h3⟩

private theorem has_spec (k : ℕ) :
    has k = true ↔ ∃ x y z : ℕ, 1 ≤ y ∧ 1 ≤ z ∧ y + z < x ∧ x ^ 2 = k + y ^ 2 + z ^ 2 := by
  unfold has
  rw [outer_spec]
  constructor
  · rintro ⟨y, hy, -, h⟩
    obtain ⟨z, hz, -, h⟩ := (inner_spec _ _ _).1 h
    simp only [chk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨Nat.sqrt (k + y * y + z * z), y, z, hy, hz, h.2, ?_⟩
    rw [sq, h.1, sq, sq]
  · rintro ⟨x, y, z, hy, hz, hlt, hx⟩
    have hx1 : y + z + 1 ≤ x := hlt
    have hsq : (y + z + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx1 2
    have hk : 2 * (y * z) + 2 * y + 2 * z + 1 ≤ k := by
      have e : (y + z + 1) ^ 2 = y ^ 2 + z ^ 2 + (2 * (y * z) + 2 * y + 2 * z + 1) := by ring
      omega
    have hyz : y ≤ y * z := Nat.le_mul_of_pos_right y hz
    have hzb : z * (2 * y + 2) ≤ k := by
      have e : z * (2 * y + 2) = 2 * (y * z) + 2 * z := by ring
      omega
    have hs : Nat.sqrt (k + y * y + z * z) = x := by
      have e : k + y * y + z * z = x ^ 2 := by rw [hx, sq, sq]
      rw [e]
      exact Nat.sqrt_eq' x
    refine ⟨y, hy, by omega, (inner_spec _ _ _).2 ⟨z, hz, ?_, ?_⟩⟩
    · exact (Nat.le_div_iff_mul_le (by omega)).2 hzb
    · simp only [chk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hs]
      refine ⟨?_, hlt⟩
      rw [← sq, hx, sq, sq]

private def terms : List ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 18, 21, 22, 24, 25, 30, 33, 37, 40, 42, 45, 48, 57, 58,
    70, 72, 78, 85, 88, 93, 102, 105, 120, 130, 133, 165, 168, 177, 190, 210, 232, 253, 273, 280,
    312, 330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848]

private def good (k : ℕ) : Bool := terms.contains k == (decide (1 ≤ k) && !has k)

private def run (a : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => good a && run (a + 1) len

private theorem run_spec (a len : ℕ) (h : run a len = true) (n : ℕ) (lo : a ≤ n)
    (hi : n < a + len) : good n = true := by
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    simp only [run, Bool.and_eq_true] at h
    by_cases e : n = a
    · rw [e]; exact h.1
    · exact ih (a + 1) h.2 (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked (b : Fin 37) : run (50 * b.val) 50 = true := by
  fin_cases b <;> decide +kernel

theorem main (k : ℕ) (hk : k ≤ 1848) :
    (1 ≤ k ∧ OMA.S_oeis_a229461.NoPentagon k) ↔ k ∈ terms := by
  have hb : k / 50 < 37 := by omega
  have h := run_spec _ 50 (checked ⟨k / 50, hb⟩) k (by dsimp only; omega) (by dsimp only; omega)
  unfold good at h
  have h' := beq_iff_eq.1 h
  unfold OMA.S_oeis_a229461.NoPentagon
  rw [← has_spec]
  rw [← List.contains_iff_mem, h']
  simp
  
end A229461Range

theorem OMA.solution : OMA.R_oeis_a229461_R1.H4 := by
  intro k hk
  rw [A229461Range.main k hk]
  simp [A229461Range.terms]
