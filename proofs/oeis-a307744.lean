import OMAStatements.S_oeis_a307744

-- Problem: A307744: a fractal function related to ruler functions and the Cantor set.
-- Upstream: formal-conjectures statements/oeis-a307744.lean:0 (declaration OMA.S_oeis_a307744.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write f = A094373 and g(x) = x + sign(x). Then f(g(x)) = 2*f(x) - 1, and the defining
equations give a(3t) = 1, a(3t+1) = g(a(t+1)), a(3t+2) = g(a(t)) for t >= 0. By the symmetry
a(-n) = a(n), the sum over n = -N..N-1 equals Sum_{i<N} (f(a(i)) + f(a(i+1))). Grouping the
terms of the sum for N = 3m by residues modulo 3 gives four times the sum for N = m, and
iterating from N = 1 (where the sum is f(0) + f(1) = 3) gives 3 * 4^k. -/

namespace A307744Aux

open OMA.S_oeis_a307744

theorem f0 : A094373 0 = 1 := by decide

theorem f1 : A094373 1 = 2 := by decide

theorem fs (j : ℕ) : A094373 (j + 1) = 2 ^ j + 1 := by
  unfold A094373
  rw [zero_pow (by omega : j + 1 ≠ 0), Nat.sub_zero, pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]

theorem fg (x : ℕ) : A094373 (x + (if x = 0 then 0 else 1)) + 1 = 2 * A094373 x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h
    simp [f0]
  · obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
    rw [if_neg (by omega), fs, fs]
    ring

/-- The summand, indexed by natural numbers. -/
def G (a : ℤ → ℕ) (i : ℕ) : ℕ := A094373 (a (i : ℤ))

theorem symm_sum (a : ℤ → ℕ) (hneg : ∀ n : ℤ, a (-n) = a n) (N : ℕ) :
    ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), A094373 (a n) =
      ∑ i ∈ Finset.range N, (G a i + G a (i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-(N : ℤ) - 1) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) (N : ℤ))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      constructor
      · intro h
        omega
      · intro h
        omega
    rw [Finset.sum_range_succ, ← ih, h1, Finset.sum_insert, Finset.sum_insert]
    · have e1 : a (-(N : ℤ) - 1) = a ((N + 1 : ℕ) : ℤ) := by
        rw [show -(N : ℤ) - 1 = -((N + 1 : ℕ) : ℤ) by push_cast; ring, hneg]
      unfold G
      rw [e1]
      ring
    all_goals
      intro h
      simp only [Finset.mem_insert, Finset.mem_Ico] at h
      omega

section

variable (a : ℤ → ℕ)
    (h1 : a 1 = 0)
    (h3 : ∀ m : ℤ, 0 ≤ m → a (3 * m) = 1)
    (hl : ∀ m : ℤ, 1 ≤ m → a (3 * m - 1) = a (m - 1) + (if a (m - 1) = 0 then 0 else 1))
    (hr : ∀ m : ℤ, 1 ≤ m → a (3 * m + 1) = a (m + 1) + (if a (m + 1) = 0 then 0 else 1))

include h3 in
theorem gA (m : ℕ) : G a (3 * m) = 2 := by
  unfold G
  rw [show ((3 * m : ℕ) : ℤ) = 3 * (m : ℤ) by norm_num, h3 _ (by omega)]
  exact f1

include h3 in
theorem gA' (m : ℕ) : G a (3 * m + 1 + 1 + 1) = 2 := by
  unfold G
  rw [show ((3 * m + 1 + 1 + 1 : ℕ) : ℤ) = 3 * ((m : ℤ) + 1) by push_cast; ring, h3 _ (by omega)]
  exact f1

include h1 hr in
theorem gB (m : ℕ) : G a (3 * m + 1) + 1 = 2 * G a (m + 1) := by
  unfold G
  have e : a ((3 * m + 1 : ℕ) : ℤ) =
      a ((m + 1 : ℕ) : ℤ) + (if a ((m + 1 : ℕ) : ℤ) = 0 then 0 else 1) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp [h1]
    · have := hr (m : ℤ) (by omega)
      exact_mod_cast this
  rw [e]
  exact fg _

include hl in
theorem gC (m : ℕ) : G a (3 * m + 1 + 1) + 1 = 2 * G a m := by
  unfold G
  have e : a ((3 * m + 1 + 1 : ℕ) : ℤ) = a (m : ℤ) + (if a (m : ℤ) = 0 then 0 else 1) := by
    have := hl ((m : ℤ) + 1) (by omega)
    rw [show 3 * ((m : ℤ) + 1) - 1 = ((3 * m + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 1 - 1 = (m : ℤ) by ring] at this
    exact this
  rw [e]
  exact fg _

include h1 h3 hl hr in
theorem tsum (m : ℕ) :
    ∑ i ∈ Finset.range (3 * m), (G a i + G a (i + 1)) =
      4 * ∑ i ∈ Finset.range m, (G a i + G a (i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
    simp only [Finset.sum_range_succ]
    rw [ih]
    have hA := gA a h3 m
    have hA' := gA' a h3 m
    have hB := gB a h1 hr m
    have hC := gC a hl m
    have hC2 : G a (3 * m + 2) + 1 = 2 * G a m := hC
    have hA2 : G a (3 * m + 2 + 1) = 2 := hA'
    have hA3 : G a (3 * m + 3) = 2 := hA'
    omega

include h1 h3 hl hr in
theorem pow_sum (k : ℕ) :
    ∑ i ∈ Finset.range (3 ^ k), (G a i + G a (i + 1)) = 3 * 4 ^ k := by
  induction k with
  | zero =>
    have ha0 : a 0 = 1 := by simpa using h3 0 le_rfl
    simp [G, ha0, h1, f0, f1]
  | succ k ih =>
    rw [show 3 ^ (k + 1) = 3 * 3 ^ k by ring, tsum a h1 h3 hl hr, ih]
    ring

end

end A307744Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a307744.main := by
  intro a h1 h3 hl hr hneg
  refine ⟨?_, ?_⟩
  · intro k
    rw [show ((3 : ℤ) ^ k) = ((3 ^ k : ℕ) : ℤ) by norm_num, A307744Aux.symm_sum a hneg]
    exact A307744Aux.pow_sum a h1 h3 hl hr k
  · intro m
    rw [show 3 * (m : ℤ) = ((3 * m : ℕ) : ℤ) by norm_num, A307744Aux.symm_sum a hneg,
      A307744Aux.symm_sum a hneg]
    exact A307744Aux.tsum a h1 h3 hl hr m
