import OMAStatements.S_mo_341331
import Mathlib

-- Each hit interval `[k, k + 1]` contains a root `r`, and then `k = ⌊r⌋₊` or `k = ⌊r⌋₊ - 1`.
-- `X - 2` hits `[1, 2]` and `[2, 3]`.

namespace OMA.P341331

open Polynomial OMA.S_mo_341331

theorem hits_sub (p : ℝ[X]) (hp : p ≠ 0) (n : ℕ) :
    hits p n ⊆ ↑(p.roots.toFinset.biUnion fun r => ({⌊r⌋₊, ⌊r⌋₊ - 1} : Finset ℕ)) := by
  rintro k ⟨hk1, -, x, ⟨hx1, hx2⟩, hx⟩
  simp only [Finset.coe_biUnion, Finset.coe_insert, Finset.coe_singleton, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, Multiset.mem_toFinset,
    exists_prop]
  refine ⟨x, (mem_roots hp).2 hx, ?_⟩
  have h0 : (0 : ℝ) ≤ x := le_trans (by positivity) hx1
  have hk : k ≤ ⌊x⌋₊ := Nat.le_floor hx1
  rcases eq_or_lt_of_le hx2 with h | h
  · right
    have : ⌊x⌋₊ = k + 1 := by rw [h]; exact_mod_cast Nat.floor_natCast (k + 1)
    omega
  · left
    have : ⌊x⌋₊ < k + 1 := (Nat.floor_lt h0).2 (by exact_mod_cast h)
    omega

theorem bound (p : ℝ[X]) (hp : p ≠ 0) (n : ℕ) : (hits p n).ncard ≤ 2 * p.natDegree := by
  classical
  calc (hits p n).ncard
      ≤ (↑(p.roots.toFinset.biUnion fun r => ({⌊r⌋₊, ⌊r⌋₊ - 1} : Finset ℕ)) : Set ℕ).ncard :=
        Set.ncard_le_ncard (hits_sub p hp n) (Finset.finite_toSet _)
    _ = (p.roots.toFinset.biUnion fun r => ({⌊r⌋₊, ⌊r⌋₊ - 1} : Finset ℕ)).card :=
        Set.ncard_coe_finset _
    _ ≤ ∑ r ∈ p.roots.toFinset, ({⌊r⌋₊, ⌊r⌋₊ - 1} : Finset ℕ).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ p.roots.toFinset, 2 := Finset.sum_le_sum fun r _ => Finset.card_le_two
    _ = 2 * p.roots.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * p.natDegree := by
        have := (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
        omega

theorem hits_ex : hits (X - C 2) 2 = {1, 2} := by
  ext k
  simp only [hits, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eval_sub,
    eval_X, eval_C, Set.mem_Icc, sub_eq_zero, exists_eq_right]
  constructor
  · rintro ⟨h1, h2, -⟩; omega
  · rintro (rfl | rfl) <;> norm_num

end OMA.P341331

open OMA.P341331 OMA.S_mo_341331 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  refine ⟨bound, fun h => ?_⟩
  have hne : (X - C 2 : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 2
  have := h _ hne 2
  rw [hits_ex, natDegree_X_sub_C] at this
  rw [Set.ncard_pair (by norm_num)] at this
  omega
