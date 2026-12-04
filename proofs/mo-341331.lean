import OMAStatements.S_mo_341331
import Mathlib

open OMA.S_mo_341331 Polynomial

private theorem part1 (p : ℝ[X]) (hp : p ≠ 0) (n : ℕ) : (hits p n).ncard ≤ 2 * p.natDegree := by
  classical
  let F : Finset ℕ := p.roots.toFinset.biUnion (fun r => {⌊r⌋₊, ⌈r⌉₊ - 1})
  have hsub : hits p n ⊆ (F : Set ℕ) := by
    rintro k ⟨hk1, _, x, ⟨hx1, hx2⟩, hx⟩
    simp only [F, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨x, (Polynomial.mem_roots hp).mpr hx, ?_⟩
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx1
    by_cases hint : x = (k : ℝ) + 1
    · right
      have : x = ((k + 1 : ℕ) : ℝ) := by rw [hint]; push_cast; ring
      rw [this, Nat.ceil_natCast]
      omega
    · left
      have hlt : x < (k : ℝ) + 1 := lt_of_le_of_ne hx2 hint
      exact ((Nat.floor_eq_iff hx0).mpr ⟨hx1, hlt⟩).symm
  calc (hits p n).ncard ≤ (F : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet F)
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ ∑ r ∈ p.roots.toFinset, ({⌊r⌋₊, ⌈r⌉₊ - 1} : Finset ℕ).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ p.roots.toFinset, 2 := Finset.sum_le_sum (fun r _ => Finset.card_le_two)
    _ = 2 * p.roots.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * p.natDegree := by
      have h1 := Multiset.toFinset_card_le p.roots
      have h2 := Polynomial.card_roots' p
      omega

private theorem part2 : ¬ (∀ (p : ℝ[X]), p ≠ 0 → ∀ n : ℕ, (hits p n).ncard ≤ p.natDegree) := by
  intro h
  have := h (X - C 2) (X_sub_C_ne_zero 2) 2
  rw [natDegree_X_sub_C] at this
  have hh : hits (X - C 2) 2 = {1, 2} := by
    ext k
    simp only [hits, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eval_sub, eval_X,
      eval_C, sub_eq_zero]
    constructor
    · rintro ⟨h1, h2, -⟩
      omega
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, by norm_num, 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      · exact ⟨by norm_num, le_rfl, 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [hh, Set.ncard_pair (by norm_num)] at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := ⟨part1, part2⟩
