import OMAStatements.S_mo_341331
import Mathlib

open OMA.S_mo_341331 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  classical
  constructor
  · intro p hp n
    have hsub : hits p n ⊆ ↑(p.roots.toFinset.biUnion (fun r : ℝ => ({⌊r⌋₊, ⌊r⌋₊ - 1} : Finset ℕ))) := by
      rintro k ⟨hk1, -, x, hx, hroot⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨x, Multiset.mem_toFinset.2 ((mem_roots hp).2 hroot), ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) hx.1
      rcases eq_or_lt_of_le hx.2 with h | h
      · right
        have hfl : ⌊x⌋₊ = k + 1 := by
          rw [h]
          exact_mod_cast Nat.floor_natCast (k + 1)
        omega
      · left
        exact ((Nat.floor_eq_iff hx0).2 ⟨hx.1, h⟩).symm
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ r ∈ p.roots.toFinset, ({⌊r⌋₊, ⌊r⌋₊ - 1} : Finset ℕ).card
        ≤ ∑ _r ∈ p.roots.toFinset, 2 := Finset.sum_le_sum fun r _ => Finset.card_le_two
      _ = p.roots.toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ p.natDegree * 2 :=
          Nat.mul_le_mul_right 2 ((Multiset.toFinset_card_le _).trans (card_roots' p))
      _ = 2 * p.natDegree := Nat.mul_comm _ _
  · intro h
    have h1 := h (X - C 2) (X_sub_C_ne_zero 2) 2
    rw [natDegree_X_sub_C] at h1
    have hsub : ({1, 2} : Set ℕ) ⊆ hits (X - C 2) 2 := by
      intro k hk
      rcases hk with rfl | rfl
      · exact ⟨le_rfl, by norm_num, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
      · exact ⟨by norm_num, le_rfl, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hfin : (hits (X - C (2 : ℝ)) 2).Finite :=
      (Set.finite_Icc 1 2).subset fun k hk => ⟨hk.1, hk.2.1⟩
    have h2 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair (by norm_num)] at h2
    omega
