import OMAStatements.S_mo_341331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  constructor
  · intro p hp n
    classical
    have hsub : OMA.S_mo_341331.hits p n ⊆
        ((p.roots.toFinset.biUnion (fun x => ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ)) : Finset ℕ) : Set ℕ) := by
      intro k hk
      obtain ⟨hk1, hkn, x, hx, hroot⟩ := hk
      simp only [Finset.coe_biUnion, Finset.mem_coe, Multiset.mem_toFinset, Set.mem_iUnion,
        Finset.mem_insert, Finset.mem_singleton, exists_prop]
      refine ⟨x, (Polynomial.mem_roots hp).mpr hroot, ?_⟩
      have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) hx.1
      have h1 : k ≤ ⌊x⌋₊ := Nat.le_floor hx.1
      have h2 : ⌊x⌋₊ ≤ k + 1 := by
        have h3 := Nat.floor_le hx0
        have h4 : (⌊x⌋₊ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          push_cast
          linarith [hx.2]
        exact_mod_cast h4
      omega
    calc (OMA.S_mo_341331.hits p n).ncard
        ≤ ((p.roots.toFinset.biUnion (fun x => ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ)) : Finset ℕ) :
            Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (p.roots.toFinset.biUnion (fun x => ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ))).card :=
          Set.ncard_coe_finset _
      _ ≤ ∑ x ∈ p.roots.toFinset, ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ p.roots.toFinset, 2 := Finset.sum_le_sum (fun x _ => Finset.card_le_two)
      _ = 2 * p.roots.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * p.natDegree := by
          have h5 := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
          omega
  · intro h
    have h2 := h (Polynomial.X - Polynomial.C 2) (Polynomial.X_sub_C_ne_zero 2) 2
    rw [Polynomial.natDegree_X_sub_C] at h2
    have hsub : ({1, 2} : Set ℕ) ⊆ OMA.S_mo_341331.hits (Polynomial.X - Polynomial.C 2) 2 := by
      intro k hk
      rcases hk with rfl | rfl
      · exact ⟨le_refl _, by norm_num, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
      · exact ⟨by norm_num, le_refl _, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hfin : (OMA.S_mo_341331.hits (Polynomial.X - Polynomial.C 2) 2).Finite :=
      (Set.finite_Icc 1 2).subset (fun k hk => ⟨hk.1, hk.2.1⟩)
    have h3 := Set.ncard_le_ncard hsub hfin
    have h4 : ({1, 2} : Set ℕ).ncard = 2 := Set.ncard_pair (by norm_num)
    omega
