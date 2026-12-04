import OMAStatements.S_mo_341331
import Mathlib

-- Problem: Intersections of algebraic surfaces with hypercubes of a $d$-dimensional grid
-- Upstream: formal-conjectures statements/mo-341331.lean:0 (declaration OMA.S_mo_341331.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  constructor
  · intro p hp n
    classical
    set R : Finset ℝ := p.roots.toFinset with hR
    have hRcard : R.card ≤ p.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
    set T : Finset ℕ := R.image (fun x => ⌊x⌋₊) ∪ R.image (fun x => ⌊x⌋₊ - 1) with hT
    have hsub : OMA.S_mo_341331.hits p n ⊆ (T : Set ℕ) := by
      intro k hk
      obtain ⟨hk1, hkn, x, ⟨hx1, hx2⟩, hx0⟩ := hk
      have hxR : x ∈ R := by
        rw [hR, Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hx0
      have hx0' : (0:ℝ) ≤ x := le_trans (Nat.cast_nonneg k) hx1
      rw [hT]
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
      rcases eq_or_lt_of_le hx2 with h | h
      · right
        refine ⟨x, hxR, ?_⟩
        have : ⌊x⌋₊ = k + 1 := by
          rw [h]
          exact_mod_cast Nat.floor_natCast (k+1)
        omega
      · left
        refine ⟨x, hxR, ?_⟩
        exact (Nat.floor_eq_iff hx0').mpr ⟨hx1, h⟩
    calc (OMA.S_mo_341331.hits p n).ncard ≤ (T : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet T)
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ (R.image (fun x => ⌊x⌋₊)).card + (R.image (fun x => ⌊x⌋₊ - 1)).card :=
          Finset.card_union_le _ _
      _ ≤ R.card + R.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 * p.natDegree := by omega
  · intro h
    have h2 := h (X - C 2) (X_sub_C_ne_zero 2) 2
    rw [natDegree_X_sub_C] at h2
    have hsub : ({1, 2} : Set ℕ) ⊆ OMA.S_mo_341331.hits (X - C 2) 2 := by
      intro k hk
      rcases hk with rfl | rfl
      · refine ⟨le_refl _, by norm_num, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
      · refine ⟨by norm_num, le_refl _, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hfin : (OMA.S_mo_341331.hits (X - C 2) 2).Finite := by
      apply Set.Finite.subset (Set.finite_Icc 1 2)
      intro k hk
      exact ⟨hk.1, hk.2.1⟩
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair (by norm_num)] at this
    omega
