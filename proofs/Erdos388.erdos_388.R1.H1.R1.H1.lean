import OMAReductions.R_Erdos388_erdos_388_R1_H1_R1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
The lower block is not longer than the upper one, so the products cannot be equal.
-/

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R1.H1 := by
  intro k₁ k₂ hk₁ hk₂ hle
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro p hp
  obtain ⟨hstart, heq⟩ := hp
  have hk4 : 4 ≤ k₁ := Nat.succ_le_of_lt hk₁
  have hkpos : 0 < k₁ := lt_of_lt_of_le (by decide : (0 : ℕ) < 4) hk4
  have h1k : 1 ≤ k₁ := Nat.succ_le_of_lt hkpos
  have hsub : Finset.Icc 1 k₁ ⊆ Finset.Icc 1 k₂ := Finset.Icc_subset_Icc le_rfl hle
  have hbase : p.1 < p.2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right hkpos) hstart
  have hpos : ∀ i ∈ Finset.Icc 1 k₁, 0 < p.1 + i := fun i hi =>
    Nat.add_pos_right _ (Finset.mem_Icc.mp hi).1
  have hlt : ∀ i ∈ Finset.Icc 1 k₁, p.1 + i < p.2 + i := fun i _ =>
    Nat.add_lt_add_right hbase i
  have hprod :
      ∏ i ∈ Finset.Icc 1 k₁, (p.1 + i) < ∏ i ∈ Finset.Icc 1 k₁, (p.2 + i) :=
    Finset.prod_lt_prod_of_nonempty hpos hlt ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h1k⟩⟩
  have hge :
      ∏ i ∈ Finset.Icc 1 k₁, (p.2 + i) ≤ ∏ i ∈ Finset.Icc 1 k₂, (p.2 + i) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _) fun i hi _ =>
      le_trans (Finset.mem_Icc.mp hi).1 (Nat.le_add_left i p.2)
  exact absurd heq (ne_of_lt (hprod.trans_le hge))
