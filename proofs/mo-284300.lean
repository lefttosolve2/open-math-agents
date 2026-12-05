import OMAStatements.S_mo_284300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  classical
  intro n d m _ _ _ H _ hrank
  have hmult : ∀ x, OMA.S_mo_284300.mult H x = (Finset.univ.filter fun i => x ∈ H i).card := by
    intro x
    unfold OMA.S_mo_284300.mult
    congr
  have ht : ∀ k, OMA.S_mo_284300.t H k =
      (((Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0).filter
        fun x => OMA.S_mo_284300.mult H x = k).card := by
    intro k
    unfold OMA.S_mo_284300.t
    congr
  have hle : ∀ x, OMA.S_mo_284300.mult H x ≤ d := by
    intro x
    rw [hmult]
    calc (Finset.univ.filter fun i => x ∈ H i).card ≤ (Finset.univ : Finset (Fin d)).card :=
          Finset.card_filter_le _ _
      _ = d := by simp
  have ha : ∑ k ∈ Finset.Icc m d, OMA.S_mo_284300.t H k =
      (((Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0).filter
        fun x => m ≤ OMA.S_mo_284300.mult H x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := OMA.S_mo_284300.mult H) (t := Finset.Icc m d)]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [ht, Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro x _
      rw [Finset.mem_Icc] at hk
      constructor
      · intro h
        exact ⟨by omega, h⟩
      · intro h
        exact h.2
    · intro x hx
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hx', hle x⟩)
  have hd : ∀ i, (((Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0).filter
      fun x => x ∈ H i).card = 2 ^ n - 1 := by
    intro i
    rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp)]
    have h1 : (Finset.univ.filter fun x : OMA.S_mo_284300.V n => x ∈ H i).card
        = Nat.card (H i) := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype (fun x : OMA.S_mo_284300.V n => x ∈ H i)).symm
    rw [h1, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hrank i]
  have hc : ∑ x ∈ (Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0,
      OMA.S_mo_284300.mult H x = d * (2 ^ n - 1) := by
    calc ∑ x ∈ (Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0, OMA.S_mo_284300.mult H x
        = ∑ x ∈ (Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0,
            ∑ i : Fin d, (if x ∈ H i then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hmult, Finset.card_filter]
      _ = ∑ i : Fin d, ∑ x ∈ (Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0,
            (if x ∈ H i then 1 else 0) := Finset.sum_comm
      _ = ∑ i : Fin d, (2 ^ n - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.card_filter, hd]
      _ = d * (2 ^ n - 1) := by simp
  rw [ha, ← hc]
  calc m * (((Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0).filter
        fun x => m ≤ OMA.S_mo_284300.mult H x).card
      = ∑ x ∈ ((Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0).filter
          (fun x => m ≤ OMA.S_mo_284300.mult H x), m := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ ((Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0).filter
          (fun x => m ≤ OMA.S_mo_284300.mult H x), OMA.S_mo_284300.mult H x := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ (Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0,
          OMA.S_mo_284300.mult H x :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
