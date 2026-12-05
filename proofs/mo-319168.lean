import OMAStatements.S_mo_319168
open scoped BigOperators
open OMA.S_mo_319168
namespace OMAAux_S_mo_319168

theorem main_aux : ∀ n k d : ℕ, k < n →
    Nat.card {a : Fin n → Fin d → Bool // ∃ w : Fin d → Bool,
      k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card} ≤
    (2 ^ d) * n.choose (k + 1) * (2 ^ d) ^ (n - (k + 1))  := by
  classical
  intro n k d hk
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set P := (Finset.univ : Finset (Fin n)).powersetCard (k + 1) with hP
  have sub : (Finset.univ.filter fun a : Fin n → Fin d → Bool => ∃ w : Fin d → Bool,
        k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card) ⊆
      (Finset.univ : Finset (Fin d → Bool)).biUnion fun w => P.biUnion fun S =>
        Finset.univ.filter fun a : Fin n → Fin d → Bool => ∀ i ∈ S, a i = w := by
    intro a ha
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hw)
    rw [Finset.mem_biUnion]
    refine ⟨w, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, ?_⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    exact (Finset.mem_filter.mp (hS hi)).2
  have one : ∀ (w : Fin d → Bool), ∀ S ∈ P,
      (Finset.univ.filter fun a : Fin n → Fin d → Bool => ∀ i ∈ S, a i = w).card ≤ (2 ^ d) ^ (n - (k + 1)) := by
    intro w S hS
    have hc : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
    have : (Finset.univ.filter fun a : Fin n → Fin d → Bool => ∀ i ∈ S, a i = w).card ≤
        (Finset.univ : Finset ({i // i ∈ Sᶜ} → Fin d → Bool)).card := by
      refine Finset.card_le_card_of_injOn (fun a i => a i.1) (fun _ _ => Finset.mem_univ _) ?_
      intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      funext i
      by_cases hi : i ∈ S
      · rw [ha' i hi, hb' i hi]
      · exact congrFun h ⟨i, Finset.mem_compl.mpr hi⟩
    refine le_trans this (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hc]
  refine le_trans (Finset.card_le_card sub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => n.choose (k + 1) * (2 ^ d) ^ (n - (k + 1))) fun w _ => ?_) (le_of_eq ?_)
  · refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum (one w)) (le_of_eq ?_))
    rw [Finset.sum_const, hP, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul, mul_assoc]
end OMAAux_S_mo_319168

theorem OMA.solution : type_of% @OMA.S_mo_319168.main := by exact @OMAAux_S_mo_319168.main_aux
