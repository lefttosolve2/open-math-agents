import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R5.H2.R3.H2.R2.H1
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2.H1 := by
  classical
  intro α β U E x s hE
  let P : Finset (Finset α) := U.powerset
  let good : Finset α → Finset β := fun B => E.filter (fun e => x e ∉ B ∧ s e ⊆ B)
  have hsum : ∑ B ∈ P, (good B).card ≥ E.card * 2 ^ (U.card - 12) →
      E.card * P.card ≤ 4096 * ∑ B ∈ P, (good B).card := by
    intro h
    have hP : P.card = 2 ^ U.card := Finset.card_powerset U
    rw [hP]
    by_cases hU : 12 ≤ U.card
    · have hpow : 2 ^ U.card = 4096 * 2 ^ (U.card - 12) := by
        rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]
        congr 1; omega
      rw [hpow]
      nlinarith
    · have hpow : 2 ^ U.card ≤ 4096 * 2 ^ (U.card - 12) := by
        have : 2 ^ U.card ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 1 ≤ 2 ^ (U.card - 12) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith [show (4096 : ℕ) = 2 ^ 12 by norm_num]
      nlinarith
  have hge : ∑ B ∈ P, (good B).card ≥ E.card * 2 ^ (U.card - 12) := by
    have h1 : ∑ B ∈ P, (good B).card = ∑ B ∈ P, ∑ e ∈ E, if x e ∉ B ∧ s e ⊆ B then 1 else 0 := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ e ∈ E, 2 ^ (U.card - 12) ≤ ∑ B ∈ P, if x e ∉ B ∧ s e ⊆ B then 1 else 0 := by
      intro e he
      obtain ⟨hxU, hxs, hsU, hscard⟩ := hE e he
      rw [← Finset.card_filter]
      let R : Finset α := (U \ s e).erase (x e)
      have hRcard : U.card - 12 ≤ R.card := by
        have h1 : (U \ s e).card = U.card - (s e).card := Finset.card_sdiff_of_subset hsU
        have hxR : x e ∈ U \ s e := Finset.mem_sdiff.mpr ⟨hxU, hxs⟩
        have h2 : R.card = (U \ s e).card - 1 := Finset.card_erase_of_mem hxR
        omega
      have hbij : (P.filter (fun B => x e ∉ B ∧ s e ⊆ B)).card = R.powerset.card := by
        symm
        refine Finset.card_bij (fun C _ => C ∪ s e) ?_ ?_ ?_
        · intro C hC
          have hCR : C ⊆ R := Finset.mem_powerset.mp hC
          have hCU : C ⊆ U := hCR.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
          have hxC : x e ∉ C := fun hx => (Finset.mem_erase.mp (hCR hx)).1 rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hCU hsU),
            by simp [hxC, hxs], Finset.subset_union_right⟩
        · intro C₁ hC₁ C₂ hC₂ heq
          have h1R : C₁ ⊆ R := Finset.mem_powerset.mp hC₁
          have h2R : C₂ ⊆ R := Finset.mem_powerset.mp hC₂
          have hd1 : Disjoint C₁ (s e) := Finset.disjoint_left.mpr fun a ha1 has =>
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (h1R ha1))).2 has
          have hd2 : Disjoint C₂ (s e) := Finset.disjoint_left.mpr fun a ha2 has =>
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (h2R ha2))).2 has
          ext a
          constructor
          · intro ha
            have : a ∈ C₂ ∪ s e := heq ▸ Finset.mem_union_left _ ha
            rcases Finset.mem_union.mp this with ha2 | has
            · exact ha2
            · exact (Finset.disjoint_left.mp hd1 ha has).elim
          · intro ha
            have : a ∈ C₁ ∪ s e := heq.symm ▸ Finset.mem_union_left _ ha
            rcases Finset.mem_union.mp this with ha1 | has
            · exact ha1
            · exact (Finset.disjoint_left.mp hd2 ha has).elim
        · intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBU, hxB, hsB⟩
          have hBU' : B ⊆ U := Finset.mem_powerset.mp hBU
          refine ⟨B \ s e, Finset.mem_powerset.mpr (fun a ha => ?_), Finset.sdiff_union_of_subset hsB⟩
          rcases Finset.mem_sdiff.mp ha with ⟨haB, has⟩
          exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ haB), Finset.mem_sdiff.mpr ⟨hBU' haB, has⟩⟩
      rw [hbij, Finset.card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) hRcard
    calc
      E.card * 2 ^ (U.card - 12) = ∑ _e ∈ E, 2 ^ (U.card - 12) := by simp
      _ ≤ ∑ e ∈ E, ∑ B ∈ P, if x e ∉ B ∧ s e ⊆ B then 1 else 0 := Finset.sum_le_sum hinner
  have hPne : P.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image P (fun B => (good B).card) hPne
  have htot := hsum hge
  have hmax_le : ∑ B ∈ P, (good B).card ≤ P.card * (good B₀).card := by
    calc
      ∑ B ∈ P, (good B).card ≤ ∑ _B ∈ P, (good B₀).card := Finset.sum_le_sum fun B hB => hmax B hB
      _ = P.card * (good B₀).card := by simp
  have hPpos : 0 < P.card := Finset.card_pos.mpr hPne
  have hbound : E.card ≤ 4096 * (good B₀).card := by
    have h1 : P.card * E.card ≤ P.card * (4096 * (good B₀).card) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h1 hPpos
  exact ⟨B₀, Finset.mem_powerset.mp hB₀, good B₀, Finset.filter_subset _ _, hbound,
    fun e he => (Finset.mem_filter.mp he).2⟩
