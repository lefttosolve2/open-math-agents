import OMAStatements.S_mo_391406
import Mathlib

namespace OMA.P391406

open OMA.S_mo_391406

lemma altsum {α : Type} [DecidableEq α] [Fintype α] {R : Type} [CommRing R]
    (F1 F2 : Finset α) (h : F1 ⊆ F2) :
    ∑ F ∈ (Finset.univ.filter (fun F : Finset α => F1 ⊆ F ∧ F ⊆ F2)),
      ((-1 : R) ^ (F2.card - F.card)) = if F1 = F2 then 1 else 0 := by
  have hb : ∑ F ∈ (Finset.univ.filter (fun F : Finset α => F1 ⊆ F ∧ F ⊆ F2)),
      ((-1 : R) ^ (F2.card - F.card)) =
      ∑ G ∈ (F2 \ F1).powerset, ((-1 : R) ^ ((F2 \ F1).card - G.card)) := by
    refine Finset.sum_nbij' (fun F => F \ F1) (fun G => F1 ∪ G) ?_ ?_ ?_ ?_ ?_
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      simp only [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hF.2 le_rfl
    · intro G hG
      simp only [Finset.mem_powerset] at hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.subset_union_left, Finset.union_subset h (hG.trans Finset.sdiff_subset)⟩
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      exact Finset.union_sdiff_of_subset hF.1
    · intro G hG
      simp only [Finset.mem_powerset] at hG
      have : Disjoint F1 G := by
        rw [Finset.disjoint_left]
        intro a ha haG
        exact (Finset.mem_sdiff.mp (hG haG)).2 ha
      simp [Finset.union_sdiff_cancel_left this]
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      have h1 : (F \ F1).card = F.card - F1.card := Finset.card_sdiff_of_subset hF.1
      have h2 : (F2 \ F1).card = F2.card - F1.card := Finset.card_sdiff_of_subset h
      have h3 := Finset.card_le_card hF.1
      have h4 := Finset.card_le_card hF.2
      rw [h1, h2]
      congr 1
      omega
  rw [hb]
  have h2 : (F2 \ F1).card = F2.card - F1.card := Finset.card_sdiff_of_subset h
  by_cases hE : F1 = F2
  · subst hE
    simp
  · have hne : (F2 \ F1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      intro h'
      exact hE (Finset.Subset.antisymm h h')
    rw [if_neg hE]
    have : ∀ G ∈ (F2 \ F1).powerset, ((-1 : R) ^ ((F2 \ F1).card - G.card)) =
        (-1) ^ (F2 \ F1).card * (-1) ^ G.card := by
      intro G hG
      have hle : G.card ≤ (F2 \ F1).card := Finset.card_le_card (Finset.mem_powerset.mp hG)
      have : (-1 : R) ^ ((F2 \ F1).card - G.card) * (-1) ^ G.card = (-1) ^ (F2 \ F1).card := by
        rw [← pow_add]; congr 1; omega
      calc (-1 : R) ^ ((F2 \ F1).card - G.card)
          = (-1 : R) ^ ((F2 \ F1).card - G.card) * ((-1) ^ G.card * (-1) ^ G.card) := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
        _ = _ := by rw [← mul_assoc, this]
    have hz := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne)
    push_cast at hz
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hz]
    simp

lemma entry {R : Type} [CommRing R] (t : R) (d : ℕ) (F1 F2 : Face d) :
    (codimMatrix t d * oddNegated t d) F1 F2 = (1 : Matrix (Face d) (Face d) R) F1 F2 := by
  classical
  rw [Matrix.mul_apply]
  let f : Finset (Fin (d + 1)) → R := fun F =>
    (if F1.1 ⊆ F then t ^ (F.card - F1.1.card) else 0) *
    (if F ⊆ F2.1 then (if Odd (F2.1.card - F.card) then -(t ^ (F2.1.card - F.card))
        else t ^ (F2.1.card - F.card)) else 0)
  have e1 : ∑ F : Face d, codimMatrix t d F1 F * oddNegated t d F F2 =
      ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin (d + 1)) => F.Nonempty), f F :=
    (Finset.sum_subtype (Finset.univ.filter (fun F : Finset (Fin (d + 1)) => F.Nonempty))
      (by simp) f).symm
  have e2 : ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin (d + 1)) => F.Nonempty), f F =
      ∑ F : Finset (Fin (d + 1)), f F := by
    apply Finset.sum_filter_of_ne
    intro F _ hF
    by_contra hne
    have : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst this
    apply hF
    have : ¬ F1.1 ⊆ ∅ := fun h => by
      rw [Finset.subset_empty] at h
      exact F1.2.ne_empty h
    simp [f, this]
  have e3 : ∀ F : Finset (Fin (d + 1)), f F =
      if F1.1 ⊆ F ∧ F ⊆ F2.1 then t ^ (F2.1.card - F1.1.card) * (-1 : R) ^ (F2.1.card - F.card)
      else 0 := by
    intro F
    by_cases h1 : F1.1 ⊆ F
    · by_cases h2 : F ⊆ F2.1
      · have c1 := Finset.card_le_card h1
        have c2 := Finset.card_le_card h2
        have : F2.1.card - F1.1.card = (F.card - F1.1.card) + (F2.1.card - F.card) := by omega
        simp only [f, h1, h2, and_self, if_true, this, pow_add]
        by_cases ho : Odd (F2.1.card - F.card)
        · simp [ho, ho.neg_one_pow]
        · simp [ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]
      · simp [f, h2]
    · simp [f, h1]
  rw [e1, e2, Finset.sum_congr rfl (fun F _ => e3 F), ← Finset.sum_filter, ← Finset.mul_sum]
  by_cases h : F1.1 ⊆ F2.1
  · rw [altsum F1.1 F2.1 h]
    by_cases hE : F1.1 = F2.1
    · have : F1 = F2 := Subtype.ext hE
      subst this
      simp
    · have : F1 ≠ F2 := fun h' => hE (by rw [h'])
      simp [hE, Matrix.one_apply, this]
  · have : F1 ≠ F2 := fun h' => h (by rw [h'])
    have hempty : Finset.univ.filter (fun F : Finset (Fin (d + 1)) => F1.1 ⊆ F ∧ F ⊆ F2.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro F _ hF
      exact h (hF.1.trans hF.2)
    simp [hempty, Matrix.one_apply, this]

end OMA.P391406

theorem OMA.solution : type_of% @OMA.S_mo_391406.main := by
  intro R _ t d
  have h : OMA.S_mo_391406.codimMatrix t d * OMA.S_mo_391406.oddNegated t d = 1 := by
    ext F1 F2
    exact OMA.P391406.entry t d F1 F2
  exact ⟨h, mul_eq_one_comm.mp h⟩
