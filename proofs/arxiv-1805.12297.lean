import OMAStatements.S_arxiv_1805_12297
import Mathlib

/-!
Purely combinatorial. With R j the number of a < j whose value is below i, the filtered set for d
lies in the filtered set for k together with Ico k d, so R d ≤ R k + (d - k). When the values
decrease on the first d positions and some a₀ < k has value below i, every a in Ico k d also has
value below i, so the filtered set for d contains the disjoint union, giving R k + (d - k) ≤ R d.
-/

open OMA.S_arxiv_1805_12297 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12297.main := by
  intro K _ _ n k d hkd _ w U _
  dsimp only
  have key1 : ∀ i, rankCount w i d ≤ rankCount w i k + (d - k) := by
    intro i
    unfold rankCount
    calc ((Finset.range d).filter (fun a => permutationValue w a < i)).card
        ≤ (((Finset.range k).filter (fun a => permutationValue w a < i)) ∪ Finset.Ico k d).card := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_filter, Finset.mem_range] at ha
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          by_cases hak : a < k
          · exact Or.inl ⟨hak, ha.2⟩
          · exact Or.inr ⟨by omega, ha.1⟩
      _ ≤ ((Finset.range k).filter (fun a => permutationValue w a < i)).card
            + (Finset.Ico k d).card := Finset.card_union_le _ _
      _ = _ := by rw [Nat.card_Ico]
  have key2 : StrictAntiOn (permutationValue w) (Set.Iio d) → ∀ i,
      rankCount w i k = 0 ∨ rankCount w i k + (d - k) ≤ rankCount w i d := by
    intro hanti i
    unfold rankCount
    by_cases h : ((Finset.range k).filter (fun a => permutationValue w a < i)).Nonempty
    · right
      obtain ⟨a₀, ha₀⟩ := h
      rw [Finset.mem_filter, Finset.mem_range] at ha₀
      have hdisj : Disjoint ((Finset.range k).filter (fun a => permutationValue w a < i))
          (Finset.Ico k d) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        rw [Finset.mem_filter, Finset.mem_range] at ha
        rw [Finset.mem_Ico] at hb
        omega
      calc ((Finset.range k).filter (fun a => permutationValue w a < i)).card + (d - k)
          = ((Finset.range k).filter (fun a => permutationValue w a < i)).card
              + (Finset.Ico k d).card := by rw [Nat.card_Ico]
        _ = (((Finset.range k).filter (fun a => permutationValue w a < i))
              ∪ Finset.Ico k d).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ _ := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha
          rw [Finset.mem_filter, Finset.mem_range]
          rcases ha with ha | ha
          · exact ⟨by omega, ha.2⟩
          · exact ⟨ha.2, lt_trans (hanti (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr ha.2)
              (by omega)) ha₀.2⟩
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.card_empty]
  constructor
  · intro hs i hi
    have h1 := hs i hi
    have h2 := key1 i
    omega
  · intro hanti hr i hi
    have h1 := hr i hi
    rcases key2 hanti i with h | h <;> omega
