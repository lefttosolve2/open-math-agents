import OMAStatements.S_arxiv_1907_09722

namespace OMA.P_arxiv_1907_09722

open OMA.S_arxiv_1907_09722 MvPolynomial

theorem solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  unfold starNearChromatic
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin m)).powerset, s.card ∈ Finset.range (m + 1) := by
    intro s _
    rw [Finset.mem_range]
    have hle : s.card ≤ m := by
      simpa using Finset.card_le_univ s
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ r ∈ Finset.range (m + 1),
      (∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter fun s => s.card = r),
        C (((-1 : ℚ) ^ s.card + 1) / 2) * X (s.card + 1) * X 1 ^ (m - s.card)) =
      if Even r then C (m.choose r : ℚ) * X (r + 1) * X 1 ^ (m - r) else 0 := by
    intro r _
    have hconst : (∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter fun s => s.card = r),
        C (((-1 : ℚ) ^ s.card + 1) / 2) * X (s.card + 1) * X 1 ^ (m - s.card)) =
        ((Finset.univ : Finset (Fin m)).powersetCard r).card •
          (C (((-1 : ℚ) ^ r + 1) / 2) * X (r + 1) * X 1 ^ (m - r)) := by
      have hfilt : ((Finset.univ : Finset (Fin m)).powerset.filter fun s => s.card = r) =
          (Finset.univ : Finset (Fin m)).powersetCard r := by
        ext s
        simp [Finset.mem_powersetCard]
      rw [hfilt]
      calc (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              C (((-1 : ℚ) ^ s.card + 1) / 2) * X (s.card + 1) * X 1 ^ (m - s.card))
          = ∑ _s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              C (((-1 : ℚ) ^ r + 1) / 2) * X (r + 1) * X 1 ^ (m - r) := by
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [(Finset.mem_powersetCard.mp hs).2]
        _ = _ := by rw [Finset.sum_const]
    rw [hconst, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    split_ifs with hev
    · rw [hev.neg_one_pow]
      norm_num
      ring
    · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
      rw [hodd.neg_one_pow]
      norm_num
  rw [Finset.sum_congr rfl hfiber, ← Finset.sum_filter]

end OMA.P_arxiv_1907_09722

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main :=
  OMA.P_arxiv_1907_09722.solution
