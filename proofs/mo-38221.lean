import OMAStatements.S_mo_38221
import Mathlib

open OMA.S_mo_38221

theorem OMA.mo38221_tri {n : ℕ} (x y : Finset (Fin n)) : x.card ≤ y.card + OMA.S_mo_38221.dist x y := by
  unfold OMA.S_mo_38221.dist
  have hsub : x ⊆ y ∪ symmDiff x y := by
    intro a ha
    by_cases hy : a ∈ y
    · exact Finset.mem_union_left _ hy
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hy⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem OMA.mo38221_sd {n : ℕ} (x T : Finset (Fin n)) (hT : T ⊆ x) : symmDiff x (x \ T) = T := by
  ext a
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · by_contra h
      exact h2 ⟨h1, h⟩
    · exact absurd h1 h3
  · intro h
    exact Or.inl ⟨hT h, fun h' => h'.2 h⟩

theorem OMA.mo38221_mem {n : ℕ} (p r : ℕ) (x : Finset (Fin n)) :
    x ∈ boundary n (ball n p) r ↔ p < x.card ∧ x.card ≤ p + r := by
  unfold boundary ball
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, y, hy, hd⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      have := h1 x (by omega)
      unfold OMA.S_mo_38221.dist at this
      simp at this
    · have := OMA.mo38221_tri x y
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · unfold OMA.S_mo_38221.dist
      rw [Finset.card_pos]
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hxy : x = y := symmDiff_eq_bot.mp h
      rw [hxy] at h1
      omega
    · obtain ⟨T, hTx, hTc⟩ := Finset.exists_subset_card_eq (show x.card - p ≤ x.card by omega)
      refine ⟨x \ T, ?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset hTx]
        omega
      · unfold OMA.S_mo_38221.dist
        rw [OMA.mo38221_sd x T hTx]
        omega

theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have hset : boundary n (ball n p) r = ball n (p + r) \ ball n p := by
    ext x
    rw [OMA.mo38221_mem]
    unfold ball
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  refine ⟨hset, ?_⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (s := boundary n (ball n p) r) (t := Finset.Ioc p (p + r)) (by
      intro x hx
      have hx' := (OMA.mo38221_mem p r x).mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr hx'))
  rw [hfib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Ioc] at hi
  have : (boundary n (ball n p) r).filter (fun x => x.card = i)
      = (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext x
    rw [Finset.mem_filter, OMA.mo38221_mem, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨Finset.subset_univ _, h⟩
    · rintro ⟨_, h⟩
      exact ⟨by omega, h⟩
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
