import OMAReductions.R_mo_387264_R1

-- Step mo-387264.R1.H1: hypothesis H1 of reduction mo-387264.R1
-- Credit: @moopmopper
-- H1 := ∀ n k : ℕ, 2*k ≤ n → (bound n k) ∈ {s : ℕ | ∃ F : Finset (Finset (Fin n)), feasible n k F ∧ F.card = s}
-- Witness: for k = 0 the family consisting of the empty set; for k ≥ 1 the star of all sets of
-- size at most k through one fixed point x0, written as insert x0 B over the subsets B of the
-- other n - 1 points with fewer than k elements. Its size is the sum of C(n-1, j) over j < k.

namespace OMA.P_mo_387264_R1_H1

theorem sum_shift (g : ℕ → ℕ) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, g (r - 1) = ∑ j ∈ Finset.range k, g j := by
  have h : Finset.Icc 1 k = (Finset.range k).image (fun a => a + 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hr
      exact ⟨r - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [h, Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem card_small_subsets {α : Type} [DecidableEq α] (S : Finset α) (k : ℕ) :
    (S.powerset.filter (fun B => B.card < k)).card =
      ∑ j ∈ Finset.range k, S.card.choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range k)
    (by
      intro B hB
      exact Finset.mem_coe.mpr
        (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.card_powersetCard j S]
  congr 1
  ext B
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [h2]; exact Finset.mem_range.mp hj⟩, h2⟩

end OMA.P_mo_387264_R1_H1

open OMA.P_mo_387264_R1_H1 OMA.S_mo_387264 in
theorem OMA.solution : OMA.R_mo_387264_R1.H1 := by
  intro n k hnk
  show ∃ F : Finset (Finset (Fin n)), feasible n k F ∧ F.card = bound n k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨{∅}, And.intro ?_ ?_, ?_⟩
    · intro A hA
      rw [Finset.mem_singleton.mp hA]
      simp
    · rw [Finset.coe_singleton]
      exact Set.pairwise_singleton _ _
    · simp [bound]
  · have hn : 0 < n := by omega
    have hx : ∀ C ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (fun B => B.card < k),
        (⟨0, hn⟩ : Fin n) ∉ C := by
      intro C hC h
      exact (Finset.notMem_erase _ Finset.univ)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1 h)
    refine ⟨((Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (fun B => B.card < k)).image
      (fun B => insert (⟨0, hn⟩ : Fin n) B), And.intro ?_ ?_, ?_⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.card_insert_of_notMem (hx B hB)]
      have := (Finset.mem_filter.mp hB).2
      omega
    · intro A hA A' hA' _
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA')
      exact Finset.not_disjoint_iff.mpr
        ⟨⟨0, hn⟩, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · rw [Finset.card_image_of_injOn, card_small_subsets]
      · have hS : (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hS]
        unfold bound
        rw [if_neg (by omega), sum_shift (fun j => (n - 1).choose j)]
      · intro B hB B' hB' h
        have e1 := Finset.erase_insert (hx B (Finset.mem_coe.mp hB))
        have e2 := Finset.erase_insert (hx B' (Finset.mem_coe.mp hB'))
        have h' : insert (⟨0, hn⟩ : Fin n) B = insert (⟨0, hn⟩ : Fin n) B' := h
        calc B = (insert (⟨0, hn⟩ : Fin n) B).erase ⟨0, hn⟩ := e1.symm
          _ = (insert (⟨0, hn⟩ : Fin n) B').erase ⟨0, hn⟩ := by rw [h']
          _ = B' := e2
