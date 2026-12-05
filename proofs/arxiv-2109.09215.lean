import OMAStatements.S_arxiv_2109_09215

open OMA.S_arxiv_2109_09215

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  intro L _ _ ⟨a, b, c, hnd⟩
  classical
  haveI : Fintype L := Fintype.ofFinite L
  by_contra hnot
  push_neg at hnot
  have hwf : WellFounded ((· < ·) : L → L → Prop) := Finite.wellFounded_of_trans_of_irrefl _
  have hle_of_irred : ∀ x y : L, (∀ p : L, SupIrred p → p ≤ x → p ≤ y) → x ≤ y := by
    intro x
    refine hwf.induction x (C := fun u => ∀ y : L, (∀ p : L, SupIrred p → p ≤ u → p ≤ y) → u ≤ y) fun u ih => ?_
    intro y huy
    by_cases hmin : IsMin u
    · by_contra hnotle
      have h1 : u ⊓ y ≤ u := inf_le_left
      have h2 : u ≤ u ⊓ y := hmin h1
      exact hnotle (h2.trans inf_le_right)
    · by_cases hirr : SupIrred u
      · exact huy u hirr le_rfl
      · unfold SupIrred at hirr
        push_neg at hirr
        obtain ⟨u1, u2, hsup, hne1, hne2⟩ := hirr hmin
        have hlt1 : u1 < u := lt_of_le_of_ne (hsup ▸ le_sup_left) hne1
        have hlt2 : u2 < u := lt_of_le_of_ne (hsup ▸ le_sup_right) hne2
        have h1 : u1 ≤ y := ih u1 hlt1 y fun p hp hpu1 => huy p hp (hpu1.trans hlt1.le)
        have h2 : u2 ≤ y := ih u2 hlt2 y fun p hp hpu2 => huy p hp (hpu2.trans hlt2.le)
        rw [← hsup]
        exact sup_le h1 h2
  apply hnd
  apply le_antisymm
  · refine hle_of_irred _ _ fun p hp hple => ?_
    have hpa : p ≤ a := hple.trans inf_le_left
    have hpbc : p ≤ b ⊔ c := hple.trans inf_le_right
    have hprime : SupPrime p := hnot p hp
    rcases hprime.2 hpbc with hpb | hpc
    · exact (le_inf hpa hpb).trans le_sup_left
    · exact (le_inf hpa hpc).trans le_sup_right
  · exact sup_le (inf_le_inf_left a le_sup_left) (inf_le_inf_left a le_sup_right)
