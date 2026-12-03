import OMAStatements.S_arxiv_2109_09215

namespace OMA.P_arxiv_2109_09215
open OMA.S_arxiv_2109_09215

theorem solution : ∀ (L : Type) [Lattice L] [Finite L],
    (∃ a b c : L, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) →
    ∃ p : L, SupIrred p ∧ ¬ SupPrime p := by
  intro L _ _ hnd
  classical
  have : Fintype L := Fintype.ofFinite L
  have hgen : ∀ (k : ℕ) (x : L), (Finset.univ.filter fun y : L => y ≤ x).card ≤ k →
      ∀ z : L, (∀ p : L, SupIrred p → p ≤ x → p ≤ z) → x ≤ z := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hmem : x ∈ Finset.univ.filter fun y : L => y ≤ x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩
      have hpos : 0 < (Finset.univ.filter fun y : L => y ≤ x).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    | succ k ih =>
      intro x hx z hz
      by_cases hirr : SupIrred x
      · exact hz x hirr le_rfl
      · by_cases hmin : IsMin x
        · have hle : x ≤ x ⊓ z := hmin (inf_le_left)
          exact hle.trans inf_le_right
        · have hsplit : ∃ u v : L, u < x ∧ v < x ∧ u ⊔ v = x := by
            by_contra hall
            push Not at hall
            apply hirr
            refine ⟨hmin, fun u v huv => ?_⟩
            by_contra hne
            rw [not_or] at hne
            have hu : u < x := lt_of_le_of_ne (huv ▸ le_sup_left) hne.1
            have hv : v < x := lt_of_le_of_ne (huv ▸ le_sup_right) hne.2
            exact hall u v hu hv huv
          obtain ⟨u, v, hux, hvx, huv⟩ := hsplit
          have hcu : (Finset.univ.filter fun y : L => y ≤ u).card ≤ k := by
            have hss : (Finset.univ.filter fun y : L => y ≤ u) ⊂ (Finset.univ.filter fun y : L => y ≤ x) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩,
                  fun h => not_le_of_gt hux (Finset.mem_filter.mp h).2⟩
              · intro y hy
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.trans hux.le⟩
            have hlt := Finset.card_lt_card hss
            omega
          have hcv : (Finset.univ.filter fun y : L => y ≤ v).card ≤ k := by
            have hss : (Finset.univ.filter fun y : L => y ≤ v) ⊂ (Finset.univ.filter fun y : L => y ≤ x) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩,
                  fun h => not_le_of_gt hvx (Finset.mem_filter.mp h).2⟩
              · intro y hy
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.trans hvx.le⟩
            have hlt := Finset.card_lt_card hss
            omega
          have huz : u ≤ z := ih u hcu z (fun p hp hpu => hz p hp (hpu.trans hux.le))
          have hvz : v ≤ z := ih v hcv z (fun p hp hpv => hz p hp (hpv.trans hvx.le))
          rw [← huv]
          exact sup_le huz hvz
  by_contra hall
  push Not at hall
  obtain ⟨a, b, c, hneq⟩ := hnd
  apply hneq
  refine le_antisymm ?_ (sup_le (inf_le_inf_left a le_sup_left) (inf_le_inf_left a le_sup_right))
  refine hgen (Fintype.card L) (a ⊓ (b ⊔ c)) (Finset.card_filter_le _ _ |>.trans (by simp))
    ((a ⊓ b) ⊔ (a ⊓ c)) ?_
  intro p hp hple
  have hprime : SupPrime p := hall p hp
  have hpa : p ≤ a := hple.trans inf_le_left
  have hpbc : p ≤ b ⊔ c := hple.trans inf_le_right
  rcases hprime.2 hpbc with hpb | hpc
  · exact (le_inf hpa hpb).trans le_sup_left
  · exact (le_inf hpa hpc).trans le_sup_right

end OMA.P_arxiv_2109_09215

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := OMA.P_arxiv_2109_09215.solution
