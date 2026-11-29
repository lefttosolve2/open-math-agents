import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1

-- Problem: Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R1.H1
-- Credit: @mijuny

namespace Aux_45532

open EuclideanGeometry
open scoped Classical

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.card_union_of_disjoint (s := s.filter p) (t := s.filter (fun x => ¬ p x))
    (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))
  rw [← h]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private lemma image_erase_card_lt {α β : Type*} [DecidableEq β]
    {U V : Finset α} (hUV : U ⊆ V) (g : α → β) {v : β}
    (hvV : v ∈ V.image g) (hvU : v ∉ U.image g) :
    (U.image g).card + 1 ≤ (V.image g).card := by
  have hsub : U.image g ⊆ (V.image g).erase v := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun h => hvU (h ▸ hy), Finset.image_subset_image hUV hy⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one hvV
  omega

end Aux_45532

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro ρ hρ S T hT
  let d : ℝ := (ρ / 6) * (S.card : ℝ)
  have hd_nonneg : 0 ≤ d := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  let phi : Finset (S × S × S) → ℝ := fun U =>
    (U.card : ℝ) - d * (((U.image (fun f => f.1)).card : ℝ) +
      ((U.image (fun f => f.2.1)).card : ℝ) + ((U.image (fun f => f.2.2)).card : ℝ))
  have hne : T.powerset.Nonempty := ⟨T, Finset.mem_powerset_self T⟩
  obtain ⟨T₁, hT₁mem, hmax⟩ := Finset.exists_max_image T.powerset phi hne
  have hT₁sub : T₁ ⊆ T := Finset.mem_powerset.mp hT₁mem
  have hphiT_le : phi T ≤ phi T₁ := hmax T (Finset.mem_powerset_self T)
  have himg_le : ∀ (g : (S × S × S) → ↥S), ((T.image g).card : ℝ) ≤ (S.card : ℝ) := by
    intro g
    have h1 : (T.image g).card ≤ Fintype.card ↥S := Finset.card_le_univ _
    rw [Fintype.card_coe] at h1
    exact_mod_cast h1
  have hA1 := himg_le (fun f => f.1)
  have hA2 := himg_le (fun f => f.2.1)
  have hA3 := himg_le (fun f => f.2.2)
  have hT₁card : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) := by
    have h1 : phi T₁ ≤ (T₁.card : ℝ) := by
      dsimp only [phi]
      have hsum_nn : 0 ≤ (((T₁.image (fun f => f.1)).card : ℝ) +
          ((T₁.image (fun f => f.2.1)).card : ℝ) + ((T₁.image (fun f => f.2.2)).card : ℝ)) := by
        positivity
      nlinarith
    have h2 : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ phi T := by
      have hsum_le : ((T.image (fun f => f.1)).card : ℝ) +
          ((T.image (fun f => f.2.1)).card : ℝ) + ((T.image (fun f => f.2.2)).card : ℝ) ≤
          3 * (S.card : ℝ) := by linarith
      have hmul : d * (((T.image (fun f => f.1)).card : ℝ) +
          ((T.image (fun f => f.2.1)).card : ℝ) + ((T.image (fun f => f.2.2)).card : ℝ)) ≤
          d * (3 * (S.card : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hd_nonneg
      have h3 : d * (3 * (S.card : ℝ)) = (ρ / 2) * (S.card : ℝ) ^ 2 := by
        dsimp only [d]; ring
      dsimp only [phi]
      linarith
    linarith
  refine ⟨T₁, hT₁sub, hT₁card, ?_⟩
  intro e he
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    let U := T₁.filter (fun f => f.1 ≠ e.1)
    have hUsub₁ : U ⊆ T₁ := Finset.filter_subset _ _
    have hUmem : U ∈ T.powerset := Finset.mem_powerset.mpr (hUsub₁.trans hT₁sub)
    have hphiU : phi U ≤ phi T₁ := hmax U hUmem
    have hcard_eq : ((T₁.filter (fun f => f.1 = e.1)).card : ℝ) + (U.card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast Aux_45532.card_filter_add_not T₁ (fun f => f.1 = e.1)
    have h1 : ((U.image (fun f => f.1)).card : ℝ) + 1 ≤ ((T₁.image (fun f => f.1)).card : ℝ) := by
      exact_mod_cast Aux_45532.image_erase_card_lt hUsub₁ (fun f => f.1)
        (Finset.mem_image_of_mem _ he)
        (by simp [U])
    have h2 : ((U.image (fun f => f.2.1)).card : ℝ) ≤ ((T₁.image (fun f => f.2.1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hUsub₁)
    have h3 : ((U.image (fun f => f.2.2)).card : ℝ) ≤ ((T₁.image (fun f => f.2.2)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hUsub₁)
    dsimp only [phi, d] at hphiU ⊢
    nlinarith
  · by_contra hlt
    push_neg at hlt
    let U := T₁.filter (fun f => f.2.1 ≠ e.2.1)
    have hUsub₁ : U ⊆ T₁ := Finset.filter_subset _ _
    have hUmem : U ∈ T.powerset := Finset.mem_powerset.mpr (hUsub₁.trans hT₁sub)
    have hphiU : phi U ≤ phi T₁ := hmax U hUmem
    have hcard_eq : ((T₁.filter (fun f => f.2.1 = e.2.1)).card : ℝ) + (U.card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast Aux_45532.card_filter_add_not T₁ (fun f => f.2.1 = e.2.1)
    have h1 : ((U.image (fun f => f.1)).card : ℝ) ≤ ((T₁.image (fun f => f.1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hUsub₁)
    have h2 : ((U.image (fun f => f.2.1)).card : ℝ) + 1 ≤ ((T₁.image (fun f => f.2.1)).card : ℝ) := by
      exact_mod_cast Aux_45532.image_erase_card_lt hUsub₁ (fun f => f.2.1)
        (Finset.mem_image_of_mem _ he)
        (by simp [U])
    have h3 : ((U.image (fun f => f.2.2)).card : ℝ) ≤ ((T₁.image (fun f => f.2.2)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hUsub₁)
    dsimp only [phi, d] at hphiU ⊢
    nlinarith
  · by_contra hlt
    push_neg at hlt
    let U := T₁.filter (fun f => f.2.2 ≠ e.2.2)
    have hUsub₁ : U ⊆ T₁ := Finset.filter_subset _ _
    have hUmem : U ∈ T.powerset := Finset.mem_powerset.mpr (hUsub₁.trans hT₁sub)
    have hphiU : phi U ≤ phi T₁ := hmax U hUmem
    have hcard_eq : ((T₁.filter (fun f => f.2.2 = e.2.2)).card : ℝ) + (U.card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast Aux_45532.card_filter_add_not T₁ (fun f => f.2.2 = e.2.2)
    have h1 : ((U.image (fun f => f.1)).card : ℝ) ≤ ((T₁.image (fun f => f.1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hUsub₁)
    have h2 : ((U.image (fun f => f.2.1)).card : ℝ) ≤ ((T₁.image (fun f => f.2.1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hUsub₁)
    have h3 : ((U.image (fun f => f.2.2)).card : ℝ) + 1 ≤ ((T₁.image (fun f => f.2.2)).card : ℝ) := by
      exact_mod_cast Aux_45532.image_erase_card_lt hUsub₁ (fun f => f.2.2)
        (Finset.mem_image_of_mem _ he)
        (by simp [U])
    dsimp only [phi, d] at hphiU ⊢
    nlinarith
