import OMAReductions.R_opg_strong_colorability_R1_H2_R1

/-!
# Four-coloring across an anticomplete cut

When a cut has no graph edges between its sides and splits at most one partition
block, independently chosen four-colorings of its sides can be combined. In the
shared block, the colors on the second side can be permuted away from the colors
on the first side because the whole block has at most four vertices. Induction
leaves connected pieces and disconnected pieces whose every component cut splits
at least two blocks.
-/

namespace OMA.R_opg_strong_colorability_R1_H2_R1_H1_R1

open Finset

private theorem move_colors {C : Type} [Fintype C] [DecidableEq C]
    (usedA usedB : Finset C) (hsize : usedA.card + usedB.card ≤ Fintype.card C) :
    ∃ p : Equiv.Perm C, ∀ b ∈ usedB, p b ∉ usedA := by
  have hroom : usedB.card ≤ usedAᶜ.card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hroom
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq usedB T hcard.symm
  refine ⟨p, fun b hb => ?_⟩
  exact Finset.mem_compl.mp (hT (by rw [← hp]; exact Finset.mem_map.mpr ⟨b, hb, rfl⟩))

private theorem glue {V : Type} [DecidableEq V] (G : SimpleGraph V) (part : V → V)
    {A B : Finset V} (hd : Disjoint A B) (b₀ : V)
    (hsmall : ((A ∪ B).filter fun v => part v = b₀).card ≤ 4)
    (hcut : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hlabel : ∀ u ∈ A, ∀ v ∈ B, part u = part v → part u = b₀)
    (cA cB : V → Fin 4)
    (hcA : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v ∨ (part u = part v ∧ u ≠ v) → cA u ≠ cA v)
    (hcB : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v ∨ (part u = part v ∧ u ≠ v) → cB u ≠ cB v) :
    ∃ c : V → Fin 4, ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B,
      G.Adj u v ∨ (part u = part v ∧ u ≠ v) → c u ≠ c v := by
  classical
  let X := A.filter fun v => part v = b₀
  let Y := B.filter fun v => part v = b₀
  have hXY : Disjoint X Y := hd.mono (filter_subset _ _) (filter_subset _ _)
  have hUnion : X ∪ Y = (A ∪ B).filter (fun v => part v = b₀) := (filter_union _ _ _).symm
  have hsize : (X.image cA).card + (Y.image cB).card ≤ Fintype.card (Fin 4) := by
    rw [Fintype.card_fin]
    calc
      _ ≤ X.card + Y.card := Nat.add_le_add card_image_le card_image_le
      _ = (X ∪ Y).card := (card_union_of_disjoint hXY).symm
      _ ≤ 4 := hUnion ▸ hsmall
  obtain ⟨p, hp⟩ := move_colors (X.image cA) (Y.image cB) hsize
  let c : V → Fin 4 := fun v => if v ∈ A then cA v else p (cB v)
  have hout (v : V) (hv : v ∈ B) : v ∉ A := fun ha => Finset.disjoint_left.mp hd ha hv
  have cross (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ B)
      (h : G.Adj u v ∨ (part u = part v ∧ u ≠ v)) : c u ≠ c v := by
    obtain ⟨heq, _⟩ := h.resolve_left (hcut u hu v hv)
    have hx := hlabel u hu v hv heq
    have hy := heq.symm.trans hx
    have hx' : cA u ∈ X.image cA := mem_image_of_mem _ (mem_filter.mpr ⟨hu, hx⟩)
    have hy' : cB v ∈ Y.image cB := mem_image_of_mem _ (mem_filter.mpr ⟨hv, hy⟩)
    simpa only [c, if_pos hu, if_neg (hout v hv)] using (fun e => hp _ hy' (e ▸ hx') : cA u ≠ p (cB v))
  refine ⟨c, ?_⟩
  intro u hu v hv h
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · simpa only [c, if_pos hu, if_pos hv] using hcA u hu v hv h
  · exact cross u hu v hv h
  · exact (cross v hv u hu (h.elim (fun ha => Or.inl ha.symm)
      (fun he => Or.inr ⟨he.1.symm, he.2.symm⟩))).symm
  · simpa only [c, if_neg (hout u hu), if_neg (hout v hv)] using p.injective.ne (hcB u hu v hv h)

private theorem small_color {V : Type} [DecidableEq V] (G : SimpleGraph V) (part : V → V)
    (S : Finset V) (hS : S.card ≤ 4) :
    ∃ c : V → Fin 4, ∀ u ∈ S, ∀ v ∈ S,
      G.Adj u v ∨ (part u = part v ∧ u ≠ v) → c u ≠ c v := by
  let e := Fintype.equivFin ↥S
  let c : V → Fin 4 := fun v => if hv : v ∈ S then
    ⟨(e ⟨v, hv⟩).val, (e ⟨v, hv⟩).isLt.trans_le (by simpa using hS)⟩ else 0
  refine ⟨c, ?_⟩
  intro u hu v hv h he
  apply h.elim G.ne_of_adj And.right
  have hval := congrArg Fin.val he
  simp only [c, dif_pos hu, dif_pos hv] at hval
  exact congrArg Subtype.val (e.injective (Fin.ext hval))

/-- The large connected induced pieces. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 2 → ∀ (part : V → V) (S : Finset V), 4 < S.card →
    (∀ x, (S.filter fun v => part v = x).card ≤ 4) →
    (G.induce (S : Set V)).Connected →
    ∃ c : V → Fin 4, ∀ u ∈ S, ∀ v ∈ S,
      G.Adj u v ∨ (part u = part v ∧ u ≠ v) → c u ≠ c v

/-- The disconnected pieces for which every nontrivial component cut splits at least two blocks. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 2 → ∀ (part : V → V) (S : Finset V), 4 < S.card →
    (∀ x, (S.filter fun v => part v = x).card ≤ 4) →
    ¬ (G.induce (S : Set V)).Connected →
    (∀ A B : Finset V, A ∪ B = S → A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) → 2 ≤ ((A.image part) ∩ (B.image part)).card) →
    ∃ c : V → Fin 4, ∀ u ∈ S, ∀ v ∈ S,
      G.Adj u v ∨ (part u = part v ∧ u ≠ v) → c u ≠ c v

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ V _ _ G _ hdeg _ _ _
  rw [hdeg]
  intro part hpart
  have color : ∀ S : Finset V, ∃ c : V → Fin 4, ∀ u ∈ S, ∀ v ∈ S,
      G.Adj u v ∨ (part u = part v ∧ u ≠ v) → c u ≠ c v := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : S.card ≤ 4
      · exact small_color G part S hs
      have hblocks (x : V) : (S.filter fun v => part v = x).card ≤ 4 :=
        (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hpart x)
      by_cases hconn : (G.induce (S : Set V)).Connected
      · exact h₁ V G hdeg part S (by omega) hblocks hconn
      by_cases hcore : ∀ A B : Finset V, A ∪ B = S → A.Nonempty → B.Nonempty → Disjoint A B →
          (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) → 2 ≤ ((A.image part) ∩ (B.image part)).card
      · exact h₂ V G hdeg part S (by omega) hblocks hconn hcore
      push Not at hcore
      obtain ⟨A, B, rfl, hA, hB, hd, hcut, hthin⟩ := hcore
      have hcard := card_union_of_disjoint hd
      have ha := card_pos.mpr hA
      have hb := card_pos.mpr hB
      obtain ⟨cA, hcA⟩ := ih A (Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_left, fun e => by rw [← e] at hcard; omega⟩)
      obtain ⟨cB, hcB⟩ := ih B (Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_right, fun e => by rw [← e] at hcard; omega⟩)
      let common := (A.image part) ∩ (B.image part)
      have hunique : common.card ≤ 1 := by dsimp [common]; omega
      have hmem (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ B) (he : part u = part v) :
          part u ∈ common := mem_inter.mpr ⟨mem_image_of_mem _ hu, he ▸ mem_image_of_mem _ hv⟩
      by_cases hne : common.Nonempty
      · obtain ⟨x, hx⟩ := hne
        exact glue G part hd x (hblocks x) hcut
          (fun u hu v hv he => card_le_one.mp hunique _ (hmem u hu v hv he) _ hx) cA cB hcA hcB
      · obtain ⟨x, _⟩ := hA
        exact glue G part hd x (hblocks x) hcut
          (fun u hu v hv he => (hne ⟨part u, hmem u hu v hv he⟩).elim) cA cB hcA hcB
  obtain ⟨c, hc⟩ := color univ
  exact ⟨c, fun u v h => hc u (mem_univ _) v (mem_univ _) (Or.inl h),
    fun u v he hn => hc u (mem_univ _) v (mem_univ _) (Or.inr ⟨he, hn⟩)⟩

end OMA.R_opg_strong_colorability_R1_H2_R1_H1_R1
