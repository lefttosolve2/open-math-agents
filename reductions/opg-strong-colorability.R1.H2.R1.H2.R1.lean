import OMAReductions.R_opg_strong_colorability_R1_H2_R1
import Mathlib.Combinatorics.Hall.Basic

/-!
A block can be removed before coloring if it has at most Δ vertices, or if all
of its edges to the remaining vertices meet a single other block. Hall's
condition extends a coloring back to that block. Repeated removal leaves a
core in which every occupied block has more than Δ vertices and meets at
least two other blocks. The two hypotheses distinguish whether a block in this
core uses the full size allowance of 2Δ.
-/

namespace OMA.R_opg_strong_colorability_R1_H2_R1_H2_R1

open Finset SimpleGraph

private def Block {V : Type} [DecidableEq V] (part : V → V) (S : Finset V) (x : V) :
    Finset V := S.filter fun v => part v = x

private def ValidOn {V C : Type} (G : SimpleGraph V) (part : V → V) (S : Finset V)
    (c : V → C) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, (G.Adj u v ∨ part u = part v ∧ u ≠ v) → c u ≠ c v

private def Peelable {V : Type} [DecidableEq V] (G : SimpleGraph V) (part : V → V)
    (D : ℕ) (S : Finset V) (x : V) : Prop :=
  let B := Block part S x
  B.card ≤ D ∨ ∃ y, ∀ u ∈ B, ∀ v ∈ S \ B, G.Adj u v → part v = y

private theorem extend_block {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → V) (S : Finset V) (x : V)
    (hcard : (Block part S x).card ≤ 2 * G.maxDegree)
    (hpeel : Peelable G part G.maxDegree S x) (c : V → Fin (2 * G.maxDegree))
    (hc : ValidOn G part (S \ Block part S x) c) :
    ∃ f : V → Fin (2 * G.maxDegree), ValidOn G part S f := by
  classical
  let D := G.maxDegree
  let C := Fin (2 * D)
  let B := Block part S x
  let A := S \ B
  have hlabel (v : V) (hv : v ∈ B) : part v = x := (mem_filter.mp hv).2
  have hout (u : V) (hu : u ∈ A) : part u ≠ x := fun h =>
    (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, h⟩)
  let bad (v : ↥B) : Finset C := (A.filter (G.Adj v.val)).image c
  let allowed (v : ↥B) : Finset C := univ \ bad v
  have hdegree (v : V) : (G.neighborFinset v).card ≤ D :=
    (G.card_neighborFinset_eq_degree v).trans_le (G.degree_le_maxDegree v)
  have hrow (v : ↥B) : D ≤ (allowed v).card := by
    have hsub : A.filter (G.Adj v.val) ⊆ G.neighborFinset v.val :=
      fun w hw => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2
    have hb : (bad v).card ≤ D := card_image_le.trans ((card_le_card hsub).trans (hdegree _))
    simp only [allowed, card_sdiff_of_subset (subset_univ (bad v)), card_univ]
    change D ≤ Fintype.card (Fin (2 * D)) - (bad v).card
    rw [Fintype.card_fin]
    omega
  have hhall (T : Finset ↥B) : T.card ≤ (T.biUnion allowed).card := by
    by_cases hs : T.card ≤ D
    · by_cases he : T.Nonempty
      · obtain ⟨v, hv⟩ := he
        exact hs.trans ((hrow v).trans (card_le_card (subset_biUnion_of_mem allowed hv)))
      · simp [not_nonempty_iff_eq_empty.mp he]
    · have hTB : T.card ≤ B.card := by simpa only [Fintype.card_coe] using card_le_univ T
      have hsingle : ∃ y, ∀ u ∈ B, ∀ v ∈ A, G.Adj u v → part v = y :=
        hpeel.resolve_left (fun h => hs (hTB.trans h))
      obtain ⟨y, hy⟩ := hsingle
      have hfull : T.biUnion allowed = univ := by
        apply eq_univ_of_forall
        intro k
        by_contra hn
        have hbad (v : ↥B) (hv : v ∈ T) : ∃ u ∈ A, G.Adj v.val u ∧ c u = k := by
          by_contra h
          apply hn
          refine mem_biUnion.mpr ⟨v, hv, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
          intro hb
          obtain ⟨u, hu, huk⟩ := mem_image.mp hb
          exact h ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2, huk⟩
        obtain ⟨v₀, hv₀⟩ : T.Nonempty := card_pos.mp (by omega)
        obtain ⟨u₀, hu₀, he₀, hk₀⟩ := hbad v₀ hv₀
        have hsub : T.image Subtype.val ⊆ G.neighborFinset u₀ := by
          intro v hv
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          obtain ⟨u, hu, he, hk⟩ := hbad w hw
          have heq : u = u₀ := by
            by_contra hne
            have hp := (hy w w.property u hu he).trans (hy v₀ v₀.property u₀ hu₀ he₀).symm
            exact hc u hu u₀ hu₀ (Or.inr ⟨hp, hne⟩) (hk.trans hk₀.symm)
          exact (G.mem_neighborFinset _ _).mpr (heq ▸ he.symm)
        have ht := (card_le_card hsub).trans (hdegree u₀)
        rw [card_image_of_injective T Subtype.val_injective] at ht
        exact hs ht
      rw [hfull, card_univ, Fintype.card_fin]
      exact hTB.trans hcard
  obtain ⟨g, hg, hallowed⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hhall
  have hcross (v : ↥B) (u : V) (hu : u ∈ A) (he : G.Adj v.val u) : g v ≠ c u := by
    intro h
    exact (mem_sdiff.mp (hallowed v)).2 (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, he⟩, h.symm⟩)
  let f : V → C := fun v => if hv : v ∈ B then g ⟨v, hv⟩ else c v
  refine ⟨f, ?_⟩
  intro u hu v hv he
  by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
  · have hne : u ≠ v := he.elim G.ne_of_adj And.right
    simpa only [f, dif_pos huB, dif_pos hvB] using
      hg.ne (fun h => hne (congrArg Subtype.val h) : (⟨u, huB⟩ : ↥B) ≠ ⟨v, hvB⟩)
  · have hvA : v ∈ A := mem_sdiff.mpr ⟨hv, hvB⟩
    have ha := he.resolve_right (fun h => hout v hvA (h.1.symm.trans (hlabel u huB)))
    simpa only [f, dif_pos huB, dif_neg hvB] using hcross ⟨u, huB⟩ v hvA ha
  · have huA : u ∈ A := mem_sdiff.mpr ⟨hu, huB⟩
    have ha := he.resolve_right (fun h => hout u huA (h.1.trans (hlabel v hvB)))
    simpa only [f, dif_neg huB, dif_pos hvB] using (hcross ⟨v, hvB⟩ u huA ha.symm).symm
  · simpa only [f, dif_neg huB, dif_neg hvB] using
      hc u (mem_sdiff.mpr ⟨hu, huB⟩) v (mem_sdiff.mpr ⟨hv, hvB⟩) he

/-- The residual core when every block is smaller than the palette. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → 2 * G.maxDegree < Fintype.card V →
    2 * G.maxDegree < (univ.filter fun v : V => 0 < G.degree v).card → ¬G.Connected →
    ∀ (part : V → V) (S : Finset V), S.Nonempty →
      (∀ x, (Block part S x).card < 2 * G.maxDegree) →
      (∀ x, (Block part S x).Nonempty → ¬ Peelable G part G.maxDegree S x) →
      ∃ c : V → Fin (2 * G.maxDegree), ValidOn G part S c

/-- The residual core with at least one block of size equal to the palette. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → 2 * G.maxDegree < Fintype.card V →
    2 * G.maxDegree < (univ.filter fun v : V => 0 < G.degree v).card → ¬G.Connected →
    ∀ (part : V → V) (S : Finset V),
      (∀ x, (Block part S x).card ≤ 2 * G.maxDegree) →
      (∃ x, (Block part S x).card = 2 * G.maxDegree) →
      (∀ x, (Block part S x).Nonempty → ¬ Peelable G part G.maxDegree S x) →
      ∃ c : V → Fin (2 * G.maxDegree), ValidOn G part S c

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ _ G _ hD hV hsupport hconn part hpart
  have hbound (S : Finset V) (x : V) : (Block part S x).card ≤ 2 * G.maxDegree :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hpart x)
  have color (n : ℕ) (S : Finset V) (hn : S.card = n) :
      ∃ c : V → Fin (2 * G.maxDegree), ValidOn G part S c := by
    induction n using Nat.strong_induction_on generalizing S with
    | h n ih =>
      by_cases he : S.Nonempty
      · by_cases hp : ∃ x, (Block part S x).Nonempty ∧ Peelable G part G.maxDegree S x
        · obtain ⟨x, hx, hpeel⟩ := hp
          have hsubset : Block part S x ⊆ S := filter_subset _ _
          have hlt : (S \ Block part S x).card < n := by
            rw [card_sdiff_of_subset hsubset, ← hn]
            have hpos := hx.card_pos
            have hle := card_le_card hsubset
            omega
          obtain ⟨c, hc⟩ := ih _ hlt _ rfl
          exact extend_block G part S x (hbound S x) hpeel c hc
        · have hcore : ∀ x, (Block part S x).Nonempty → ¬ Peelable G part G.maxDegree S x :=
            fun x hx hp' => hp ⟨x, hx, hp'⟩
          by_cases hf : ∃ x, (Block part S x).card = 2 * G.maxDegree
          · exact h2 V G hD hV hsupport hconn part S (hbound S) hf hcore
          · exact h1 V G hD hV hsupport hconn part S he
              (fun x => lt_of_le_of_ne (hbound S x) (fun hx => hf ⟨x, hx⟩)) hcore
      · have hempty := not_nonempty_iff_eq_empty.mp he
        subst S
        exact ⟨fun _ => ⟨0, by omega⟩, by simp [ValidOn]⟩
  obtain ⟨c, hc⟩ := color _ univ rfl
  exact ⟨c, fun u v h => hc u (mem_univ _) v (mem_univ _) (Or.inl h),
    fun u v hp hn => hc u (mem_univ _) v (mem_univ _) (Or.inr ⟨hp, hn⟩)⟩

end OMA.R_opg_strong_colorability_R1_H2_R1_H2_R1
