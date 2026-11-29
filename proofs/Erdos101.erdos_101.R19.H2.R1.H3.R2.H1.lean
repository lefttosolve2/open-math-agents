import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Triangle removal on the shadow of a linear four-uniform hypergraph

Given `ε > 0`, put `c = SimpleGraph.triangleRemovalBound ε > 0`, `δ = c / 2`, and
`N = ⌈8 / c⌉₊ + 1`. Form the shadow simple graph `G` on `↥P` where `u` and `v` are adjacent iff
`u ≠ v` and some block `B f` (`f ∈ L`) contains both `u.1` and `v.1`.

1. Every block `B f` (`f ∈ L`) has size `4` and therefore contains a triangle of `G`, while distinct
   blocks intersect in at most `1` point (`|B f ∩ B g| ≤ 1`). Any triangle-free subgraph `G' ≤ G`
   must delete at least one edge from each block `B f`, and those deleted edges are pairwise distinct
   across `f ∈ L`. By `SimpleGraph.triangle_removal`, `|L| ≥ ε |P|^2` forces at least
   `c |P|^3` triangles in `G`.
2. Each block `B f` has at least one ordered pair in `P ×ˢ P` determining `f`, so `|L| ≤ |P|^2`,
   and each block contains `choose 4 3 = 4` triangles of `G`. Hence at most `4 |L| ≤ 4 |P|^2`
   triangles of `G` lie inside single blocks. Since `|P| ≥ 8 / c`, at least `(c / 2) |P|^3`
   triangles of `G` are not contained in any single block, giving `(c / 2) |P|^3` ordered triples in
   `P ×ˢ (P ×ˢ P)` satisfying the target predicate.
-/

namespace HypergraphShadowTriangleRemoval

open Finset
open scoped Classical BigOperators

lemma card_split_filter {α : Type*} (S : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x) :
    (S.filter P).card + (S.filter N).card = S.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ S, ((if P x then 1 else 0) + if N x then 1 else 0)
      = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun x _ => by
          have := hPN x
          split_ifs <;> tauto
    _ = S.card := by simp

lemma finset_triple_congr {α : Type*} [DecidableEq α] {a₁ a₂ b₁ b₂ c₁ c₂ : α}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    ({a₁, b₁, c₁} : Finset α) = {a₂, b₂, c₂} := by
  subst ha; subst hb; subst hc; rfl

end HypergraphShadowTriangleRemoval

open Finset HypergraphShadowTriangleRemoval
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2.H1 := by
  intro ε hε
  let c : ℝ := SimpleGraph.triangleRemovalBound ε
  have hc : 0 < c := SimpleGraph.triangleRemovalBound_pos hε
  refine ⟨c / 2, by positivity, Nat.ceil (8 / c) + 1, ?_⟩
  intro P L B hN hDense hB4 hInter
  dsimp only
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  let u₀ : ↥P := ⟨Classical.choose hP_ne, Classical.choose_spec hP_ne⟩
  let G : SimpleGraph ↥P :=
    { Adj := fun u v => u ≠ v ∧ ∃ f ∈ L, u.1 ∈ B f ∧ v.1 ∈ B f
      symm := ⟨fun _ _ ⟨hne, f, hf, hu, hv⟩ => ⟨hne.symm, f, hf, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have htri_ge : c * (P.card : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hlt' : #(G.cliqueFinset 3) < SimpleGraph.triangleRemovalBound ε * Fintype.card ↥P ^ 3 := by
      simpa [c, Fintype.card_coe] using hlt
    obtain ⟨G', hG'le, hdec, hdrop, hCF⟩ := SimpleGraph.triangle_removal (G := G) (ε := ε) hlt'
    let : DecidableRel G'.Adj := hdec
    have hsubE : G'.edgeFinset ⊆ G.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hG'le (SimpleGraph.mem_edgeFinset.mp he))
    have hblock_drop : ∀ f ∈ L, ∃ e ∈ G.edgeFinset \ G'.edgeFinset,
        ∃ a b : ↥P, a ≠ b ∧ a.1 ∈ B f ∧ b.1 ∈ B f ∧ e = s(a, b) := by
      intro f hf
      have hsubP : B f ⊆ P := (hB4 f hf).1
      have hcard4 : (B f).card = 4 := (hB4 f hf).2
      obtain ⟨s3, hs3B, hs3_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (B f).card)
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs3_card
      have hxB : x ∈ B f := hs3B (by simp)
      have hyB : y ∈ B f := hs3B (by simp)
      have hzB : z ∈ B f := hs3B (by simp)
      let u : ↥P := ⟨x, hsubP hxB⟩
      let v : ↥P := ⟨y, hsubP hyB⟩
      let w : ↥P := ⟨z, hsubP hzB⟩
      have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
      have huw : u ≠ w := fun h => hxz (congrArg Subtype.val h)
      have hvw : v ≠ w := fun h => hyz (congrArg Subtype.val h)
      have hGuv : G.Adj u v := ⟨huv, f, hf, hxB, hyB⟩
      have hGuw : G.Adj u w := ⟨huw, f, hf, hxB, hzB⟩
      have hGvw : G.Adj v w := ⟨hvw, f, hf, hyB, hzB⟩
      have hnot3 : ¬ (G'.Adj u v ∧ G'.Adj u w ∧ G'.Adj v w) := by
        rintro ⟨h1, h2, h3⟩
        have htri : G'.IsNClique 3 ({u, v, w} : Finset ↥P) := by
          refine ⟨?_, Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩⟩
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact False.elim (hab rfl)
          · exact h1
          · exact h2
          · exact h1.symm
          · exact False.elim (hab rfl)
          · exact h3
          · exact h2.symm
          · exact h3.symm
          · exact False.elim (hab rfl)
        exact hCF ({u, v, w} : Finset ↥P) htri
      by_cases h1 : G'.Adj u v
      · by_cases h2 : G'.Adj u w
        · have h3 : ¬ G'.Adj v w := fun h3 => hnot3 ⟨h1, h2, h3⟩
          refine ⟨s(v, w), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, v, w, hvw, hyB, hzB, rfl⟩
          · exact SimpleGraph.mem_edgeFinset.mpr hGvw
          · intro hmem; exact h3 (SimpleGraph.mem_edgeFinset.mp hmem)
        · refine ⟨s(u, w), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, u, w, huw, hxB, hzB, rfl⟩
          · exact SimpleGraph.mem_edgeFinset.mpr hGuw
          · intro hmem; exact h2 (SimpleGraph.mem_edgeFinset.mp hmem)
      · refine ⟨s(u, v), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, u, v, huv, hxB, hyB, rfl⟩
        · exact SimpleGraph.mem_edgeFinset.mpr hGuv
        · intro hmem; exact h1 (SimpleGraph.mem_edgeFinset.mp hmem)
    let witnessEdge (f : ℝ × ℝ) : Sym2 ↥P :=
      if h : f ∈ L then Classical.choose (hblock_drop f h) else s(u₀, u₀)
    have hwitness_inj : Set.InjOn witnessEdge (L : Set (ℝ × ℝ)) := by
      intro f hf g hg hEq
      have hfL : f ∈ L := Finset.mem_coe.mp hf
      have hgL : g ∈ L := Finset.mem_coe.mp hg
      by_contra hne
      have hspecf := Classical.choose_spec (hblock_drop f hfL)
      have hspecg := Classical.choose_spec (hblock_drop g hgL)
      dsimp only [witnessEdge] at hEq
      rw [dif_pos hfL, dif_pos hgL] at hEq
      obtain ⟨_, a₁, b₁, hab₁, ha₁f, hb₁f, he₁⟩ := hspecf
      obtain ⟨_, a₂, b₂, _, ha₂g, hb₂g, he₂⟩ := hspecg
      have hsym : s(a₁, b₁) = s(a₂, b₂) := he₁.symm.trans (hEq.trans he₂)
      have ha₁g : a₁.1 ∈ B g := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ha₂g
        · exact hb₂g
      have hb₁g : b₁.1 ∈ B g := by
        rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hb₂g
        · exact ha₂g
      have hvalne : a₁.1 ≠ b₁.1 := fun h => hab₁ (Subtype.ext h)
      have h2 : 2 ≤ (B f ∩ B g).card :=
        Finset.one_lt_card.mpr ⟨a₁.1, Finset.mem_inter.mpr ⟨ha₁f, ha₁g⟩,
          b₁.1, Finset.mem_inter.mpr ⟨hb₁f, hb₁g⟩, hvalne⟩
      have h1 := hInter f hfL g hgL hne
      omega
    have hL_le_diff : L.card ≤ (G.edgeFinset \ G'.edgeFinset).card := by
      refine Finset.card_le_card_of_injOn witnessEdge ?_ hwitness_inj
      intro f hf
      have hfL : f ∈ L := Finset.mem_coe.mp hf
      dsimp only [witnessEdge]
      rw [dif_pos hfL]
      exact Finset.mem_coe.mpr (Classical.choose_spec (hblock_drop f hfL)).1
    have hdiff_card : (G.edgeFinset \ G'.edgeFinset).card + G'.edgeFinset.card = G.edgeFinset.card := by
      have hdisj : Disjoint (G.edgeFinset \ G'.edgeFinset) G'.edgeFinset :=
        Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
      rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_of_subset hsubE]
    have hL_lt : (L.card : ℝ) < ε * (P.card : ℝ) ^ 2 := by
      have hcast1 : (L.card : ℝ) ≤ ((G.edgeFinset \ G'.edgeFinset).card : ℝ) := by
        exact_mod_cast hL_le_diff
      have hcast2 : ((G.edgeFinset \ G'.edgeFinset).card : ℝ) + (G'.edgeFinset.card : ℝ) =
          (G.edgeFinset.card : ℝ) := by exact_mod_cast hdiff_card
      have hdrop' : (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (P.card : ℝ) ^ 2 := by
        simpa [Fintype.card_coe] using hdrop
      linarith
    linarith
  have hL_le_sq : L.card ≤ P.card ^ 2 := by
    let pairOf (f : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
      if h : ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q then
        (Classical.choose h, Classical.choose (Classical.choose_spec h).2)
      else ((0, 0), (0, 0))
    have hex_pair : ∀ f ∈ L, ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q := by
      intro f hf
      have h4 := (hB4 f hf).2
      exact Finset.one_lt_card.mp (by omega : 1 < (B f).card)
    have hcard_le : L.card ≤ (P ×ˢ P).card := by
      refine Finset.card_le_card_of_injOn pairOf ?_ ?_
      · intro f hf
        have hfL : f ∈ L := Finset.mem_coe.mp hf
        have hex := hex_pair f hfL
        dsimp only [pairOf]
        rw [dif_pos hex]
        set p := Classical.choose hex
        have hpB : p ∈ B f := (Classical.choose_spec hex).1
        set q := Classical.choose (Classical.choose_spec hex).2
        have hqB : q ∈ B f := (Classical.choose_spec (Classical.choose_spec hex).2).1
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨(hB4 f hfL).1 hpB, (hB4 f hfL).1 hqB⟩)
      · intro f hf g hg hEq
        have hfL : f ∈ L := Finset.mem_coe.mp hf
        have hgL : g ∈ L := Finset.mem_coe.mp hg
        by_contra hne
        have hexf := hex_pair f hfL
        have hexg := hex_pair g hgL
        dsimp only [pairOf] at hEq
        rw [dif_pos hexf, dif_pos hexg] at hEq
        have hpEq : Classical.choose hexf = Classical.choose hexg := congrArg Prod.fst hEq
        have hqEq : Classical.choose (Classical.choose_spec hexf).2 =
            Classical.choose (Classical.choose_spec hexg).2 := congrArg Prod.snd hEq
        set p := Classical.choose hexf
        set q := Classical.choose (Classical.choose_spec hexf).2
        have hpBf : p ∈ B f := (Classical.choose_spec hexf).1
        have hpBg : p ∈ B g := hpEq ▸ (Classical.choose_spec hexg).1
        have hqBf : q ∈ B f := (Classical.choose_spec (Classical.choose_spec hexf).2).1
        have hqBg : q ∈ B g := hqEq ▸ (Classical.choose_spec (Classical.choose_spec hexg).2).1
        have hpq : p ≠ q := (Classical.choose_spec (Classical.choose_spec hexf).2).2
        have h2 : 2 ≤ (B f ∩ B g).card :=
          Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨hpBf, hpBg⟩,
            q, Finset.mem_inter.mpr ⟨hqBf, hqBg⟩, hpq⟩
        have h1 := hInter f hfL g hgL hne
        omega
    simpa [Finset.card_product, pow_two] using hcard_le
  let T_in : Finset (Finset ↥P) :=
    (G.cliqueFinset 3).filter (fun s => ∃ f ∈ L, ∀ u ∈ s, u.1 ∈ B f)
  let T_out : Finset (Finset ↥P) :=
    (G.cliqueFinset 3).filter (fun s => ¬ ∃ f ∈ L, ∀ u ∈ s, u.1 ∈ B f)
  have hT_split : T_in.card + T_out.card = (G.cliqueFinset 3).card :=
    card_split_filter (G.cliqueFinset 3)
      (fun s => ∃ f ∈ L, ∀ u ∈ s, u.1 ∈ B f)
      (fun s => ¬ ∃ f ∈ L, ∀ u ∈ s, u.1 ∈ B f)
      (fun _ => Iff.rfl)
  have hTin_le : T_in.card ≤ 4 * L.card := by
    let img (s : Finset ↥P) : Finset (ℝ × ℝ) := s.image Subtype.val
    let Target : Finset (Finset (ℝ × ℝ)) := L.biUnion (fun f => (B f).powersetCard 3)
    have hcard_le : T_in.card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn img ?_ ?_
      · intro s hs
        obtain ⟨hsClq, f, hfL, hsub⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
        have hscard : s.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hsClq).2
        have himg_card : (img s).card = 3 := by
          rw [← hscard]
          exact Finset.card_image_of_injective s Subtype.val_injective
        have himg_sub : img s ⊆ B f := by
          intro x hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact hsub u hu
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨f, hfL,
          Finset.mem_powersetCard.mpr ⟨himg_sub, himg_card⟩⟩)
      · intro s₁ _ s₂ _ hEq
        ext u
        have hu : u.1 ∈ img s₁ ↔ u.1 ∈ img s₂ := by rw [hEq]
        simp only [img, Finset.mem_image] at hu
        constructor
        · intro hu1
          obtain ⟨v, hv, hvEq⟩ := hu.mp ⟨u, hu1, rfl⟩
          exact (Subtype.ext hvEq) ▸ hv
        · intro hu2
          obtain ⟨v, hv, hvEq⟩ := hu.mpr ⟨u, hu2, rfl⟩
          exact (Subtype.ext hvEq) ▸ hv
    have hTarget_le : Target.card ≤ 4 * L.card := by
      calc Target.card
          ≤ ∑ f ∈ L, ((B f).powersetCard 3).card := Finset.card_biUnion_le
        _ = ∑ f ∈ L, (B f).card.choose 3 :=
              Finset.sum_congr rfl fun f _ => Finset.card_powersetCard 3 (B f)
        _ = ∑ _f ∈ L, 4 := Finset.sum_congr rfl fun f hf => by rw [(hB4 f hf).2]; decide
        _ = 4 * L.card := by simp [mul_comm]
    exact hcard_le.trans hTarget_le
  have hTout_ge : (c / 2) * (P.card : ℝ) ^ 3 ≤ (T_out.card : ℝ) := by
    have h8c : (8 / c) ≤ (P.card : ℝ) := by
      have hceil : 8 / c ≤ (Nat.ceil (8 / c) : ℝ) := Nat.le_ceil (8 / c)
      have hnat : (Nat.ceil (8 / c) : ℝ) ≤ (P.card : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _) hN)
      exact hceil.trans hnat
    have hPpos : (0 : ℝ) < (P.card : ℝ) := by
      have : 0 < P.card := by omega
      exact_mod_cast this
    have hcP : 8 ≤ c * (P.card : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hc).mp h8c
    have hTin_real : (T_in.card : ℝ) ≤ (c / 2) * (P.card : ℝ) ^ 3 := by
      have h1 : (T_in.card : ℝ) ≤ 4 * (P.card : ℝ) ^ 2 := by
        have : T_in.card ≤ 4 * P.card ^ 2 := hTin_le.trans (Nat.mul_le_mul_left 4 hL_le_sq)
        exact_mod_cast this
      have h2 : 4 * (P.card : ℝ) ^ 2 ≤ (c / 2) * (P.card : ℝ) ^ 3 := by
        have hsq : (0 : ℝ) ≤ (P.card : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      exact h1.trans h2
    have hsplitR : (T_in.card : ℝ) + (T_out.card : ℝ) = ((G.cliqueFinset 3).card : ℝ) := by
      exact_mod_cast hT_split
    linarith
  let GoodTriples : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    (P ×ˢ (P ×ˢ P)).filter fun t =>
      (∃ f ∈ L, t.1 ∈ B f ∧ t.2.1 ∈ B f) ∧
      (∃ f ∈ L, t.2.1 ∈ B f ∧ t.2.2 ∈ B f) ∧
      (∃ f ∈ L, t.2.2 ∈ B f ∧ t.1 ∈ B f) ∧
      ¬ ∃ f ∈ L, t.1 ∈ B f ∧ t.2.1 ∈ B f ∧ t.2.2 ∈ B f
  have hTout_sub : T_out.card ≤ GoodTriples.card := by
    let toTriple (s : Finset ↥P) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      if h : ∃ u v w : ↥P, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ s = {u, v, w} then
        let u := Classical.choose h
        let v := Classical.choose (Classical.choose_spec h)
        let w := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
        (u.1, (v.1, w.1))
      else ((0, 0), ((0, 0), (0, 0)))
    have hex_tri : ∀ s ∈ T_out, ∃ u v w : ↥P, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ s = {u, v, w} := by
      intro s hs
      have hsClq := (Finset.mem_filter.mp hs).1
      exact Finset.card_eq_three.mp (SimpleGraph.mem_cliqueFinset_iff.mp hsClq).2
    refine Finset.card_le_card_of_injOn toTriple ?_ ?_
    · intro s hs
      have hsOut : s ∈ T_out := Finset.mem_coe.mp hs
      have hex := hex_tri s hsOut
      dsimp only [toTriple]
      rw [dif_pos hex]
      set u := Classical.choose hex
      set v := Classical.choose (Classical.choose_spec hex)
      set w := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      obtain ⟨huv, huw, hvw, hseq⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      have hseq' : s = {u, v, w} := hseq
      have huv' : u ≠ v := huv
      have huw' : u ≠ w := huw
      have hvw' : v ≠ w := hvw
      have hmem := Finset.mem_filter.mp hsOut
      have hclq := (SimpleGraph.mem_cliqueFinset_iff.mp hmem.1).1
      have hu_mem : u ∈ s := by rw [hseq']; simp
      have hv_mem : v ∈ s := by rw [hseq']; simp
      have hw_mem : w ∈ s := by rw [hseq']; simp
      have he1 : G.Adj u v := hclq hu_mem hv_mem huv'
      have he2 : G.Adj v w := hclq hv_mem hw_mem hvw'
      have he3 : G.Adj w u := hclq hw_mem hu_mem huw'.symm
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨u.2, Finset.mem_product.mpr ⟨v.2, w.2⟩⟩,
          he1.2, he2.2, he3.2, ?_⟩)
      rintro ⟨f, hfL, huf, hvf, hwf⟩
      apply hmem.2
      refine ⟨f, hfL, fun z hz => ?_⟩
      rw [hseq'] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact huf
      · exact hvf
      · exact hwf
    · intro s₁ hs₁ s₂ hs₂ hEq
      have hs₁Out : s₁ ∈ T_out := Finset.mem_coe.mp hs₁
      have hs₂Out : s₂ ∈ T_out := Finset.mem_coe.mp hs₂
      have hex₁ := hex_tri s₁ hs₁Out
      have hex₂ := hex_tri s₂ hs₂Out
      dsimp only [toTriple] at hEq
      rw [dif_pos hex₁, dif_pos hex₂] at hEq
      set u₁ := Classical.choose hex₁
      set v₁ := Classical.choose (Classical.choose_spec hex₁)
      set w₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex₁))
      set u₂ := Classical.choose hex₂
      set v₂ := Classical.choose (Classical.choose_spec hex₂)
      set w₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex₂))
      have hs₁_eq := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex₁))).2.2.2
      have hs₂_eq := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex₂))).2.2.2
      have hu : u₁ = u₂ := Subtype.ext (congrArg Prod.fst hEq)
      have hv : v₁ = v₂ := Subtype.ext (congrArg (fun t => t.2.1) hEq)
      have hw : w₁ = w₂ := Subtype.ext (congrArg (fun t => t.2.2) hEq)
      exact hs₁_eq.trans ((finset_triple_congr hu hv hw).trans hs₂_eq.symm)
  have hTout_real : (T_out.card : ℝ) ≤ (GoodTriples.card : ℝ) := by exact_mod_cast hTout_sub
  exact hTout_ge.trans hTout_real
