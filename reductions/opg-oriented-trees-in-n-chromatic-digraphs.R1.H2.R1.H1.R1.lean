import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
import Mathlib

/-!
A high chromatic number gives a vertex with enough distinct outgoing neighbors
for an outward star, and reversal gives the inward case. When the host has a
nonempty subgraph of sufficient minimum in- and outdegree, a leaf deletion
induction embeds every oriented tree of the prescribed order.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R1

open SimpleGraph Finset OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
noncomputable section


private def OutNeighbors {V : Type} (D : Digraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => v ≠ w ∧ D.Adj v w

private def InNeighbors {V : Type} (D : Digraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => w ≠ v ∧ D.Adj w v

private lemma sum_degrees_le {V : Type} (D : Digraph V) (S : Finset V) :
    ∑ v ∈ S, (S.filter ((SimpleGraph.fromRel D.Adj).Adj v)).card ≤
      2 * ∑ v ∈ S, (OutNeighbors D S v).card := by
  have hUnion (v : V) : S.filter ((SimpleGraph.fromRel D.Adj).Adj v) =
      OutNeighbors D S v ∪ InNeighbors D S v := by
    ext w
    simp only [OutNeighbors, InNeighbors, mem_filter, mem_union, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hw, hne, h | h⟩
      · exact Or.inl ⟨hw,hne,h⟩
      · exact Or.inr ⟨hw,hne.symm,h⟩
    · rintro (⟨hw,hne,h⟩ | ⟨hw,hne,h⟩)
      · exact ⟨hw,hne,Or.inl h⟩
      · exact ⟨hw,hne.symm,Or.inr h⟩
  have hsum : ∑ v ∈ S, (InNeighbors D S v).card = ∑ v ∈ S, (OutNeighbors D S v).card := by
    simp only [OutNeighbors, InNeighbors, card_filter]
    exact sum_comm
  calc
    _ ≤ ∑ v ∈ S, ((OutNeighbors D S v).card + (InNeighbors D S v).card) :=
      sum_le_sum fun v _ => hUnion v ▸ card_union_le _ _
    _ = _ := by rw [sum_add_distrib, hsum, two_mul]

private lemma color_of_small_degree {V : Type} (G : SimpleGraph V) {q : ℕ} (hq : 0 < q)
    (S : Finset V) (hsmall : ∀ U ⊆ S, U.Nonempty → ∃ x ∈ U, (U.filter (G.Adj x)).card < q) :
    ∃ f : V → Fin q, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≠ f b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => ⟨0,hq⟩, by simp⟩
    obtain ⟨v,hv,hsmallv⟩ := hsmall S Subset.rfl hS
    let R := S.erase v
    have hRS : R ⊆ S := erase_subset _ _
    obtain ⟨f,hf⟩ := ih R (erase_ssubset hv) (fun U hU => hsmall U (hU.trans hRS))
    let used := (R.filter (G.Adj v)).image f
    have hused : used.card < (univ : Finset (Fin q)).card := by
      simpa only [card_univ,Fintype.card_fin] using
        (card_image_le.trans (card_le_card (filter_subset_filter (G.Adj v) hRS))).trans_lt hsmallv
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hused
    have hfresh {a : V} (ha : a ∈ R) (hva : G.Adj v a) : f a ≠ c := fun h =>
      hc (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hva⟩,h⟩)
    refine ⟨fun a => if a = v then c else f a, ?_⟩
    intro a ha b hb hab
    by_cases hav : a = v
    · subst a
      exact by simpa [hab.ne.symm] using (hfresh (mem_erase.mpr ⟨hab.ne.symm,hb⟩) hab).symm
    · by_cases hbv : b = v
      · subst b
        simpa [hav] using hfresh (mem_erase.mpr ⟨hav,ha⟩) hab.symm
      · simpa [hav,hbv] using hf a (mem_erase.mpr ⟨hav,ha⟩) b (mem_erase.mpr ⟨hbv,hb⟩) hab

private lemma large_out {V : Type} [Fintype V] (D : Digraph V) {k : ℕ} (hk : 2 ≤ k)
    (hχ : ((2*k-2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber) :
    ∃ v, k-1 ≤ (OutNeighbors D univ v).card := by
  by_contra! hn
  let G := SimpleGraph.fromRel D.Adj
  let q := 2 * (k-2) + 1
  have hsmall (S : Finset V) (hS : S.Nonempty) :
      ∃ x ∈ S, (S.filter (G.Adj x)).card < q := by
    by_contra! hs
    have hlo : S.card * q ≤ ∑ v ∈ S, (S.filter (G.Adj v)).card := by
      simpa [Nat.mul_comm] using (sum_le_sum fun v hv => hs v hv)
    have hdeg (v : V) : (OutNeighbors D S v).card ≤ k-2 := by
      have hle := card_le_card (filter_subset_filter (fun w => v ≠ w ∧ D.Adj v w) (subset_univ S))
      change (OutNeighbors D S v).card ≤ (OutNeighbors D univ v).card at hle
      have := hn v
      omega
    have hhi : ∑ v ∈ S, (OutNeighbors D S v).card ≤ S.card * (k-2) := by
      simpa [Nat.mul_comm] using (sum_le_sum fun v (_ : v ∈ S) => hdeg v)
    have hle := hlo.trans ((sum_degrees_le D S).trans (Nat.mul_le_mul_left 2 hhi))
    have hp := card_pos.mpr hS
    exact (not_lt_of_ge hle) (by simp only [q, Nat.mul_add, Nat.mul_one]; rw [Nat.mul_left_comm 2]; omega)
  have hq : 0 < q := by
    dsimp [q]
    omega
  obtain ⟨f,hf⟩ := color_of_small_degree G hq univ (by
    intro S _ hS
    obtain ⟨v,hv,h⟩ := hsmall S hS
    refine ⟨v,hv,?_⟩
    convert h using 1
    congr 1
    ext w
    simp)
  have hcolor : G.Colorable q := ⟨Coloring.mk f (fun {a b} hab => hf a (mem_univ _) b (mem_univ _) hab)⟩
  have hbound : ((2*k-2 : ℕ) : ℕ∞) ≤ (q : ℕ∞) := hχ.trans hcolor.chromaticNumber_le
  have hnat : 2*k-2 ≤ q := by exact_mod_cast hbound
  dsimp [q] at hnat
  omega

private def OutStar {W : Type} (T : Digraph W) : Prop :=
  ∃ r : W, ∀ a b, T.Adj a b → a = r

private def InStar {W : Type} (T : Digraph W) : Prop :=
  ∃ r : W, ∀ a b, T.Adj a b → b = r

private def Reverse {W : Type} (T : Digraph W) : Digraph W := ⟨fun a b => T.Adj b a⟩

private lemma fromRel_reverse {W : Type} (T : Digraph W) :
    SimpleGraph.fromRel (Reverse T).Adj = SimpleGraph.fromRel T.Adj := by
  ext a b
  simp [Reverse, SimpleGraph.fromRel_adj, or_comm]

private lemma embed_out_star {V : Type} [Fintype V] {k : ℕ} (hk : 2 ≤ k) (D : Digraph V)
    (hχ : ((2*k-2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (hor : ∀ a b, T.Adj a b → ¬ T.Adj b a)
    (hstar : OutStar T) : ContainsSubdigraph D T := by
  obtain ⟨v,hv⟩ := large_out D hk hχ
  obtain ⟨r,hr⟩ := hstar
  have hfin : Fintype.card {a : Fin k // a ≠ r} = k-1 := by
    simp
  obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset (α := {a : Fin k // a ≠ r})
    (hfin.symm ▸ hv)
  let f (a : Fin k) := if h : a = r then v else g ⟨a,h⟩
  have hgood {a : Fin k} (ha : a ≠ r) : v ≠ g ⟨a,ha⟩ ∧ D.Adj v (g ⟨a,ha⟩) :=
    (mem_filter.mp (hg ⟨⟨a,ha⟩,rfl⟩)).2
  have hinj : Function.Injective f := by
    intro a b h
    by_cases ha : a = r <;> by_cases hb : b = r
    · exact ha.trans hb.symm
    · exact ((hgood hb).1 (by simpa [f,ha,hb] using h)).elim
    · exact ((hgood ha).1 (by simpa [f,ha,hb] using h.symm)).elim
    · have he : g ⟨a,ha⟩ = g ⟨b,hb⟩ := (dif_neg ha).symm.trans (h.trans (dif_neg hb))
      exact congrArg Subtype.val (g.injective he)
  refine ⟨f,hinj,?_⟩
  intro a b hab
  have ha := hr a b hab
  subst a
  have hb : b ≠ r := fun e => hor r r (e ▸ hab) (e ▸ hab)
  simpa [f,hb] using (hgood hb).2

private def Core {V : Type} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ U : Finset V, U.Nonempty ∧ ∀ v ∈ U,
    k-1 ≤ (OutNeighbors D U v).card ∧ k-1 ≤ (InNeighbors D U v).card

private lemma embed_tree_in_core {V : Type} (D : Digraph V) {k : ℕ} (U : Finset V)
    (hU : U.Nonempty) (hdeg : ∀ v ∈ U,
      k-1 ≤ (OutNeighbors D U v).card ∧ k-1 ≤ (InNeighbors D U v).card)
    (n : ℕ) (W : Type) [Fintype W] (T : Digraph W) (ht : IsOrientedTree T)
    (hcard : Fintype.card W = n) (hn : n ≤ k) :
    ∃ f : W → V, Function.Injective f ∧ (∀ x, f x ∈ U) ∧
      ∀ x y, T.Adj x y → D.Adj (f x) (f y) := by
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hnt : Nontrivial W
    · let := hnt
      let G := SimpleGraph.fromRel T.Adj
      obtain ⟨a,ha⟩ := ht.2.exists_vert_degree_one_of_nontrivial
      have ha' : G.degree a = 1 := ha
      obtain ⟨b,hab,hub⟩ := degree_eq_one_iff_existsUnique_adj.mp ha'
      let R := {x : W // x ≠ a}
      let T' : Digraph R := ⟨fun x y => T.Adj x.val y.val⟩
      have heq : SimpleGraph.fromRel T'.Adj = G.induce {x | x ≠ a} := by
        ext x y
        simp [G,T',SimpleGraph.fromRel_adj]
        exact fun _ => not_congr Subtype.ext_iff
      have hconn : (G.induce {x | x ≠ a}).Connected := by
        change (G.induce ({a} : Set W)ᶜ).Connected
        exact ht.2.connected.induce_compl_singleton_of_degree_eq_one ha'
      have hT' : IsOrientedTree T' := ⟨fun x y => ht.1 x.val y.val,
        heq.symm ▸ ⟨hconn,ht.2.isAcyclic.induce _⟩⟩
      have hR : Fintype.card R = n-1 := by
        simp [R,hcard]
      have hn2 : 2 ≤ n := by rw [← hcard]; exact Fintype.one_lt_card
      obtain ⟨f,hfi,hfU,hf⟩ := ih (n-1) (by omega) R T' hT' hR (by omega)
      let neighbor : R := ⟨b,hab.ne.symm⟩
      let z := f neighbor
      let used := (univ : Finset R).image f
      have hused : used.card ≤ n-1 := card_image_le.trans (by simp [hR])
      have hz : z ∈ used := mem_image.mpr ⟨neighbor,mem_univ _,rfl⟩
      let pool := if T.Adj a b then InNeighbors D U z else OutNeighbors D U z
      have hp : k-1 ≤ pool.card := by
        dsimp only [pool]
        split
        · exact (hdeg z (hfU neighbor)).2
        · exact (hdeg z (hfU neighbor)).1
      have hlt : (used.erase z).card < pool.card := by rw [card_erase_of_mem hz]; omega
      obtain ⟨v,hv,hvfree⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hvU : v ∈ U := by
        dsimp only [pool] at hv
        split at hv <;> exact (mem_filter.mp hv).1
      have hvz : v ≠ z := by
        dsimp only [pool] at hv
        split at hv
        · exact (mem_filter.mp hv).2.1
        · exact (mem_filter.mp hv).2.1.symm
      have hnot : ∀ x : R, f x ≠ v := by
        intro x hx
        exact hvfree (mem_erase.mpr ⟨hvz,mem_image.mpr ⟨x,mem_univ _,hx⟩⟩)
      let F (x : W) := if hx : x = a then v else f ⟨x,hx⟩
      have hfold {x : W} (hx : x ≠ a) : F x = f ⟨x,hx⟩ := dif_neg hx
      have hfa : F a = v := dif_pos rfl
      have arc_ne {x y : W} (h : T.Adj x y) : x ≠ y := by
        rintro rfl
        exact ht.1 _ _ h h
      refine ⟨F,?_,?_,?_⟩
      · intro x y hxy
        by_cases hx : x = a <;> by_cases hy : y = a
        · exact hx.trans hy.symm
        · exact (hnot ⟨y,hy⟩ (by simpa [F,hx,hy] using hxy.symm)).elim
        · exact (hnot ⟨x,hx⟩ (by simpa [F,hx,hy] using hxy)).elim
        · exact congrArg Subtype.val (hfi (by simpa only [hfold hx,hfold hy] using hxy))
      · intro x
        by_cases hx : x = a
        · simpa [F,hx] using hvU
        · simpa only [hfold hx] using hfU ⟨x,hx⟩
      · intro x y hxy
        by_cases hx : x = a
        · subst x
          have hy : y = b := hub y ((SimpleGraph.fromRel_adj T.Adj a y).mpr ⟨arc_ne hxy,Or.inl hxy⟩)
          subst y
          rw [hfa,hfold hab.ne.symm]
          exact (mem_filter.mp (by simpa only [pool,if_pos hxy] using hv : v ∈ InNeighbors D U z)).2.2
        · by_cases hy : y = a
          · subst y
            have hxb : x = b := hub x ((SimpleGraph.fromRel_adj T.Adj a x).mpr ⟨(arc_ne hxy).symm,Or.inr hxy⟩)
            subst x
            rw [hfa,hfold hab.ne.symm]
            have hno := ht.1 b a hxy
            exact (mem_filter.mp (by simpa only [pool,if_neg hno] using hv : v ∈ OutNeighbors D U z)).2.2
          · rw [hfold hx,hfold hy]
            exact hf ⟨x,hx⟩ ⟨y,hy⟩ hxy
    · have hs : Subsingleton W := not_nontrivial_iff_subsingleton.mp hnt
      obtain ⟨u,hu⟩ := hU
      refine ⟨fun _ => u,fun _ _ _ => hs.elim _ _,fun _ => hu,?_⟩
      intro a b hab
      have he : a = b := hs.elim _ _
      subst b
      exact (ht.1 a a hab hab).elim

private def Rooted {k : ℕ} (T : Digraph (Fin k)) : Prop :=
  (∃ r, ∀ v, Relation.ReflTransGen T.Adj r v) ∨ (∃ r, ∀ v, Relation.ReflTransGen T.Adj v r)

-- These are the double-star coordinates in the merged prerequisite.
private abbrev Shape (r s : ℕ) := Fin 2 ⊕ (Fin r ⊕ Fin s)

private def ShapeAdj {r s : ℕ} : Shape r s → Shape r s → Prop
  | .inl i, .inl j => i = 0 ∧ j = 1
  | .inl i, .inr (.inl _) => i = 0
  | .inl i, .inr (.inr _) => i = 1
  | _, _ => False

private def DoubleStar {k : ℕ} (T : Digraph (Fin k)) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ∃ e : Fin k ≃ Shape r s,
    (∀ a b, T.Adj a b ↔ ShapeAdj (e a) (e b)) ∨
      (∀ a b, T.Adj a b ↔ ShapeAdj (e b) (e a))

private def Residual (Q : ℕ → Prop) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber → ¬ Core D k →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
      Rooted T → ¬ DoubleStar T → ¬ OutStar T → ¬ InStar T →
      Q (SimpleGraph.fromRel T.Adj).maxDegree → ContainsSubdigraph D T

/-- The residual for arborescences with underlying maximum degree at most three. -/
def H1 : Prop := Residual (· ≤ 3)

/-- The residual for arborescences with underlying maximum degree at least four. -/
def H2 : Prop := Residual (4 ≤ ·)

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.H1 := by
  intro h1 h2 k hk V _ D hχ T hT hp hr hd
  by_cases ho : OutStar T
  · exact embed_out_star hk D hχ T hT.1 ho
  by_cases hi : InStar T
  · have horev : ∀ a b, (Reverse T).Adj a b → ¬ (Reverse T).Adj b a := fun a b => hT.1 b a
    obtain ⟨r,hr⟩ := hi
    obtain ⟨F,hF,hmap⟩ := embed_out_star hk (Reverse D) (by rwa [fromRel_reverse])
      (Reverse T) horev ⟨r,fun a b h => hr b a h⟩
    exact ⟨F,hF,fun a b hab => hmap b a hab⟩
  by_cases hc : Core D k
  · obtain ⟨U,hU,hdeg⟩ := hc
    obtain ⟨F,hF,_,hmap⟩ := embed_tree_in_core D U hU hdeg k (Fin k) T hT (by simp) le_rfl
    exact ⟨F,hF,hmap⟩
  by_cases hm : (SimpleGraph.fromRel T.Adj).maxDegree ≤ 3
  · exact h1 k hk V D hχ hc T hT hp hr hd ho hi hm
  · exact h2 k hk V D hχ hc T hT hp hr hd ho hi (by omega)

end

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R1
