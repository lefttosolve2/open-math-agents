import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto

/-!
# Two paired eight-spoke highs

The degree, spoke and local packing hypotheses exclude the paired marks.
The needed graph, counting and terminal lemmas are assembled from the research
sources at Drefetr/open-math-agents commit 23765aa395ff3e2bbe5109fa2c988250b734c1fb.
Here the packing assumptions are needed only for independent, locally maximal
sets. Independence is carried through both enlargement chains.
-/

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

/-- All common-neighbor witnesses are taken in the ambient graph `G`. -/
def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

/-- The number of ambient bare edges incident to a vertex. -/
noncomputable def bareDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (univ.filter (Bare G v)).card

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The number of bare contacts from `v` into `I`. -/
noncomputable def bareContacts (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (I.filter (Bare G v)).card

/-- Bare contact counts add across the high and low parts of the selected set. -/
theorem bareContacts_partition {I H : Finset (Fin n)} (v : Fin n) :
    bareContacts G (I \ H) v + bareContacts G (I ∩ H) v = bareContacts G I v := by
  classical
  let L := I \ H
  let S := I ∩ H
  have hDisj : Disjoint L S := Finset.disjoint_left.mpr (by
    intro x hxL hxS
    exact (mem_sdiff.mp hxL).2 (mem_inter.mp hxS).2)
  have hUnion : L ∪ S = I := by
    ext x
    simp only [L, S, mem_union, mem_sdiff, mem_inter]
    tauto
  have hFilterDisj : Disjoint (L.filter (Bare G v)) (S.filter (Bare G v)) :=
    hDisj.mono (filter_subset _ _) (filter_subset _ _)
  change (L.filter (Bare G v)).card + (S.filter (Bare G v)).card = (I.filter (Bare G v)).card
  rw [← card_union_of_disjoint hFilterDisj, ← filter_union, hUnion]

private theorem reverseBare {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

/-- A sum of bare contact counts across two sets can be counted from either set. -/
theorem sum_bareContacts_comm (S T : Finset (Fin n)) :
    (∑ x ∈ S, bareContacts G T x) = ∑ y ∈ T, bareContacts G S y := by
  classical
  calc
    _ = ∑ x ∈ S, (T.bipartiteAbove (Bare G) x).card := by
      simp [bareContacts, bipartiteAbove]
    _ = ∑ y ∈ T, (S.bipartiteBelow (Bare G) y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Bare G)
    _ = _ := by
      apply sum_congr rfl
      intro y _
      change (S.bipartiteBelow (Bare G) y).card = (S.filter (Bare G y)).card
      congr 1
      ext x
      simp only [mem_bipartiteBelow, mem_filter]
      exact and_congr_right (fun _ => ⟨reverseBare, reverseBare⟩)

private theorem bareDegree_high_split {I H : Finset (Fin n)} (hI : G.IsIndepSet I) :
    (∑ x ∈ I ∩ H, bareDegree G x) =
      (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) +
        ∑ y ∈ H \ I, bareContacts G (I ∩ H) y := by
  classical
  let S := I ∩ H
  let Y := H \ I
  have hAt (x : Fin n) (hx : x ∈ S) :
      bareDegree G x = bareContacts G (univ \ H) x + (Y.bipartiteAbove (Bare G) x).card := by
    have hxI : x ∈ I := (mem_inter.mp hx).1
    let B := univ.filter (Bare G x)
    have hHigh : (B.filter fun y => y ∈ H) = Y.bipartiteAbove (Bare G) x := by
      ext y
      simp only [B, Y, mem_filter, mem_univ, true_and, mem_bipartiteAbove, mem_sdiff]
      exact ⟨fun ⟨hxy, hy⟩ => ⟨⟨hy, fun hyI => hI hxI hyI hxy.1.ne hxy.1⟩, hxy⟩,
        fun ⟨hy, hxy⟩ => ⟨hxy, hy.1⟩⟩
    have hLow : (B.filter fun y => y ∉ H) = (univ \ H).filter (Bare G x) := by
      ext y
      simp [B, and_comm]
    have hPart := card_filter_add_card_filter_not (s := B) (fun y => y ∈ H)
    rw [hHigh, hLow] at hPart
    simpa [B, bareDegree, bareContacts, Nat.add_comm] using hPart.symm
  have hCut : (∑ x ∈ S, (Y.bipartiteAbove (Bare G) x).card) = ∑ y ∈ Y, bareContacts G S y := by
    calc
      _ = ∑ y ∈ Y, (S.bipartiteBelow (Bare G) y).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Bare G)
      _ = _ := by
        apply sum_congr rfl
        intro y _
        congr 1
        ext x
        simp only [mem_bipartiteBelow, mem_filter]
        exact and_congr_right (fun _ => ⟨reverseBare, reverseBare⟩)
  change (∑ x ∈ S, bareDegree G x) = (∑ x ∈ S, bareContacts G (univ \ H) x) +
    ∑ y ∈ Y, bareContacts G S y
  rw [sum_congr rfl hAt, sum_add_distrib, hCut]

/-- In an independent set all bare incidences cross to outsiders. -/
theorem bareDegree_sum_eq_outside_contacts {I : Finset (Fin n)} (hI : G.IsIndepSet I) :
    (∑ x ∈ I, bareDegree G x) = ∑ y ∈ univ \ I, bareContacts G I y := by
  classical
  simpa [bareContacts] using bareDegree_high_split (H := (univ : Finset (Fin n))) hI

/-- The bare-degree sum is the capped contact sum plus the excess above two. -/
theorem bareDegree_sum_eq_effective_add_excess {I : Finset (Fin n)} (hI : G.IsIndepSet I) :
    (∑ x ∈ I, bareDegree G x) =
      (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
        ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
  classical
  rw [bareDegree_sum_eq_outside_contacts hI, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  omega

/-- Effective bare-degree cap with separate charges for marked and unmarked omissions. -/
theorem bare_packing_marked_cap {I H : Finset (Fin n)} (M : Finset (Fin n))
    (hI : G.IsIndepSet I) (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5) :
    (∑ x ∈ I, bareDegree G x) +
        (∑ y ∈ H \ I, if y ∈ M then bareContacts G (I \ H) y
          else 2 - bareContacts G (I ∩ H) y) ≤
      5 * (I \ H).card + (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) + 2 * (H \ I).card +
        ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
  classical
  let S := I ∩ H
  let L := I \ H
  let Y := H \ I
  let charge (y : Fin n) := if y ∈ M then bareContacts G L y else 2 - bareContacts G S y
  have hDisj : Disjoint L S := Finset.disjoint_left.mpr (by
    intro x hxL hxS
    exact (mem_sdiff.mp hxL).2 (mem_inter.mp hxS).2)
  have hUnion : L ∪ S = I := by
    ext x
    simp only [L, S, mem_union, mem_sdiff, mem_inter]
    tauto
  have hPoint (y : Fin n) : bareContacts G S y + charge y ≤ 2 + (bareContacts G I y - 2) := by
    have hSplit : bareContacts G L y + bareContacts G S y = bareContacts G I y :=
      bareContacts_partition y
    unfold charge
    by_cases hy : y ∈ M
    · rw [if_pos hy]
      omega
    · rw [if_neg hy]
      omega
  have hCharges := sum_le_sum (s := Y) (fun y _ => hPoint y)
  rw [sum_add_distrib, sum_add_distrib] at hCharges
  have hTwo : (∑ y ∈ Y, (2 : ℕ)) = 2 * Y.card := by simp [Nat.mul_comm]
  rw [hTwo] at hCharges
  have hOut : Y ⊆ univ \ I := by
    intro y hy
    exact mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩
  have hExcess : (∑ y ∈ Y, (bareContacts G I y - 2)) ≤ ∑ y ∈ univ \ I, (bareContacts G I y - 2) :=
    sum_le_sum_of_subset_of_nonneg hOut (fun _ _ _ => Nat.zero_le _)
  have hLowSum : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by
    calc
      _ ≤ ∑ x ∈ L, (5 : ℕ) := sum_le_sum hLow
      _ = _ := by simp [Nat.mul_comm]
  have hDegree : (∑ x ∈ I, bareDegree G x) =
      (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareContacts G (univ \ H) x) +
        ∑ y ∈ Y, bareContacts G S y := by
    calc
      _ = ∑ x ∈ L ∪ S, bareDegree G x := by rw [hUnion]
      _ = _ := by rw [sum_union hDisj, bareDegree_high_split hI]; simp [S, Y, Nat.add_assoc]
  change (∑ x ∈ I, bareDegree G x) + (∑ y ∈ Y, charge y) ≤
    5 * L.card + (∑ x ∈ S, bareContacts G (univ \ H) x) + 2 * Y.card +
      ∑ y ∈ univ \ I, (bareContacts G I y - 2)
  rw [hDegree]
  omega

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def OrdinaryPrivateAt (G : SimpleGraph V) (I : Finset V) (a x : V) : Prop :=
  x ∉ I ∧ G.Adj x a ∧ ∀ y ∈ I, y ≠ a → ¬ G.Adj x y

def OrdinaryLocal (G : SimpleGraph V) (I : Finset V) : Prop :=
  (∀ x ∉ I, ∃ a ∈ I, G.Adj x a) ∧
    ∀ a ∈ I, ∀ x y, OrdinaryPrivateAt G I a x → OrdinaryPrivateAt G I a y →
      x ≠ y → G.Adj x y

private theorem indep_insert_of_misses {I : Finset V} {x : V}
    (hI : G.IsIndepSet I) (hMiss : ∀ a ∈ I, ¬ G.Adj x a) :
    G.IsIndepSet (↑(insert x I) : Set V) := by
  intro u hu v hv hne hAdj
  change u ∈ insert x I at hu
  change v ∈ insert x I at hv
  rcases mem_insert.mp hu with rfl | huI
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hne rfl
    · exact hMiss v hvI hAdj
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hMiss u huI hAdj.symm
    · exact hI huI hvI hne hAdj

/-- An ordinary enlargement remembers the edges from a removed anchor to its replacements. -/
structure OrdinaryEnlargementStep (G : SimpleGraph V) (I J : Finset V) : Prop where
  size : J.card = I.card + 1
  lost : (I \ J).card ≤ 1
  replacement_adj : ∀ a ∈ I \ J, ∀ x ∈ J \ I, G.Adj x a

/-- A failure of locality gives an independent append or a private-pair swap. -/
theorem exists_ordinary_enlargement_step {I : Finset V} (hI : G.IsIndepSet I)
    (hNonlocal : ¬ OrdinaryLocal G I) :
    ∃ J : Finset V, G.IsIndepSet J ∧ OrdinaryEnlargementStep G I J := by
  classical
  by_cases hDom : ∀ x ∉ I, ∃ a ∈ I, G.Adj x a
  · have hPair : ∃ a ∈ I, ∃ x y, OrdinaryPrivateAt G I a x ∧
          OrdinaryPrivateAt G I a y ∧ x ≠ y ∧ ¬ G.Adj x y := by
      by_contra! hNoPair
      exact hNonlocal ⟨hDom, hNoPair⟩
    obtain ⟨a, ha, x, y, hx, hy, hxy, hNotAdj⟩ := hPair
    let J := insert x (insert y (I.erase a))
    have hErase : G.IsIndepSet (↑(I.erase a) : Set V) :=
      fun _ hu _ hv => hI (mem_of_mem_erase hu) (mem_of_mem_erase hv)
    have hY : G.IsIndepSet (↑(insert y (I.erase a)) : Set V) :=
      indep_insert_of_misses hErase (fun v hv => hy.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hJ : G.IsIndepSet J := indep_insert_of_misses hY (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hNotAdj
      · exact hx.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hMissX : x ∉ insert y (I.erase a) := by
      simp [hxy, hx.1]
    have hMissY : y ∉ I.erase a := fun hyI => hy.1 (mem_of_mem_erase hyI)
    have hLost : I \ J ⊆ {a} := by
      intro v hv
      rw [mem_singleton]
      by_contra hvne
      obtain ⟨hvI, hvJ⟩ := mem_sdiff.mp hv
      exact hvJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvne, hvI⟩)))
    refine ⟨J, hJ, ⟨?_, by simpa using card_le_card hLost, ?_⟩⟩
    · dsimp [J]
      rw [card_insert_of_notMem hMissX, card_insert_of_notMem hMissY, card_erase_of_mem ha]
      have hPos := card_pos.mpr ⟨a, ha⟩
      omega
    · intro v hv w hw
      have hvEq := mem_singleton.mp (hLost hv)
      subst v
      obtain ⟨hwJ, hwI⟩ := mem_sdiff.mp hw
      rcases mem_insert.mp hwJ with rfl | hwJ
      · exact hx.2.1
      rcases mem_insert.mp hwJ with rfl | hwJ
      · exact hy.2.1
      · exact (hwI (mem_of_mem_erase hwJ)).elim
  · push Not at hDom
    obtain ⟨x, hxI, hxMiss⟩ := hDom
    have hLost : I \ insert x I = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x I)
    refine ⟨insert x I, indep_insert_of_misses hI hxMiss,
      ⟨card_insert_of_notMem hxI, by simp [hLost], ?_⟩⟩
    simp [hLost]

/-- A chain records only the cardinality and removal bounds of each ordinary enlargement. -/
inductive EnlargementChain : Finset V → Finset V → ℕ → Prop
  | refl (I : Finset V) : EnlargementChain I I 0
  | step {I J K : Finset V} {m : ℕ} (size : J.card = I.card + 1)
      (lost : (I \ J).card ≤ 1) (rest : EnlargementChain J K m) :
      EnlargementChain I K (m + 1)

/-- An ordinary chain retains the replacement edges at each step. -/
inductive OrdinaryEnlargementChain (G : SimpleGraph V) : Finset V → Finset V → ℕ → Prop
  | refl (I : Finset V) : OrdinaryEnlargementChain G I I 0
  | step {I J K : Finset V} {m : ℕ} (enlarge : OrdinaryEnlargementStep G I J)
      (rest : OrdinaryEnlargementChain G J K m) : OrdinaryEnlargementChain G I K (m + 1)

theorem OrdinaryEnlargementChain.toEnlargementChain {I J : Finset V} {m : ℕ}
    (h : OrdinaryEnlargementChain G I J m) : EnlargementChain I J m := by
  induction h with
  | refl I => exact .refl I
  | step enlarge _ ih => exact .step enlarge.size enlarge.lost ih

private theorem difference_card_triangle (I J K : Finset V) :
    (I \ K).card ≤ (I \ J).card + (J \ K).card := by
  have hSub : I \ K ⊆ (I \ J) ∪ (J \ K) := by
    intro x hx
    obtain ⟨hxI, hxK⟩ := mem_sdiff.mp hx
    by_cases hxJ : x ∈ J
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxJ, hxK⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxI, hxJ⟩)
  exact (card_le_card hSub).trans (card_union_le _ _)

/-- After `m` enlargements at most `m` old anchors are lost and at most `2*m` new ones are used. -/
theorem enlargement_chain_bounds {I J : Finset V} {m : ℕ} (h : EnlargementChain I J m) :
    J.card = I.card + m ∧ (I \ J).card ≤ m ∧ (J \ I).card ≤ 2 * m := by
  induction h with
  | refl => simp
  | @step I J K m hSize hLost hRest ih =>
    have hGain : (J \ I).card ≤ 2 := by
      have hIJ := card_sdiff_add_card I J
      have hJI := card_sdiff_add_card J I
      rw [union_comm J I] at hJI
      omega
    have hLoss := difference_card_triangle I J K
    have hAdded := difference_card_triangle K J I
    obtain ⟨hCard, hMissing, hNew⟩ := ih
    exact ⟨by omega, by omega, by omega⟩

private theorem added_highs_card_add_old (I J H : Finset V) :
    ((J \ I) ∩ H).card + (I ∩ H).card =
      (J ∩ H).card + ((I ∩ H) \ J).card := by
  let shared := I ∩ J ∩ H
  have hSubI : shared ⊆ I ∩ H := by
    intro v hv
    simp only [shared, mem_inter] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  have hSubJ : shared ⊆ J ∩ H := by
    intro v hv
    simp only [shared, mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have hOld : (I ∩ H) \ shared = (I ∩ H) \ J := by
    ext v
    simp only [shared, mem_sdiff, mem_inter]
    tauto
  have hNew : (J ∩ H) \ shared = (J \ I) ∩ H := by
    ext v
    simp only [shared, mem_sdiff, mem_inter]
    tauto
  have hOldCount := card_sdiff_add_card_eq_card hSubI
  have hNewCount := card_sdiff_add_card_eq_card hSubJ
  rw [hOld] at hOldCount
  rw [hNew] at hNewCount
  omega

/-- A lost high anchor reduces the possible net increase in the number of highs. -/
theorem enlargement_chain_high_count {I J H : Finset V} {m : ℕ}
    (h : EnlargementChain I J m) :
    (J ∩ H).card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m := by
  have hCount := added_highs_card_add_old I J H
  have hNew := (card_le_card (inter_subset_left : (J \ I) ∩ H ⊆ J \ I)).trans
    (enlargement_chain_bounds h).2.2
  omega

/-- Equality in the high-growth bound identifies all endpoint additions as
highs and accounts for every removal, including lost old highs. -/
theorem enlargement_chain_of_saturated_high_gain {I J H : Finset V} {m : ℕ}
    (h : EnlargementChain I J m)
    (hGain : (J ∩ H).card + ((I ∩ H) \ J).card = (I ∩ H).card + 2 * m) :
    (J \ I).card = 2 * m ∧ (I \ J).card = m ∧ J \ I ⊆ H := by
  have hHigh := added_highs_card_add_old I J H
  have hNewHighCount : ((J \ I) ∩ H).card = 2 * m := by omega
  obtain ⟨hSize, _, hNewBound⟩ := enlargement_chain_bounds h
  have hAll : (J \ I) ∩ H = J \ I :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have hNewCount : (J \ I).card = 2 * m := by rw [← hAll, hNewHighCount]
  have hIJ := card_sdiff_add_card I J
  have hJI := card_sdiff_add_card J I
  rw [union_comm J I] at hJI
  refine ⟨hNewCount, by omega, ?_⟩
  rw [← hAll]
  exact inter_subset_right

/-- At the first step of a chain attaining the high-growth bound, the swap
adds two distinct final highs and removes one permanently lost old anchor.
The remaining chain also attains its high-growth bound. -/
theorem enlargement_step_of_saturated_high_gain {I J K H : Finset V} {m : ℕ}
    (hSize : J.card = I.card + 1) (hLost : (I \ J).card ≤ 1)
    (hRest : EnlargementChain J K m)
    (hGain : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * (m + 1)) :
    (I \ J).card = 1 ∧ (J \ I).card = 2 ∧
      J \ I ⊆ (K \ I) ∩ H ∧ I \ J ⊆ I \ K ∧
      (K ∩ H).card + ((J ∩ H) \ K).card = (J ∩ H).card + 2 * m := by
  let first := (J \ I) ∩ H
  let later := (K \ J) ∩ H
  let final := (K \ I) ∩ H
  have hFinal := added_highs_card_add_old I K H
  have hC : final.card = 2 * (m + 1) := by
    dsimp [final]
    omega
  have hCover : final ⊆ first ∪ later := by
    intro v hv
    obtain ⟨hvK, hvH⟩ := mem_inter.mp hv
    obtain ⟨hvK, hvI⟩ := mem_sdiff.mp hvK
    by_cases hvJ : v ∈ J
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvJ, hvI⟩, hvH⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvK, hvJ⟩, hvH⟩)
  have hFirst : EnlargementChain I J 1 := .step hSize hLost (.refl J)
  have hA : first.card ≤ 2 := (card_le_card (inter_subset_left : first ⊆ J \ I)).trans
    (enlargement_chain_bounds hFirst).2.2
  have hB : later.card ≤ 2 * m := (card_le_card (inter_subset_left : later ⊆ K \ J)).trans
    (enlargement_chain_bounds hRest).2.2
  have hCombined := (card_le_card hCover).trans (card_union_le first later)
  have hACard : first.card = 2 := by omega
  have hBCard : later.card = 2 * m := by omega
  have hEqual : final = first ∪ later := eq_of_subset_of_card_le hCover (by
    have hUnion := card_union_le first later
    omega)
  have hFirstCount := added_highs_card_add_old I J H
  have hFirstGain : (J ∩ H).card + ((I ∩ H) \ J).card = (I ∩ H).card + 2 * 1 := by
    change ((J \ I) ∩ H).card = 2 at hACard
    omega
  have hTailCount := added_highs_card_add_old J K H
  have hTailGain : (K ∩ H).card + ((J ∩ H) \ K).card = (J ∩ H).card + 2 * m := by
    change ((K \ J) ∩ H).card = 2 * m at hBCard
    omega
  obtain ⟨hFirstNew, hFirstLost, hFirstHigh⟩ :=
    enlargement_chain_of_saturated_high_gain hFirst hFirstGain
  obtain ⟨_, _, hTailHigh⟩ :=
    enlargement_chain_of_saturated_high_gain hRest hTailGain
  refine ⟨hFirstLost, by simpa using hFirstNew, ?_, ?_, hTailGain⟩
  · intro v hv
    have hvA : v ∈ first := mem_inter.mpr ⟨hv, hFirstHigh hv⟩
    change v ∈ final
    rw [hEqual]
    exact mem_union_left later hvA
  · intro v hv
    obtain ⟨hvI, hvJ⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨hvI, fun hvK => ?_⟩
    have hvAdded : v ∈ K \ J := mem_sdiff.mpr ⟨hvK, hvJ⟩
    have hvB : v ∈ later := mem_inter.mpr ⟨hvAdded, hTailHigh hvAdded⟩
    have hvC : v ∈ final := hEqual ▸ mem_union_right first hvB
    exact (mem_sdiff.mp (mem_inter.mp hvC).1).2 hvI

/-- A net gain of two highs per enlargement retains every old high and uses the
entire removal allowance on old lows. All new vertices are high. -/
theorem enlargement_chain_of_full_high_gain {I J H : Finset V} {m : ℕ}
    (h : EnlargementChain I J m)
    (hGain : (J ∩ H).card = (I ∩ H).card + 2 * m) :
    I ∩ H ⊆ J ∧ (I \ J).card = m ∧ J \ I ⊆ H := by
  have hHigh := enlargement_chain_high_count (H := H) h
  have hNoLost : ((I ∩ H) \ J).card = 0 := by omega
  have hKeep := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hNoLost)
  obtain ⟨_, hLost, hAddedHigh⟩ :=
    enlargement_chain_of_saturated_high_gain (H := H) h (by omega)
  exact ⟨hKeep, hLost, hAddedHigh⟩

theorem exists_ordinary_local_after_adjacency_enlargements [Fintype V] {I : Finset V}
    (hI : G.IsIndepSet I) :
    ∃ J : Finset V, ∃ m : ℕ, G.IsIndepSet J ∧ OrdinaryLocal G J ∧ OrdinaryEnlargementChain G I J m := by
  classical
  suffices aux : ∀ k (S : Finset V), Fintype.card V - S.card = k → G.IsIndepSet S →
      ∃ J : Finset V, ∃ m : ℕ, G.IsIndepSet J ∧ OrdinaryLocal G J ∧ OrdinaryEnlargementChain G S J m by
    exact aux _ I rfl hI
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hSize hS
    by_cases hLocal : OrdinaryLocal G S
    · exact ⟨S, 0, hS, hLocal, .refl S⟩
    · obtain ⟨T, hT, hStep⟩ := exists_ordinary_enlargement_step hS hLocal
      have hTSize := hStep.size
      have hTBound := card_le_univ T
      have hLt : Fintype.card V - T.card < k := by omega
      obtain ⟨J, m, hJ, hJLocal, hChain⟩ := ih _ hLt T rfl hT
      exact ⟨J, m + 1, hJ, hJLocal, .step hStep hChain⟩

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem bare_reverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

/-- In a saturated chain, each move introducing two shared choices incurs
excess at its permanently removed anchor. The removed anchors partition
between the first move and the rest of the chain. -/
private theorem shared_le_moves_add_discarded_excess
    {I K H R shared : Finset (Fin n)} {m : ℕ} {mark : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m)
    (hNew : shared ⊆ K \ I) (hRecv : shared ⊆ R)
    (hMark : mark ∈ R) (hNotShared : mark ∉ shared)
    (hOld : ∀ l ∈ I \ K, Bare G mark l)
    (hGood : ∀ x ∈ shared, ∀ l ∈ I \ K, G.Adj x l → Bare G x l) :
    shared.card ≤ m + ∑ l ∈ I \ K, (bareContacts G R l - 2) := by
  classical
  induction hChain generalizing shared with
  | refl I =>
    have hEmpty : shared = ∅ := subset_empty.mp (by simpa using hNew)
    simp [hEmpty]
  | @step I J K m hStep hRest ih =>
    obtain ⟨hLost, hAdded, hFinal, hPermanent, hTailGain⟩ :=
      enlargement_step_of_saturated_high_gain hStep.size hStep.lost
        hRest.toEnlargementChain hGain
    have hTailLost : J \ K ⊆ I \ K := by
      intro l hl
      obtain ⟨hlJ, hlK⟩ := mem_sdiff.mp hl
      apply mem_sdiff.mpr
      refine ⟨?_, hlK⟩
      by_contra hlI
      exact hlK (mem_sdiff.mp (mem_inter.mp (hFinal (mem_sdiff.mpr ⟨hlJ, hlI⟩))).1).1
    let first := shared ∩ J
    let later := shared \ J
    have hFirstAdds : first ⊆ J \ I := by
      intro x hx
      obtain ⟨hxShared, hxJ⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxJ, (mem_sdiff.mp (hNew hxShared)).2⟩
    have hLaterNew : later ⊆ K \ J := by
      intro x hx
      obtain ⟨hxShared, hxJ⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hNew hxShared)).1, hxJ⟩
    have hCount : later.card + first.card = shared.card := by
      rw [show later = shared \ first by simp [later, first]]
      exact card_sdiff_add_card_eq_card inter_subset_left
    have hLater := ih hTailGain hLaterNew (fun _ hx => hRecv (mem_sdiff.mp hx).1)
      (fun hm => hNotShared (mem_sdiff.mp hm).1) (fun l hl => hOld l (hTailLost hl))
      (fun x hx l hl => hGood x (mem_sdiff.mp hx).1 l (hTailLost hl))
    obtain ⟨l, hSingleton⟩ := card_eq_one.mp hLost
    have hl : l ∈ I \ J := by simp [hSingleton]
    have hFirstCard := card_le_card hFirstAdds
    rw [hAdded] at hFirstCard
    have hFirst : first.card ≤ 1 + (bareContacts G R l - 2) := by
      by_cases hOne : first.card ≤ 1
      · omega
      · have hContact : insert mark first ⊆ R.filter (Bare G l) := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_filter.mpr ⟨hMark, bare_reverse (hOld l (hPermanent hl))⟩
          · have hxShared := (mem_inter.mp hx).1
            have hAdj := hStep.replacement_adj l hl x (hFirstAdds hx)
            exact mem_filter.mpr ⟨hRecv hxShared,
              bare_reverse (hGood x hxShared l (hPermanent hl) hAdj)⟩
        have hContactCount : (insert mark first).card ≤ bareContacts G R l :=
          card_le_card hContact
        have hMarkOut : mark ∉ first := fun hm => hNotShared (mem_inter.mp hm).1
        rw [card_insert_of_notMem hMarkOut] at hContactCount
        omega
    have hPartition : (I \ J) ∪ (J \ K) = I \ K := by
      apply Subset.antisymm
      · exact union_subset hPermanent hTailLost
      · intro x hx
        by_cases hxJ : x ∈ J
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hxJ, (mem_sdiff.mp hx).2⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hxJ⟩)
    have hDisjoint : Disjoint (I \ J) (J \ K) :=
      disjoint_left.mpr fun _ hIJ hJK => (mem_sdiff.mp hIJ).2 (mem_sdiff.mp hJK).1
    rw [← hPartition, sum_union hDisjoint, hSingleton, sum_singleton]
    omega

/-- If a receiving independent set chooses a source center, its shared
low-good choices cost one per source swap and any remaining choices are paid for
by bare excess at the receiver's low outsiders. A low-good vertex has only bare
edges to low vertices. -/
theorem ordinary_terminal_shared_low_good_le
    {I K H R shared : Finset (Fin n)} {m : ℕ} {mark : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card = (I ∩ H).card + 2 * m)
    (hOld : ∀ l ∈ I, Bare G mark l)
    (hReceiver : G.IsIndepSet R) (hMark : mark ∈ R) (hMarkOut : mark ∉ K)
    (hSource : shared ⊆ K) (hShared : shared ⊆ R)
    (hGood : ∀ x ∈ shared, ∀ l ∉ H, G.Adj x l → Bare G x l) :
    shared.card ≤ m + ∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2) := by
  classical
  have hOldOut (l : Fin n) (hl : l ∈ I) : l ∉ R := by
    intro hlR
    have hBare := hOld l hl
    exact hReceiver hMark hlR hBare.1.ne hBare.1
  have hNew : shared ⊆ K \ I :=
    fun x hx => mem_sdiff.mpr ⟨hSource hx, fun hxI => hOldOut x hxI (hShared hx)⟩
  have hKeep := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).1
  have hLow (l : Fin n) (hl : l ∈ I \ K) : l ∉ H :=
    fun hlH => (mem_sdiff.mp hl).2 (hKeep (mem_inter.mpr ⟨(mem_sdiff.mp hl).1, hlH⟩))
  have hNoLostHigh : ((I ∩ H) \ K).card = 0 :=
    card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr hKeep)
  have hOverlap := shared_le_moves_add_discarded_excess (H := H) hChain (by omega) hNew hShared hMark
    (fun hm => hMarkOut (hSource hm)) (fun l hl => hOld l (mem_sdiff.mp hl).1)
    (fun x hx l hl => hGood x hx l (hLow l hl))
  have hDiscarded : I \ K ⊆ (univ \ H) \ R := by
    intro l hl
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ l, hLow l hl⟩,
      hOldOut l (mem_sdiff.mp hl).1⟩
  have hExcess := sum_le_sum_of_subset_of_nonneg (f := fun l => bareContacts G R l - 2)
    hDiscarded (fun _ _ _ => Nat.zero_le _)
  omega

/-- The raw degree sum pays the effective floor, the centered excess, high
excess at the other omitted highs, and the low excess that is available for
shared-choice witnesses. -/
theorem terminal_floor_add_excess_le_bare_degree_sum
    {H R : Finset (Fin n)} {mark : Fin n} {floor : ℕ}
    (hR : G.IsIndepSet R) (hMarkHigh : mark ∈ H) (hMarkOut : mark ∉ R)
    (hFloor : floor ≤ ∑ x ∈ univ \ R, min (bareContacts G R x) 2) :
    floor + (bareContacts G R mark - 2) +
      (∑ x ∈ (H \ R).erase mark, (bareContacts G (R ∩ H) x - 2)) +
      (∑ x ∈ (univ \ H) \ R, (bareContacts G R x - 2)) ≤
        ∑ x ∈ R, bareDegree G x := by
  classical
  let highs := (H \ R).erase mark
  let lows := (univ \ H) \ R
  let excess := fun x => bareContacts G R x - 2
  have hDisjoint : Disjoint highs lows := by
    apply Finset.disjoint_left.mpr
    intro x hxHigh hxLow
    exact (mem_sdiff.mp (mem_sdiff.mp hxLow).1).2 (mem_sdiff.mp (mem_of_mem_erase hxHigh)).1
  have hMarkOutBoth : mark ∉ highs ∪ lows := by
    simp [highs, lows, hMarkHigh]
  have hOutside : insert mark (highs ∪ lows) = univ \ R := by
    ext x
    simp only [highs, lows, mem_insert, mem_union, mem_erase, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, _, hx⟩ | ⟨_, hx⟩) <;> assumption
    · intro hx
      by_cases he : x = mark
      · exact Or.inl he
      · by_cases hh : x ∈ H
        · exact Or.inr (Or.inl ⟨he, hh, hx⟩)
        · exact Or.inr (Or.inr ⟨hh, hx⟩)
  have hSplit : (∑ x ∈ univ \ R, excess x) =
      excess mark + (∑ x ∈ highs, excess x) + ∑ x ∈ lows, excess x := by
    rw [← hOutside, sum_insert hMarkOutBoth, sum_union hDisjoint, Nat.add_assoc]
  have hHighExcess :
      (∑ x ∈ highs, (bareContacts G (R ∩ H) x - 2)) ≤ ∑ x ∈ highs, excess x := by
    apply sum_le_sum
    intro x _
    have hContacts : bareContacts G (R ∩ H) x ≤ bareContacts G R x :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    exact Nat.sub_le_sub_right hContacts _
  have hRaw := bareDegree_sum_eq_effective_add_excess hR
  change _ = _ + ∑ x ∈ univ \ R, excess x at hRaw
  rw [hSplit] at hRaw
  change floor + excess mark + (∑ x ∈ highs, (bareContacts G (R ∩ H) x - 2)) +
    (∑ x ∈ lows, excess x) ≤ _
  omega

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Selected high deficits, low contacts at the center, and shortages at
the other omitted highs share the marked packing budget. -/
theorem bare_selected_spoke_deficit_center_and_shortage_bound {S H : Finset (Fin n)}
    {center : Fin n} {floor : Nat} (hInd : G.IsIndepSet S) (hH : H.card = 14)
    (hCenter : center ∈ H) (hOut : center ∉ S)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : floor ≤ ∑ y ∈ univ \ S, min (bareContacts G S y) 2) :
    floor + bareContacts G (S \ H) center +
      (∑ v ∈ S ∩ H, (8 - bareContacts G (univ \ H) v)) +
      (∑ y ∈ (H \ S).erase center, (2 - bareContacts G (S ∩ H) y)) ≤
      5 * S.card + 28 + (S ∩ H).card := by
  classical
  let cost := fun y : Fin n => if y ∈ ({center} : Finset (Fin n)) then bareContacts G (S \ H) y
    else 2 - bareContacts G (S ∩ H) y
  have hMarked := bare_packing_marked_cap (G := G) ({center} : Finset (Fin n)) hInd
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  change (∑ x ∈ S, bareDegree G x) + (∑ y ∈ H \ S, cost y) ≤ _ at hMarked
  have hY : center ∈ H \ S := mem_sdiff.mpr ⟨hCenter, hOut⟩
  have hCenterCost : cost center = bareContacts G (S \ H) center := by simp [cost]
  have hOtherCost : (∑ y ∈ (H \ S).erase center, cost y) =
      ∑ y ∈ (H \ S).erase center, (2 - bareContacts G (S ∩ H) y) := by
    apply sum_congr rfl
    intro y hy
    simp [cost, (mem_erase.mp hy).1]
  have hCosts := sum_erase_add (H \ S) cost hY
  rw [hOtherCost, hCenterCost] at hCosts
  have hBalance := bareDegree_sum_eq_effective_add_excess hInd
  have hSpokeSum : (∑ v ∈ S ∩ H, bareContacts G (univ \ H) v) +
      (∑ v ∈ S ∩ H, (8 - bareContacts G (univ \ H) v)) = 8 * (S ∩ H).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S ∩ H, (8 : ℕ) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hSCards := card_sdiff_add_card_inter S H
  have hHCards := card_sdiff_add_card_inter H S
  rw [inter_comm H S, hH] at hHCards
  omega

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The projected inequalities for a local terminal at any bare center.
`S` is its chosen high set and `p` counts its retained old highs. The
grade sum and spoke deficits are those of the actual chosen highs. -/
theorem terminal_high_row_budgets {I K H : Finset (Fin n)} {x : Fin n} {m F : ℕ}
    (hx : x ∈ H) (hH : H.card = 14) (hReach : m < I.card)
    (hOld : ∀ z ∈ I, Bare G x z) (hInd : G.IsIndepSet K)
    (hChain : OrdinaryEnlargementChain G I K m)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hFloor : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := K ∩ H
    let p := ((I ∩ H) ∩ K).card
    K.card = I.card + m ∧ x ∉ K ∧ (I ∩ H).card ≤ p + m ∧ S.card ≤ p + 2 * m ∧
      F + (I.card - m - 2) + (∑ z ∈ (H \ S).erase x, (bareContacts G S z - 2)) ≤
        5 * (K \ H).card + (∑ z ∈ S, bareDegree G z) ∧
      F + (I.card - m - p) + (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
        (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤ 5 * K.card + 28 + S.card := by
  classical
  dsimp only
  let S := K ∩ H
  let p := ((I ∩ H) ∩ K).card
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  have hOldSplit := card_sdiff_add_card_inter I K
  have hLostHigh := card_sdiff_add_card_inter (I ∩ H) K
  have hOldHighLost : ((I ∩ H) \ K).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left K inter_subset_left)).trans hLost
  have hWidth := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  have hContact : (I ∩ K).card ≤ bareContacts G K x := by
    apply card_le_card
    intro z hz
    obtain ⟨hzI, hzK⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hzK, hOld z hzI⟩
  have hxOut : x ∉ K := by
    intro hxK
    have hPositive : 0 < (K.filter (Bare G x)).card := by
      change 0 < bareContacts G K x
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hPositive
    obtain ⟨hzK, hxz⟩ := mem_filter.mp hz
    exact hInd hxK hzK hxz.1.ne hxz.1
  have hOmitted : H \ S = H \ K := by
    ext z
    simp only [S, mem_sdiff, mem_inter]
    tauto
  refine ⟨hSize, hxOut, by omega, by omega, ?_, ?_⟩
  · change F + (I.card - m - 2) + (∑ z ∈ (H \ S).erase x, (bareContacts G S z - 2)) ≤
      5 * (K \ H).card + (∑ z ∈ S, bareDegree G z)
    have hRaw := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hFloor
    have hGradeSplit := sum_sdiff (f := bareDegree G) (show S ⊆ K from inter_subset_left)
    change (∑ z ∈ K \ (K ∩ H), bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hGradeSplit
    rw [sdiff_inter_self_left] at hGradeSplit
    have hLowCap : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
        (∑ z ∈ K \ H, bareDegree G z) ≤ ∑ _ ∈ K \ H, 5)
    rw [hOmitted]
    change F + (bareContacts G K x - 2) +
      (∑ z ∈ (H \ K).erase x, (bareContacts G S z - 2)) + _ ≤ _ at hRaw
    omega
  · change F + (I.card - m - p) + (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤ 5 * K.card + 28 + S.card
    have hKeptSplit := card_inter_add_card_sdiff (I ∩ K) H
    rw [inter_right_comm I K H] at hKeptSplit
    change p + ((I ∩ K) \ H).card = (I ∩ K).card at hKeptSplit
    have hContactLow : ((I ∩ K) \ H).card ≤ bareContacts G (K \ H) x := by
      apply card_le_card
      intro z hz
      obtain ⟨hzIK, hzH⟩ := mem_sdiff.mp hz
      obtain ⟨hzI, hzK⟩ := mem_inter.mp hzIK
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzK, hzH⟩, hOld z hzI⟩
    have hMarked := bare_selected_spoke_deficit_center_and_shortage_bound hInd hH hx hxOut hLow hSpokes hFloor
    rw [hOmitted]
    change F + bareContacts G (K \ H) x + (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ K).erase x, (2 - bareContacts G S z)) ≤ 5 * K.card + 28 + S.card at hMarked
    omega

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

set_option maxHeartbeats 1000000 in
private theorem at_most_two_mark_ten_seven_arithmetic
    {m p w k q grade d s : ℕ}
    (hm : m ≤ 2) (hp : p ≤ 3) (hpOld : 3 ≤ p + m)
    (hWidth : w ≤ p + 2 * m)
    (hFloor : (m = 0 → 71 ≤ 5 * (10 - w) + grade) ∧
      (m = 1 → 81 ≤ 5 * (11 - w) + grade) ∧
      (m = 2 → 90 ≤ 5 * (12 - w) + grade))
    (hGrade : grade + k ≤ 10 * w)
    (hMarked : (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - p) + d + s ≤
      5 * (10 + m) + 28 + w)
    (hD : w - k ≤ d) (hS : q - k ≤ s) (hq : q ≤ 2) (hkq : k ≤ q) :
    m = 2 ∧ w = 7 ∧ p = 3 ∧ k = q ∧ 1 ≤ q ∧
      (q = 1 → d = 6 ∧ s = 0) ∧ (q = 2 → d + s ≤ 6) := by
  have hwUpper : w ≤ 3 + 2 * m := by omega
  have hmEq : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hmEq with h0 | h1 | h2
  · have hraw := hFloor.1 h0
    subst m
    omega
  · have hraw := hFloor.2.1 h1
    subst m
    omega
  · have hRaw := hFloor.2.2 h2
    subst m
    have hGradeLow : 30 + 5 * w ≤ grade := by omega
    have hKBound : 2 * k + p ≥ q + 4 := by
      have := hMarked
      simp at this
      omega
    have hqPos : 1 ≤ q := by omega
    have hkEq : k = q := by omega
    have hkPos : 1 ≤ k := by omega
    have hwSeven : w = 7 := by
      by_contra hnw
      have hwSix : w ≤ 6 := by omega
      have hGradeUpper : grade ≤ 10 * w - k := by omega
      omega
    have hpThree : p = 3 := by omega
    have hDPlusS : d + s ≤ 6 := by
      have := hMarked
      simp at this
      omega
    have hQ1 : q = 1 → d = 6 ∧ s = 0 := by
      intro hq1
      have hDLower : 6 ≤ d := by omega
      omega
    have hQ2 : q = 2 → d + s ≤ 6 := by
      intro _
      exact hDPlusS
    refine ⟨rfl, hwSeven, hpThree, hkEq, hqPos, hQ1, hQ2⟩

set_option maxHeartbeats 1000000 in
/-- A terminal reached from a bare `(10,7)` high with three old high
neighbors must make two enlargements and use all seven possible high slots.
If at most two marks are available, there is at least one and the terminal
selects all of them. For one mark the deficit and shortage sums are six
and zero. For two marks their sum is at most six. -/
theorem at_most_two_mark_ten_seven_terminal_ranks
    {I K H M : Finset (Fin n)} {x : Fin n} {m : ℕ}
    (hH : H.card = 14) (hM : M.card ≤ 2) (hMH : M ⊆ H)
    (hx : x ∈ H) (hxM : x ∉ M)
    (hI : I.card = 10) (hILow : (I \ H).card = 7)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m)
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hMarkGrade : ∀ z ∈ M, bareDegree G z ≤ 9)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 7)
    (hFloor : (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    let S := K ∩ H
    let d := ∑ z ∈ S, (8 - bareContacts G (univ \ H) z)
    let s := ∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)
    m = 2 ∧ S.card = 7 ∧ ((I ∩ H) ⊆ K) ∧ 1 ≤ M.card ∧
      (S ∩ M).card = M.card ∧ (M.card = 1 → d = 6 ∧ s = 0) ∧
      (M.card = 2 → d + s ≤ 6) := by
  classical
  let S := K ∩ H
  let P := S \ M
  let U := M \ S
  let p := ((I ∩ H) ∩ K).card
  let w := S.card
  let k := (S ∩ M).card
  let grade := ∑ z ∈ S, bareDegree G z
  let deficit z := 8 - bareContacts G (univ \ H) z
  let shortage z := 2 - bareContacts G S z
  let d := ∑ z ∈ S, deficit z
  let s := ∑ z ∈ (H \ S).erase x, shortage z
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hmBound : m ≤ 2 := by omega
  have hOldHigh : (I ∩ H).card = 3 := by
    have hh := card_inter_add_card_sdiff I H
    omega
  have hpBound : p ≤ 3 := (card_le_card inter_subset_left).trans hOldHigh.le
  have hpOld : 3 ≤ p + m := by
    have hLost := card_sdiff_add_card_inter (I ∩ H) K
    have hLostBound : ((I ∩ H) \ K).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left K inter_subset_left)).trans
        (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    change ((I ∩ H) \ K).card + p = (I ∩ H).card at hLost
    omega
  have hxOut : x ∉ K := by
    intro hxK
    have hLost := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    have hPart := card_sdiff_add_card_inter I K
    have hContact : 0 < (I ∩ K).card := by omega
    have hpositive : 0 < bareContacts G K x := by
      apply lt_of_lt_of_le hContact
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, hOld z (mem_inter.mp hz).1⟩
    obtain ⟨z, hz⟩ := card_pos.mp hpositive
    obtain ⟨hzK, hxz⟩ := mem_filter.mp hz
    exact hInd hxK hzK hxz.1.ne hxz.1
  have hFloorF :
      (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
        ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    have hmCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hmCases with h0 | h1 | h2
    · simpa [h0] using hFloor.1 (by omega)
    · simpa [h1] using hFloor.2.1 (by omega)
    · simpa [h2] using hFloor.2.2 (by omega)
  obtain ⟨_, _, _, hWidth, hRaw, hMarked⟩ :=
    terminal_high_row_budgets hx hH (by omega) hOld hInd hChain hLow hSpokes hFloorF
  change w ≤ p + 2 * m at hWidth
  have hPartsEarly := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hPartsEarly
  have hLowCount : (K \ H).card = 10 + m - w := by omega
  have hParts := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hParts
  have hRaw' :
      (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - 2) ≤
        5 * (10 + m - w) + grade := by
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (I.card - m - 2) + _ ≤
      5 * (K \ H).card + grade at hRaw
    have hRawRewritten := hRaw
    rw [hI, hLowCount] at hRawRewritten
    exact (Nat.le_add_right _ _).trans hRawRewritten
  have hMarked' :
      (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - p) + d + s ≤
        5 * (10 + m) + 28 + w := by
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (I.card - m - p) +
      (∑ z ∈ S, deficit z) + (∑ z ∈ (H \ S).erase x, shortage z) ≤
      5 * K.card + 28 + S.card at hMarked
    rw [hI, hSize] at hMarked
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - p) + d + s ≤
      5 * (10 + m) + 28 + w at hMarked
    exact hMarked
  have hChoose := card_inter_add_card_sdiff S M
  change k + P.card = w at hChoose
  have hMarks := card_sdiff_add_card_inter M S
  rw [inter_comm M S] at hMarks
  change U.card + k = M.card at hMarks
  have hMarkShort : U.card ≤ ∑ z ∈ U, shortage z := by
    calc
      U.card = ∑ _z ∈ U, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ U, shortage z := by
        apply sum_le_sum
        intro z hz
        have hzM : z ∈ M := (mem_sdiff.mp hz).1
        have hContact : bareContacts G S z ≤ 1 := by
          exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hMarkDegree z hzM)
        dsimp [shortage]
        omega
  have hDBase : w - k ≤ d := by
    have hP : P.card = w - k := by omega
    calc
      w - k = P.card := hP.symm
      _ = ∑ _z ∈ P, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ P, deficit z := by
        apply sum_le_sum
        intro z hz
        have hzNM : z ∈ H \ M := mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,
          (mem_sdiff.mp hz).2⟩
        have hc := hNonmark z hzNM
        dsimp [deficit]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show P ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hSBase : M.card - k ≤ s := by
    have hU := hMarkShort
    have hSubset : U ⊆ (H \ S).erase x := by
      intro z hz
      have hzM := (mem_sdiff.mp hz).1
      have hzH := hMH hzM
      have hzNotS := (mem_sdiff.mp hz).2
      exact mem_erase.mpr ⟨by
        intro hzx
        subst z
        exact hxM hzM, mem_sdiff.mpr ⟨hzH, hzNotS⟩⟩
    have hSumSub := sum_le_sum_of_subset_of_nonneg (f := shortage) hSubset (fun _ _ _ => Nat.zero_le _)
    omega
  have hGradeCap : grade + k ≤ 10 * w := by
    have hMarkCap : (∑ z ∈ S ∩ M, bareDegree G z) ≤ 9 * k := by
      simpa [Nat.mul_comm] using (sum_le_sum fun z hz => hMarkGrade z (mem_inter.mp hz).2 :
        (∑ z ∈ S ∩ M, bareDegree G z) ≤ ∑ _z ∈ S ∩ M, 9)
    have hNonmarkCap : (∑ z ∈ P, bareDegree G z) ≤ 10 * P.card := by
      simpa [Nat.mul_comm] using (sum_le_sum fun z hz =>
        hHigh z (mem_inter.mp (mem_sdiff.mp hz).1).2 :
          (∑ z ∈ P, bareDegree G z) ≤ ∑ _z ∈ P, 10)
    have hSplit := sum_sdiff (f := bareDegree G) (show S ∩ M ⊆ S from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    change (∑ z ∈ P, bareDegree G z) + (∑ z ∈ S ∩ M, bareDegree G z) = grade at hSplit
    omega
  have hkq : k ≤ M.card := by omega
  have hArithmetic := at_most_two_mark_ten_seven_arithmetic hmBound hpBound hpOld hWidth
    (by
      constructor
      · intro h0
        simpa [h0] using hRaw'
      constructor
      · intro h1
        simpa [h1] using hRaw'
      · intro h2
        simpa [h2] using hRaw') hGradeCap hMarked' hDBase hSBase hM hkq
  rcases hArithmetic with ⟨hm, hw, hp, hkEq, hqPos, hQ1, hQ2⟩
  have hFull : (K ∩ H).card = (I ∩ H).card + 2 * m := by
    change w = (I ∩ H).card + 2 * m
    rw [hw, hOldHigh, hm]
  have hRetained := enlargement_chain_of_full_high_gain hChain.toEnlargementChain hFull
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hm
  · exact hw
  · intro z hz
    exact hRetained.1 hz
  · exact hqPos
  · exact hkEq
  · intro hq1
    exact hQ1 hq1
  · intro hq2
    exact hQ2 hq2

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

set_option maxHeartbeats 1000000 in
private theorem paired_d_terminal_arithmetic
    {m p w k grade d s : ℕ}
    (hm : m ≤ 2) (hp : p ≤ 4) (hpOld : 4 ≤ p + m)
    (hWidth : w ≤ p + 2 * m)
    (hFloor : (m = 0 → 71 ≤ 5 * (10 - w) + grade) ∧
      (m = 1 → 81 ≤ 5 * (11 - w) + grade) ∧
      (m = 2 → 90 ≤ 5 * (12 - w) + grade))
    (hGrade : grade ≤ 10 * w)
    (hMarked : (if m = 0 then 63 else if m = 1 then 74 else 84) +
      (10 - m - p) + d + s ≤ 5 * (10 + m) + 28 + w)
    (hk : k ≤ 1) (hD : 2 * (w - k) ≤ d) (hS : 2 - k ≤ s) : False := by
  have hmCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hmCases with h0 | h1 | h2
  · have hRaw := hFloor.1 h0
    subst m
    have hW : w ≤ 4 := by omega
    omega
  · have hRaw := hFloor.2.1 h1
    subst m
    have hW : w = 6 := by omega
    have hBudget := hMarked
    simp at hBudget
    omega
  · have hRaw := hFloor.2.2 h2
    subst m
    have hW : 6 ≤ w := by omega
    have hBudget := hMarked
    simp at hBudget
    omega

set_option maxHeartbeats 1000000 in
/-- If two adjacent eight-spoke marks have at most one selected, no
terminal can be reached from a bare (10,6) high when every other high has at
most six outside spokes. -/
theorem paired_d_terminal_impossible
    {I K H M : Finset (Fin n)} {x : Fin n} {m : ℕ}
    (hH : H.card = 14) (hM : M.card = 2) (hMH : M ⊆ H)
    (hx : x ∈ H) (hxM : x ∉ M)
    (hI : I.card = 10) (hILow : (I \ H).card = 6)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m)
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 6)
    (hSelected : ((K ∩ H) ∩ M).card ≤ 1)
    (hFloor : (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    False := by
  classical
  let S := K ∩ H
  let P := S \ M
  let U := M \ S
  let p := ((I ∩ H) ∩ K).card
  let w := S.card
  let k := (S ∩ M).card
  let grade := ∑ z ∈ S, bareDegree G z
  let deficit z := 8 - bareContacts G (univ \ H) z
  let shortage z := 2 - bareContacts G S z
  let d := ∑ z ∈ S, deficit z
  let s := ∑ z ∈ (H \ S).erase x, shortage z
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hmBound : m ≤ 2 := by omega
  have hOldHigh : (I ∩ H).card = 4 := by
    have hh := card_inter_add_card_sdiff I H
    omega
  have hpBound : p ≤ 4 := (card_le_card inter_subset_left).trans hOldHigh.le
  have hpOld : 4 ≤ p + m := by
    have hLost := card_sdiff_add_card_inter (I ∩ H) K
    have hLostBound : ((I ∩ H) \ K).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left K inter_subset_left)).trans
        (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    change ((I ∩ H) \ K).card + p = (I ∩ H).card at hLost
    omega
  have hFloorF :
      (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
        ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    have hmCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hmCases with h0 | h1 | h2
    · simpa [h0] using hFloor.1 (by omega)
    · simpa [h1] using hFloor.2.1 (by omega)
    · simpa [h2] using hFloor.2.2 (by omega)
  obtain ⟨_, _, _, hWidth, hRaw, hMarked⟩ :=
    terminal_high_row_budgets hx hH (by omega) hOld hInd hChain hLow hSpokes hFloorF
  change w ≤ p + 2 * m at hWidth
  have hParts := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hParts
  have hLowCount : (K \ H).card = 10 + m - w := by omega
  have hRaw' :
      (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - 2) ≤
        5 * (10 + m - w) + grade := by
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (I.card - m - 2) + _ ≤
      5 * (K \ H).card + grade at hRaw
    have hRawRewritten := hRaw
    rw [hI, hLowCount] at hRawRewritten
    exact (Nat.le_add_right _ _).trans hRawRewritten
  have hMarked' :
      (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - p) + d + s ≤
        5 * (10 + m) + 28 + w := by
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (I.card - m - p) +
      (∑ z ∈ S, deficit z) + (∑ z ∈ (H \ S).erase x, shortage z) ≤
      5 * K.card + 28 + S.card at hMarked
    rw [hI, hSize] at hMarked
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - p) + d + s ≤
      5 * (10 + m) + 28 + w at hMarked
    exact hMarked
  have hGrade : grade ≤ 10 * w := by
    dsimp [grade]
    simpa [Nat.mul_comm] using
      (sum_le_sum fun z hz => hHigh z (mem_inter.mp hz).2 :
        (∑ z ∈ S, bareDegree G z) ≤ ∑ _z ∈ S, 10)
  have hMarks := card_sdiff_add_card_inter M S
  rw [inter_comm M S] at hMarks
  change U.card + k = M.card at hMarks
  have hk : k ≤ 1 := by
    change (K ∩ H ∩ M).card ≤ 1 at hSelected
    exact hSelected
  have hChoose := card_inter_add_card_sdiff S M
  change k + P.card = w at hChoose
  have hDeficit : 2 * (w - k) ≤ d := by
    have hP : P.card = w - k := by omega
    calc
      2 * (w - k) = ∑ _z ∈ P, (2 : ℕ) := by simp [hP]; omega
      _ ≤ ∑ z ∈ P, deficit z := by
        apply sum_le_sum
        intro z hz
        have hzNM : z ∈ H \ M :=
          mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2, (mem_sdiff.mp hz).2⟩
        have hc := hNonmark z hzNM
        dsimp [deficit]
        omega
      _ ≤ d := sum_le_sum_of_subset_of_nonneg (show P ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hShortage : 2 - k ≤ s := by
    have hUM : U.card = 2 - k := by omega
    have hSubset : U ⊆ (H \ S).erase x := by
      intro z hz
      have hzM := (mem_sdiff.mp hz).1
      exact mem_erase.mpr ⟨by
        intro hzx
        subst z
        exact hxM hzM, mem_sdiff.mpr ⟨hMH hzM, (mem_sdiff.mp hz).2⟩⟩
    have hMarkShort : U.card ≤ ∑ z ∈ U, shortage z := by
      calc
        U.card = ∑ _z ∈ U, (1 : ℕ) := by simp
        _ ≤ ∑ z ∈ U, shortage z := by
          apply sum_le_sum
          intro z hz
          have hzM := (mem_sdiff.mp hz).1
          have hc : bareContacts G S z ≤ 1 :=
            (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hMarkDegree z hzM)
          dsimp [shortage]
          omega
    have hSumSub := sum_le_sum_of_subset_of_nonneg (f := shortage) hSubset
      (fun _ _ _ => Nat.zero_le _)
    have hSumSubS : (∑ z ∈ U, shortage z) ≤ s := by simpa [s] using hSumSub
    omega
  have hFloorCases :
      (m = 0 → 71 ≤ 5 * (10 - w) + grade) ∧
      (m = 1 → 81 ≤ 5 * (11 - w) + grade) ∧
      (m = 2 → 90 ≤ 5 * (12 - w) + grade) := by
    constructor
    · intro h0
      simpa [h0] using hRaw'
    constructor
    · intro h1
      simpa [h1] using hRaw'
    · intro h2
      simpa [h2] using hRaw'
  exact paired_d_terminal_arithmetic hmBound hpBound hpOld hWidth hFloorCases
    hGrade hMarked' hk hDeficit hShortage

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

/-- The effective degree floor at a terminal of order nine plus `m`. -/
def pairedLeafFloor (m : Nat) : Nat :=
  if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84

private theorem paired_leaf_rank_arithmetic
    {m p w g t d s e : Nat}
    (hm : m ≤ 3) (hp : p ≤ 1) (hWidth : w ≤ p + 2 * m)
    (hSize : w ≤ 9 + m) (hTen : t ≤ w - p)
    (hGrade : g ≤ 9 * w + t) (hDeficit : w - p + t ≤ d)
    (hRaw : pairedLeafFloor m + (9 - m - 2) + e ≤ 5 * (9 + m - w) + g)
    (hMarked : pairedLeafFloor m + (9 - m - p) + d + s ≤ 5 * (9 + m) + 28 + w) :
    p = 1 ∧ e = 0 ∧ s = 0 ∧
      ((m = 2 ∧ w = 5 ∧ g = 49 ∧ t = 4 ∧ d = 8) ∨
       (m = 3 ∧ w = 7 ∧ g = 63 ∧ t = 0 ∧ d = 6)) := by
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · simp [pairedLeafFloor] at hRaw
    omega
  · simp [pairedLeafFloor] at hRaw
    omega
  · simp [pairedLeafFloor] at hRaw hMarked
    have hw : w = 5 := by omega
    omega
  · simp [pairedLeafFloor] at hRaw hMarked
    have hw : 6 ≤ w := by omega
    have hpEq : p = 1 := by omega
    have hwEq : w = 7 := by omega
    omega

private theorem term_eq_of_sum_eq {α : Type*} {S : Finset α} {f g : α → Nat}
    (hLe : ∀ x ∈ S, f x ≤ g x) (hSum : (∑ x ∈ S, f x) = ∑ x ∈ S, g x)
    (x : α) (hx : x ∈ S) : f x = g x := by
  by_contra hNe
  have hLt := lt_of_le_of_ne (hLe x hx) hNe
  have hSumLt := sum_lt_sum hLe ⟨x, hx, hLt⟩
  omega

/-- Each terminal from a paired mark keeps its mate. It uses either four
six-spoke grade tens at order eleven or six seven-spoke grade nines at
order twelve. Every other omitted high receives exactly two high contacts,
and there is no low excess. -/
theorem paired_leaf_terminal_ranks
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H : Finset (Fin n)}
    {x y : Fin n} {m : Nat}
    (hH : H.card = 14) (hx : x ∈ H) (hy : y ∈ H)
    (hI : I.card = 9) (hPeer : I ∩ H = {y})
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m)
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hPeerGrade : bareDegree G y = 9)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ {x, y}, bareContacts G (univ \ H) z ≤ 7)
    (hNoTenSeven : ∀ z ∈ H \ {x, y}, bareDegree G z = 10 →
      bareContacts G (univ \ H) z ≤ 6)
    (hFloor : pairedLeafFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := K ∩ H
    let P := S \ {y}
    y ∈ K ∧ (∀ z ∈ (H \ S).erase x, bareContacts G S z = 2) ∧
      (∑ z ∈ (univ \ H) \ K, (bareContacts G K z - 2)) = 0 ∧
      ((m = 2 ∧ P.card = 4 ∧
          ∀ z ∈ P, bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
       (m = 3 ∧ P.card = 6 ∧
          ∀ z ∈ P, bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7)) := by
  classical
  let S := K ∩ H
  let P := S \ {y}
  let Q := P.filter fun z => bareDegree G z = 10
  let U := (H \ S).erase x
  let deficit z := 8 - bareContacts G (univ \ H) z
  let shortage z := 2 - bareContacts G S z
  let excess z := bareContacts G S z - 2
  let w := S.card
  let p := ((I ∩ H) ∩ K).card
  let g := ∑ z ∈ S, bareDegree G z
  let d := ∑ z ∈ S, deficit z
  let s := ∑ z ∈ U, shortage z
  let e := ∑ z ∈ U, excess z
  have hChainSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hChainSize
  have hm : m ≤ 3 := by omega
  obtain ⟨hSize, hxOut, _, hWidth, hRaw, hMarked⟩ :=
    terminal_high_row_budgets hx hH (by omega) hOld hInd hChain hLow hSpokes hFloor
  have hParts := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hParts
  have hLowCount : (K \ H).card = 9 + m - w := by omega
  have hwSize : w ≤ 9 + m := by omega
  have hYEq : S ∩ {y} = (I ∩ H) ∩ K := by
    rw [hPeer]
    ext z
    simp only [S, mem_inter, mem_singleton]
    constructor
    · exact fun h => ⟨h.2, h.1.1⟩
    · rintro ⟨rfl, hyK⟩
      exact ⟨⟨hyK, hy⟩, rfl⟩
  have hPParts := card_inter_add_card_sdiff S {y}
  rw [hYEq] at hPParts
  change p + P.card = w at hPParts
  have hp : p ≤ 1 := by
    change ((I ∩ H) ∩ K).card ≤ 1
    rw [hPeer]
    simpa using card_le_card (show {y} ∩ K ⊆ {y} from inter_subset_left)
  have hPSub : P ⊆ S := sdiff_subset
  have hQSub : Q ⊆ P := filter_subset _ _
  have hQCard : Q.card ≤ w - p := by have := card_le_card hQSub; omega
  have hNonmarkMem (z : Fin n) (hz : z ∈ P) : z ∈ H \ {x, y} := by
    have hzS := (mem_sdiff.mp hz).1
    have hzKH := mem_inter.mp hzS
    simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨hzKH.2, fun h => h.elim (fun heq => hxOut (heq ▸ hzKH.1))
      (fun heq => (mem_sdiff.mp hz).2 (mem_singleton.mpr heq))⟩
  have hCountIndicator :
      (∑ z ∈ P, if bareDegree G z = 10 then (1 : Nat) else 0) = Q.card := by
    rw [← sum_filter]
    simp [Q]
  have hGradeBound : g ≤ 9 * w + Q.card := by
    have hPeerSplit := sum_sdiff (f := bareDegree G)
      (show S ∩ {y} ⊆ S from inter_subset_left)
    rw [sdiff_inter_self_left] at hPeerSplit
    have hPeerBound : (∑ z ∈ S ∩ {y}, bareDegree G z) ≤ 9 * p := by
      calc
        _ ≤ ∑ _z ∈ S ∩ {y}, (9 : Nat) := by
          apply sum_le_sum
          intro z hz
          have heq := mem_singleton.mp (mem_inter.mp hz).2
          simp [heq, hPeerGrade]
        _ = _ := by rw [hYEq]; simp [p, Nat.mul_comm]
    have hPBound :
        (∑ z ∈ P, bareDegree G z) ≤ 9 * P.card + Q.card := by
      calc
        _ ≤ ∑ z ∈ P, (9 + if bareDegree G z = 10 then (1 : Nat) else 0) := by
          apply sum_le_sum
          intro z hz
          have h := hHigh z (mem_sdiff.mp (hNonmarkMem z hz)).1
          split <;> omega
        _ = _ := by rw [sum_add_distrib, hCountIndicator]; simp [Nat.mul_comm]
    change (∑ z ∈ P, bareDegree G z) + _ = g at hPeerSplit
    omega
  have hDefBound : w - p + Q.card ≤ d := by
    calc
      _ = ∑ z ∈ P, (1 + if bareDegree G z = 10 then (1 : Nat) else 0) := by
        rw [sum_add_distrib, hCountIndicator]
        simp
        omega
      _ ≤ ∑ z ∈ P, deficit z := by
        apply sum_le_sum
        intro z hz
        have h := hNonmark z (hNonmarkMem z hz)
        dsimp [deficit]
        split
        · have := hNoTenSeven z (hNonmarkMem z hz) ‹bareDegree G z = 10›
          omega
        · omega
      _ ≤ d := sum_le_sum_of_subset_of_nonneg hPSub (fun _ _ _ => Nat.zero_le _)
  change w ≤ p + 2 * m at hWidth
  change pairedLeafFloor m + (I.card - m - 2) + e ≤ 5 * (K \ H).card + g at hRaw
  rw [hI, hLowCount] at hRaw
  change pairedLeafFloor m + (I.card - m - p) + d + s ≤ 5 * K.card + 28 + w at hMarked
  rw [hI, hChainSize] at hMarked
  obtain ⟨hpEq, heZero, hsZero, hRanks⟩ :=
    paired_leaf_rank_arithmetic hm hp hWidth hwSize hQCard hGradeBound hDefBound hRaw hMarked
  have hyK : y ∈ K := by
    change ((I ∩ H) ∩ K).card = 1 at hpEq
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((I ∩ H) ∩ K).card by omega)
    have hzY : z = y := by
      have hzI := (mem_inter.mp hz).1
      rw [hPeer] at hzI
      exact mem_singleton.mp hzI
    simpa [hzY] using (mem_inter.mp hz).2
  refine ⟨hyK, ?_, ?_, ?_⟩
  · intro z hz
    have he := single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) hz
    have hs := single_le_sum (f := shortage) (fun _ _ => Nat.zero_le _) hz
    change excess z ≤ e at he
    change shortage z ≤ s at hs
    rw [heZero] at he
    rw [hsZero] at hs
    change bareContacts G S z - 2 ≤ 0 at he
    change 2 - bareContacts G S z ≤ 0 at hs
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp (le_antisymm he (Nat.zero_le _)))
      (Nat.sub_eq_zero_iff_le.mp (le_antisymm hs (Nat.zero_le _)))
  · have hOldLost := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    have hOldPart := card_sdiff_add_card_inter I K
    have hOldContacts : (I ∩ K).card ≤ bareContacts G K x := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, hOld z (mem_inter.mp hz).1⟩
    have hBudget := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hFloor
    have hSumSplit := sum_sdiff (f := bareDegree G) (show S ⊆ K from inter_subset_left)
    change (∑ z ∈ K \ (K ∩ H), bareDegree G z) + g = _ at hSumSplit
    rw [sdiff_inter_self_left] at hSumSplit
    have hLowGrade : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (9 + m - w) := by
      rw [← hLowCount]
      simpa [Nat.mul_comm] using
        (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
          (∑ z ∈ K \ H, bareDegree G z) ≤ ∑ _z ∈ K \ H, (5 : Nat))
    rcases hRanks with ⟨hmEq, hwEq, hgEq, _, _⟩ | ⟨hmEq, hwEq, hgEq, _, _⟩ <;>
      rw [hmEq, hwEq] at hLowGrade <;> rw [hmEq] at hBudget hOldLost <;>
      simp [pairedLeafFloor] at hBudget <;> omega
  · have hDefSum : (∑ z ∈ P, deficit z) ≤ d :=
      sum_le_sum_of_subset_of_nonneg hPSub (fun _ _ _ => Nat.zero_le _)
    rcases hRanks with ⟨hmEq, hwEq, hgEq, hQEq, hdEq⟩ | ⟨hmEq, hwEq, hgEq, hQEq, hdEq⟩
    · left
      have hPCard : P.card = 4 := by omega
      have hQP : Q = P := eq_of_subset_of_card_le hQSub (by omega)
      have hAllTen (z : Fin n) (hz : z ∈ P) : bareDegree G z = 10 := by
        have hzQ : z ∈ Q := by rwa [hQP]
        exact (mem_filter.mp hzQ).2
      have hDefTwo (z : Fin n) (hz : z ∈ P) : 2 ≤ deficit z := by
        have := hNoTenSeven z (hNonmarkMem z hz) (hAllTen z hz)
        dsimp [deficit]
        omega
      have hDefConst : (∑ _z ∈ P, (2 : Nat)) = 8 := by simp [hPCard]
      have hDefLower := sum_le_sum hDefTwo
      refine ⟨hmEq, hPCard, fun z hz => ⟨hAllTen z hz, ?_⟩⟩
      have hEq := term_eq_of_sum_eq hDefTwo (by omega) z hz
      dsimp [deficit] at hEq
      omega
    · right
      have hPCard : P.card = 6 := by omega
      have hQEmpty : Q = ∅ := card_eq_zero.mp hQEq
      have hGradeLe (z : Fin n) (hz : z ∈ S) : bareDegree G z ≤ 9 := by
        by_cases hzy : z = y
        · simp [hzy, hPeerGrade]
        · have h := hHigh z (mem_inter.mp hz).2
          by_contra hNot
          have hzQ : z ∈ Q := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz, by simpa using hzy⟩, by omega⟩
          simp [hQEmpty] at hzQ
      have hGradeConst : (∑ _z ∈ S, (9 : Nat)) = 63 := by simp [show S.card = 7 from hwEq]
      have hDefOne (z : Fin n) (hz : z ∈ P) : 1 ≤ deficit z := by
        have := hNonmark z (hNonmarkMem z hz)
        dsimp [deficit]
        omega
      have hDefConst : (∑ _z ∈ P, (1 : Nat)) = 6 := by simp [hPCard]
      have hDefLower := sum_le_sum hDefOne
      refine ⟨hmEq, hPCard, fun z hz => ⟨?_, ?_⟩⟩
      · exact term_eq_of_sum_eq hGradeLe (by omega) z (hPSub hz)
      · have hEq := term_eq_of_sum_eq hDefOne (by omega) z hz
        dsimp [deficit] at hEq
        omega

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

open Classical in
/-- A four-set and a six-set cannot each meet the other exactly twice per vertex. -/
theorem exact_four_six_bare_crossings_forbidden
    {n : Nat} {G : SimpleGraph (Fin n)} (S T : Finset (Fin n))
    (hS : S.card = 4) (hT : T.card = 6)
    (hST : ∀ x ∈ S, bareContacts G T x = 2)
    (hTS : ∀ x ∈ T, bareContacts G S x = 2) : False := by
  have hCount := sum_bareContacts_comm (G := G) S T
  have hCountS : (∑ x ∈ S, bareContacts G T x) = 8 := by
    rw [show (∑ x ∈ S, bareContacts G T x) = ∑ _x ∈ S, (2 : Nat) from sum_congr rfl hST]
    simp [hS]
  have hCountT : (∑ x ∈ T, bareContacts G S x) = 12 := by
    rw [show (∑ x ∈ T, bareContacts G S x) = ∑ _x ∈ T, (2 : Nat) from sum_congr rfl hTS]
    simp [hT]
  omega

open Classical in
/-- In a twelve-set, two independent four-sets with crossing degree two
and overlap at most two are disjoint if each selected vertex has degree four.
Each exterior vertex then has at least four neighbors in the twelve-set. -/
theorem two_exact_four_supports_disjoint_and_exterior_degree
    {n : Nat} {G : SimpleGraph (Fin n)} (W S T : Finset (Fin n))
    (hW : W.card = 12) (hS : S.card = 4) (hT : T.card = 4)
    (hSW : S ⊆ W) (hTW : T ⊆ W) (hOverlap : (S ∩ T).card ≤ 2)
    (hSInd : G.IsIndepSet S)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hDegree : ∀ x ∈ S ∪ T, (W.filter (G.Adj x)).card = 4)
    (hCrossS : ∀ x ∈ W \ S, (S.filter (G.Adj x)).card = 2)
    (hCrossT : ∀ x ∈ W \ T, (T.filter (G.Adj x)).card = 2) :
    Disjoint S T ∧
      ∀ x ∈ W \ (S ∪ T), 4 ≤ (W.filter (G.Adj x)).card := by
  let A := S \ T
  let B := T \ S
  let C := S ∩ T
  let E := W \ (S ∪ T)
  have hCMax : C.card ≤ 2 := hOverlap
  have hCardA : A.card + C.card = 4 := by
    have hs := card_inter_add_card_sdiff S T
    change C.card + A.card = S.card at hs
    omega
  have hCardB : B.card + C.card = 4 := by
    have ht := card_inter_add_card_sdiff T S
    rw [inter_comm T S] at ht
    change C.card + B.card = T.card at ht
    omega
  have hCardE : E.card = 4 + C.card := by
    have hUnion := card_union_add_card_inter S T
    have hOff := card_sdiff_add_card_eq_card (union_subset hSW hTW)
    change (S ∪ T).card + C.card = S.card + T.card at hUnion
    change E.card + (S ∪ T).card = W.card at hOff
    omega
  have hDis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro u huS huT
    have huC : u ∈ C := mem_inter.mpr ⟨huS, huT⟩
    have hNonempty : 0 < C.card := card_pos.mpr ⟨u, huC⟩
    have huDeg := hDegree u (mem_union_left _ huS)
    have hMissing : ∃ x ∈ E, ¬ G.Adj u x := by
      by_contra hNone
      have hSub : E ⊆ W.filter (G.Adj u) := by
        intro e he
        exact mem_filter.mpr ⟨(mem_sdiff.mp he).1, by
          by_contra hNot
          exact hNone ⟨e, he, hNot⟩⟩
      have hBound := card_le_card hSub
      omega
    obtain ⟨e, heE, hue⟩ := hMissing
    have heW := (mem_sdiff.mp heE).1
    have heNotS : e ∉ S := fun he => (mem_sdiff.mp heE).2 (mem_union_left _ he)
    have heNotT : e ∉ T := fun he => (mem_sdiff.mp heE).2 (mem_union_right _ he)
    have hAff := hCrossS e (mem_sdiff.mpr ⟨heW, heNotS⟩)
    have hBff := hCrossT e (mem_sdiff.mpr ⟨heW, heNotT⟩)
    have hSubS : C.filter (G.Adj e) ⊆ S.filter (G.Adj e) :=
      filter_subset_filter _ inter_subset_left
    have hSubT : C.filter (G.Adj e) ⊆ T.filter (G.Adj e) :=
      filter_subset_filter _ inter_subset_right
    have hFCard : (C.filter (G.Adj e)).card < C.card := by
      apply card_lt_card
      apply ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _, ?_⟩
      intro heq
      have hMem : u ∈ C.filter (G.Adj e) := by
        rw [heq]
        exact huC
      exact hue (mem_filter.mp hMem).2.symm
    have hEqA : S.filter (G.Adj e) \ C.filter (G.Adj e) = A.filter (G.Adj e) := by
      ext x
      simp only [A, C, mem_filter, mem_sdiff, mem_inter]
      tauto
    have hEqB : T.filter (G.Adj e) \ C.filter (G.Adj e) = B.filter (G.Adj e) := by
      ext x
      simp only [B, C, mem_filter, mem_sdiff, mem_inter]
      tauto
    have hAffSplit := card_sdiff_add_card_eq_card hSubS
    have hBffSplit := card_sdiff_add_card_eq_card hSubT
    rw [hEqA, hAff] at hAffSplit
    rw [hEqB, hBff] at hBffSplit
    obtain ⟨a, ha⟩ : (A.filter (G.Adj e)).Nonempty := card_pos.mp (by omega)
    obtain ⟨haA, hea⟩ := mem_filter.mp ha
    have haS := (mem_sdiff.mp haA).1
    have haNotT := (mem_sdiff.mp haA).2
    have hCrossA := hCrossT a (mem_sdiff.mpr ⟨hSW haS, haNotT⟩)
    have hAcross : T.filter (G.Adj a) = B.filter (G.Adj a) := by
      ext y
      simp only [B, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hyT, hay⟩
        exact ⟨⟨hyT, fun hyS => hSInd haS hyS hay.ne hay⟩, hay⟩
      · rintro ⟨⟨hyT, _⟩, hay⟩
        exact ⟨hyT, hay⟩
    rw [hAcross] at hCrossA
    have hMeet : (B.filter (G.Adj a) ∩ B.filter (G.Adj e)).Nonempty := by
      by_contra hEmpty
      have hSep : Disjoint (B.filter (G.Adj a)) (B.filter (G.Adj e)) := by
        apply Finset.disjoint_left.mpr
        intro b hbA hbE
        exact hEmpty ⟨b, mem_inter.mpr ⟨hbA, hbE⟩⟩
      have hUnionSub : B.filter (G.Adj a) ∪ B.filter (G.Adj e) ⊆ B :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      have hFits := card_le_card hUnionSub
      rw [card_union_of_disjoint hSep, hCrossA] at hFits
      omega
    obtain ⟨b, hb⟩ := hMeet
    exact hTriangle e a b hea (mem_filter.mp (mem_inter.mp hb).1).2
      (mem_filter.mp (mem_inter.mp hb).2).2
  refine ⟨hDis, ?_⟩
  intro x hxE
  have hxW := (mem_sdiff.mp hxE).1
  have hxNotS : x ∉ S := fun hx => (mem_sdiff.mp hxE).2 (mem_union_left _ hx)
  have hxNotT : x ∉ T := fun hx => (mem_sdiff.mp hxE).2 (mem_union_right _ hx)
  have hSCount := hCrossS x (mem_sdiff.mpr ⟨hxW, hxNotS⟩)
  have hTCount := hCrossT x (mem_sdiff.mpr ⟨hxW, hxNotT⟩)
  have hSub : S.filter (G.Adj x) ∪ T.filter (G.Adj x) ⊆ W.filter (G.Adj x) :=
    union_subset (filter_subset_filter _ hSW) (filter_subset_filter _ hTW)
  have hSep : Disjoint (S.filter (G.Adj x)) (T.filter (G.Adj x)) :=
    hDis.mono (filter_subset _ _) (filter_subset _ _)
  have hBound := card_le_card hSub
  rw [card_union_of_disjoint hSep, hSCount, hTCount] at hBound
  exact hBound

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

open Classical in
theorem support_degree_two_saturated
    {n : Nat} {G : SimpleGraph (Fin n)} (W S T : Finset (Fin n)) (x : Fin n)
    (hInd : G.IsIndepSet S) (hT : T ⊆ W) (hxS : x ∈ S)
    (hDegree : (W.filter (G.Adj x)).card ≤ 2)
    (hCross : 2 ≤ (T.filter (G.Adj x)).card) :
    W.filter (G.Adj x) = (T \ S).filter (G.Adj x) := by
  have hEq : T.filter (G.Adj x) = (T \ S).filter (G.Adj x) := by
    ext y
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hyT, hxy⟩
      exact ⟨⟨hyT, fun hyS => hInd hxS hyS hxy.ne hxy⟩, hxy⟩
    · rintro ⟨⟨hyT, _⟩, hxy⟩
      exact ⟨hyT, hxy⟩
  have hSub : (T \ S).filter (G.Adj x) ⊆ W.filter (G.Adj x) := by
    intro y hy
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hT (mem_sdiff.mp hy).1, hxy⟩
  have hLower : 2 ≤ ((T \ S).filter (G.Adj x)).card := by rw [← hEq]; exact hCross
  symm
  apply eq_of_subset_of_card_le hSub
  omega

open Classical in
/-- The graph-theoretic part of the two-support argument. The intersection
bound is explicit; no support size, ambient width, or distinctness premise is
needed once both directed saturation identities are available. -/
theorem two_exact_supports_degree_two_of_inter_card_le_three
    {n : Nat} {G : SimpleGraph (Fin n)}
    (W S T : Finset (Fin n))
    (hSSub : S ⊆ W)
    (hInter : (S ∩ T).card ≤ 3)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hDegree : ∀ x ∈ S ∪ T, (W.filter (G.Adj x)).card = 2)
    (hCrossS : ∀ x ∈ W \ S, (S.filter (G.Adj x)).card = 2)
    (hBSat : ∀ x ∈ S \ T, W.filter (G.Adj x) = (T \ S).filter (G.Adj x))
    (hCSat : ∀ x ∈ T \ S, W.filter (G.Adj x) = (S \ T).filter (G.Adj x)) :
    ∀ x ∈ W, (W.filter (G.Adj x)).card = 2 := by
  let A := S ∩ T
  let B := S \ T
  let C := T \ S
  let D := W \ (S ∪ T)
  have hDNeighA (x : Fin n) (hxD : x ∈ D) :
      S.filter (G.Adj x) = A.filter (G.Adj x) := by
    have hxW := (mem_sdiff.mp hxD).1
    have hxNot := (mem_sdiff.mp hxD).2
    change S.filter (G.Adj x) = (S ∩ T).filter (G.Adj x)
    ext y
    simp only [mem_filter, mem_inter]
    constructor
    · rintro ⟨hyS, hxy⟩
      refine ⟨⟨hyS, ?_⟩, hxy⟩
      by_contra hyT
      have hyB : y ∈ B := mem_sdiff.mpr ⟨hyS, hyT⟩
      have hxNeighbor : x ∈ W.filter (G.Adj y) :=
        mem_filter.mpr ⟨hxW, hxy.symm⟩
      rw [hBSat y hyB] at hxNeighbor
      exact hxNot (mem_union_right S (mem_sdiff.mp (mem_filter.mp hxNeighbor).1).1)
    · rintro ⟨⟨hyS, _⟩, hxy⟩
      exact ⟨hyS, hxy⟩
  have hTwoA (x : Fin n) (hxD : x ∈ D) : (A.filter (G.Adj x)).card = 2 := by
    have hx := mem_sdiff.mp hxD
    have hxS : x ∈ W \ S :=
      mem_sdiff.mpr ⟨hx.1, fun h => hx.2 (mem_union_left T h)⟩
    have h := hCrossS x hxS
    rw [hDNeighA x hxD] at h
    exact h
  have hACard : A.card ≤ 3 := by simpa [A] using hInter
  have hDIndependent : G.IsIndepSet D := by
    intro x hx y hy hxyNe hxy
    let X := A.filter (G.Adj x)
    let Y := A.filter (G.Adj y)
    have hX : X.card = 2 := hTwoA x hx
    have hY : Y.card = 2 := hTwoA y hy
    have hXY : (X ∩ Y).Nonempty := by
      by_contra hEmpty
      have hDisj : Disjoint X Y := disjoint_left.mpr (by
        intro z hzX hzY
        exact hEmpty ⟨z, mem_inter.mpr ⟨hzX, hzY⟩⟩)
      have hSub : X ∪ Y ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
      have hBound := card_le_card hSub
      rw [card_union_of_disjoint hDisj] at hBound
      omega
    obtain ⟨z, hz⟩ := hXY
    have hxz := (mem_filter.mp (mem_inter.mp hz).1).2
    have hyz := (mem_filter.mp (mem_inter.mp hz).2).2
    exact hTriangle x y z hxy hyz hxz
  intro x hxW
  by_cases hxST : x ∈ S ∪ T
  · exact hDegree x hxST
  · have hxD : x ∈ D := mem_sdiff.mpr ⟨hxW, hxST⟩
    have hSubset : W.filter (G.Adj x) ⊆ A.filter (G.Adj x) := by
      intro y hy
      obtain ⟨hyW, hxy⟩ := mem_filter.mp hy
      have hyD : y ∉ D := fun hyD => hDIndependent hxD hyD hxy.ne hxy
      have hyUnion : y ∈ S ∪ T := by
        by_contra hh
        exact hyD (mem_sdiff.mpr ⟨hyW, hh⟩)
      have hyS : y ∈ S := by
        rcases mem_union.mp hyUnion with hs | ht
        · exact hs
        · by_contra hs
          have hyC : y ∈ C := mem_sdiff.mpr ⟨ht, hs⟩
          have hxNeighbor : x ∈ W.filter (G.Adj y) :=
            mem_filter.mpr ⟨hxW, hxy.symm⟩
          rw [hCSat y hyC] at hxNeighbor
          exact hxST (mem_union_left T (mem_sdiff.mp (mem_filter.mp hxNeighbor).1).1)
      have hyT : y ∈ T := by
        by_contra ht
        have hyB : y ∈ B := mem_sdiff.mpr ⟨hyS, ht⟩
        have hxNeighbor : x ∈ W.filter (G.Adj y) :=
          mem_filter.mpr ⟨hxW, hxy.symm⟩
        rw [hBSat y hyB] at hxNeighbor
        exact hxST (mem_union_right S (mem_sdiff.mp (mem_filter.mp hxNeighbor).1).1)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyS, hyT⟩, hxy⟩
    have hReverse : A.filter (G.Adj x) ⊆ W.filter (G.Adj x) := by
      intro y hy
      exact mem_filter.mpr
        ⟨hSSub (mem_inter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩
    have hEqual := Subset.antisymm hSubset hReverse
    rw [hEqual]
    have hxS : x ∈ W \ S :=
      mem_sdiff.mpr ⟨hxW, fun hs => hxST (mem_union_left T hs)⟩
    have h := hCrossS x hxS
    rw [hDNeighA x hxD] at h
    exact h

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

private def pairedBareGraph {n : Nat} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  ⟨Bare G, ⟨fun _ _ h => ⟨h.1.symm, fun ⟨z, hza, hzb⟩ => h.2 ⟨z, hzb, hza⟩⟩⟩,
   ⟨fun _ h => h.1.ne rfl⟩⟩

/-- The two exact supports from a paired-leaf profile are incompatible.
The local obstruction when every nonmark has at most six spokes is
supplied as a separate premise. -/
theorem paired_exact_supports_forbidden
    {n : Nat} {G : SimpleGraph (Fin n)} (H W S T : Finset (Fin n))
    (hW : W.card = 12) (hSW : S ⊆ W) (hTW : T ⊆ W)
    (hSInd : G.IsIndepSet S) (hTInd : G.IsIndepSet T)
    (hDegree : ∀ z ∈ W, bareDegree G z =
      bareContacts G (univ \ H) z + bareContacts G W z)
    (hGrade : ∀ z ∈ W, bareDegree G z ≤ 10)
    (hSpokes : ∀ z ∈ W, bareContacts G (univ \ H) z ≤ 7)
    (hTen : ∃ z ∈ W, bareDegree G z = 10)
    (hNoSixSpokeCore : (∀ z ∈ W, bareContacts G (univ \ H) z ≤ 6) →
      ∀ z ∈ W, bareDegree G z = 10 → bareContacts G (univ \ H) z = 6 → False)
    (hCrossS : ∀ z ∈ W \ S, bareContacts G S z = 2)
    (hCrossT : ∀ z ∈ W \ T, bareContacts G T z = 2)
    (hBothFourOverlap : S.card = 4 → T.card = 4 → (S ∩ T).card ≤ 2)
    (hBothSixOverlap : S.card = 6 → T.card = 6 → (S ∩ T).card ≤ 3)
    (hSProfile : (S.card = 4 ∧ ∀ z ∈ S, bareDegree G z = 10 ∧
        bareContacts G (univ \ H) z = 6) ∨
      (S.card = 6 ∧ ∀ z ∈ S, bareDegree G z = 9 ∧
        bareContacts G (univ \ H) z = 7))
    (hTProfile : (T.card = 4 ∧ ∀ z ∈ T, bareDegree G z = 10 ∧
        bareContacts G (univ \ H) z = 6) ∨
      (T.card = 6 ∧ ∀ z ∈ T, bareDegree G z = 9 ∧
        bareContacts G (univ \ H) z = 7)) : False := by
  classical
  let B := pairedBareGraph G
  have hSIndBare : B.IsIndepSet S := fun _ hx _ hy hxy hEdge => hSInd hx hy hxy hEdge.1
  have hTIndBare : B.IsIndepSet T := fun _ hx _ hy hxy hEdge => hTInd hx hy hxy hEdge.1
  have hTriangle (x y z : Fin n) (hxy : B.Adj x y) (hyz : B.Adj y z) :
      ¬ B.Adj x z := fun hxz => hxy.2 ⟨z, hxz.1.symm, hyz.1.symm⟩
  have hMixed {U V : Finset (Fin n)}
      (hU : U.card = 4) (hV : V.card = 6) (hUW : U ⊆ W) (hVW : V ⊆ W)
      (hUGrade : ∀ z ∈ U, bareDegree G z = 10)
      (hVGrade : ∀ z ∈ V, bareDegree G z = 9)
      (hUCross : ∀ z ∈ W \ U, bareContacts G U z = 2)
      (hVCross : ∀ z ∈ W \ V, bareContacts G V z = 2) : False := by
    have hDis : Disjoint U V := Finset.disjoint_left.mpr (by
      intro z hzU hzV
      have h1 := hUGrade z hzU
      have h2 := hVGrade z hzV
      omega)
    apply exact_four_six_bare_crossings_forbidden U V hU hV
    · intro z hz
      exact hVCross z (mem_sdiff.mpr ⟨hUW hz, Finset.disjoint_left.mp hDis hz⟩)
    · intro z hz
      exact hUCross z (mem_sdiff.mpr ⟨hVW hz, Finset.disjoint_left.mp hDis.symm hz⟩)
  rcases hSProfile with ⟨hSCard, hSTypes⟩ | ⟨hSCard, hSTypes⟩ <;>
    rcases hTProfile with ⟨hTCard, hTTypes⟩ | ⟨hTCard, hTTypes⟩
  · have hD : ∀ z ∈ S ∪ T, (W.filter (B.Adj z)).card = 4 := by
      intro z hz
      have hWz := (union_subset hSW hTW) hz
      have hh := hDegree z hWz
      change bareContacts G W z = 4
      obtain hzS | hzT := mem_union.mp hz
      · obtain ⟨hb, hc⟩ := hSTypes z hzS
        omega
      · obtain ⟨hb, hc⟩ := hTTypes z hzT
        omega
    obtain ⟨_, hExterior⟩ :=
      two_exact_four_supports_disjoint_and_exterior_degree (G := B) W S T
        hW hSCard hTCard hSW hTW (hBothFourOverlap hSCard hTCard) hSIndBare
        hTriangle hD hCrossS hCrossT
    have hAllSix : ∀ z ∈ W, bareContacts G (univ \ H) z ≤ 6 := by
      intro z hzW
      by_cases hz : z ∈ S ∪ T
      · obtain hzS | hzT := mem_union.mp hz
        · exact (hSTypes z hzS).2.le
        · exact (hTTypes z hzT).2.le
      · have hNeighbors := hExterior z (mem_sdiff.mpr ⟨hzW, hz⟩)
        change 4 ≤ bareContacts G W z at hNeighbors
        have hTotal := hDegree z hzW
        have hMax := hGrade z hzW
        omega
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < S.card by omega)
    exact hNoSixSpokeCore hAllSix z (hSW hz) (hSTypes z hz).1 (hSTypes z hz).2
  · exact hMixed hSCard hTCard hSW hTW
      (fun z hz => (hSTypes z hz).1) (fun z hz => (hTTypes z hz).1) hCrossS hCrossT
  · exact hMixed hTCard hSCard hTW hSW
      (fun z hz => (hTTypes z hz).1) (fun z hz => (hSTypes z hz).1) hCrossT hCrossS
  · have hD : ∀ z ∈ S ∪ T, (W.filter (B.Adj z)).card = 2 := by
      intro z hz
      have hWz := (union_subset hSW hTW) hz
      have hh := hDegree z hWz
      change bareContacts G W z = 2
      obtain hzS | hzT := mem_union.mp hz
      · obtain ⟨hb, hc⟩ := hSTypes z hzS
        omega
      · obtain ⟨hb, hc⟩ := hTTypes z hzT
        omega
    have hSatS : ∀ z ∈ S \ T, W.filter (B.Adj z) = (T \ S).filter (B.Adj z) := by
      intro z hz
      obtain ⟨hzS, hzT⟩ := mem_sdiff.mp hz
      exact support_degree_two_saturated W S T z hSIndBare hTW hzS
        (hD z (mem_union_left _ hzS)).le
        (hCrossT z (mem_sdiff.mpr ⟨hSW hzS, hzT⟩)).ge
    have hSatT : ∀ z ∈ T \ S, W.filter (B.Adj z) = (S \ T).filter (B.Adj z) := by
      intro z hz
      obtain ⟨hzT, hzS⟩ := mem_sdiff.mp hz
      exact support_degree_two_saturated W T S z hTIndBare hSW hzT
        (hD z (mem_union_right _ hzT)).le
        (hCrossS z (mem_sdiff.mpr ⟨hTW hzT, hzS⟩)).ge
    have hAllTwo := two_exact_supports_degree_two_of_inter_card_le_three (G := B) W S T
      hSW (hBothSixOverlap hSCard hTCard) hTriangle hD hCrossS hSatS hSatT
    obtain ⟨z, hz, hb⟩ := hTen
    have hNeighbors := hAllTwo z hz
    change bareContacts G W z = 2 at hNeighbors
    have hTotal := hDegree z hz
    have hLow := hSpokes z hz
    omega

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

/-- Paired marks cannot both have centered terminals under the low-good
and six-spoke-core hypotheses. The supports and their overlap constraints
are extracted from actual ordinary enlargement chains. -/
theorem paired_leaf_endpoints_forbidden
    {n : Nat} {G : SimpleGraph (Fin n)}
    {H I J K L : Finset (Fin n)} {a b : Fin n} {m k : Nat}
    (hH : H.card = 14) (ha : a ∈ H) (hb : b ∈ H)
    (hPair : Bare G a b)
    (hI : I.card = 9) (hJ : J.card = 9)
    (hIHigh : I ∩ H = {b}) (hJHigh : J ∩ H = {a})
    (hOldI : ∀ z ∈ I, Bare G a z) (hOldJ : ∀ z ∈ J, Bare G b z)
    (hChainI : OrdinaryEnlargementChain G I K m)
    (hChainJ : OrdinaryEnlargementChain G J L k)
    (hKInd : G.IsIndepSet K) (hLInd : G.IsIndepSet L)
    (hKMax : K.card ≤ 12) (hLMax : L.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hAGrade : bareDegree G a = 9) (hBGrade : bareDegree G b = 9)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ {a, b}, bareContacts G (univ \ H) z ≤ 7)
    (hNoTenSeven : ∀ z ∈ H \ {a, b}, bareDegree G z = 10 →
      bareContacts G (univ \ H) z ≤ 6)
    (hNoMarkContact : ∀ z ∈ H \ {a, b}, ¬ Bare G z a ∧ ¬ Bare G z b)
    (hTen : ∃ z ∈ H \ {a, b}, bareDegree G z = 10)
    (hNoSixSpokeCore : (∀ z ∈ H \ {a, b}, bareContacts G (univ \ H) z ≤ 6) →
      ∀ z ∈ H \ {a, b}, bareDegree G z = 10 → bareContacts G (univ \ H) z = 6 → False)
    (hLowGood : ∀ z ∈ H \ {a, b},
      ((bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
       (bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7)) →
      ∀ l ∉ H, G.Adj z l → Bare G z l)
    (hKFloor : pairedLeafFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)
    (hLFloor : pairedLeafFloor k ≤ ∑ z ∈ univ \ L, min (bareContacts G L z) 2) : False := by
  classical
  let W := H \ {a, b}
  let S := (K ∩ H) \ {b}
  let T := (L ∩ H) \ {a}
  have hMarkEq : ({b, a} : Finset (Fin n)) = {a, b} := by
    rw [Finset.pair_comm]
  obtain ⟨hbK, hCrossK, _, hRankK⟩ :=
    paired_leaf_terminal_ranks hH ha hb hI hIHigh hOldI hChainI hKInd hKMax
      hLow hHigh hBGrade hSpokes hNonmark hNoTenSeven hKFloor
  obtain ⟨haL, hCrossL, hZeroL, hRankL⟩ :=
    paired_leaf_terminal_ranks hH hb ha hJ hJHigh hOldJ hChainJ hLInd hLMax
      hLow hHigh hAGrade hSpokes (by simpa [hMarkEq] using hNonmark)
      (by simpa [hMarkEq] using hNoTenSeven) hLFloor
  change (m = 2 ∧ S.card = 4 ∧ ∀ z ∈ S,
      bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
    (m = 3 ∧ S.card = 6 ∧ ∀ z ∈ S,
      bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7) at hRankK
  change (k = 2 ∧ T.card = 4 ∧ ∀ z ∈ T,
      bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
    (k = 3 ∧ T.card = 6 ∧ ∀ z ∈ T,
      bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7) at hRankL
  have haOut : a ∉ K := fun h => hKInd h hbK hPair.1.ne hPair.1
  have hbOut : b ∉ L := fun h => hLInd haL h hPair.1.ne hPair.1
  have hWCard : W.card = 12 := by
    have hSub : ({a, b} : Finset (Fin n)) ⊆ H := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    have hCard := card_sdiff_add_card_eq_card hSub
    have hPairCard : ({a, b} : Finset (Fin n)).card = 2 := by simp [hPair.1.ne]
    change W.card + ({a, b} : Finset (Fin n)).card = H.card at hCard
    omega
  have hSW : S ⊆ W := by
    intro z hz
    simp only [S, W, mem_sdiff, mem_inter, mem_insert, mem_singleton] at hz ⊢
    exact ⟨hz.1.2, fun h => h.elim (fun e => haOut (e ▸ hz.1.1)) hz.2⟩
  have hTW : T ⊆ W := by
    intro z hz
    simp only [T, W, mem_sdiff, mem_inter, mem_insert, mem_singleton] at hz ⊢
    exact ⟨hz.1.2, fun h => h.elim hz.2 (fun e => hbOut (e ▸ hz.1.1))⟩
  have hSK : S ⊆ K := sdiff_subset.trans inter_subset_left
  have hTL : T ⊆ L := sdiff_subset.trans inter_subset_left
  have hWCrossK : ∀ z ∈ W \ S, bareContacts G S z = 2 := by
    intro z hz
    obtain ⟨hzW, hzS⟩ := mem_sdiff.mp hz
    have hzH := (mem_sdiff.mp hzW).1
    have hza : z ≠ a := fun e => (mem_sdiff.mp hzW).2 (by simp [e])
    have hzb : z ≠ b := fun e => (mem_sdiff.mp hzW).2 (by simp [e])
    have hzK : z ∉ K ∩ H := fun h => hzS (mem_sdiff.mpr ⟨h, by simpa using hzb⟩)
    have hEq : S.filter (Bare G z) = (K ∩ H).filter (Bare G z) := by
      ext v
      simp only [S, mem_sdiff, mem_filter, mem_singleton]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨hv, hEdge⟩
        exact ⟨⟨hv, fun e => (hNoMarkContact z hzW).2 (e ▸ hEdge)⟩, hEdge⟩
    change (S.filter (Bare G z)).card = 2
    rw [hEq]
    exact hCrossK z (mem_erase.mpr ⟨hza, mem_sdiff.mpr ⟨hzH, hzK⟩⟩)
  have hWCrossL : ∀ z ∈ W \ T, bareContacts G T z = 2 := by
    intro z hz
    obtain ⟨hzW, hzT⟩ := mem_sdiff.mp hz
    have hzH := (mem_sdiff.mp hzW).1
    have hza : z ≠ a := fun e => (mem_sdiff.mp hzW).2 (by simp [e])
    have hzb : z ≠ b := fun e => (mem_sdiff.mp hzW).2 (by simp [e])
    have hzL : z ∉ L ∩ H := fun h => hzT (mem_sdiff.mpr ⟨h, by simpa using hza⟩)
    have hEq : T.filter (Bare G z) = (L ∩ H).filter (Bare G z) := by
      ext v
      simp only [T, mem_sdiff, mem_filter, mem_singleton]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨hv, hEdge⟩
        exact ⟨⟨hv, fun e => (hNoMarkContact z hzW).1 (e ▸ hEdge)⟩, hEdge⟩
    change (T.filter (Bare G z)).card = 2
    rw [hEq]
    exact hCrossL z (mem_erase.mpr ⟨hzb, mem_sdiff.mpr ⟨hzH, hzL⟩⟩)
  have hGain : (K ∩ H).card = (I ∩ H).card + 2 * m := by
    have hParts := card_inter_add_card_sdiff (K ∩ H) {b}
    have hOne : (K ∩ H) ∩ ({b} : Finset (Fin n)) = {b} := by
      apply inter_eq_right.mpr
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hbK, hb⟩)
    rw [hOne, card_singleton] at hParts
    change 1 + S.card = (K ∩ H).card at hParts
    rw [hIHigh, card_singleton]
    rcases hRankK with ⟨hm, hw, _⟩ | ⟨hm, hw, _⟩ <;> omega
  have hGoodST : ∀ z ∈ S ∩ T, ∀ l ∉ H, G.Adj z l → Bare G z l := by
    intro z hz
    have hzS := (mem_inter.mp hz).1
    apply hLowGood z (hSW hzS)
    rcases hRankK with ⟨_, _, hFour⟩ | ⟨_, _, hSix⟩
    · exact Or.inl (hFour z hzS)
    · exact Or.inr (hSix z hzS)
  have hOverlap := ordinary_terminal_shared_low_good_le hChainI hGain hOldI
    hLInd haL haOut (inter_subset_left.trans hSK) (inter_subset_right.trans hTL) hGoodST
  rw [hZeroL, Nat.add_zero] at hOverlap
  change (S ∩ T).card ≤ m at hOverlap
  have hDegreeSplit : ∀ z ∈ W, bareDegree G z =
      bareContacts G (univ \ H) z + bareContacts G W z := by
    intro z hz
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) z
    rw [univ_inter] at hSplit
    have hEq : H.filter (Bare G z) = W.filter (Bare G z) := by
      ext v
      simp only [W, mem_filter, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hvH, he⟩
        have hAbsent := hNoMarkContact z hz
        exact ⟨⟨hvH, fun h => h.elim (fun e => hAbsent.1 (e ▸ he))
          (fun e => hAbsent.2 (e ▸ he))⟩, he⟩
      · exact fun h => ⟨h.1.1, h.2⟩
    have hContactEq : bareContacts G H z = bareContacts G W z :=
      congrArg Finset.card hEq
    rw [hContactEq] at hSplit
    exact hSplit.symm
  apply paired_exact_supports_forbidden H W S T hWCard hSW hTW
    (hKInd.mono hSK) (hLInd.mono hTL) hDegreeSplit
    (fun z hz => hHigh z (mem_sdiff.mp hz).1) hNonmark hTen hNoSixSpokeCore hWCrossK hWCrossL
  · intro hFour _
    rcases hRankK with ⟨hm, _, _⟩ | ⟨_, hSix, _⟩ <;> omega
  · intro hSix _
    rcases hRankK with ⟨_, hFour, _⟩ | ⟨hm, _, _⟩ <;> omega
  · rcases hRankK with ⟨_, hCard, hType⟩ | ⟨_, hCard, hType⟩
    · exact Or.inl ⟨hCard, hType⟩
    · exact Or.inr ⟨hCard, hType⟩
  · rcases hRankL with ⟨_, hCard, hType⟩ | ⟨_, hCard, hType⟩
    · exact Or.inl ⟨hCard, hType⟩
    · exact Or.inr ⟨hCard, hType⟩

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem bare_degree_sum_le_card_and_high_card {S H : Finset (Fin n)}
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) :
    (∑ v ∈ S, bareDegree G v) ≤ 5 * S.card + 5 * (S ∩ H).card := by
  have hHighSum : (∑ v ∈ S ∩ H, bareDegree G v) ≤ 10 * (S ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun v hv => hHigh v (mem_inter.mp hv).2) :
      (∑ v ∈ S ∩ H, bareDegree G v) ≤ ∑ _ ∈ S ∩ H, 10)
  have hLowSum : (∑ v ∈ S \ H, bareDegree G v) ≤ 5 * (S \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun v hv => hLow v (mem_sdiff.mp hv).2) :
      (∑ v ∈ S \ H, bareDegree G v) ≤ ∑ _ ∈ S \ H, 5)
  have hSplit := sum_sdiff (f := bareDegree G) (show S ∩ H ⊆ S from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCard := card_inter_add_card_sdiff S H
  omega

private theorem bare_ten_no_independent_append_of_width {I H : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ H) (hy : y ∉ I) (hOldCard : I.card = 10)
    (hAHigh : (insert y I ∩ H).card ≤ 4)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 11 ∨ S.card = 12) →
      10 * S.card - 36 ≤ ∑ v ∈ univ \ S, min (bareContacts G S v) 2) :
    ¬ G.IsIndepSet (insert y I : Finset (Fin n)) := by
  classical
  intro hAppend
  have hNoTerminal (S : Finset (Fin n)) (hInd : G.IsIndepSet S) (hLocal : OrdinaryLocal G S)
      (hProfile : (S.card = 11 ∧ (S ∩ H).card ≤ 4 ∧ 10 ≤ bareContacts G S x) ∨
        (S.card = 12 ∧ (S ∩ H).card ≤ 6 ∧ 9 ≤ bareContacts G S x)) : False := by
    have hSize : S.card = 11 ∨ S.card = 12 := hProfile.imp And.left And.left
    have hCenter : 0 < bareContacts G S x := by
      rcases hProfile with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    have hxOut : x ∉ S := by
      intro hxIn
      obtain ⟨v, hv⟩ := card_pos.mp hCenter
      obtain ⟨hvS, hvBare⟩ := mem_filter.mp hv
      exact hInd hxIn hvS hvBare.1.ne hvBare.1
    have hFloor' := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut (hFloor S hInd hLocal hSize)
    have hRaw := bare_degree_sum_le_card_and_high_card (S := S) hHigh hLow
    rcases hProfile with ⟨hSize, hWidth, hCenter⟩ | ⟨hSize, hWidth, hCenter⟩ <;> omega
  have hContacts (S : Finset (Fin n)) : (I ∩ S).card ≤ bareContacts G S x := by
    apply card_le_card
    intro v hv
    obtain ⟨hvI, hvS⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨hvS, hOld v hvI⟩
  let A := insert y I
  change (A ∩ H).card ≤ 4 at hAHigh
  have hA : A.card = 11 := by rw [show A = insert y I from rfl, card_insert_of_notMem hy, hOldCard]
  have hIA : I ⊆ A := subset_insert _ _
  by_cases hLocal : OrdinaryLocal G A
  · have hCenter := hContacts A
    rw [inter_eq_left.mpr hIA, hOldCard] at hCenter
    exact hNoTerminal A hAppend hLocal (Or.inl ⟨hA, hAHigh, hCenter⟩)
  · obtain ⟨B, hBInd, hBStep⟩ := exists_ordinary_enlargement_step hAppend hLocal
    have hB : B.card = 12 := by rw [hBStep.size, hA]
    have hBLocal : OrdinaryLocal G B := by
      by_contra hNotLocal
      obtain ⟨C, hCInd, hCStep⟩ := exists_ordinary_enlargement_step hBInd hNotLocal
      have hMaxC := hMax C hCInd
      have hCSize := hCStep.size
      omega
    have hChain : EnlargementChain A B 1 := .step hBStep.size hBStep.lost (.refl B)
    have hBWidth := enlargement_chain_high_count (H := H) hChain
    have hLost : (I \ B).card ≤ 1 := by
      exact (card_le_card (sdiff_subset_sdiff_left B hIA)).trans hBStep.lost
    have hRetained := card_sdiff_add_card_inter I B
    have hCenter := hContacts B
    exact hNoTerminal B hBInd hBLocal (Or.inr ⟨hB, by omega, by omega⟩)

/-- A bare ten with at most four high neighbors has only bare edges to
lows. An appended low does not increase its initial high width. -/
theorem bare_ten_four_highs_low_good {I H : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ H) (hOldCard : I.card = 10) (hOldHigh : (I ∩ H).card ≤ 4)
    (hOld : ∀ v, v ∈ I ↔ Bare G x v)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 11 ∨ S.card = 12) →
      10 * S.card - 36 ≤ ∑ v ∈ univ \ S, min (bareContacts G S v) 2) :
    ∀ y ∉ H, G.Adj x y → Bare G x y := by
  intro y hyH hy
  by_contra hNotBare
  have hyI : y ∉ I := fun hyI => hNotBare ((hOld y).mp hyI)
  have hSub : insert y I ∩ H ⊆ I ∩ H := by
    intro z hz
    obtain ⟨hzA, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzA with rfl | hzI
    · exact (hyH hzH).elim
    · exact mem_inter.mpr ⟨hzI, hzH⟩
  apply bare_ten_no_independent_append_of_width hx hyI hOldCard
    ((card_le_card hSub).trans hOldHigh) (fun v hv => (hOld v).mp hv) hHigh hLow hMax hFloor
  intro a ha b hb hne hab
  change a ∈ insert y I at ha
  change b ∈ insert y I at hb
  rcases mem_insert.mp ha with hEq | haOld
  · subst a
    rcases mem_insert.mp hb with hEq | hbOld
    · exact hne hEq.symm
    · exact ((hOld b).mp hbOld).2 ⟨y, hy.symm, hab⟩
  · rcases mem_insert.mp hb with hEq | hbOld
    · subst b
      exact ((hOld a).mp haOld).2 ⟨y, hy.symm, hab.symm⟩
    · exact ((hOld a).mp haOld).2 ⟨b, ((hOld b).mp hbOld).1.symm, hab.symm⟩

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A bare `(10,6)` center is low-good under the order-67 local floors. -/
theorem paired_d_low_good
    {I H : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ H) (hI : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hOld : ∀ z, z ∈ I ↔ Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 11 ∨ S.card = 12) →
      10 * S.card - 36 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) :
    ∀ y, y ∉ H → G.Adj x y → Bare G x y :=
  bare_ten_four_highs_low_good hx hI hWidth hOld hHigh hLow hMax hFloor

/-- The raw floor excludes orders ten and eleven for a `(9,7)` center
whose bare neighborhood has two old highs; order twelve forces width six
and selected grade at least 58. -/
theorem paired_r_raw_rank_arithmetic
    {m w grade : Nat}
    (hm : 1 ≤ m) (hm3 : m ≤ 3)
    (hWidth : w ≤ 2 + 2 * (m - 1))
    (hRaw : (if m = 1 then 63 else if m = 2 then 74 else 84) + (9 - m - 2) ≤
      5 * (9 + m - w) + grade)
    (hGrade : grade ≤ 10 * w) :
    m = 3 ∧ w = 6 ∧ 58 ≤ grade := by
  have hmCases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hmCases with h1 | h2 | h3
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    constructor
    · rfl
    constructor <;> omega

/-- A width-six order-twelve `(9,7)` row violates the marked budget if it
has grade at least 58, at most one of the adjacent marks is selected, and
its spoke deficit/omitted-mark shortage costs have the stated lower bounds. -/
theorem paired_r_marked_rank_arithmetic
    {p q d s : Nat}
    (hp : p ≤ 2) (_hq : q ≤ 1)
    (hd : 9 ≤ d) (hs : 1 ≤ s)
    (hMarked : 84 + (6 - p) + d + s ≤ 94) : False := by
  omega

/-- In a width-six row of grade at least 58, at most one mark is selected,
so the selected nonmarks and grade-ten vertices force at least nine deficit
units. An omitted paired mark contributes one shortage unit. -/
theorem paired_r_row_cost_lower
    {S H M : Finset (Fin n)} {x : Fin n}
    (hS : S.card = 6) (hSsub : S ⊆ H) (hM : M.card = 2) (hMH : M ⊆ H)
    (hX : x ∈ H \ M) (hSelected : (S ∩ M).card ≤ 1)
    (hGrade : 58 ≤ ∑ z ∈ S, bareDegree G z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hMarkGrade : ∀ z ∈ M, bareDegree G z = 9)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 7)
    (hNoT : ∀ z ∈ H \ M, bareDegree G z = 10 →
      bareContacts G (univ \ H) z ≤ 6) :
    9 ≤ (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) ∧
      1 ≤ (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) := by
  classical
  let Q := S.filter (fun z => bareDegree G z = 10)
  let deficit := fun z => 8 - bareContacts G (univ \ H) z
  let shortage := fun z => 2 - bareContacts G S z
  have hQSub : Q ⊆ S \ M := by
    intro z hz
    have hzS := (mem_filter.mp hz).1
    have hzTen := (mem_filter.mp hz).2
    refine mem_sdiff.mpr ⟨hzS, ?_⟩
    intro hzM
    have hzNine := hMarkGrade z hzM
    rw [hzNine] at hzTen
    omega
  have hGradeBound : (∑ z ∈ S, bareDegree G z) ≤ 9 * S.card + Q.card := by
    have hPoint (z : Fin n) (hz : z ∈ S) :
        bareDegree G z ≤ 9 + if z ∈ Q then 1 else 0 := by
      by_cases hzTen : bareDegree G z = 10
      · have hzQ : z ∈ Q := mem_filter.mpr ⟨hz, hzTen⟩
        simp [hzQ, hzTen]
      · have hzBound := hHigh z (hSsub hz)
        have hzNotQ : z ∉ Q := fun h => hzTen (mem_filter.mp h).2
        simp [hzNotQ]
        omega
    calc
      _ ≤ ∑ z ∈ S, (9 + if z ∈ Q then 1 else 0) := sum_le_sum (fun z hz => hPoint z hz)
      _ = 9 * S.card + Q.card := by
        rw [sum_add_distrib]
        have hIndicator : (∑ z ∈ S, if z ∈ Q then (1 : Nat) else 0) = Q.card := by
          rw [← sum_filter]
          have hFilter : S.filter (fun z => z ∈ Q) = Q := by
            ext z
            simp only [mem_filter]
            constructor
            · rintro ⟨hzS, hzQ⟩
              exact hzQ
            · intro hzQ
              exact ⟨(mem_sdiff.mp (hQSub hzQ)).1, hzQ⟩
          rw [hFilter]
          simp
        rw [hIndicator]
        simp [Nat.mul_comm]
  have hQCount : 4 ≤ Q.card := by
    have h := hGradeBound
    rw [hS] at h
    omega
  have hNonmarkCount : 5 ≤ (S \ M).card := by
    have hParts := card_sdiff_add_card_inter S M
    rw [hS] at hParts
    omega
  have hDeficit : 9 ≤ ∑ z ∈ S, deficit z := by
    have hPoint (z : Fin n) (hz : z ∈ S \ M) :
        1 + (if z ∈ Q then 1 else 0) ≤ deficit z := by
      have hzH : z ∈ H := hSsub (mem_sdiff.mp hz).1
      have hzNM := mem_sdiff.mpr ⟨hzH, (mem_sdiff.mp hz).2⟩
      have hc := hNonmark z hzNM
      by_cases hzTen : bareDegree G z = 10
      · have hcTen := hNoT z hzNM hzTen
        have hzQ : z ∈ Q := mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hzTen⟩
        simp [hzQ, deficit]
        omega
      · have hzQ : z ∉ Q := by
          intro hzQ
          exact hzTen (mem_filter.mp hzQ).2
        simp [hzQ, deficit]
        omega
    have hPointSum := sum_le_sum hPoint
    have hIndicator : (∑ z ∈ S \ M, if z ∈ Q then (1 : Nat) else 0) = Q.card := by
      rw [← sum_filter]
      have hFilter : (S \ M).filter (fun z => z ∈ Q) = Q := by
        ext z
        simp only [mem_filter]
        constructor
        · rintro ⟨_, hzQ⟩
          exact hzQ
        · intro hzQ
          exact ⟨hQSub hzQ, hzQ⟩
      rw [hFilter]
      simp
    have hCard : (∑ _z ∈ S \ M, (1 : Nat)) = (S \ M).card := by simp
    have hSubset := sum_le_sum_of_subset_of_nonneg (f := deficit)
      (show S \ M ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
    have hDPart : 9 ≤ ∑ z ∈ S \ M, deficit z := by
      have hCount : 9 ≤ (S \ M).card + Q.card := by omega
      have hSum : (∑ z ∈ S \ M, (1 + if z ∈ Q then (1 : Nat) else 0)) =
          (S \ M).card + Q.card := by
        rw [sum_add_distrib, hCard, hIndicator]
      have hCountSum : 9 ≤ ∑ z ∈ S \ M, (1 + if z ∈ Q then (1 : Nat) else 0) := by
        rw [hSum]
        exact hCount
      exact hCountSum.trans hPointSum
    exact hDPart.trans hSubset
  have hOmitted : ∃ z ∈ M \ S, z ≠ x := by
    have hParts := card_sdiff_add_card_inter M S
    rw [inter_comm M S, hM] at hParts
    have hPos : 0 < (M \ S).card := by omega
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    refine ⟨z, hz, ?_⟩
    intro hzx
    subst z
    exact (mem_sdiff.mp hX).2 (mem_sdiff.mp hz).1
  have hShortage : 1 ≤ ∑ z ∈ (H \ S).erase x, shortage z := by
    obtain ⟨z, hzMS, hzx⟩ := hOmitted
    have hzH : z ∈ H := hMH (mem_sdiff.mp hzMS).1
    have hzOmit : z ∈ H \ S := mem_sdiff.mpr ⟨hzH, (mem_sdiff.mp hzMS).2⟩
    have hzErase : z ∈ (H \ S).erase x := mem_erase.mpr ⟨hzx, hzOmit⟩
    have hContacts : bareContacts G S z ≤ 1 := by
      have hSub : S.filter (Bare G z) ⊆ H.filter (Bare G z) :=
        filter_subset_filter _ hSsub
      have hCard := card_le_card hSub
      simpa [bareContacts] using le_trans hCard (hMarkDegree z (mem_sdiff.mp hzMS).1)
    have hSingle := single_le_sum (f := shortage) (fun _ _ => Nat.zero_le _) hzErase
    dsimp [shortage] at hSingle
    have hPoint : 1 ≤ shortage z := by dsimp [shortage]; omega
    exact hPoint.trans hSingle
  exact ⟨hDeficit, hShortage⟩

/-- A seven-spoke ninth is low-good in the paired-mark branch.
An ordinary nonbare low append leads to a width-six terminal whose
deficit and shortage exceed its marked budget. -/
theorem paired_r_low_good
    {I H M : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hM : M.card = 2) (hMH : M ⊆ H) (hX : x ∈ H \ M)
    (hI : I.card = 9) (hOldHigh : (I ∩ H).card = 2)
    (hOld : ∀ z, z ∈ I ↔ Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hMarkGrade : ∀ z ∈ M, bareDegree G z = 9)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 7)
    (hNoT : ∀ z ∈ H \ M, bareDegree G z = 10 → bareContacts G (univ \ H) z ≤ 6)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hSelected : ∀ K : Finset (Fin n), G.IsIndepSet K → ((K ∩ H) ∩ M).card ≤ 1)
    (hFloor : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    ∀ y, y ∉ H → G.Adj x y → Bare G x y := by
  classical
  intro y hyLow hxy
  by_contra hyNot
  have hyI : y ∉ I := fun hy => hyNot ((hOld y).mp hy)
  have hAppendInd : G.IsIndepSet ((insert y I : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv hne huv
    simp only [mem_coe] at hu hv
    rcases mem_insert.mp hu with huy | hu <;> rcases mem_insert.mp hv with hvy | hv
    · exact hne (huy.trans hvy.symm)
    · exact ((hOld v).mp hv).2 ⟨y, hxy.symm, huy ▸ huv⟩
    · exact ((hOld u).mp hu).2 ⟨y, hxy.symm, hvy ▸ huv.symm⟩
    · exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  have hAppend : OrdinaryEnlargementStep G I (insert y I) := by
    have hEmpty : I \ insert y I = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (subset_insert y I)
    refine ⟨card_insert_of_notMem hyI, by simp [hEmpty], ?_⟩
    intro v hv
    simp [hEmpty] at hv
  obtain ⟨K, k, hInd, hLocal, hRest⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hAppendInd
  have hChain : OrdinaryEnlargementChain G I K (k + 1) := .step hAppend hRest
  let S := K ∩ H
  let p := ((I ∩ H) ∩ K).card
  let grade := ∑ z ∈ S, bareDegree G z
  let d := ∑ z ∈ S, (8 - bareContacts G (univ \ H) z)
  let s := ∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hKMax := hMax K hInd
  have hm : k + 1 ≤ 3 := by omega
  have hLH : insert y I ∩ H = I ∩ H := by
    ext z
    simp only [mem_inter, mem_insert]
    by_cases hzy : z = y
    · simp [hzy, hyLow]
    · simp [hzy]
  have hWidth : S.card ≤ 2 + 2 * ((k + 1) - 1) := by
    have h := enlargement_chain_high_count (H := H) hRest.toEnlargementChain
    rw [hLH, hOldHigh] at h
    change S.card + _ ≤ _ at h
    omega
  have hIWidths := card_inter_add_card_sdiff K H
  change S.card + (K \ H).card = K.card at hIWidths
  have hKLow : (K \ H).card = 9 + (k + 1) - S.card := by omega
  have hF : (if k + 1 = 1 then 63 else if k + 1 = 2 then 74 else 84) ≤
      ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h10, h11, h12⟩ := hFloor K hInd hLocal
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · simpa using h10 (by omega)
    · simpa using h11 (by omega)
    · simpa using h12 (by omega)
  obtain ⟨_, _, _, _, hRaw, hMarked⟩ :=
    terminal_high_row_budgets (mem_sdiff.mp hX).1 hH (by omega : k + 1 < I.card)
      (fun z hz => (hOld z).mp hz) hInd hChain hLow hSpokes hF
  change (if k + 1 = 1 then 63 else if k + 1 = 2 then 74 else 84) +
    (I.card - (k + 1) - 2) + _ ≤ 5 * (K \ H).card + grade at hRaw
  have hRaw' := (Nat.le_add_right _ _).trans hRaw
  rw [hI, hKLow] at hRaw'
  have hGrade : grade ≤ 10 * S.card := by
    calc
      grade ≤ ∑ _z ∈ S, (10 : Nat) := sum_le_sum
        (fun z hz => hHigh z (mem_inter.mp hz).2)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨hmEq, hSix, hGradeMinimum⟩ :=
    paired_r_raw_rank_arithmetic (by omega) hm hWidth hRaw' hGrade
  have hPick : (S ∩ M).card ≤ 1 := hSelected K hInd
  obtain ⟨hd, hs⟩ := paired_r_row_cost_lower hSix inter_subset_right hM hMH hX
    hPick hGradeMinimum hHigh hMarkGrade hMarkDegree hNonmark hNoT
  have hP : p ≤ 2 := by
    have h := card_le_card (show (I ∩ H) ∩ K ⊆ I ∩ H from inter_subset_left)
    simpa [p, hOldHigh] using h
  change (if k + 1 = 1 then 63 else if k + 1 = 2 then 74 else 84) +
    (I.card - (k + 1) - p) + d + s ≤ 5 * K.card + 28 + S.card at hMarked
  have hK12 : K.card = 12 := by omega
  have hBudget : 84 + (6 - p) + d + s ≤ 94 := by
    simpa [hmEq, hI, hK12, hSix] using hMarked
  exact paired_r_marked_rank_arithmetic hP hPick hd hs hBudget

end Erdos151.PairedEightSpoke

namespace Erdos151.PairedEightSpoke

open Finset SimpleGraph

/-- The two paired marks are impossible under the order-67 grade, spoke,
and local packing hypotheses. The centered terminals are constructed by
ordinary enlargement in the ambient graph. -/
theorem paired_eight_spoke_highs_impossible
    {n : Nat} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)} {a b : Fin n}
    (hH : H.card = 14) (ha : a ∈ H) (hb : b ∈ H) (hPair : Bare G a b)
    (hMarkGrade : ∀ z ∈ ({a, b} : Finset (Fin n)), bareDegree G z = 9)
    (hMarkSpokes : ∀ z ∈ ({a, b} : Finset (Fin n)), bareContacts G (univ \ H) z = 8)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ {a, b}, bareContacts G (univ \ H) z ≤ 7)
    (hTen : ∃ z ∈ H \ {a, b}, bareDegree G z = 10)
    (hIndMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hLocalFloor : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      ∀ j : Nat, K.card = 9 + j →
      pairedLeafFloor j ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) : False := by
  classical
  let M : Finset (Fin n) := {a, b}
  let N (x : Fin n) := univ.filter (Bare G x)
  have hMSub : M ⊆ H := by
    intro z hz
    simp only [M, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have hMCard : M.card = 2 := by simp [M, hPair.1.ne]
  have hBareReverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm, fun ⟨z, hx, hy⟩ => h.2 ⟨z, hy, hx⟩⟩
  have hNOld (x z : Fin n) (hz : z ∈ N x) : Bare G x z := (mem_filter.mp hz).2
  have hNSize (x : Fin n) : (N x).card = bareDegree G x := rfl
  have hNLow (x : Fin n) : (N x \ H).card = bareContacts G (univ \ H) x := by
    apply congrArg Finset.card
    ext z
    simp only [N, mem_sdiff, mem_filter, mem_univ, true_and]
    tauto
  have hNHigh (x : Fin n) : (N x ∩ H).card = bareContacts G H x := by
    apply congrArg Finset.card
    ext z
    simp only [N, mem_inter, mem_filter, mem_univ, true_and, and_comm]
  have hNInd (x : Fin n) : G.IsIndepSet (N x) := by
    intro u hu v hv _ huv
    exact (hNOld x u hu).2 ⟨v, (hNOld x v hv).1.symm, huv.symm⟩
  have hMarkHighEq (x : Fin n) (hx : x ∈ M) : (N x ∩ H).card = 1 := by
    have hParts := card_inter_add_card_sdiff (N x) H
    rw [hNSize x, hNLow x, hMarkGrade x hx, hMarkSpokes x hx] at hParts
    omega
  have hMarkHigh (x : Fin n) (hx : x ∈ M) : bareContacts G H x ≤ 1 := by
    rw [← hNHigh, hMarkHighEq x hx]
  have hMate (x y : Fin n) (hx : x ∈ M) (hy : y ∈ H) (hxy : Bare G x y) :
      N x ∩ H = {y} := by
    have hSub : ({y} : Finset (Fin n)) ⊆ N x ∩ H := singleton_subset_iff.mpr
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy⟩, hy⟩)
    exact (eq_of_subset_of_card_le hSub (by simp [hMarkHighEq x hx])).symm
  have haM : a ∈ M := by simp [M]
  have hbM : b ∈ M := by simp [M]
  have hMateA := hMate a b haM hb hPair
  have hMateB := hMate b a hbM ha (hBareReverse hPair)
  have hNoMarkContact : ∀ z ∈ H \ M, ¬ Bare G z a ∧ ¬ Bare G z b := by
    intro z hz
    obtain ⟨hzH, hzNot⟩ := mem_sdiff.mp hz
    constructor
    · intro hza
      have hMem : z ∈ N a ∩ H := mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hBareReverse hza⟩, hzH⟩
      rw [hMateA] at hMem
      exact hzNot ((mem_singleton.mp hMem) ▸ hbM)
    · intro hzb
      have hMem : z ∈ N b ∩ H := mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hBareReverse hzb⟩, hzH⟩
      rw [hMateB] at hMem
      exact hzNot ((mem_singleton.mp hMem) ▸ haM)
  have hSelected (K : Finset (Fin n)) (hK : G.IsIndepSet K) :
      ((K ∩ H) ∩ M).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hxK := (mem_inter.mp (mem_inter.mp hx).1).1
    have hyK := (mem_inter.mp (mem_inter.mp hy).1).1
    have hxM := (mem_inter.mp hx).2
    have hyM := (mem_inter.mp hy).2
    simp only [M, mem_insert, mem_singleton] at hxM hyM
    rcases hxM with rfl | rfl <;> rcases hyM with rfl | rfl
    · rfl
    · exact (hK hxK hyK hPair.1.ne hPair.1).elim
    · exact (hK hyK hxK hPair.1.ne hPair.1).elim
    · rfl
  have hTenFloors (K : Finset (Fin n)) (hInd : G.IsIndepSet K) (hK : OrdinaryLocal G K) :
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hLocalFloor K hInd hK 1 h
    · intro h
      exact hLocalFloor K hInd hK 2 h
    · intro h
      exact hLocalFloor K hInd hK 3 h
  have hNoTenSeven : ∀ z ∈ H \ M, bareDegree G z = 10 →
      bareContacts G (univ \ H) z ≤ 6 := by
    intro z hz hzTen
    have hSeven := hNonmark z hz
    by_contra hNot
    have hzSpokes : bareContacts G (univ \ H) z = 7 := by omega
    obtain ⟨K, m, hK, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements (hNInd z)
    have hRank := at_most_two_mark_ten_seven_terminal_ranks (M := M)
      hH hMCard.le hMSub (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
      ((hNSize z).trans hzTen) ((hNLow z).trans hzSpokes) (hNOld z)
      hChain hK (hIndMax K hK) hLow hHigh (fun x hx => (hMarkGrade x hx).le)
      hMarkHigh hSpokes hNonmark (hTenFloors K hK hLocal)
    obtain ⟨_, _, _, _, hChosen, _, _⟩ := hRank
    have hBound := hSelected K hK
    omega
  have hLowGood : ∀ z ∈ H \ M,
      ((bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
       (bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7)) →
      ∀ l ∉ H, G.Adj z l → Bare G z l := by
    intro z hz hType
    have hOld : ∀ y, y ∈ N z ↔ Bare G z y := by simp [N]
    have hParts := card_inter_add_card_sdiff (N z) H
    rw [hNSize, hNLow] at hParts
    rcases hType with ⟨hGrade, hSpoke⟩ | ⟨hGrade, hSpoke⟩
    · have hWidth : (N z ∩ H).card ≤ 4 := by omega
      apply paired_d_low_good (mem_sdiff.mp hz).1 ((hNSize z).trans hGrade)
        hWidth hOld hHigh hLow hIndMax
      intro K hInd hLocal hSize
      rcases hSize with hXI | hXII
      · simpa [hXI, pairedLeafFloor] using hLocalFloor K hInd hLocal 2 hXI
      · simpa [hXII, pairedLeafFloor] using hLocalFloor K hInd hLocal 3 hXII
    · have hWidth : (N z ∩ H).card = 2 := by omega
      exact paired_r_low_good hH hMCard hMSub hz ((hNSize z).trans hGrade)
        hWidth hOld hHigh hLow hMarkGrade hMarkHigh hSpokes hNonmark hNoTenSeven
        hIndMax hSelected hTenFloors
  have hNoSixSpokeCore : (∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 6) →
      ∀ z ∈ H \ M, bareDegree G z = 10 → bareContacts G (univ \ H) z = 6 → False := by
    intro hAll z hz hzTen hzSpokes
    obtain ⟨K, m, hK, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements (hNInd z)
    exact paired_d_terminal_impossible hH hMCard hMSub (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
      ((hNSize z).trans hzTen) ((hNLow z).trans hzSpokes) (hNOld z)
      hChain hK (hIndMax K hK) hLow hHigh hMarkHigh hSpokes hAll
      (hSelected K hK) (hTenFloors K hK hLocal)
  obtain ⟨K, m, hK, hKLocal, hKChain⟩ := exists_ordinary_local_after_adjacency_enlargements (hNInd a)
  obtain ⟨L, k, hL, hLLocal, hLChain⟩ := exists_ordinary_local_after_adjacency_enlargements (hNInd b)
  have hNineA := (hNSize a).trans (hMarkGrade a haM)
  have hNineB := (hNSize b).trans (hMarkGrade b hbM)
  have hSizeK := (enlargement_chain_bounds hKChain.toEnlargementChain).1
  have hSizeL := (enlargement_chain_bounds hLChain.toEnlargementChain).1
  rw [hNineA] at hSizeK
  rw [hNineB] at hSizeL
  exact paired_leaf_endpoints_forbidden hH ha hb hPair hNineA hNineB hMateA hMateB
    (hNOld a) (hNOld b) hKChain hLChain hK hL (hIndMax K hK) (hIndMax L hL)
    hLow hHigh (hMarkGrade a haM) (hMarkGrade b hbM) hSpokes hNonmark
    hNoTenSeven hNoMarkContact hTen hNoSixSpokeCore hLowGood
    (hLocalFloor K hK hKLocal m hSizeK) (hLocalFloor L hL hLLocal k hSizeL)

end Erdos151.PairedEightSpoke

open Finset SimpleGraph Erdos151.PairedEightSpoke in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2.H1 := by
  classical
  intro n G
  dsimp only
  intro H a b hH ha hb hPair hMarkGrade hMarkSpokes hLow hHigh hSpokes
    hNonmark hTen hIndMax hLocalFloor
  have contacts_eq (K : Finset (Fin n)) (x : Fin n)
      (d : DecidablePred (fun y => G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y)) :
      (@Finset.filter _ _ d K).card = bareContacts G K x := by
    unfold bareContacts
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter, Bare]
  simp only [contacts_eq] at hMarkGrade hMarkSpokes hLow hHigh hSpokes hNonmark hTen hLocalFloor
  exact paired_eight_spoke_highs_impossible hH ha hb hPair hMarkGrade hMarkSpokes hLow
    hHigh hSpokes hNonmark hTen hIndMax hLocalFloor
