import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1

/-!
Remove the stars at two opposite vertices of the unique chordless square.
In the graph left behind each former neighborhood is an open packing, and
their intersection consists of the other two corners. Two new packings
may share one point. In particular their sizes can be traded against
each other. The residual problem concerns only square-free graphs with
two isolated vertices where even joint optimization loses one edge.
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1_H1_R2
open Filter Finset SimpleGraph
open OMA.R_Erdos60_erdos_60_variants_two_copies_R4

/-- A finite construction. Attach both isolated vertices to new packings. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) (b d : Fin n), b ≠ d →
    (∀ z, ¬ D.Adj b z) → (∀ z, ¬ D.Adj d z) →
    (∀ u v x y, u ≠ v → D.Adj u x → D.Adj v x → D.Adj u y → D.Adj v y → x = y) →
    let pack (P : Finset (Fin n)) := b ∉ P ∧ d ∉ P ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z, D.Adj x z → ¬ D.Adj y z
    ∀ P Q, pack P → pack Q → (P ∩ Q).card ≤ 1 →
      ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧
        D.edgeSet.ncard + P.card + Q.card = F.edgeSet.ncard

/-- It remains to bound the edge count in a square-free core when
    a two-point overlap beats every allowed pair of packings. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (D : SimpleGraph (Fin n)) (b d : Fin n), b ≠ d →
    (∀ z, ¬ D.Adj b z) → (∀ z, ¬ D.Adj d z) →
    (∀ u v x y, u ≠ v → D.Adj u x → D.Adj v x → D.Adj u y → D.Adj v y → x = y) →
    let pack (P : Finset (Fin n)) := b ∉ P ∧ d ∉ P ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z, D.Adj x z → ¬ D.Adj y z
    ∀ S T, pack S → pack T → 3 ≤ S.card → 3 ≤ T.card → (S ∩ T).card = 2 →
      (∀ x ∈ S ∩ T, ∀ y ∈ S ∩ T, ¬ D.Adj x y) →
      (∀ x ∈ S ∩ T, ∃ z, D.Adj x z) →
      (∀ P Q, pack P → pack Q → (P ∩ Q).card ≤ 1 →
        P.card + Q.card < S.card + T.card) →
      ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧
        D.edgeSet.ncard + S.card + T.card ≤ F.edgeSet.ncard

/- Deleting the edges at one end of a pair of codegree two
    removes at least one of the four ordered diagonal contributions. -/
set_option maxHeartbeats 1200000 in
theorem cut_unique {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u, ∑ v : {v : Fin n // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.val) = 2 then 1 else 0) = 4)
    {b d : Fin n} (bd : b ≠ d) (two : Fintype.card (G.commonNeighbors b d) = 2) :
    let A := G.deleteIncidenceSet b
    ∀ u v x y, u ≠ v → A.Adj u x → A.Adj v x → A.Adj u y → A.Adj v y → x = y := by
  classical
  let A := G.deleteIncidenceSet b
  let w (u v : Fin n) := (Fintype.card (A.commonNeighbors u v)).choose 2
  let t (u v : Fin n) := if Fintype.card (G.commonNeighbors u v) = 2 then 1 else 0
  have le (u v : Fin n) (ne : u ≠ v) : w u v ≤ t u v := by
    let f : A.commonNeighbors u v → G.commonNeighbors u v :=
      fun z => ⟨z.val, G.deleteIncidenceSet_le b z.property.1,
        G.deleteIncidenceSet_le b z.property.2⟩
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : G.commonNeighbors u v => z.val) h)
    have k := (Fintype.card_le_of_injective f inj)
    have l := bound u v ne
    apply (Nat.choose_le_choose 2 k).trans
    dsimp [t]
    interval_cases Fintype.card (G.commonNeighbors u v) <;> decide
  have empty : IsEmpty (A.commonNeighbors b d) :=
    ⟨fun z => (deleteIncidenceSet_adj.mp z.property.1).2.1 rfl⟩
  have lt : w b d < t b d := by
    dsimp only [w, t]
    rw [Fintype.card_eq_zero_iff.mpr empty, two]
    decide
  have budget : (∑ u, ∑ v : {v : Fin n // v ≠ u}, w u v.val) < 4 := by
    rw [← four]
    refine sum_lt_sum (fun u _ => sum_le_sum (fun v _ => le u v.val v.property.symm)) ?_
    exact ⟨b, mem_univ _, sum_lt_sum (fun v _ => le b v.val v.property.symm)
      ⟨⟨d, bd.symm⟩, mem_univ _, lt⟩⟩
  have count : 4 * A.copyCount (cycleGraph 4) =
      ∑ u, ∑ v : {v : Fin n // v ≠ u}, w u v.val := count_codegrees A
  have zero := Finset.sum_eq_zero_iff_of_nonneg
    (fun (u : Fin n) (_ : u ∈ univ) => Nat.zero_le
      (∑ v : {v : Fin n // v ≠ u}, w u v.val))
  intro _ u v x y ne ux vx uy vy
  have row := zero.mp (by omega) u (mem_univ _)
  have entry : w u v = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (a : {j : Fin n // j ≠ u}) (_ : a ∈ univ) => Nat.zero_le (w u a.val))).mp
      row ⟨v, ne.symm⟩ (mem_univ _)
  have small : Fintype.card (A.commonNeighbors u v) ≤ 1 := by
    by_contra! big
    have pos : 1 ≤ w u v := Nat.choose_le_choose 2
      (show 2 ≤ Fintype.card (A.commonNeighbors u v) by omega)
    omega
  exact congrArg Subtype.val (Fintype.card_le_one_iff.mp small ⟨x, ux, vx⟩ ⟨y, uy, vy⟩)

lemma edge_balance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (b : Fin n) :
    (G.deleteIncidenceSet b).edgeSet.ncard + G.degree b = G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change (G.deleteIncidenceSet b).edgeFinset.card + G.degree b = G.edgeFinset.card
  rw [card_edgeFinset_deleteIncidenceSet, Nat.sub_add_cancel (G.degree_le_card_edgeFinset b)]

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1.H1 := by
  intro attach hard
  filter_upwards [hard] with n limit
  intro G inst c bound four chord high
  classical
  have existsPair : ∃ b d, b ≠ d ∧ c b d = 2 := by
    by_contra! no
    have zero : (∑ u, ∑ v : {v : Fin n // v ≠ u}, if c u v.val = 2 then 1 else 0) = 0 :=
      sum_eq_zero fun u _ => sum_eq_zero fun v _ => if_neg (no u v.val v.property.symm)
    omega
  obtain ⟨b, d, bd, two⟩ := existsPair
  have non := chord b d bd two
  have rev : c d b = 2 := (Fintype.card_congr
    (Equiv.setCongr (G.commonNeighbors_symm d b))).trans two
  let A := G.deleteIncidenceSet b
  let B := G.deleteIncidenceSet d
  let D := A.deleteIncidenceSet d
  let S := G.neighborFinset b
  let T := G.neighborFinset d
  have sm (x) : x ∈ S ↔ G.Adj b x := G.mem_neighborFinset b x
  have tm (x) : x ∈ T ↔ G.Adj d x := G.mem_neighborFinset d x
  have inS : b ∉ S := fun h => G.irrefl ((sm b).mp h)
  have inT : d ∉ T := fun h => G.irrefl ((tm d).mp h)
  have ds : d ∉ S := fun h => non ((sm d).mp h)
  have bt : b ∉ T := fun h => non ((tm b).mp h).symm
  have acard : (S ∩ T).card = 2 := by
    have e : S ∩ T = (G.commonNeighbors b d).toFinset := by
      ext x
      simp only [mem_inter, sm, tm, Set.mem_toFinset, mem_commonNeighbors]
    rw [e, Set.toFinset_card]
    exact two
  have diag (x) (hx : x ∈ S ∩ T) : G.Adj b x ∧ G.Adj d x :=
    ⟨(sm x).mp (mem_inter.mp hx).1, (tm x).mp (mem_inter.mp hx).2⟩
  have dual (x y) (hx : x ∈ S ∩ T) (hy : y ∈ S ∩ T) (ne : x ≠ y) : c x y = 2 := by
    apply le_antisymm (bound x y ne)
    by_contra! lt
    have low : Fintype.card (G.commonNeighbors x y) ≤ 1 := Nat.le_of_lt_succ lt
    exact bd (congrArg Subtype.val (Fintype.card_le_one_iff.mp low
      ⟨b, (diag x hx).1.symm, (diag y hy).1.symm⟩
      ⟨d, (diag x hx).2.symm, (diag y hy).2.symm⟩))
  obtain ⟨a, ha, e, he, ae⟩ := Finset.one_lt_card.mp
    (show 1 < (S ∩ T).card by omega)
  have cross := dual a e ha he ae
  have bigS : 3 ≤ S.card := by
    have h := high a b e ae cross (diag a ha).1.symm (diag e he).1.symm
    have lo := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
    have hs : S.card = G.degree b := G.card_neighborFinset_eq_degree b
    omega
  have bigT : 3 ≤ T.card := by
    have h := high a d e ae cross (diag a ha).2.symm (diag e he).2.symm
    have lo := card_le_card (inter_subset_right (s₁ := S) (s₂ := T))
    have ht : T.card = G.degree d := G.card_neighborFinset_eq_degree d
    omega
  have ab := cut_unique G bound four bd two
  have ad := cut_unique G bound four bd.symm rev
  have da : D ≤ A := A.deleteIncidenceSet_le d
  have db : D ≤ B := by
    intro x y h
    obtain ⟨k, i, j⟩ := deleteIncidenceSet_adj.mp h
    exact deleteIncidenceSet_adj.mpr ⟨G.deleteIncidenceSet_le b k, i, j⟩
  have isoB (z) : ¬ D.Adj b z := fun h => (deleteIncidenceSet_adj.mp (da h)).2.1 rfl
  have isoD (z) : ¬ D.Adj d z := fun h => (deleteIncidenceSet_adj.mp h).2.1 rfl
  have unique (u v x y) (ne : u ≠ v) (h : D.Adj u x) (i : D.Adj v x)
      (j : D.Adj u y) (k : D.Adj v y) : x = y :=
    ab u v x y ne (da h) (da i) (da j) (da k)
  let pack (P : Finset (Fin n)) := b ∉ P ∧ d ∉ P ∧
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z, D.Adj x z → ¬ D.Adj y z
  have ps : pack S := by
    refine ⟨inS, ds, ?_⟩
    intro x hx y hy ne z xz yz
    have lift (w) (hw : w ∈ S) : B.Adj w b :=
      deleteIncidenceSet_adj.mpr ⟨((sm w).mp hw).symm, ne_of_mem_of_not_mem hw ds, bd⟩
    exact isoB x ((ad x y b z ne (lift x hx) (lift y hy) (db xz) (db yz)).symm ▸ xz.symm)
  have pt : pack T := by
    refine ⟨bt, inT, ?_⟩
    intro x hx y hy ne z xz yz
    have lift (w) (hw : w ∈ T) : A.Adj w d :=
      deleteIncidenceSet_adj.mpr ⟨((tm w).mp hw).symm, ne_of_mem_of_not_mem hw bt, bd.symm⟩
    exact isoD x ((ab x y d z ne (lift x hx) (lift y hy) (da xz) (da yz)).symm ▸ xz.symm)
  have plain (x) (hx : x ∈ S ∩ T) (y) (hy : y ∈ S ∩ T) : ¬ D.Adj x y :=
    fun h => chord x y h.ne (dual x y hx hy h.ne) (G.deleteIncidenceSet_le b (da h))
  have live (x) (hx : x ∈ S ∩ T) : ∃ z, D.Adj x z := by
    obtain ⟨bx, dx⟩ := diag x hx
    have h := high b x d bd two bx dx
    by_contra! none
    have eq : G.neighborFinset x = {b, d} := by
      ext z
      rw [mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · intro hz
        by_contra! p
        exact none z (deleteIncidenceSet_adj.mpr
          ⟨deleteIncidenceSet_adj.mpr ⟨hz, bx.ne.symm, p.1⟩, dx.ne.symm, p.2⟩)
      · rintro (rfl | rfl)
        · exact bx.symm
        · exact dx.symm
    apply h
    rw [← G.card_neighborFinset_eq_degree, eq]
    simp [bd]
  have bal : D.edgeSet.ncard + S.card + T.card = G.edgeSet.ncard := by
    have td : A.neighborFinset d = T := by
      ext z
      rw [mem_neighborFinset, tm, deleteIncidenceSet_adj]
      exact ⟨fun h => h.1, fun h => ⟨h, bd.symm, fun q => non (q ▸ h.symm)⟩⟩
    have ts : T.card = A.degree d := td ▸ A.card_neighborFinset_eq_degree d
    have ss : S.card = G.degree b := G.card_neighborFinset_eq_degree b
    rw [ss, ts, add_right_comm, show D.edgeSet.ncard + A.degree d = A.edgeSet.ncard from
      edge_balance A d, show A.edgeSet.ncard + G.degree b = G.edgeSet.ncard from edge_balance G b]
  by_cases imp : ∃ P Q, pack P ∧ pack Q ∧ (P ∩ Q).card ≤ 1 ∧ S.card + T.card ≤ P.card + Q.card
  · obtain ⟨P, Q, p, q, h, k⟩ := imp
    obtain ⟨F, good, hf⟩ := attach n D b d bd isoB isoD unique P Q p q h
    exact ⟨F, good, by omega⟩
  · rw [← bal]
    exact limit D b d bd isoB isoD unique S T ps pt bigS bigT acard plain live
      (fun P Q p q h => lt_of_not_ge (fun k => imp ⟨P, Q, p, q, h, k⟩))

end OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1_H1_R2
