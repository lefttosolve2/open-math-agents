import OMAReductions.R_wp_gilbert_pollak_conjecture_R1_H1_R1

/-
Six or seven terminals in the plane

The four remaining inequalities are stated first. Each uses eleven
nonnegative real lengths and three balanced unit vectors. Only two laws
of the terminal cost are needed, an upper bound on a pair and an upper
bound on the union of two intersecting sets.

Here is how to use the reduction. For a given set P compare the cost F
on its terminals with the infimum S over all finite supersets. Extract
a tree of trivalent junctions from a connected graph, allowing zero
lengths. Compactness gives a minimum in each shape. If a terminal lies
on a junction, cut there and use induction. If junctions coalesce,
varying the junction gives four unit directions with impossible pairwise
inner products. All remaining junctions are balanced. In the plane one
incident direction then determines the unordered pair of other directions.
After exchanging the two sides of the tree there are four cases. Repeating
a terminal at zero cost brings smaller trees under the same estimates.

The proof uses the walk bounds from the parent reduction by @dzako.
The four terminal and five terminal arguments by @thehalvo supplied the
starting point for the graph and variation lemmas.
-/

noncomputable section
open scoped Classical
open OMA.S_wp_gilbert_pollak_conjecture
open OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1 (walk_dist_le_sum_darts sum_darts_le_treeLength)
namespace OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1_H4_R1

/-- The three terminal pairs. Two pairs meet the central junction directly,
and the remaining pair lies beyond one more junction. -/
def H1 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ,
  (∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b) →
  (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B) →
  ∀ w U V W : (EuclideanSpace ℝ (Fin 2)), ‖U‖ = 1 → ‖V‖ = 1 → ‖W‖ = 1 → U + V + W = 0 →
  ∀ pa pb pc pd pe pf pg px py pz pt : ℝ,
  0 ≤ pa → 0 ≤ pb → 0 ≤ pc → 0 ≤ pd → 0 ≤ pe → 0 ≤ pf → 0 ≤ pg → 0 ≤ px → 0 ≤ py → 0 ≤ pz → 0 ≤ pt →
  let x := w + px • U
  let y := w + py • V
  let t := w + pt • W
  let z := t + pz • (-U)
  let g := t + pg • (-V)
  let a := x + pa • (-V)
  let b := x + pb • (-W)
  let c := y + pc • (-W)
  let d := y + pd • (-U)
  let e := z + pe • V
  let f := z + pf • W
  Real.sqrt 3 * F ({a,b} ∪ {c,d} ∪ {e,f} ∪ {g}) ≤
    2 * (pa + pb + pc + pd + pe + pf + pg + px + py + pz + pt)

/-- A chain of five junctions with the two end branches in directions
negative V and negative U. -/
def H2 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ,
  (∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b) →
  (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B) →
  ∀ w U V W : (EuclideanSpace ℝ (Fin 2)), ‖U‖ = 1 → ‖V‖ = 1 → ‖W‖ = 1 → U + V + W = 0 →
  ∀ pa pb pc pd pe pf pg px py pz pt : ℝ,
  0 ≤ pa → 0 ≤ pb → 0 ≤ pc → 0 ≤ pd → 0 ≤ pe → 0 ≤ pf → 0 ≤ pg → 0 ≤ px → 0 ≤ py → 0 ≤ pz → 0 ≤ pt →
  let z := w + pz • U
  let t := w + pt • V
  let g := w + pg • W
  let x := z + px • (-V)
  let e := z + pe • (-W)
  let y := t + py • (-U)
  let f := t + pf • (-W)
  let a := x + pa • U
  let b := x + pb • W
  let c := y + pc • V
  let d := y + pd • W
  Real.sqrt 3 * F ({a,b} ∪ {c,d} ∪ {e} ∪ {f} ∪ {g}) ≤
    2 * (pa + pb + pc + pd + pe + pf + pg + px + py + pz + pt)

/-- The mixed chain, with end branches in directions negative V and negative W. -/
def H3 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ,
  (∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b) →
  (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B) →
  ∀ w U V W : (EuclideanSpace ℝ (Fin 2)), ‖U‖ = 1 → ‖V‖ = 1 → ‖W‖ = 1 → U + V + W = 0 →
  ∀ pa pb pc pd pe pf pg px py pz pt : ℝ,
  0 ≤ pa → 0 ≤ pb → 0 ≤ pc → 0 ≤ pd → 0 ≤ pe → 0 ≤ pf → 0 ≤ pg → 0 ≤ px → 0 ≤ py → 0 ≤ pz → 0 ≤ pt →
  let z := w + pz • U
  let t := w + pt • V
  let g := w + pg • W
  let x := z + px • (-V)
  let e := z + pe • (-W)
  let y := t + py • (-W)
  let f := t + pf • (-U)
  let a := x + pa • U
  let b := x + pb • W
  let c := y + pc • V
  let d := y + pd • U
  Real.sqrt 3 * F ({a,b} ∪ {c,d} ∪ {e} ∪ {f} ∪ {g}) ≤
    2 * (pa + pb + pc + pd + pe + pf + pg + px + py + pz + pt)

/-- The chain with both end branches in direction negative W. -/
def H4 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ,
  (∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b) →
  (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B) →
  ∀ w U V W : (EuclideanSpace ℝ (Fin 2)), ‖U‖ = 1 → ‖V‖ = 1 → ‖W‖ = 1 → U + V + W = 0 →
  ∀ pa pb pc pd pe pf pg px py pz pt : ℝ,
  0 ≤ pa → 0 ≤ pb → 0 ≤ pc → 0 ≤ pd → 0 ≤ pe → 0 ≤ pf → 0 ≤ pg → 0 ≤ px → 0 ≤ py → 0 ≤ pz → 0 ≤ pt →
  let z := w + pz • U
  let t := w + pt • V
  let g := w + pg • W
  let x := z + px • (-W)
  let e := z + pe • (-V)
  let y := t + py • (-W)
  let f := t + pf • (-U)
  let a := x + pa • U
  let b := x + pb • V
  let c := y + pc • V
  let d := y + pd • U
  Real.sqrt 3 * F ({a,b} ∪ {c,d} ∪ {e} ∪ {f} ∪ {g}) ≤
    2 * (pa + pb + pc + pd + pe + pf + pg + px + py + pz + pt)

/- Connect terminals in arbitrary finite supersets and control the cost of
gluing graphs. -/
section
open SimpleGraph (edge edge_adj sup_adj connected_iff_exists_forall_reachable)

variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {a b : (EuclideanSpace ℝ (Fin 2))}
lemma length_mono (G H : SimpleGraph P) (h : G ≤ H) : treeLength P G ≤ treeLength P H := by
  unfold treeLength
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => ?_) (by norm_num)
  by_cases hg : G.Adj x y
  · rw [if_pos hg,if_pos (h hg)]
  rw [if_neg hg]
  split
  · exact dist_nonneg
  · exact le_rfl

lemma length_union (G H : SimpleGraph P) :
    treeLength P (G ⊔ H) ≤ treeLength P G + treeLength P H := by
  unfold treeLength
  rw [← add_div,← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hg : G.Adj x y <;> by_cases hh : H.Adj x y <;>
    simp [sup_adj,hg,hh,dist_nonneg]

lemma length_edge (a b : P) : treeLength P (edge a b) ≤ dist a.val b.val := by
  let D := dist a.val b.val
  have h0 : 0 ≤ D := dist_nonneg
  have ht : (∑ x : P, ∑ y : P,
      ((if x = a then if y = b then D else 0 else 0) +
       (if x = b then if y = a then D else 0 else 0))) = D + D := by
    simp [Finset.sum_add_distrib,Finset.sum_ite_irrel]
  unfold treeLength
  change _ / 2 ≤ D
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_two,← ht]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split
  next h =>
    obtain ⟨h,hne⟩ := (edge_adj ..).mp h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [D,hne]
    · simp [D,hne,dist_comm]
  next =>
    split_ifs <;> simp [h0]

lemma reach_edge {G : SimpleGraph P} {x y : P} (h : edge x y ≤ G) : G.Reachable x y := by
  by_cases hh : x = y
  · subst y; exact .rfl
  exact (h ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hh⟩)).reachable

lemma length_nonneg (G : SimpleGraph P) : 0 ≤ treeLength P G := by
  unfold treeLength
  refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_) (by norm_num)
  split
  · exact dist_nonneg
  · exact le_rfl

section
variable {B : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ → Prop}
variable (desc : ∀ S D, B S D ↔
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ P → ∃ G : SimpleGraph P, treeLength P G ≤ D ∧
    ∀ x y : P, x.val ∈ S → y.val ∈ S → G.Reachable x y)
include desc

lemma make_edge (a b : (EuclideanSpace ℝ (Fin 2))) : B {a,b} (dist a b) := by
  apply (desc _ _).mpr
  intro P h
  let A : P := ⟨a,h (by simp)⟩
  let B : P := ⟨b,h (by simp)⟩
  refine ⟨SimpleGraph.edge A B,length_edge _ _,?_⟩
  have hab : (SimpleGraph.edge A B).Reachable A B := reach_edge le_rfl
  have link (x : P) (hx : x.val ∈ ({a,b} : Finset (EuclideanSpace ℝ (Fin 2)))) :
      (SimpleGraph.edge A B).Reachable A x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with he|he
    · rw [show x = A from Subtype.ext he]
    rw [show x = B from Subtype.ext he]
    exact hab
  intro x y hx hy
  exact (link x hx).symm.trans (link y hy)

lemma make_glue {S T : Finset (EuclideanSpace ℝ (Fin 2))} {D F : ℝ} (s : B S D) (t : B T F)
    (hs : a ∈ S) (ht : a ∈ T) : B (S ∪ T) (D+F) := by
  apply (desc _ _).mpr
  intro P h
  have h1 : S ⊆ P := fun _ hq => h (Finset.mem_union_left _ hq)
  have h2 : T ⊆ P := fun _ hq => h (Finset.mem_union_right _ hq)
  obtain ⟨G,hg,hu⟩ := (desc _ _).mp s P h1
  obtain ⟨H,hh,hv⟩ := (desc _ _).mp t P h2
  refine ⟨G ⊔ H,(length_union _ _).trans (add_le_add hg hh),?_⟩
  let A : P := ⟨a,h1 hs⟩
  have link (x : P) (hx : x.val ∈ S ∪ T) : (G ⊔ H).Reachable A x := by
    rcases Finset.mem_union.mp hx with he|he
    · exact (hu A x hs he).mono le_sup_left
    exact (hv A x ht he).mono le_sup_right
  intro x y hx hy
  exact (link x hx).symm.trans (link y hy)

lemma make_tree {D : ℝ} (s : B P D) (hn : P.Nonempty) :
    ∃ M : SimpleGraph P, M.IsTree ∧ treeLength P M ≤ D := by
  obtain ⟨G,hg,h⟩ := (desc _ _).mp s P (Finset.Subset.refl _)
  obtain ⟨x,hx⟩ := hn
  have hc : G.Connected :=
    (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨x,hx⟩,fun y => h _ y hx y.property⟩
  obtain ⟨M,hM,ht⟩ := hc.exists_isTree_le
  exact ⟨M,ht,(length_mono _ _ hM).trans hg⟩

lemma make_some (S : Finset (EuclideanSpace ℝ (Fin 2))) (hn : S.Nonempty) : ∃ L, B S L := by
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert b S _ ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨a,ha⟩ := hS
      obtain ⟨D,hD⟩ := ih ⟨a,ha⟩
      have hh := make_glue desc hD (make_edge desc a b) ha (by simp)
      rw [show S ∪ {a,b} = insert b S by
        ext z; simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
        constructor
        · rintro (h|rfl|rfl)
          · exact .inr h
          · exact .inr ha
          · exact .inl rfl
        rintro (h|h)
        · exact .inr (.inr h)
        exact .inl h] at hh
      exact ⟨_,hh⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    refine ⟨0,?_⟩
    simpa using make_edge desc b b

end

end

section
lemma inf_sum {X Y : Set ℝ} (hx : X.Nonempty) (hy : Y.Nonempty)
    {v : ℝ} (h : ∀ x ∈ X, ∀ y ∈ Y, v ≤ x+y) : v ≤ sInf X + sInf Y := by
  apply sub_le_iff_le_add.mp
  apply le_csInf hx
  intro x hxx
  apply sub_le_iff_le_add.mpr
  apply sub_le_iff_le_add'.mp
  exact le_csInf hy fun y hyy => sub_le_iff_le_add'.mpr (h x hxx y hyy)

/-- An upper bound for the cost of connecting terminal sets. It is
subadditive on intersecting sets and is realized or improved by a tree. -/
lemma terminal_cost :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ, (∀ A, 0 ≤ F A) ∧
      (∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b) ∧
      (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B) ∧
      ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.Nonempty → ∃ T : SimpleGraph A, T.IsTree ∧ treeLength A T ≤ F A := by
  let B : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ → Prop := fun S D =>
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ P → ∃ G : SimpleGraph P, treeLength P G ≤ D ∧
      ∀ x y : P, x.val ∈ S → y.val ∈ S → G.Reachable x y
  have desc : ∀ S D, B S D ↔
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ P → ∃ G : SimpleGraph P, treeLength P G ≤ D ∧
        ∀ x y : P, x.val ∈ S → y.val ∈ S → G.Reachable x y := fun _ _ => Iff.rfl
  let F := fun P => sInf {D | B P D}
  have pos (P) (D) (h : B P D) : 0 ≤ D := by
    obtain ⟨G,hg,_⟩ := h P (Finset.Subset.refl _)
    exact (length_nonneg G).trans hg
  have upper {P} {D} (h : B P D) : F P ≤ D :=
    csInf_le ⟨0,fun D hD => pos P D hD⟩ h
  refine ⟨F,fun P => Real.sInf_nonneg (pos P),fun a b => upper (make_edge desc a b),?_,?_⟩
  · intro A C x ha hc
    refine inf_sum (make_some desc A ⟨x,ha⟩) (make_some desc C ⟨x,hc⟩) ?_
    intro D hD D' hD'
    exact upper (make_glue desc hD hD' ha hc)
  intro A hn
  let _ : Fintype (SimpleGraph A) := Fintype.ofFinite _
  let U := (Finset.univ : Finset (SimpleGraph A)).filter fun G => G.IsTree
  obtain ⟨D,hD⟩ := make_some desc A hn
  obtain ⟨T,hT,_⟩ := make_tree desc hD hn
  obtain ⟨M,hM,hmin⟩ := U.exists_min_image (treeLength A)
    ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩⟩
  refine ⟨M,(Finset.mem_filter.mp hM).2,le_csInf ⟨D,hD⟩ ?_⟩
  intro L hL
  obtain ⟨N,hN,hb⟩ := make_tree desc hL hn
  exact (hmin N (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hN⟩)).trans hb

/-- Permit arbitrary extra junctions. The last property passes lower
bounds on lengths of connected graphs through the infimum. -/
lemma free_cost (F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ) (pos : ∀ A, 0 ≤ F A)
    (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b)
    (join : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B)
    (tree : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.Nonempty → ∃ T : SimpleGraph A, T.IsTree ∧ treeLength A T ≤ F A) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ, (∀ a b : (EuclideanSpace ℝ (Fin 2)), S {a,b} ≤ dist a b) ∧
      (∀ A B C : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B ∪ C → ∀ x ∈ B, x ∈ C → S A ≤ S B + S C) ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → ∀ L : ℝ,
        (∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q → ∀ G : SimpleGraph Q, G.Connected → L ≤ treeLength Q G) →
        L ≤ S P := by
  let U := fun P : Finset (EuclideanSpace ℝ (Fin 2)) => {L : ℝ | ∃ Q, P ⊆ Q ∧ L = F Q}
  let S := fun P => sInf (U P)
  have hn (P) : (U P).Nonempty := ⟨F P,P,Finset.Subset.refl _,rfl⟩
  have upper {P Q} (h : P ⊆ Q) : S P ≤ F Q := by
    apply csInf_le _ (show F Q ∈ U P from ⟨Q,h,rfl⟩)
    refine ⟨0,?_⟩
    rintro _ ⟨W,_,rfl⟩
    exact pos W
  refine ⟨S,fun a b => (upper (Finset.Subset.refl _)).trans (pair a b),?_,?_⟩
  · intro P A B hp x ha hb
    apply inf_sum (hn A) (hn B)
    rintro _ ⟨C,hc,rfl⟩ _ ⟨D,hd,rfl⟩
    exact (upper (hp.trans (Finset.union_subset_union hc hd))).trans (join C D x (hc ha) (hd hb))
  intro P hP L hl
  apply le_csInf (hn P)
  rintro _ ⟨Q,hq,rfl⟩
  obtain ⟨G,hg,hb⟩ := tree Q (hP.mono hq)
  exact (hl Q hq G hg.connected).trans hb

end

/- Add one terminal at a time. Its first meeting with the old walks splits a
single walk in two. Empty walks allow junctions to coincide. -/
section
open SimpleGraph (Walk Dart)

section
variable {V : Type} {T : SimpleGraph V}

/-- Join a new point to a nonempty set without using any edge internal to the set. -/
lemma first_meeting (hT : T.Connected) (u : V) (S : Finset V) (hne : S.Nonempty) :
    ∃ w ∈ S, ∃ p : T.Walk u w, p.edges.Nodup ∧
      ∀ a b : V, ∀ q : T.Walk a b, (∀ z ∈ q.support, z ∈ S) →
        p.edges.Disjoint q.edges := by
  classical
  obtain ⟨v,hv⟩ := hne
  obtain ⟨p,hp⟩ := hT.exists_isPath u v
  have hon : (S.filter (· ∈ p.support)).Nonempty :=
    ⟨v,Finset.mem_filter.mpr ⟨hv,p.end_mem_support⟩⟩
  obtain ⟨w,hw,hm,hu⟩ := p.exists_mem_support_forall_mem_support_imp_eq S hon
  refine ⟨w,hw,p.takeUntil w hm,(hp.takeUntil hm).isTrail.edges_nodup,?_⟩
  intro a b q hq e he h
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx := hu x (hq x (q.fst_mem_support_of_mem_edges h))
      ((p.takeUntil w hm).fst_mem_support_of_mem_edges he)
    have hy := hu y (hq y (q.snd_mem_support_of_mem_edges h))
      ((p.takeUntil w hm).snd_mem_support_of_mem_edges he)
    exact (q.adj_of_mem_edges h).ne (hx.trans hy.symm)

lemma edge_split [DecidableEq V] {a b x : V} (p : T.Walk a b) (hx : x ∈ p.support) :
    p.edges = (p.takeUntil x hx).edges ++ (p.dropUntil x hx).edges := by
  rw [← Walk.edges_append,p.take_spec hx]

end

variable {P Q : Finset (EuclideanSpace ℝ (Fin 2))} {T : SimpleGraph Q}

lemma arms2 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 2) :
   (∃ a b : Q,
    ∃ p1 : T.Walk a b,
    P = {a.val,b.val} ∧
    (p1.edges).Nodup) := by
  obtain ⟨i,j,_,he⟩ := Finset.card_eq_two.mp hp
  let X : Q := ⟨i,hs (by rw [he];simp)⟩
  let Y : Q := ⟨j,hs (by rw [he];simp)⟩
  obtain ⟨p,hp⟩ := ht.exists_isPath X Y
  exact ⟨X,Y,p,he,hp.isTrail.edges_nodup⟩

set_option maxHeartbeats 1600000 in
lemma expand_T2 (ht : T.Connected) {a b c : Q}
    (p1 : T.Walk a b)
    (hp : P = {c.val,a.val,b.val})
    (hn : (p1.edges).Nodup) :
   (∃ a b c x : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c x,
    P = {a.val,b.val,c.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges).Nodup) := by
  let S := (p1.support).toFinset
  obtain ⟨u,hu,s,hs,hd⟩ := first_meeting ht c S ⟨a,by simp [S]⟩
  have hN : (p1.edges ++ s.edges).Nodup := by
    refine List.nodup_append'.mpr ⟨hn,hs,?_⟩
    intro i hi his
    exact hd _ _ p1 (by intro v hv; simp [S,hv]) his hi
  simp only [S,List.mem_toFinset] at hu
  have h := hu
  · refine ⟨a,b,c,u,p1.takeUntil u h,(p1.dropUntil u h).reverse,s,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p1 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]

lemma arms3 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 3) :
   (∃ a b c x : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c x,
    P = {a.val,b.val,c.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges).Nodup) := by
  obtain ⟨i,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  have hR : R ⊆ Q := fun _ h => hs (by rw [← hi];exact Finset.mem_insert_of_mem h)
  let A : Q := ⟨i,hs (by rw [← hi];simp)⟩
  rcases arms2 ht hR hr with ⟨a,b,p1,he,hn⟩
  · exact expand_T2 ht (c:=A) p1 (by rw [← hi,he]) hn

set_option maxHeartbeats 1600000 in
lemma expand_T3 (ht : T.Connected) {a b c x d : Q}
    (p1 : T.Walk a x) (p2 : T.Walk b x) (p3 : T.Walk c x)
    (hp : P = {d.val,a.val,b.val,c.val})
    (hn : (p1.edges ++ p2.edges ++ p3.edges).Nodup) :
   (∃ a b c d x y : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk x y,
    P = {a.val,b.val,c.val,d.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges).Nodup) := by
  let S := (p1.support ++ p2.support ++ p3.support).toFinset
  obtain ⟨u,hu,s,hs,hd⟩ := first_meeting ht d S ⟨a,by simp [S]⟩
  have hN : (p1.edges ++ p2.edges ++ p3.edges ++ s.edges).Nodup := by
    refine List.nodup_append'.mpr ⟨hn,hs,?_⟩
    intro i hi his
    simp only [List.mem_append] at hi
    rcases hi with ((h|h)|h)
    · exact hd _ _ p1 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p2 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p3 (by intro v hv; simp [S,hv]) his h
  simp only [S,List.mem_toFinset,List.mem_append] at hu
  rcases hu with ((h|h)|h)
  · refine ⟨b,c,a,d,x,u,p2,p3,p1.takeUntil u h,s,(p1.dropUntil u h).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p1 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · refine ⟨a,c,b,d,x,u,p1,p3,p2.takeUntil u h,s,(p2.dropUntil u h).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p2 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · refine ⟨a,b,c,d,x,u,p1,p2,p3.takeUntil u h,s,(p3.dropUntil u h).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p3 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl

lemma arms4 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 4) :
   (∃ a b c d x y : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk x y,
    P = {a.val,b.val,c.val,d.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges).Nodup) := by
  obtain ⟨i,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  have hR : R ⊆ Q := fun _ h => hs (by rw [← hi];exact Finset.mem_insert_of_mem h)
  let A : Q := ⟨i,hs (by rw [← hi];simp)⟩
  rcases arms3 ht hR hr with ⟨a,b,c,x,p1,p2,p3,he,hn⟩
  · exact expand_T3 ht (d:=A) p1 p2 p3 (by rw [← hi,he]) hn

set_option maxHeartbeats 1600000 in
lemma expand_T4 (ht : T.Connected) {a b c d x y e : Q}
    (p1 : T.Walk a x) (p2 : T.Walk b x) (p3 : T.Walk c y) (p4 : T.Walk d y) (p5 : T.Walk x y)
    (hp : P = {e.val,a.val,b.val,c.val,d.val})
    (hn : (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges).Nodup) :
   (∃ a b c d e x y z : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk x z, ∃ p7 : T.Walk y z,
    P = {a.val,b.val,c.val,d.val,e.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges).Nodup) := by
  let S := (p1.support ++ p2.support ++ p3.support ++ p4.support ++ p5.support).toFinset
  obtain ⟨u,hu,s,hs,hd⟩ := first_meeting ht e S ⟨a,by simp [S]⟩
  have hN : (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ s.edges).Nodup := by
    refine List.nodup_append'.mpr ⟨hn,hs,?_⟩
    intro i hi his
    simp only [List.mem_append] at hi
    rcases hi with ((((h|h)|h)|h)|h)
    · exact hd _ _ p1 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p2 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p3 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p4 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p5 (by intro v hv; simp [S,hv]) his h
  simp only [S,List.mem_toFinset,List.mem_append] at hu
  rcases hu with ((((h|h)|h)|h)|h)
  · refine ⟨c,d,a,e,b,y,u,x,p3,p4,p1.takeUntil u h,s,p2,(p5).reverse,p1.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p1 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · refine ⟨c,d,b,e,a,y,u,x,p3,p4,p2.takeUntil u h,s,p1,(p5).reverse,p2.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p2 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · refine ⟨a,b,c,e,d,x,u,y,p1,p2,p3.takeUntil u h,s,p4,p5,p3.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p3 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · refine ⟨a,b,d,e,c,x,u,y,p1,p2,p4.takeUntil u h,s,p3,p5,p4.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p4 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · refine ⟨a,b,c,d,e,x,y,u,p1,p2,p3,p4,s,p5.takeUntil u h,(p5.dropUntil u h).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p5 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl

lemma arms5 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 5) :
   (∃ a b c d e x y z : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk x z, ∃ p7 : T.Walk y z,
    P = {a.val,b.val,c.val,d.val,e.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges).Nodup) := by
  obtain ⟨i,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  have hR : R ⊆ Q := fun _ h => hs (by rw [← hi];exact Finset.mem_insert_of_mem h)
  let A : Q := ⟨i,hs (by rw [← hi];simp)⟩
  rcases arms4 ht hR hr with ⟨a,b,c,d,x,y,p1,p2,p3,p4,p5,he,hn⟩
  · exact expand_T4 ht (e:=A) p1 p2 p3 p4 p5 (by rw [← hi,he]) hn

end

/- The final two expansions give a chain or a fork. Reversing a walk preserves
its undirected edges. -/
section
open SimpleGraph (Walk Dart)

variable {P Q : Finset (EuclideanSpace ℝ (Fin 2))} {T : SimpleGraph Q}

set_option maxHeartbeats 1600000 in
lemma expand_T5 (ht : T.Connected) {a b c d e x y z f : Q}
    (p1 : T.Walk a x) (p2 : T.Walk b x) (p3 : T.Walk c y) (p4 : T.Walk d y) (p5 : T.Walk e z) (p6 : T.Walk x z) (p7 : T.Walk y z)
    (hp : P = {f.val,a.val,b.val,c.val,d.val,e.val})
    (hn : (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges).Nodup) :
   (∃ a b c d e f x y z t : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f t, ∃ p7 : T.Walk x z, ∃ p8 : T.Walk y t, ∃ p9 : T.Walk z t,
    P = {a.val,b.val,c.val,d.val,e.val,f.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges).Nodup) ∨
   (∃ a b c d e f x y z w : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f z, ∃ p7 : T.Walk x w, ∃ p8 : T.Walk y w, ∃ p9 : T.Walk z w,
    P = {a.val,b.val,c.val,d.val,e.val,f.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges).Nodup) := by
  let S := (p1.support ++ p2.support ++ p3.support ++ p4.support ++ p5.support ++ p6.support ++ p7.support).toFinset
  obtain ⟨u,hu,s,hs,hd⟩ := first_meeting ht f S ⟨a,by simp [S]⟩
  have hN : (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ s.edges).Nodup := by
    refine List.nodup_append'.mpr ⟨hn,hs,?_⟩
    intro i hi his
    simp only [List.mem_append] at hi
    rcases hi with ((((((h|h)|h)|h)|h)|h)|h)
    · exact hd _ _ p1 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p2 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p3 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p4 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p5 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p6 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p7 (by intro v hv; simp [S,hv]) his h
  simp only [S,List.mem_toFinset,List.mem_append] at hu
  rcases hu with ((((((h|h)|h)|h)|h)|h)|h)
  · left
    refine ⟨c,d,a,f,e,b,y,u,z,x,p3,p4,p1.takeUntil u h,s,p5,p2,p7,p1.dropUntil u h,(p6).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p1 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · left
    refine ⟨c,d,b,f,e,a,y,u,z,x,p3,p4,p2.takeUntil u h,s,p5,p1,p7,p2.dropUntil u h,(p6).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p2 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · left
    refine ⟨a,b,c,f,e,d,x,u,z,y,p1,p2,p3.takeUntil u h,s,p5,p4,p6,p3.dropUntil u h,(p7).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p3 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · left
    refine ⟨a,b,d,f,e,c,x,u,z,y,p1,p2,p4.takeUntil u h,s,p5,p3,p6,p4.dropUntil u h,(p7).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p4 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · right
    refine ⟨a,b,c,d,e,f,x,y,u,z,p1,p2,p3,p4,p5.takeUntil u h,s,p6,p7,p5.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p5 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · left
    refine ⟨a,b,c,d,f,e,x,y,u,z,p1,p2,p3,p4,s,p5,p6.takeUntil u h,p7,p6.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p6 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · left
    refine ⟨a,b,c,d,e,f,x,y,z,u,p1,p2,p3,p4,p5,s,p6,p7.takeUntil u h,(p7.dropUntil u h).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p7 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl

lemma arms6 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 6) :
   (∃ a b c d e f x y z t : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f t, ∃ p7 : T.Walk x z, ∃ p8 : T.Walk y t, ∃ p9 : T.Walk z t,
    P = {a.val,b.val,c.val,d.val,e.val,f.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges).Nodup) ∨
   (∃ a b c d e f x y z w : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f z, ∃ p7 : T.Walk x w, ∃ p8 : T.Walk y w, ∃ p9 : T.Walk z w,
    P = {a.val,b.val,c.val,d.val,e.val,f.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges).Nodup) := by
  obtain ⟨i,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  have hR : R ⊆ Q := fun _ h => hs (by rw [← hi];exact Finset.mem_insert_of_mem h)
  let A : Q := ⟨i,hs (by rw [← hi];simp)⟩
  rcases arms5 ht hR hr with ⟨a,b,c,d,e,x,y,z,p1,p2,p3,p4,p5,p6,p7,he,hn⟩
  · exact expand_T5 ht (f:=A) p1 p2 p3 p4 p5 p6 p7 (by rw [← hi,he]) hn

set_option maxHeartbeats 1600000 in
lemma expand_T6 (ht : T.Connected) {a b c d e f x y z t g : Q}
    (p1 : T.Walk a x) (p2 : T.Walk b x) (p3 : T.Walk c y) (p4 : T.Walk d y) (p5 : T.Walk e z) (p6 : T.Walk f t) (p7 : T.Walk x z) (p8 : T.Walk y t) (p9 : T.Walk z t)
    (hp : P = {g.val,a.val,b.val,c.val,d.val,e.val,f.val})
    (hn : (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges).Nodup) :
   (∃ a b c d e f g x y z t w : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f t, ∃ p7 : T.Walk g w, ∃ p8 : T.Walk x z, ∃ p9 : T.Walk y t, ∃ p10 : T.Walk z w, ∃ p11 : T.Walk t w,
    P = {a.val,b.val,c.val,d.val,e.val,f.val,g.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges ++ p10.edges ++ p11.edges).Nodup) ∨
   (∃ a b c d e f g x y z t w : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f z, ∃ p7 : T.Walk g t, ∃ p8 : T.Walk x w, ∃ p9 : T.Walk y w, ∃ p10 : T.Walk z t, ∃ p11 : T.Walk t w,
    P = {a.val,b.val,c.val,d.val,e.val,f.val,g.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges ++ p10.edges ++ p11.edges).Nodup) := by
  let S := (p1.support ++ p2.support ++ p3.support ++ p4.support ++ p5.support ++ p6.support ++ p7.support ++ p8.support ++ p9.support).toFinset
  obtain ⟨u,hu,s,hs,hd⟩ := first_meeting ht g S ⟨a,by simp [S]⟩
  have hN : (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges ++ s.edges).Nodup := by
    refine List.nodup_append'.mpr ⟨hn,hs,?_⟩
    intro i hi his
    simp only [List.mem_append] at hi
    rcases hi with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
    · exact hd _ _ p1 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p2 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p3 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p4 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p5 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p6 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p7 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p8 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p9 (by intro v hv; simp [S,hv]) his h
  simp only [S,List.mem_toFinset,List.mem_append] at hu
  rcases hu with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · left
    refine ⟨c,d,a,g,f,b,e,y,u,t,x,z,p3,p4,p1.takeUntil u h,s,p6,p2,p5,p8,p1.dropUntil u h,(p9).reverse,p7,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p1 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · left
    refine ⟨c,d,b,g,f,a,e,y,u,t,x,z,p3,p4,p2.takeUntil u h,s,p6,p1,p5,p8,p2.dropUntil u h,(p9).reverse,p7,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p2 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · left
    refine ⟨a,b,c,g,e,d,f,x,u,z,y,t,p1,p2,p3.takeUntil u h,s,p5,p4,p6,p7,p3.dropUntil u h,p9,p8,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p3 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · left
    refine ⟨a,b,d,g,e,c,f,x,u,z,y,t,p1,p2,p4.takeUntil u h,s,p5,p3,p6,p7,p4.dropUntil u h,p9,p8,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p4 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨a,b,e,g,c,d,f,x,u,y,t,z,p1,p2,p5.takeUntil u h,s,p3,p4,p6,p7,p5.dropUntil u h,p8,(p9).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p5 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · right
    refine ⟨c,d,f,g,a,b,e,y,u,x,z,t,p3,p4,p6.takeUntil u h,s,p1,p2,p5,p8,p6.dropUntil u h,p7,p9,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p6 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · left
    refine ⟨a,b,c,d,g,f,e,x,y,u,t,z,p1,p2,p3,p4,s,p6,p5,p7.takeUntil u h,p8,p7.dropUntil u h,(p9).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p7 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl
  · left
    refine ⟨a,b,c,d,e,g,f,x,y,z,u,t,p1,p2,p3,p4,p5,s,p6,p7,p8.takeUntil u h,p9,p8.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p8 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · left
    refine ⟨a,b,c,d,e,f,g,x,y,z,t,u,p1,p2,p3,p4,p5,p6,s,p7,p8,p9.takeUntil u h,(p9.dropUntil u h).reverse,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p9 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,Walk.edges_reverse,List.count_reverse]
    ac_rfl

set_option maxHeartbeats 1600000 in
lemma expand_S6 (ht : T.Connected) {a b c d e f x y z w g : Q}
    (p1 : T.Walk a x) (p2 : T.Walk b x) (p3 : T.Walk c y) (p4 : T.Walk d y) (p5 : T.Walk e z) (p6 : T.Walk f z) (p7 : T.Walk x w) (p8 : T.Walk y w) (p9 : T.Walk z w)
    (hp : P = {g.val,a.val,b.val,c.val,d.val,e.val,f.val})
    (hn : (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges).Nodup) :
   (∃ a b c d e f g x y z t w : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f t, ∃ p7 : T.Walk g w, ∃ p8 : T.Walk x z, ∃ p9 : T.Walk y t, ∃ p10 : T.Walk z w, ∃ p11 : T.Walk t w,
    P = {a.val,b.val,c.val,d.val,e.val,f.val,g.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges ++ p10.edges ++ p11.edges).Nodup) ∨
   (∃ a b c d e f g x y z t w : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f z, ∃ p7 : T.Walk g t, ∃ p8 : T.Walk x w, ∃ p9 : T.Walk y w, ∃ p10 : T.Walk z t, ∃ p11 : T.Walk t w,
    P = {a.val,b.val,c.val,d.val,e.val,f.val,g.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges ++ p10.edges ++ p11.edges).Nodup) := by
  let S := (p1.support ++ p2.support ++ p3.support ++ p4.support ++ p5.support ++ p6.support ++ p7.support ++ p8.support ++ p9.support).toFinset
  obtain ⟨u,hu,s,hs,hd⟩ := first_meeting ht g S ⟨a,by simp [S]⟩
  have hN : (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges ++ s.edges).Nodup := by
    refine List.nodup_append'.mpr ⟨hn,hs,?_⟩
    intro i hi his
    simp only [List.mem_append] at hi
    rcases hi with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
    · exact hd _ _ p1 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p2 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p3 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p4 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p5 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p6 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p7 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p8 (by intro v hv; simp [S,hv]) his h
    · exact hd _ _ p9 (by intro v hv; simp [S,hv]) his h
  simp only [S,List.mem_toFinset,List.mem_append] at hu
  rcases hu with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · right
    refine ⟨c,d,e,f,a,g,b,y,z,u,x,w,p3,p4,p5,p6,p1.takeUntil u h,s,p2,p8,p9,p1.dropUntil u h,p7,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p1 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨c,d,e,f,b,g,a,y,z,u,x,w,p3,p4,p5,p6,p2.takeUntil u h,s,p1,p8,p9,p2.dropUntil u h,p7,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p2 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨a,b,e,f,c,g,d,x,z,u,y,w,p1,p2,p5,p6,p3.takeUntil u h,s,p4,p7,p9,p3.dropUntil u h,p8,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p3 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨a,b,e,f,d,g,c,x,z,u,y,w,p1,p2,p5,p6,p4.takeUntil u h,s,p3,p7,p9,p4.dropUntil u h,p8,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p4 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨a,b,c,d,e,g,f,x,y,u,z,w,p1,p2,p3,p4,p5.takeUntil u h,s,p6,p7,p8,p5.dropUntil u h,p9,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p5 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨a,b,c,d,f,g,e,x,y,u,z,w,p1,p2,p3,p4,p6.takeUntil u h,s,p5,p7,p8,p6.dropUntil u h,p9,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p6 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨c,d,e,f,a,b,g,y,z,x,u,w,p3,p4,p5,p6,p1,p2,s,p8,p9,p7.takeUntil u h,p7.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p7 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨a,b,e,f,c,d,g,x,z,y,u,w,p1,p2,p5,p6,p3,p4,s,p7,p9,p8.takeUntil u h,p8.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p8 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl
  · right
    refine ⟨a,b,c,d,e,f,g,x,y,z,u,w,p1,p2,p3,p4,p5,p6,s,p7,p8,p9.takeUntil u h,p9.dropUntil u h,?_,?_⟩
    · rw [hp];ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [edge_split p9 h] at hN
    refine (List.Perm.nodup_iff ?_).mpr hN
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    ac_rfl

lemma arms7 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 7) :
   (∃ a b c d e f g x y z t w : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f t, ∃ p7 : T.Walk g w, ∃ p8 : T.Walk x z, ∃ p9 : T.Walk y t, ∃ p10 : T.Walk z w, ∃ p11 : T.Walk t w,
    P = {a.val,b.val,c.val,d.val,e.val,f.val,g.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges ++ p10.edges ++ p11.edges).Nodup) ∨
   (∃ a b c d e f g x y z t w : Q,
    ∃ p1 : T.Walk a x, ∃ p2 : T.Walk b x, ∃ p3 : T.Walk c y, ∃ p4 : T.Walk d y, ∃ p5 : T.Walk e z, ∃ p6 : T.Walk f z, ∃ p7 : T.Walk g t, ∃ p8 : T.Walk x w, ∃ p9 : T.Walk y w, ∃ p10 : T.Walk z t, ∃ p11 : T.Walk t w,
    P = {a.val,b.val,c.val,d.val,e.val,f.val,g.val} ∧
    (p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++ p5.edges ++ p6.edges ++ p7.edges ++ p8.edges ++ p9.edges ++ p10.edges ++ p11.edges).Nodup) := by
  obtain ⟨i,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  have hR : R ⊆ Q := fun _ h => hs (by rw [← hi];exact Finset.mem_insert_of_mem h)
  let A : Q := ⟨i,hs (by rw [← hi];simp)⟩
  rcases arms6 ht hR hr with ⟨a,b,c,d,e,f,x,y,z,t,p1,p2,p3,p4,p5,p6,p7,p8,p9,he,hn⟩|⟨a,b,c,d,e,f,x,y,z,w,p1,p2,p3,p4,p5,p6,p7,p8,p9,he,hn⟩
  · exact expand_T6 ht (g:=A) p1 p2 p3 p4 p5 p6 p7 p8 p9 (by rw [← hi,he]) hn
  · exact expand_S6 ht (g:=A) p1 p2 p3 p4 p5 p6 p7 p8 p9 (by rw [← hi,he]) hn

end

/- Bound the sum of straight distances by the length of the disjoint walks and
hence by the length of the original network. -/
section
open SimpleGraph (Walk Dart)

variable {P Q : Finset (EuclideanSpace ℝ (Fin 2))} {T : SimpleGraph Q}

lemma extract2 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 2) :
   (∃ a b : (EuclideanSpace ℝ (Fin 2)), P = {a,b} ∧
     dist a b ≤ treeLength Q T) := by
  rcases arms2 ht hs hp with ⟨a,b,p1,he,hn⟩
  · refine ⟨a.val,b.val,he,?_⟩
    let ds := p1.darts
    have hd : (ds.map Dart.edge).Nodup := by
      simpa only [ds,List.map_append,← Walk.edges_eq_map_darts] using hn
    have h := sum_darts_le_treeLength Q T ds hd
    exact le_trans (walk_dist_le_sum_darts Q T p1) h

lemma extract3 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 3) :
   (∃ a b c x : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c} ∧
     dist a x + dist b x + dist c x ≤ treeLength Q T) := by
  rcases arms3 ht hs hp with ⟨a,b,c,x,p1,p2,p3,he,hn⟩
  · refine ⟨a.val,b.val,c.val,x.val,he,?_⟩
    let ds := p1.darts ++ p2.darts ++ p3.darts
    have hd : (ds.map Dart.edge).Nodup := by
      simpa only [ds,List.map_append,← Walk.edges_eq_map_darts] using hn
    have h := sum_darts_le_treeLength Q T ds hd
    simp only [ds,List.map_append,List.sum_append] at h
    exact le_trans (add_le_add (add_le_add (walk_dist_le_sum_darts Q T p1) (walk_dist_le_sum_darts Q T p2)) (walk_dist_le_sum_darts Q T p3)) h

lemma extract4 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 4) :
   (∃ a b c d x y : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d} ∧
     dist a x + dist b x + dist c y + dist d y + dist x y ≤ treeLength Q T) := by
  rcases arms4 ht hs hp with ⟨a,b,c,d,x,y,p1,p2,p3,p4,p5,he,hn⟩
  · refine ⟨a.val,b.val,c.val,d.val,x.val,y.val,he,?_⟩
    let ds := p1.darts ++ p2.darts ++ p3.darts ++ p4.darts ++ p5.darts
    have hd : (ds.map Dart.edge).Nodup := by
      simpa only [ds,List.map_append,← Walk.edges_eq_map_darts] using hn
    have h := sum_darts_le_treeLength Q T ds hd
    simp only [ds,List.map_append,List.sum_append] at h
    exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (walk_dist_le_sum_darts Q T p1) (walk_dist_le_sum_darts Q T p2)) (walk_dist_le_sum_darts Q T p3)) (walk_dist_le_sum_darts Q T p4)) (walk_dist_le_sum_darts Q T p5)) h

lemma extract5 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 5) :
   (∃ a b c d e x y z : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z ≤ treeLength Q T) := by
  rcases arms5 ht hs hp with ⟨a,b,c,d,e,x,y,z,p1,p2,p3,p4,p5,p6,p7,he,hn⟩
  · refine ⟨a.val,b.val,c.val,d.val,e.val,x.val,y.val,z.val,he,?_⟩
    let ds := p1.darts ++ p2.darts ++ p3.darts ++ p4.darts ++ p5.darts ++ p6.darts ++ p7.darts
    have hd : (ds.map Dart.edge).Nodup := by
      simpa only [ds,List.map_append,← Walk.edges_eq_map_darts] using hn
    have h := sum_darts_le_treeLength Q T ds hd
    simp only [ds,List.map_append,List.sum_append] at h
    exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (walk_dist_le_sum_darts Q T p1) (walk_dist_le_sum_darts Q T p2)) (walk_dist_le_sum_darts Q T p3)) (walk_dist_le_sum_darts Q T p4)) (walk_dist_le_sum_darts Q T p5)) (walk_dist_le_sum_darts Q T p6)) (walk_dist_le_sum_darts Q T p7)) h

lemma extract6 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 6) :
   (∃ a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t ≤ treeLength Q T) ∨
   (∃ a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w ≤ treeLength Q T) := by
  rcases arms6 ht hs hp with ⟨a,b,c,d,e,f,x,y,z,t,p1,p2,p3,p4,p5,p6,p7,p8,p9,he,hn⟩|⟨a,b,c,d,e,f,x,y,z,w,p1,p2,p3,p4,p5,p6,p7,p8,p9,he,hn⟩
  · left
    refine ⟨a.val,b.val,c.val,d.val,e.val,f.val,x.val,y.val,z.val,t.val,he,?_⟩
    let ds := p1.darts ++ p2.darts ++ p3.darts ++ p4.darts ++ p5.darts ++ p6.darts ++ p7.darts ++ p8.darts ++ p9.darts
    have hd : (ds.map Dart.edge).Nodup := by
      simpa only [ds,List.map_append,← Walk.edges_eq_map_darts] using hn
    have h := sum_darts_le_treeLength Q T ds hd
    simp only [ds,List.map_append,List.sum_append] at h
    exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (walk_dist_le_sum_darts Q T p1) (walk_dist_le_sum_darts Q T p2)) (walk_dist_le_sum_darts Q T p3)) (walk_dist_le_sum_darts Q T p4)) (walk_dist_le_sum_darts Q T p5)) (walk_dist_le_sum_darts Q T p6)) (walk_dist_le_sum_darts Q T p7)) (walk_dist_le_sum_darts Q T p8)) (walk_dist_le_sum_darts Q T p9)) h
  · right
    refine ⟨a.val,b.val,c.val,d.val,e.val,f.val,x.val,y.val,z.val,w.val,he,?_⟩
    let ds := p1.darts ++ p2.darts ++ p3.darts ++ p4.darts ++ p5.darts ++ p6.darts ++ p7.darts ++ p8.darts ++ p9.darts
    have hd : (ds.map Dart.edge).Nodup := by
      simpa only [ds,List.map_append,← Walk.edges_eq_map_darts] using hn
    have h := sum_darts_le_treeLength Q T ds hd
    simp only [ds,List.map_append,List.sum_append] at h
    exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (walk_dist_le_sum_darts Q T p1) (walk_dist_le_sum_darts Q T p2)) (walk_dist_le_sum_darts Q T p3)) (walk_dist_le_sum_darts Q T p4)) (walk_dist_le_sum_darts Q T p5)) (walk_dist_le_sum_darts Q T p6)) (walk_dist_le_sum_darts Q T p7)) (walk_dist_le_sum_darts Q T p8)) (walk_dist_le_sum_darts Q T p9)) h

lemma extract7 (ht : T.Connected) (hs : P ⊆ Q) (hp : P.card = 7) :
   (∃ a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w ≤ treeLength Q T) ∨
   (∃ a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w ≤ treeLength Q T) := by
  rcases arms7 ht hs hp with ⟨a,b,c,d,e,f,g,x,y,z,t,w,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,he,hn⟩|⟨a,b,c,d,e,f,g,x,y,z,t,w,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,he,hn⟩
  · left
    refine ⟨a.val,b.val,c.val,d.val,e.val,f.val,g.val,x.val,y.val,z.val,t.val,w.val,he,?_⟩
    let ds := p1.darts ++ p2.darts ++ p3.darts ++ p4.darts ++ p5.darts ++ p6.darts ++ p7.darts ++ p8.darts ++ p9.darts ++ p10.darts ++ p11.darts
    have hd : (ds.map Dart.edge).Nodup := by
      simpa only [ds,List.map_append,← Walk.edges_eq_map_darts] using hn
    have h := sum_darts_le_treeLength Q T ds hd
    simp only [ds,List.map_append,List.sum_append] at h
    exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (walk_dist_le_sum_darts Q T p1) (walk_dist_le_sum_darts Q T p2)) (walk_dist_le_sum_darts Q T p3)) (walk_dist_le_sum_darts Q T p4)) (walk_dist_le_sum_darts Q T p5)) (walk_dist_le_sum_darts Q T p6)) (walk_dist_le_sum_darts Q T p7)) (walk_dist_le_sum_darts Q T p8)) (walk_dist_le_sum_darts Q T p9)) (walk_dist_le_sum_darts Q T p10)) (walk_dist_le_sum_darts Q T p11)) h
  · right
    refine ⟨a.val,b.val,c.val,d.val,e.val,f.val,g.val,x.val,y.val,z.val,t.val,w.val,he,?_⟩
    let ds := p1.darts ++ p2.darts ++ p3.darts ++ p4.darts ++ p5.darts ++ p6.darts ++ p7.darts ++ p8.darts ++ p9.darts ++ p10.darts ++ p11.darts
    have hd : (ds.map Dart.edge).Nodup := by
      simpa only [ds,List.map_append,← Walk.edges_eq_map_darts] using hn
    have h := sum_darts_le_treeLength Q T ds hd
    simp only [ds,List.map_append,List.sum_append] at h
    exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (walk_dist_le_sum_darts Q T p1) (walk_dist_le_sum_darts Q T p2)) (walk_dist_le_sum_darts Q T p3)) (walk_dist_le_sum_darts Q T p4)) (walk_dist_le_sum_darts Q T p5)) (walk_dist_le_sum_darts Q T p6)) (walk_dist_le_sum_darts Q T p7)) (walk_dist_le_sum_darts Q T p8)) (walk_dist_le_sum_darts Q T p9)) (walk_dist_le_sum_darts Q T p10)) (walk_dist_le_sum_darts Q T p11)) h

end

/- To minimize one shape, restrict the junctions to closed balls. Every
junction is reached from the first terminal at a cost bounded by the total
length. -/
section
open Metric

lemma attain_T3 (a b c : (EuclideanSpace ℝ (Fin 2))) :
    ∃ x : (EuclideanSpace ℝ (Fin 2)), ∀ x' : (EuclideanSpace ℝ (Fin 2)),
      dist a x + dist b x + dist c x ≤
      dist a x' + dist b x' + dist c x' := by
  let G : (EuclideanSpace ℝ (Fin 2)) → ℝ := fun s => dist a s + dist b s + dist c s
  let R := G a
  have hr : 0 ≤ R := by dsimp [R,G]; positivity
  let U := closedBall a R
  have hc : IsCompact U := (isCompact_closedBall a R)
  have h0 : a ∈ U := mem_closedBall_self hr
  have hg : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨s,_,hs⟩ := hc.exists_isMinOn ⟨_,h0⟩ hg.continuousOn
  refine ⟨s,fun x => ?_⟩
  change G s ≤ G x
  rcases le_total (G x) R with hl|hl
  · apply hs
    dsimp [G] at hl
    have h0 : 0 ≤ dist a x := dist_nonneg
    have h1 : 0 ≤ dist b x := dist_nonneg
    have h2 : 0 ≤ dist c x := dist_nonneg
    refine mem_closedBall.mpr ?_
    · change dist x a ≤ R
      rw [dist_comm]
      linarith only [hl,h1,h2]
  exact (hs h0).trans hl

lemma attain_T4 (a b c d : (EuclideanSpace ℝ (Fin 2))) :
    ∃ x y : (EuclideanSpace ℝ (Fin 2)), ∀ x' y' : (EuclideanSpace ℝ (Fin 2)),
      dist a x + dist b x + dist c y + dist d y + dist x y ≤
      dist a x' + dist b x' + dist c y' + dist d y' + dist x' y' := by
  let G : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → ℝ := fun s => dist a s.1 + dist b s.1 + dist c s.2 + dist d s.2 + dist s.1 s.2
  let R := G (a,c)
  have hr : 0 ≤ R := by dsimp [R,G]; positivity
  let U := closedBall a R ×ˢ closedBall c R
  have hc : IsCompact U := ((isCompact_closedBall a R).prod (isCompact_closedBall c R))
  have h0 : (a,c) ∈ U := ⟨mem_closedBall_self hr,mem_closedBall_self hr⟩
  have hg : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨s,_,hs⟩ := hc.exists_isMinOn ⟨_,h0⟩ hg.continuousOn
  refine ⟨s.1,s.2,fun x y => ?_⟩
  change G s ≤ G (x,y)
  rcases le_total (G (x,y)) R with hl|hl
  · apply hs
    dsimp [G] at hl
    have h0 : 0 ≤ dist a x := dist_nonneg
    have h1 : 0 ≤ dist b x := dist_nonneg
    have h2 : 0 ≤ dist c y := dist_nonneg
    have h3 : 0 ≤ dist d y := dist_nonneg
    have h4 : 0 ≤ dist x y := dist_nonneg
    refine ⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩
    · change dist x a ≤ R
      rw [dist_comm]
      linarith only [hl,h1,h2,h3,h4]
    · change dist y c ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h3,h4]
  exact (hs h0).trans hl

lemma attain_T5 (a b c d e : (EuclideanSpace ℝ (Fin 2))) :
    ∃ x y z : (EuclideanSpace ℝ (Fin 2)), ∀ x' y' z' : (EuclideanSpace ℝ (Fin 2)),
      dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z ≤
      dist a x' + dist b x' + dist c y' + dist d y' + dist e z' + dist x' z' + dist y' z' := by
  let G : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → ℝ := fun s => dist a s.1 + dist b s.1 + dist c s.2.1 + dist d s.2.1 + dist e s.2.2 + dist s.1 s.2.2 + dist s.2.1 s.2.2
  let R := G (a,c,e)
  have hr : 0 ≤ R := by dsimp [R,G]; positivity
  let U := closedBall a R ×ˢ closedBall c R ×ˢ closedBall e R
  have hc : IsCompact U := ((isCompact_closedBall a R).prod ((isCompact_closedBall c R).prod (isCompact_closedBall e R)))
  have h0 : (a,c,e) ∈ U := ⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,mem_closedBall_self hr⟩⟩
  have hg : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨s,_,hs⟩ := hc.exists_isMinOn ⟨_,h0⟩ hg.continuousOn
  refine ⟨s.1,s.2.1,s.2.2,fun x y z => ?_⟩
  change G s ≤ G (x,y,z)
  rcases le_total (G (x,y,z)) R with hl|hl
  · apply hs
    dsimp [G] at hl
    have h0 : 0 ≤ dist a x := dist_nonneg
    have h1 : 0 ≤ dist b x := dist_nonneg
    have h2 : 0 ≤ dist c y := dist_nonneg
    have h3 : 0 ≤ dist d y := dist_nonneg
    have h4 : 0 ≤ dist e z := dist_nonneg
    have h5 : 0 ≤ dist x z := dist_nonneg
    have h6 : 0 ≤ dist y z := dist_nonneg
    refine ⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩⟩
    · change dist x a ≤ R
      rw [dist_comm]
      linarith only [hl,h1,h2,h3,h4,h5,h6]
    · change dist y c ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h3,h4,h5,h6]
    · change dist z e ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h5,h6]
  exact (hs h0).trans hl

lemma attain_T6 (a b c d e f : (EuclideanSpace ℝ (Fin 2))) :
    ∃ x y z t : (EuclideanSpace ℝ (Fin 2)), ∀ x' y' z' t' : (EuclideanSpace ℝ (Fin 2)),
      dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t ≤
      dist a x' + dist b x' + dist c y' + dist d y' + dist e z' + dist f t' + dist x' z' + dist y' t' + dist z' t' := by
  let G : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → ℝ := fun s => dist a s.1 + dist b s.1 + dist c s.2.1 + dist d s.2.1 + dist e s.2.2.1 + dist f s.2.2.2 + dist s.1 s.2.2.1 + dist s.2.1 s.2.2.2 + dist s.2.2.1 s.2.2.2
  let R := G (a,c,e,f)
  have hr : 0 ≤ R := by dsimp [R,G]; positivity
  let U := closedBall a R ×ˢ closedBall c R ×ˢ closedBall e R ×ˢ closedBall f R
  have hc : IsCompact U := ((isCompact_closedBall a R).prod ((isCompact_closedBall c R).prod ((isCompact_closedBall e R).prod (isCompact_closedBall f R))))
  have h0 : (a,c,e,f) ∈ U := ⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,mem_closedBall_self hr⟩⟩⟩
  have hg : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨s,_,hs⟩ := hc.exists_isMinOn ⟨_,h0⟩ hg.continuousOn
  refine ⟨s.1,s.2.1,s.2.2.1,s.2.2.2,fun x y z t => ?_⟩
  change G s ≤ G (x,y,z,t)
  rcases le_total (G (x,y,z,t)) R with hl|hl
  · apply hs
    dsimp [G] at hl
    have h0 : 0 ≤ dist a x := dist_nonneg
    have h1 : 0 ≤ dist b x := dist_nonneg
    have h2 : 0 ≤ dist c y := dist_nonneg
    have h3 : 0 ≤ dist d y := dist_nonneg
    have h4 : 0 ≤ dist e z := dist_nonneg
    have h5 : 0 ≤ dist f t := dist_nonneg
    have h6 : 0 ≤ dist x z := dist_nonneg
    have h7 : 0 ≤ dist y t := dist_nonneg
    have h8 : 0 ≤ dist z t := dist_nonneg
    refine ⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩⟩⟩
    · change dist x a ≤ R
      rw [dist_comm]
      linarith only [hl,h1,h2,h3,h4,h5,h6,h7,h8]
    · change dist y c ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h3,h4,h5,h6,h7,h8]
    · change dist z e ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h5,h6,h7,h8]
    · change dist t f ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h4,h6,h7,h8]
  exact (hs h0).trans hl

lemma attain_S6 (a b c d e f : (EuclideanSpace ℝ (Fin 2))) :
    ∃ x y z w : (EuclideanSpace ℝ (Fin 2)), ∀ x' y' z' w' : (EuclideanSpace ℝ (Fin 2)),
      dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w ≤
      dist a x' + dist b x' + dist c y' + dist d y' + dist e z' + dist f z' + dist x' w' + dist y' w' + dist z' w' := by
  let G : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → ℝ := fun s => dist a s.1 + dist b s.1 + dist c s.2.1 + dist d s.2.1 + dist e s.2.2.1 + dist f s.2.2.1 + dist s.1 s.2.2.2 + dist s.2.1 s.2.2.2 + dist s.2.2.1 s.2.2.2
  let R := G (a,c,e,a)
  have hr : 0 ≤ R := by dsimp [R,G]; positivity
  let U := closedBall a R ×ˢ closedBall c R ×ˢ closedBall e R ×ˢ closedBall a R
  have hc : IsCompact U := ((isCompact_closedBall a R).prod ((isCompact_closedBall c R).prod ((isCompact_closedBall e R).prod (isCompact_closedBall a R))))
  have h0 : (a,c,e,a) ∈ U := ⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,mem_closedBall_self hr⟩⟩⟩
  have hg : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨s,_,hs⟩ := hc.exists_isMinOn ⟨_,h0⟩ hg.continuousOn
  refine ⟨s.1,s.2.1,s.2.2.1,s.2.2.2,fun x y z w => ?_⟩
  change G s ≤ G (x,y,z,w)
  rcases le_total (G (x,y,z,w)) R with hl|hl
  · apply hs
    dsimp [G] at hl
    have h0 : 0 ≤ dist a x := dist_nonneg
    have h1 : 0 ≤ dist b x := dist_nonneg
    have h2 : 0 ≤ dist c y := dist_nonneg
    have h3 : 0 ≤ dist d y := dist_nonneg
    have h4 : 0 ≤ dist e z := dist_nonneg
    have h5 : 0 ≤ dist f z := dist_nonneg
    have h6 : 0 ≤ dist x w := dist_nonneg
    have h7 : 0 ≤ dist y w := dist_nonneg
    have h8 : 0 ≤ dist z w := dist_nonneg
    refine ⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩⟩⟩
    · change dist x a ≤ R
      rw [dist_comm]
      linarith only [hl,h1,h2,h3,h4,h5,h6,h7,h8]
    · change dist y c ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h3,h4,h5,h6,h7,h8]
    · change dist z e ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h5,h6,h7,h8]
    · change dist w a ≤ R
      rw [dist_comm]
      linarith only [hl,dist_triangle a x w,h1,h2,h3,h4,h5,h7,h8]
  exact (hs h0).trans hl

lemma attain_T7 (a b c d e f g : (EuclideanSpace ℝ (Fin 2))) :
    ∃ x y z t w : (EuclideanSpace ℝ (Fin 2)), ∀ x' y' z' t' w' : (EuclideanSpace ℝ (Fin 2)),
      dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w ≤
      dist a x' + dist b x' + dist c y' + dist d y' + dist e z' + dist f t' + dist g w' + dist x' z' + dist y' t' + dist z' w' + dist t' w' := by
  let G : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → ℝ := fun s => dist a s.1 + dist b s.1 + dist c s.2.1 + dist d s.2.1 + dist e s.2.2.1 + dist f s.2.2.2.1 + dist g s.2.2.2.2 + dist s.1 s.2.2.1 + dist s.2.1 s.2.2.2.1 + dist s.2.2.1 s.2.2.2.2 + dist s.2.2.2.1 s.2.2.2.2
  let R := G (a,c,e,f,g)
  have hr : 0 ≤ R := by dsimp [R,G]; positivity
  let U := closedBall a R ×ˢ closedBall c R ×ˢ closedBall e R ×ˢ closedBall f R ×ˢ closedBall g R
  have hc : IsCompact U := ((isCompact_closedBall a R).prod ((isCompact_closedBall c R).prod ((isCompact_closedBall e R).prod ((isCompact_closedBall f R).prod (isCompact_closedBall g R)))))
  have h0 : (a,c,e,f,g) ∈ U := ⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,mem_closedBall_self hr⟩⟩⟩⟩
  have hg : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨s,_,hs⟩ := hc.exists_isMinOn ⟨_,h0⟩ hg.continuousOn
  refine ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2,fun x y z t w => ?_⟩
  change G s ≤ G (x,y,z,t,w)
  rcases le_total (G (x,y,z,t,w)) R with hl|hl
  · apply hs
    dsimp [G] at hl
    have h0 : 0 ≤ dist a x := dist_nonneg
    have h1 : 0 ≤ dist b x := dist_nonneg
    have h2 : 0 ≤ dist c y := dist_nonneg
    have h3 : 0 ≤ dist d y := dist_nonneg
    have h4 : 0 ≤ dist e z := dist_nonneg
    have h5 : 0 ≤ dist f t := dist_nonneg
    have h6 : 0 ≤ dist g w := dist_nonneg
    have h7 : 0 ≤ dist x z := dist_nonneg
    have h8 : 0 ≤ dist y t := dist_nonneg
    have h9 : 0 ≤ dist z w := dist_nonneg
    have h10 : 0 ≤ dist t w := dist_nonneg
    refine ⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩⟩⟩⟩
    · change dist x a ≤ R
      rw [dist_comm]
      linarith only [hl,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
    · change dist y c ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h3,h4,h5,h6,h7,h8,h9,h10]
    · change dist z e ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h5,h6,h7,h8,h9,h10]
    · change dist t f ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h4,h6,h7,h8,h9,h10]
    · change dist w g ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h4,h5,h7,h8,h9,h10]
  exact (hs h0).trans hl

lemma attain_S7 (a b c d e f g : (EuclideanSpace ℝ (Fin 2))) :
    ∃ x y z t w : (EuclideanSpace ℝ (Fin 2)), ∀ x' y' z' t' w' : (EuclideanSpace ℝ (Fin 2)),
      dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w ≤
      dist a x' + dist b x' + dist c y' + dist d y' + dist e z' + dist f z' + dist g t' + dist x' w' + dist y' w' + dist z' t' + dist t' w' := by
  let G : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → ℝ := fun s => dist a s.1 + dist b s.1 + dist c s.2.1 + dist d s.2.1 + dist e s.2.2.1 + dist f s.2.2.1 + dist g s.2.2.2.1 + dist s.1 s.2.2.2.2 + dist s.2.1 s.2.2.2.2 + dist s.2.2.1 s.2.2.2.1 + dist s.2.2.2.1 s.2.2.2.2
  let R := G (a,c,e,g,a)
  have hr : 0 ≤ R := by dsimp [R,G]; positivity
  let U := closedBall a R ×ˢ closedBall c R ×ˢ closedBall e R ×ˢ closedBall g R ×ˢ closedBall a R
  have hc : IsCompact U := ((isCompact_closedBall a R).prod ((isCompact_closedBall c R).prod ((isCompact_closedBall e R).prod ((isCompact_closedBall g R).prod (isCompact_closedBall a R)))))
  have h0 : (a,c,e,g,a) ∈ U := ⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,⟨mem_closedBall_self hr,mem_closedBall_self hr⟩⟩⟩⟩
  have hg : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨s,_,hs⟩ := hc.exists_isMinOn ⟨_,h0⟩ hg.continuousOn
  refine ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2,fun x y z t w => ?_⟩
  change G s ≤ G (x,y,z,t,w)
  rcases le_total (G (x,y,z,t,w)) R with hl|hl
  · apply hs
    dsimp [G] at hl
    have h0 : 0 ≤ dist a x := dist_nonneg
    have h1 : 0 ≤ dist b x := dist_nonneg
    have h2 : 0 ≤ dist c y := dist_nonneg
    have h3 : 0 ≤ dist d y := dist_nonneg
    have h4 : 0 ≤ dist e z := dist_nonneg
    have h5 : 0 ≤ dist f z := dist_nonneg
    have h6 : 0 ≤ dist g t := dist_nonneg
    have h7 : 0 ≤ dist x w := dist_nonneg
    have h8 : 0 ≤ dist y w := dist_nonneg
    have h9 : 0 ≤ dist z t := dist_nonneg
    have h10 : 0 ≤ dist t w := dist_nonneg
    refine ⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩⟩⟩⟩
    · change dist x a ≤ R
      rw [dist_comm]
      linarith only [hl,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
    · change dist y c ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h3,h4,h5,h6,h7,h8,h9,h10]
    · change dist z e ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h5,h6,h7,h8,h9,h10]
    · change dist t g ≤ R
      rw [dist_comm]
      linarith only [hl,h0,h1,h2,h3,h4,h5,h7,h8,h9,h10]
    · change dist w a ≤ R
      rw [dist_comm]
      linarith only [hl,dist_triangle a x w,h1,h2,h3,h4,h5,h6,h8,h9,h10]
  exact (hs h0).trans hl

end

/- Minimize over the finite set of labellings of the terminals. -/
section
lemma choose_min {α β : Type} (U : Finset α) (hu : U.Nonempty) (f : α → β → ℝ)
    (hb : ∀ a, ∃ b, ∀ d, f a b ≤ f a d) :
    ∃ a ∈ U, ∃ b, ∀ c ∈ U, ∀ d, f a b ≤ f c d := by
  choose r hr using hb
  obtain ⟨a,ha,h⟩ := U.exists_min_image (fun c => f c (r c)) hu
  exact ⟨a,ha,r a,fun c hc d => (h c hc).trans (hr c d)⟩

variable {P : Finset (EuclideanSpace ℝ (Fin 2))}

lemma labels2 (hp : P.card = 2) :
    ∃ a b : (EuclideanSpace ℝ (Fin 2)), P = {a,b} := by
  obtain ⟨a,b,_,he⟩ := Finset.card_eq_two.mp hp
  exact ⟨a,b,he⟩

lemma min_T2 (hp : P.card = 2) :
    ∃ L : ℝ, (∃ a b : (EuclideanSpace ℝ (Fin 2)), P = {a,b} ∧
      dist a b = L) ∧
      ∀ a b : (EuclideanSpace ℝ (Fin 2)), P = {a,b} → L ≤ dist a b := by
  let U := (P ×ˢ P).filter (fun r => P = {r.1,r.2})
  have mem (a b : (EuclideanSpace ℝ (Fin 2))) (h : P = {a,b}) : (a,b) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  have hn : U.Nonempty := by
    obtain ⟨a,b,he⟩ := labels2 hp
    exact ⟨_,mem a b he⟩
  let G : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → (Unit) → ℝ := fun r _ =>
    dist r.1 r.2
  have hb : ∀ r, ∃ s, ∀ v, G r s ≤ G r v := by
    intro r
    exact ⟨(),fun _ => le_rfl⟩
  obtain ⟨r,hr,s,h⟩ := choose_min U hn G hb
  refine ⟨G r s,⟨r.1,r.2,(Finset.mem_filter.mp hr).2,rfl⟩,?_⟩
  intro a b he
  exact h _ (mem a b he) ()

lemma labels3 (hp : P.card = 3) :
    ∃ a b c : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c} := by
  obtain ⟨a,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  obtain ⟨b,c,he⟩ := labels2 hr
  exact ⟨a,b,c,by rw [← hi,he]⟩

lemma min_T3 (hp : P.card = 3) :
    ∃ L : ℝ, (∃ a b c x : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c} ∧
      dist a x + dist b x + dist c x = L) ∧
      ∀ a b c x : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c} → L ≤ dist a x + dist b x + dist c x := by
  let U := (P ×ˢ P ×ˢ P).filter (fun r => P = {r.1,r.2.1,r.2.2})
  have mem (a b c : (EuclideanSpace ℝ (Fin 2))) (h : P = {a,b,c}) : (a,b,c) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  have hn : U.Nonempty := by
    obtain ⟨a,b,c,he⟩ := labels3 hp
    exact ⟨_,mem a b c he⟩
  let G : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ((EuclideanSpace ℝ (Fin 2))) → ℝ := fun r s =>
    dist r.1 s + dist r.2.1 s + dist r.2.2 s
  have hb : ∀ r, ∃ s, ∀ v, G r s ≤ G r v := by
    intro r
    obtain ⟨x,hh⟩ := attain_T3 r.1 r.2.1 r.2.2
    refine ⟨x,fun v => ?_⟩
    exact hh v
  obtain ⟨r,hr,s,h⟩ := choose_min U hn G hb
  refine ⟨G r s,⟨r.1,r.2.1,r.2.2,s,(Finset.mem_filter.mp hr).2,rfl⟩,?_⟩
  intro a b c x he
  exact h _ (mem a b c he) x

lemma labels4 (hp : P.card = 4) :
    ∃ a b c d : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d} := by
  obtain ⟨a,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  obtain ⟨b,c,d,he⟩ := labels3 hr
  exact ⟨a,b,c,d,by rw [← hi,he]⟩

lemma min_T4 (hp : P.card = 4) :
    ∃ L : ℝ, (∃ a b c d x y : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d} ∧
      dist a x + dist b x + dist c y + dist d y + dist x y = L) ∧
      ∀ a b c d x y : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d} → L ≤ dist a x + dist b x + dist c y + dist d y + dist x y := by
  let U := (P ×ˢ P ×ˢ P ×ˢ P).filter (fun r => P = {r.1,r.2.1,r.2.2.1,r.2.2.2})
  have mem (a b c d : (EuclideanSpace ℝ (Fin 2))) (h : P = {a,b,c,d}) : (a,b,c,d) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  have hn : U.Nonempty := by
    obtain ⟨a,b,c,d,he⟩ := labels4 hp
    exact ⟨_,mem a b c d he⟩
  let G : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ℝ := fun r s =>
    dist r.1 s.1 + dist r.2.1 s.1 + dist r.2.2.1 s.2 + dist r.2.2.2 s.2 + dist s.1 s.2
  have hb : ∀ r, ∃ s, ∀ v, G r s ≤ G r v := by
    intro r
    obtain ⟨x,y,hh⟩ := attain_T4 r.1 r.2.1 r.2.2.1 r.2.2.2
    refine ⟨(x,y),fun v => ?_⟩
    exact hh v.1 v.2
  obtain ⟨r,hr,s,h⟩ := choose_min U hn G hb
  refine ⟨G r s,⟨r.1,r.2.1,r.2.2.1,r.2.2.2,s.1,s.2,(Finset.mem_filter.mp hr).2,rfl⟩,?_⟩
  intro a b c d x y he
  exact h _ (mem a b c d he) (x,y)

lemma labels5 (hp : P.card = 5) :
    ∃ a b c d e : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e} := by
  obtain ⟨a,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  obtain ⟨b,c,d,e,he⟩ := labels4 hr
  exact ⟨a,b,c,d,e,by rw [← hi,he]⟩

lemma min_T5 (hp : P.card = 5) :
    ∃ L : ℝ, (∃ a b c d e x y z : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e} ∧
      dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z = L) ∧
      ∀ a b c d e x y z : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e} → L ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z := by
  let U := (P ×ˢ P ×ˢ P ×ˢ P ×ˢ P).filter (fun r => P = {r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2})
  have mem (a b c d e : (EuclideanSpace ℝ (Fin 2))) (h : P = {a,b,c,d,e}) : (a,b,c,d,e) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  have hn : U.Nonempty := by
    obtain ⟨a,b,c,d,e,he⟩ := labels5 hp
    exact ⟨_,mem a b c d e he⟩
  let G : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ℝ := fun r s =>
    dist r.1 s.1 + dist r.2.1 s.1 + dist r.2.2.1 s.2.1 + dist r.2.2.2.1 s.2.1 + dist r.2.2.2.2 s.2.2 + dist s.1 s.2.2 + dist s.2.1 s.2.2
  have hb : ∀ r, ∃ s, ∀ v, G r s ≤ G r v := by
    intro r
    obtain ⟨x,y,z,hh⟩ := attain_T5 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
    refine ⟨(x,y,z),fun v => ?_⟩
    exact hh v.1 v.2.1 v.2.2
  obtain ⟨r,hr,s,h⟩ := choose_min U hn G hb
  refine ⟨G r s,⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2,s.1,s.2.1,s.2.2,(Finset.mem_filter.mp hr).2,rfl⟩,?_⟩
  intro a b c d e x y z he
  exact h _ (mem a b c d e he) (x,y,z)

lemma labels6 (hp : P.card = 6) :
    ∃ a b c d e f : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} := by
  obtain ⟨a,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  obtain ⟨b,c,d,e,f,he⟩ := labels5 hr
  exact ⟨a,b,c,d,e,f,by rw [← hi,he]⟩

lemma min_T6 (hp : P.card = 6) :
    ∃ L : ℝ, (∃ a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} ∧
      dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t = L) ∧
      ∀ a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} → L ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t := by
  let U := (P ×ˢ P ×ˢ P ×ˢ P ×ˢ P ×ˢ P).filter (fun r => P = {r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2})
  have mem (a b c d e f : (EuclideanSpace ℝ (Fin 2))) (h : P = {a,b,c,d,e,f}) : (a,b,c,d,e,f) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  have hn : U.Nonempty := by
    obtain ⟨a,b,c,d,e,f,he⟩ := labels6 hp
    exact ⟨_,mem a b c d e f he⟩
  let G : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ℝ := fun r s =>
    dist r.1 s.1 + dist r.2.1 s.1 + dist r.2.2.1 s.2.1 + dist r.2.2.2.1 s.2.1 + dist r.2.2.2.2.1 s.2.2.1 + dist r.2.2.2.2.2 s.2.2.2 + dist s.1 s.2.2.1 + dist s.2.1 s.2.2.2 + dist s.2.2.1 s.2.2.2
  have hb : ∀ r, ∃ s, ∀ v, G r s ≤ G r v := by
    intro r
    obtain ⟨x,y,z,t,hh⟩ := attain_T6 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2
    refine ⟨(x,y,z,t),fun v => ?_⟩
    exact hh v.1 v.2.1 v.2.2.1 v.2.2.2
  obtain ⟨r,hr,s,h⟩ := choose_min U hn G hb
  refine ⟨G r s,⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2,s.1,s.2.1,s.2.2.1,s.2.2.2,(Finset.mem_filter.mp hr).2,rfl⟩,?_⟩
  intro a b c d e f x y z t he
  exact h _ (mem a b c d e f he) (x,y,z,t)

lemma min_S6 (hp : P.card = 6) :
    ∃ L : ℝ, (∃ a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} ∧
      dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w = L) ∧
      ∀ a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} → L ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w := by
  let U := (P ×ˢ P ×ˢ P ×ˢ P ×ˢ P ×ˢ P).filter (fun r => P = {r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2})
  have mem (a b c d e f : (EuclideanSpace ℝ (Fin 2))) (h : P = {a,b,c,d,e,f}) : (a,b,c,d,e,f) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  have hn : U.Nonempty := by
    obtain ⟨a,b,c,d,e,f,he⟩ := labels6 hp
    exact ⟨_,mem a b c d e f he⟩
  let G : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ℝ := fun r s =>
    dist r.1 s.1 + dist r.2.1 s.1 + dist r.2.2.1 s.2.1 + dist r.2.2.2.1 s.2.1 + dist r.2.2.2.2.1 s.2.2.1 + dist r.2.2.2.2.2 s.2.2.1 + dist s.1 s.2.2.2 + dist s.2.1 s.2.2.2 + dist s.2.2.1 s.2.2.2
  have hb : ∀ r, ∃ s, ∀ v, G r s ≤ G r v := by
    intro r
    obtain ⟨x,y,z,w,hh⟩ := attain_S6 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2
    refine ⟨(x,y,z,w),fun v => ?_⟩
    exact hh v.1 v.2.1 v.2.2.1 v.2.2.2
  obtain ⟨r,hr,s,h⟩ := choose_min U hn G hb
  refine ⟨G r s,⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2,s.1,s.2.1,s.2.2.1,s.2.2.2,(Finset.mem_filter.mp hr).2,rfl⟩,?_⟩
  intro a b c d e f x y z w he
  exact h _ (mem a b c d e f he) (x,y,z,w)

lemma labels7 (hp : P.card = 7) :
    ∃ a b c d e f g : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} := by
  obtain ⟨a,R,_,hi,hr⟩ := Finset.card_eq_succ.mp hp
  obtain ⟨b,c,d,e,f,g,he⟩ := labels6 hr
  exact ⟨a,b,c,d,e,f,g,by rw [← hi,he]⟩

lemma min_T7 (hp : P.card = 7) :
    ∃ L : ℝ, (∃ a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} ∧
      dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w = L) ∧
      ∀ a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} → L ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w := by
  let U := (P ×ˢ P ×ˢ P ×ˢ P ×ˢ P ×ˢ P ×ˢ P).filter (fun r => P = {r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2})
  have mem (a b c d e f g : (EuclideanSpace ℝ (Fin 2))) (h : P = {a,b,c,d,e,f,g}) : (a,b,c,d,e,f,g) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  have hn : U.Nonempty := by
    obtain ⟨a,b,c,d,e,f,g,he⟩ := labels7 hp
    exact ⟨_,mem a b c d e f g he⟩
  let G : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ℝ := fun r s =>
    dist r.1 s.1 + dist r.2.1 s.1 + dist r.2.2.1 s.2.1 + dist r.2.2.2.1 s.2.1 + dist r.2.2.2.2.1 s.2.2.1 + dist r.2.2.2.2.2.1 s.2.2.2.1 + dist r.2.2.2.2.2.2 s.2.2.2.2 + dist s.1 s.2.2.1 + dist s.2.1 s.2.2.2.1 + dist s.2.2.1 s.2.2.2.2 + dist s.2.2.2.1 s.2.2.2.2
  have hb : ∀ r, ∃ s, ∀ v, G r s ≤ G r v := by
    intro r
    obtain ⟨x,y,z,t,w,hh⟩ := attain_T7 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2
    refine ⟨(x,y,z,t,w),fun v => ?_⟩
    exact hh v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  obtain ⟨r,hr,s,h⟩ := choose_min U hn G hb
  refine ⟨G r s,⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2,s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2,(Finset.mem_filter.mp hr).2,rfl⟩,?_⟩
  intro a b c d e f g x y z t w he
  exact h _ (mem a b c d e f g he) (x,y,z,t,w)

lemma min_S7 (hp : P.card = 7) :
    ∃ L : ℝ, (∃ a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} ∧
      dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w = L) ∧
      ∀ a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} → L ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w := by
  let U := (P ×ˢ P ×ˢ P ×ˢ P ×ˢ P ×ˢ P ×ˢ P).filter (fun r => P = {r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2})
  have mem (a b c d e f g : (EuclideanSpace ℝ (Fin 2))) (h : P = {a,b,c,d,e,f,g}) : (a,b,c,d,e,f,g) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  have hn : U.Nonempty := by
    obtain ⟨a,b,c,d,e,f,g,he⟩ := labels7 hp
    exact ⟨_,mem a b c d e f g he⟩
  let G : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) → ℝ := fun r s =>
    dist r.1 s.1 + dist r.2.1 s.1 + dist r.2.2.1 s.2.1 + dist r.2.2.2.1 s.2.1 + dist r.2.2.2.2.1 s.2.2.1 + dist r.2.2.2.2.2.1 s.2.2.1 + dist r.2.2.2.2.2.2 s.2.2.2.1 + dist s.1 s.2.2.2.2 + dist s.2.1 s.2.2.2.2 + dist s.2.2.1 s.2.2.2.1 + dist s.2.2.2.1 s.2.2.2.2
  have hb : ∀ r, ∃ s, ∀ v, G r s ≤ G r v := by
    intro r
    obtain ⟨x,y,z,t,w,hh⟩ := attain_S7 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2
    refine ⟨(x,y,z,t,w),fun v => ?_⟩
    exact hh v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  obtain ⟨r,hr,s,h⟩ := choose_min U hn G hb
  refine ⟨G r s,⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2,s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2,(Finset.mem_filter.mp hr).2,rfl⟩,?_⟩
  intro a b c d e f g x y z t w he
  exact h _ (mem a b c d e f g he) (x,y,z,t,w)

end

/- The best shape is a lower bound for every competitor in the definition of S. -/
section
variable {S : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
variable (below : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → ∀ L : ℝ,
    (∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q → ∀ G : SimpleGraph Q, G.Connected → L ≤ treeLength Q G) →
    L ≤ S P)
include below

lemma optimum2 (hp : P.card = 2) :
   (∃ a b : (EuclideanSpace ℝ (Fin 2)), P = {a,b} ∧
     dist a b ≤ S P) := by
  obtain ⟨D0,net0,h0⟩ := min_T2 hp
  have h : D0 ≤ S P := by
    refine below P (Finset.card_pos.mp (by omega)) _ ?_
    intro Q hs G ht
    rcases extract2 ht hs hp with ⟨a,b,he,hc⟩
    · exact (h0 a b he).trans hc
  obtain ⟨a,b,he,hv⟩ := net0
  refine ⟨a,b,he,?_⟩
  rw [hv]
  exact h

lemma optimum3 (hp : P.card = 3) :
   (∃ a b c x : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c} ∧
     dist a x + dist b x + dist c x ≤ S P) := by
  obtain ⟨D0,net0,h0⟩ := min_T3 hp
  have h : D0 ≤ S P := by
    refine below P (Finset.card_pos.mp (by omega)) _ ?_
    intro Q hs G ht
    rcases extract3 ht hs hp with ⟨a,b,c,x,he,hc⟩
    · exact (h0 a b c x he).trans hc
  obtain ⟨a,b,c,x,he,hv⟩ := net0
  refine ⟨a,b,c,x,he,?_⟩
  rw [hv]
  exact h

lemma optimum4 (hp : P.card = 4) :
   (∃ a b c d x y : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d} ∧
     dist a x + dist b x + dist c y + dist d y + dist x y ≤ S P) := by
  obtain ⟨D0,net0,h0⟩ := min_T4 hp
  have h : D0 ≤ S P := by
    refine below P (Finset.card_pos.mp (by omega)) _ ?_
    intro Q hs G ht
    rcases extract4 ht hs hp with ⟨a,b,c,d,x,y,he,hc⟩
    · exact (h0 a b c d x y he).trans hc
  obtain ⟨a,b,c,d,x,y,he,hv⟩ := net0
  refine ⟨a,b,c,d,x,y,he,?_⟩
  rw [hv]
  exact h

lemma optimum5 (hp : P.card = 5) :
   (∃ a b c d e x y z : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z ≤ S P) := by
  obtain ⟨D0,net0,h0⟩ := min_T5 hp
  have h : D0 ≤ S P := by
    refine below P (Finset.card_pos.mp (by omega)) _ ?_
    intro Q hs G ht
    rcases extract5 ht hs hp with ⟨a,b,c,d,e,x,y,z,he,hc⟩
    · exact (h0 a b c d e x y z he).trans hc
  obtain ⟨a,b,c,d,e,x,y,z,he,hv⟩ := net0
  refine ⟨a,b,c,d,e,x,y,z,he,?_⟩
  rw [hv]
  exact h

lemma optimum6 (hp : P.card = 6) :
   (∃ a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t ≤ S P) ∨
   (∃ a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w ≤ S P) := by
  obtain ⟨D0,net0,h0⟩ := min_T6 hp
  obtain ⟨D1,net1,h1⟩ := min_S6 hp
  have h : min D0 D1 ≤ S P := by
    refine below P (Finset.card_pos.mp (by omega)) _ ?_
    intro Q hs G ht
    rcases extract6 ht hs hp with ⟨a,b,c,d,e,f,x,y,z,t,he,hc⟩|⟨a,b,c,d,e,f,x,y,z,w,he,hc⟩
    · exact (min_le_left _ _).trans ((h0 a b c d e f x y z t he).trans hc)
    · exact (min_le_right _ _).trans ((h1 a b c d e f x y z w he).trans hc)
  rcases le_total D0 D1 with hle|hle
  · left
    obtain ⟨a,b,c,d,e,f,x,y,z,t,he,hv⟩ := net0
    refine ⟨a,b,c,d,e,f,x,y,z,t,he,?_⟩
    rw [hv]
    exact (le_min le_rfl hle).trans h
  · right
    obtain ⟨a,b,c,d,e,f,x,y,z,w,he,hv⟩ := net1
    refine ⟨a,b,c,d,e,f,x,y,z,w,he,?_⟩
    rw [hv]
    exact (le_min hle le_rfl).trans h

lemma optimum7 (hp : P.card = 7) :
   (∃ a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w ≤ S P) ∨
   (∃ a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)), P = {a,b,c,d,e,f,g} ∧
     dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w ≤ S P) := by
  obtain ⟨D0,net0,h0⟩ := min_T7 hp
  obtain ⟨D1,net1,h1⟩ := min_S7 hp
  have h : min D0 D1 ≤ S P := by
    refine below P (Finset.card_pos.mp (by omega)) _ ?_
    intro Q hs G ht
    rcases extract7 ht hs hp with ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,hc⟩|⟨a,b,c,d,e,f,g,x,y,z,t,w,he,hc⟩
    · exact (min_le_left _ _).trans ((h0 a b c d e f g x y z t w he).trans hc)
    · exact (min_le_right _ _).trans ((h1 a b c d e f g x y z t w he).trans hc)
  rcases le_total D0 D1 with hle|hle
  · left
    obtain ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,hv⟩ := net0
    refine ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,?_⟩
    rw [hv]
    exact (le_min le_rfl hle).trans h
  · right
    obtain ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,hv⟩ := net1
    refine ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,?_⟩
    rw [hv]
    exact (le_min hle le_rfl).trans h

end

/- First variation at a junction. A coincident arm contributes one unit to the
error bound, while three nonzero arms must balance. -/
section
open scoped RealInnerProductSpace

lemma first_order (v C : ℝ) (hyp : ∀ t : ℝ, 0 ≤ t → 0 ≤ t*v+t^2*C) : 0 ≤ v := by
  by_contra! h
  obtain ⟨t,ht,hb⟩ : ∃ t : ℝ, 0 < t ∧ t*C < -v := by
    rcases lt_or_ge 0 C with hc|hc
    · refine ⟨(-v/2)/C,div_pos (div_pos (neg_pos.mpr h) (by norm_num)) hc,?_⟩
      rw [div_mul_cancel₀ _ hc.ne']
      linarith
    exact ⟨1,one_pos,by linarith⟩
  have hneg := mul_neg_of_pos_of_neg ht (show v+t*C<0 by linarith)
  linarith only [hyp t ht.le,hneg]

lemma sixty {u v : (EuclideanSpace ℝ (Fin 2))} (hu : ‖u‖=1) (hv : ‖v‖=1) (h : ‖u+v‖=1) :
    2 * ⟪u,v⟫ = -1 := by
  have e := norm_add_sq_real u v
  rw [hu,hv,h] at e
  linarith

lemma gram (a b c : (EuclideanSpace ℝ (Fin 2))) :
    ⟪a,a⟫ * ⟪b,b⟫ * ⟪c,c⟫ + 2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ =
    ⟪a,a⟫*⟪b,c⟫^2 + ⟪b,b⟫*⟪a,c⟫^2 + ⟪c,c⟫*⟪a,b⟫^2 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two]
  simp [RCLike.inner_apply]
  ring

/-- A nonzero unit sum determines the unordered pair of unit vectors in the plane. -/
lemma axis {u v w z : (EuclideanSpace ℝ (Fin 2))} (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) (hz : ‖z‖=1)
    (hs : u+v = w+z) (hn : ‖u+v‖=1) :
    w = u ∧ z = v ∨ w = v ∧ z = u := by
  have h1 := sixty hu hv hn
  have h2 := sixty hw hz (hs ▸ hn)
  have h3 : 2 * ⟪u+v,w⟫ = 1 := by
    rw [hs,inner_add_left,real_inner_self_eq_norm_sq,hw,real_inner_comm w z]
    linarith only [h2]
  have h4 : ⟪u+v,w-u⟫ = 0 := by
    rw [inner_sub_right,inner_add_left _ _ u,real_inner_self_eq_norm_sq,hu,real_inner_comm u v]
    linarith only [h1,h3]
  have h5 : ⟪u+v,w-v⟫ = 0 := by
    rw [inner_sub_right,inner_add_left _ _ v,real_inner_self_eq_norm_sq,hv]
    linarith only [h1,h3]
  have h6 : ⟪w-u,w-v⟫ = 0 := by
    rw [inner_add_left] at h3
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,hw,
      real_inner_comm v w]
    linarith only [h1,h3]
  have g := gram (u+v) (w-u) (w-v)
  simp only [h4,h5,h6,real_inner_self_eq_norm_sq,hn] at g
  have hor : w = u ∨ w = v := by simpa [sub_eq_zero] using g
  rcases hor with rfl|rfl
  · exact .inl ⟨rfl,add_left_cancel hs.symm⟩
  · exact .inr ⟨rfl,add_left_cancel (hs.symm.trans (add_comm _ _))⟩

lemma packing {u v w z : (EuclideanSpace ℝ (Fin 2))} (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) (hz : ‖z‖=1)
    (h1 : 2*⟪u,v⟫ ≤ -1) (h2 : 2*⟪u,w⟫ ≤ -1) (h3 : 2*⟪u,z⟫ ≤ -1)
    (h4 : 2*⟪v,w⟫ ≤ -1) (h5 : 2*⟪v,z⟫ ≤ -1) (h6 : 2*⟪w,z⟫ ≤ -1) : False := by
  have h := sq_nonneg ‖u+v+w+z‖
  simp only [norm_add_sq_real,inner_add_left,hu,hv,hw,hz] at h
  linarith only [h,h1,h2,h3,h4,h5,h6]

section
variable {R : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} (hR : ∀ x a : (EuclideanSpace ℝ (Fin 2)), R x a = (dist a x)⁻¹ • (a-x))
include hR

lemma ray_norm {a x : (EuclideanSpace ℝ (Fin 2))} (ha : a ≠ x) : ‖R x a‖ = 1 := by
  have ht : 0 < dist a x := dist_pos.mpr ha
  rw [hR,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (dist a x)⁻¹),
    ← dist_eq_norm,inv_mul_cancel₀ ht.ne']

lemma along (x a : (EuclideanSpace ℝ (Fin 2))) : dist a x • R x a = a-x := by
  by_cases ha : a = x
  · simp [ha]
  rw [hR,smul_smul,mul_inv_cancel₀ (dist_pos.mpr ha).ne',one_smul]

/-- An upper tangent estimate with a quadratic error also at a terminal. -/
lemma shift (a x u : (EuclideanSpace ℝ (Fin 2))) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    dist a (x+t • u) ≤ dist a x + t * ((if a = x then (1:ℝ) else 0) * ‖u‖ - ⟪R x a,u⟫) + t^2*C := by
  by_cases ha : a = x
  · refine ⟨0,fun t ht => ?_⟩
    subst a
    simp [hR,dist_eq_norm,norm_smul,Real.norm_of_nonneg ht]
  have ht : 0 < dist a x := dist_pos.mpr ha
  refine ⟨‖u‖^2/(2*dist a x),fun t h => ?_⟩
  have hd : dist a (x+t • u)^2 =
      dist a x ^ 2 - 2*t*(dist a x * ⟪R x a,u⟫) + t^2*‖u‖^2 := by
    rw [← real_inner_smul_left,along hR,dist_eq_norm,← sub_sub,norm_sub_sq_real,
      real_inner_smul_right,norm_smul,Real.norm_of_nonneg h,dist_eq_norm]
    ring
  have hmul : 2*dist a x*(‖u‖^2 / (2*dist a x)) = ‖u‖^2 := by
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*dist a x ≠ 0)]
  rw [if_neg ha]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hd,sq_nonneg (dist a (x+t • u)-dist a x),
    congrArg (fun z : ℝ => t^2*z) hmul]

lemma force {a b c x : (EuclideanSpace ℝ (Fin 2))} (h : ∀ v : (EuclideanSpace ℝ (Fin 2)), dist a x + dist b x + dist c x ≤
      dist a v + dist b v + dist c v) :
    ‖R x a + R x b + R x c‖ ≤ (if a = x then (1:ℝ) else 0) + (if b = x then (1:ℝ) else 0) + (if c = x then (1:ℝ) else 0) := by
  let u := R x a + R x b + R x c
  obtain ⟨A,ha⟩ := shift hR a x u
  obtain ⟨B,hb⟩ := shift hR b x u
  obtain ⟨C,hc⟩ := shift hR c x u
  let k := (if a = x then (1:ℝ) else 0) + (if b = x then (1:ℝ) else 0) + (if c = x then (1:ℝ) else 0)
  have hd : 0 ≤ k * ‖u‖ - ⟪u,u⟫ := by
    apply first_order _ (A+B+C)
    intro t ht
    have hi : ⟪u,u⟫ = ⟪R x a,u⟫ + ⟪R x b,u⟫ + ⟪R x c,u⟫ := by
      change ⟪R x a + R x b + R x c,u⟫ = _
      rw [inner_add_left,inner_add_left]
    rw [hi]
    unfold k
    linarith only [ha t ht,hb t ht,hc t ht,h (x+t • u)]
  rw [real_inner_self_eq_norm_sq] at hd
  change ‖u‖ ≤ k
  rcases (norm_nonneg u).eq_or_lt with hu|hu
  · rw [← hu]
    unfold k
    split_ifs <;> norm_num
  exact le_of_mul_le_mul_right (by linarith only [hd]) hu

lemma balanced {a b c x : (EuclideanSpace ℝ (Fin 2))} (h : ∀ v : (EuclideanSpace ℝ (Fin 2)), dist a x + dist b x + dist c x ≤
      dist a v + dist b v + dist c v)
    (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) :
    R x a + R x b + R x c = 0 := by
  apply norm_le_zero_iff.mp
  simpa [ha,hb,hc] using force hR h

lemma collision {a b x : (EuclideanSpace ℝ (Fin 2))} (h : ∀ v : (EuclideanSpace ℝ (Fin 2)), dist a x + dist b x + dist x x ≤
      dist a v + dist b v + dist x v) (ha : a ≠ x) (hb : b ≠ x) :
    2*⟪R x a,R x b⟫ ≤ -1 := by
  have hn : ‖R x a + R x b‖ ≤ 1 := by
    have h0 : R x x = 0 := by simp [hR]
    simpa [ha,hb,h0] using force hR h
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [norm_add_sq_real,ray_norm hR ha,ray_norm hR hb] at hs
  linarith

lemma opposite (x a : (EuclideanSpace ℝ (Fin 2))) : R a x = - R x a := by
  rw [hR,hR,dist_comm x a,← smul_neg,neg_sub]

end

end

/- Gluing estimates allow a local replacement even when some vertices coincide. -/
section
open scoped RealInnerProductSpace

variable {S : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ} {a b c d x y : (EuclideanSpace ℝ (Fin 2))}

section
variable (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), S {a,b} ≤ dist a b) (join : ∀ A B C : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B ∪ C → ∀ x ∈ B, x ∈ C → S A ≤ S B + S C)
include pair join

lemma grow {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :
    S (insert y A) ≤ D + dist x y := by
  apply (join _ A {x,y} _ x hx (by simp)).trans (add_le_add h (pair x y))
  intro z hz
  rcases Finset.mem_insert.mp hz with he|he
  · exact Finset.mem_union_right _ (by simp [he])
  · exact Finset.mem_union_left _ he

lemma keep {A B : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S B ≤ D)
    (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ B) (ha : A ⊆ B) : S A ≤ D := by
  have e : S {x} ≤ 0 := by simpa using pair x x
  have hj := join A B {x} (ha.trans Finset.subset_union_left) x hx (by simp)
  linarith only [hj,e,h]

lemma hub (a b c x : (EuclideanSpace ℝ (Fin 2))) : S {a,b,c} ≤ dist a x + dist b x + dist c x := by
  have h := grow pair join (grow pair join (pair a x) x b (by simp)) x c (by simp)
  rw [dist_comm x b,dist_comm x c] at h
  exact keep pair join h x (by simp) (by simp [Finset.insert_subset_iff])

lemma equilibrium {R : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} (hR : ∀ x a : (EuclideanSpace ℝ (Fin 2)), R x a = (dist a x)⁻¹ • (a-x))
    (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x)
    (h : dist a x + dist b x + dist c x ≤ S {a,b,c}) :
    R x a + R x b + R x c = 0 :=
  balanced hR (fun v => h.trans (hub pair join a b c v)) ha hb hc

lemma extreme_pair {R : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} (hR : ∀ x a : (EuclideanSpace ℝ (Fin 2)), R x a = (dist a x)⁻¹ • (a-x))
    (ha : a ≠ x) (hb : b ≠ x) (h : dist a x + dist b x ≤ S {a,b,x}) :
    2*⟪R x a,R x b⟫ ≤ -1 := by
  apply collision hR _ ha hb
  intro v
  rw [dist_self,add_zero]
  exact h.trans (hub pair join a b x v)

lemma four_rays (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ y) (hd : d ≠ y)
    (he : x = y) (h : dist a x + dist b x + dist c y + dist d y ≤ S {x,y,a,b,c,d}) :
    False := by
  subst y
  let R := fun x a : (EuclideanSpace ℝ (Fin 2)) => (dist a x)⁻¹ • (a-x)
  have hR : ∀ x a, R x a = (dist a x)⁻¹ • (a-x) := fun _ _ => rfl
  have opp (i j k l : (EuclideanSpace ℝ (Fin 2))) (hi : i ≠ x) (hj : j ≠ x)
      (hz : dist i x + dist j x + dist k x + dist l x ≤ S {x,x,i,j,k,l}) :
      2*⟪R x i,R x j⟫ ≤ -1 := by
    apply extreme_pair pair join hR hi hj
    have hu := grow pair join (grow pair join (le_refl (S {i,j,x})) x k (by simp)) x l (by simp)
    rw [dist_comm x k,dist_comm x l] at hu
    have hee := keep pair join (A:={x,x,i,j,k,l}) hu x (by simp)
      (by simp [Finset.insert_subset_iff])
    linarith only [hee,hz]
  apply packing (ray_norm hR ha) (ray_norm hR hb) (ray_norm hR hc) (ray_norm hR hd)
  · apply opp a b c d ha hb
    exact h
  · apply opp a c b d ha hc
    rw [show ({x,x,a,c,b,d} : Finset (EuclideanSpace ℝ (Fin 2))) = {x,x,a,b,c,d} by
      ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]]
    linarith only [h]
  · apply opp a d b c ha hd
    rw [show ({x,x,a,d,b,c} : Finset (EuclideanSpace ℝ (Fin 2))) = {x,x,a,b,c,d} by
      ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]]
    linarith only [h]
  · apply opp b c a d hb hc
    rw [show ({x,x,b,c,a,d} : Finset (EuclideanSpace ℝ (Fin 2))) = {x,x,a,b,c,d} by
      ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]]
    linarith only [h]
  · apply opp b d a c hb hd
    rw [show ({x,x,b,d,a,c} : Finset (EuclideanSpace ℝ (Fin 2))) = {x,x,a,b,c,d} by
      ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]]
    linarith only [h]
  · apply opp c d a b hc hd
    rw [show ({x,x,c,d,a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {x,x,a,b,c,d} by
      ext v;simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]]
    linarith only [h]

end

end

section
variable {S : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ}
variable (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), S {a,b} ≤ dist a b) (join : ∀ A B C : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B ∪ C → ∀ x ∈ B, x ∈ C → S A ≤ S B + S C)
include pair join

lemma upper_T3 (a b c x : (EuclideanSpace ℝ (Fin 2))) :
    S {a,b,c} ≤ dist a x + dist b x + dist c x := by
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have u := keep pair join (A:={a,b,c})
    (step (step (pair a x) x b (by simp)) x c (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
  rw [dist_comm x b,dist_comm x c] at u
  linarith only [u]

lemma upper_T4 (a b c d x y : (EuclideanSpace ℝ (Fin 2))) :
    S {a,b,c,d} ≤ dist a x + dist b x + dist c y + dist d y + dist x y := by
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have u := keep pair join (A:={a,b,c,d})
    (step (step (step (step (pair a x) x b (by simp)) x y (by simp)) y c (by simp)) y d (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
  rw [dist_comm x b,dist_comm y c,dist_comm y d] at u
  linarith only [u]

lemma upper_T5 (a b c d e x y z : (EuclideanSpace ℝ (Fin 2))) :
    S {a,b,c,d,e} ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z := by
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have u := keep pair join (A:={a,b,c,d,e})
    (step (step (step (step (step (step (pair a x) x b (by simp)) x z (by simp)) z e (by simp)) z y (by simp)) y c (by simp)) y d (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
  rw [dist_comm x b,dist_comm z e,dist_comm z y,dist_comm y c,dist_comm y d] at u
  linarith only [u]

lemma upper_T6 (a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2))) :
    S {a,b,c,d,e,f} ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t := by
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have u := keep pair join (A:={a,b,c,d,e,f})
    (step (step (step (step (step (step (step (step (pair a x) x b (by simp)) x z (by simp)) z e (by simp)) z t (by simp)) t f (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
  rw [dist_comm x b,dist_comm z e,dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at u
  linarith only [u]

lemma upper_S6 (a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2))) :
    S {a,b,c,d,e,f} ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w := by
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have u := keep pair join (A:={a,b,c,d,e,f})
    (step (step (step (step (step (step (step (step (pair a x) x b (by simp)) x w (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) w z (by simp)) z e (by simp)) z f (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
  rw [dist_comm x b,dist_comm w y,dist_comm y c,dist_comm y d,dist_comm w z,dist_comm z e,dist_comm z f] at u
  linarith only [u]

lemma upper_T7 (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2))) :
    S {a,b,c,d,e,f,g} ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w := by
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have u := keep pair join (A:={a,b,c,d,e,f,g})
    (step (step (step (step (step (step (step (step (step (step (pair a x) x b (by simp)) x z (by simp)) z e (by simp)) z w (by simp)) w g (by simp)) w t (by simp)) t f (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
  rw [dist_comm x b,dist_comm z e,dist_comm w g,dist_comm w t,dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at u
  linarith only [u]

lemma upper_S7 (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2))) :
    S {a,b,c,d,e,f,g} ≤ dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w := by
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have u := keep pair join (A:={a,b,c,d,e,f,g})
    (step (step (step (step (step (step (step (step (step (step (pair a x) x b (by simp)) x w (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) w t (by simp)) t g (by simp)) t z (by simp)) z e (by simp)) z f (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
  rw [dist_comm x b,dist_comm w y,dist_comm y c,dist_comm y d,dist_comm w t,dist_comm t g,dist_comm t z,dist_comm z e,dist_comm z f] at u
  linarith only [u]

end

/- Split at a shared terminal. The two smaller sets must each have at least two
elements by the strict cardinal bounds on the other set. -/
section
lemma at_most2 (a b : (EuclideanSpace ℝ (Fin 2))) : ({a,b} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 2 := by
  have h := Finset.card_insert_le a ({b} : Finset (EuclideanSpace ℝ (Fin 2)))
  simpa using h

lemma at_most3 (a b c : (EuclideanSpace ℝ (Fin 2))) : ({a,b,c} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 3 := by
  have h := Finset.card_insert_le a ({b,c} : Finset (EuclideanSpace ℝ (Fin 2)))
  have h1 := at_most2 b c
  omega

lemma at_most4 (a b c d : (EuclideanSpace ℝ (Fin 2))) : ({a,b,c,d} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 4 := by
  have h := Finset.card_insert_le a ({b,c,d} : Finset (EuclideanSpace ℝ (Fin 2)))
  have h1 := at_most3 b c d
  omega

lemma at_most5 (a b c d e : (EuclideanSpace ℝ (Fin 2))) : ({a,b,c,d,e} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 5 := by
  have h := Finset.card_insert_le a ({b,c,d,e} : Finset (EuclideanSpace ℝ (Fin 2)))
  have h1 := at_most4 b c d e
  omega

lemma at_most6 (a b c d e f : (EuclideanSpace ℝ (Fin 2))) : ({a,b,c,d,e,f} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 6 := by
  have h := Finset.card_insert_le a ({b,c,d,e,f} : Finset (EuclideanSpace ℝ (Fin 2)))
  have h1 := at_most5 b c d e f
  omega

variable {F S : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ} {P : Finset (EuclideanSpace ℝ (Fin 2))}

/-- A terminal junction splits a network into two smaller networks with
a terminal in common. The two smaller estimates add without loss. -/
lemma divide (merge : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B)
    (ih : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ A.card → A.card < P.card → Real.sqrt 3 * F A ≤ 2 * S A)
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} {u : (EuclideanSpace ℝ (Fin 2))}
    (he : P = A ∪ B) (ha : u ∈ A) (hb : u ∈ B)
    (ca : A.card < P.card) (cb : B.card < P.card)
    (hc : S A + S B ≤ S P) :
    Real.sqrt 3 * F P ≤ 2 * S P := by
  have pos : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨u,Finset.mem_inter.mpr ⟨ha,hb⟩⟩
  have ht := Finset.card_union_add_card_inter A B
  rw [← he] at ht
  have hu := merge A B u ha hb
  rw [← he] at hu
  have h1 := ih A (by omega) ca
  have h2 := ih B (by omega) cb
  linarith only [mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg 3),hc,h1,h2]

end

/- In a counterexample of minimum cardinality, no arm ending at a terminal can
vanish. -/
section
variable {S : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ}
variable (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), S {a,b} ≤ dist a b) (join : ∀ A B C : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B ∪ C → ∀ x ∈ B, x ∈ C → S A ≤ S B + S C)
include pair join

variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ}
variable (merge : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B)
    (ih : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ A.card → A.card < P.card → Real.sqrt 3 * F A ≤ 2 * S A)
    (bad : 2 * S P < Real.sqrt 3 * F P)
include merge ih bad

set_option maxHeartbeats 600000 in
omit join in
lemma detached_T3 (hp : P.card = 3) (a b c x : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c})
    (hl : dist a x + dist b x + dist c x ≤ S P) :
    a ≠ x ∧ b ≠ x ∧ c ≠ x := by
  refine ⟨?_,?_,?_⟩
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={b,a}) (B:={c,a}) (u:=a)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 b a
      omega
    · have h := at_most2 c a
      omega
    have h := add_le_add (pair b a) (pair c a)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b}) (B:={c,b}) (u:=b)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 a b
      omega
    · have h := at_most2 c b
      omega
    have h := add_le_add (pair a b) (pair c b)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,c}) (B:={b,c}) (u:=c)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 a c
      omega
    · have h := at_most2 b c
      omega
    have h := add_le_add (pair a c) (pair b c)
    rw [dist_self] at hl
    linarith only [h,hl]

set_option maxHeartbeats 600000 in
lemma detached_T4 (hp : P.card = 4) (a b c d x y : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d})
    (hl : dist a x + dist b x + dist c y + dist d y + dist x y ≤ S P) :
    a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={b,a}) (B:={a,c,d}) (u:=a)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 b a
      omega
    · have h := at_most3 a c d
      omega
    have h := add_le_add (pair b a) (upper_T3 pair join a c d y)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b}) (B:={b,c,d}) (u:=b)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 a b
      omega
    · have h := at_most3 b c d
      omega
    have h := add_le_add (pair a b) (upper_T3 pair join b c d y)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={d,c}) (B:={a,b,c}) (u:=c)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 d c
      omega
    · have h := at_most3 a b c
      omega
    have h := add_le_add (pair d c) (upper_T3 pair join a b c x)
    rw [dist_comm c x] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={c,d}) (B:={a,b,d}) (u:=d)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 c d
      omega
    · have h := at_most3 a b d
      omega
    have h := add_le_add (pair c d) (upper_T3 pair join a b d x)
    rw [dist_comm d x] at h
    rw [dist_self] at hl
    linarith only [h,hl]

set_option maxHeartbeats 600000 in
lemma detached_T5 (hp : P.card = 5) (a b c d e x y z : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z ≤ S P) :
    a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={b,a}) (B:={c,d,a,e}) (u:=a)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 b a
      omega
    · have h := at_most4 c d a e
      omega
    have h := add_le_add (pair b a) (upper_T4 pair join c d a e y z)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b}) (B:={c,d,b,e}) (u:=b)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 a b
      omega
    · have h := at_most4 c d b e
      omega
    have h := add_le_add (pair a b) (upper_T4 pair join c d b e y z)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={d,c}) (B:={a,b,c,e}) (u:=c)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 d c
      omega
    · have h := at_most4 a b c e
      omega
    have h := add_le_add (pair d c) (upper_T4 pair join a b c e x z)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={c,d}) (B:={a,b,d,e}) (u:=d)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 c d
      omega
    · have h := at_most4 a b d e
      omega
    have h := add_le_add (pair c d) (upper_T4 pair join a b d e x z)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst z
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b,e}) (B:={c,d,e}) (u:=e)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most3 a b e
      omega
    · have h := at_most3 c d e
      omega
    have h := add_le_add (upper_T3 pair join a b e x) (upper_T3 pair join c d e y)
    rw [dist_comm e x,dist_comm e y] at h
    rw [dist_self] at hl
    linarith only [h,hl]

set_option maxHeartbeats 600000 in
lemma detached_T6 (hp : P.card = 6) (a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e,f})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t ≤ S P) :
    a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ t := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={b,a}) (B:={c,d,a,e,f}) (u:=a)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 b a
      omega
    · have h := at_most5 c d a e f
      omega
    have h := add_le_add (pair b a) (upper_T5 pair join c d a e f y z t)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b}) (B:={c,d,b,e,f}) (u:=b)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 a b
      omega
    · have h := at_most5 c d b e f
      omega
    have h := add_le_add (pair a b) (upper_T5 pair join c d b e f y z t)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={d,c}) (B:={a,b,c,f,e}) (u:=c)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 d c
      omega
    · have h := at_most5 a b c f e
      omega
    have h := add_le_add (pair d c) (upper_T5 pair join a b c f e x t z)
    rw [dist_comm t z] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={c,d}) (B:={a,b,d,f,e}) (u:=d)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 c d
      omega
    · have h := at_most5 a b d f e
      omega
    have h := add_le_add (pair c d) (upper_T5 pair join a b d f e x t z)
    rw [dist_comm t z] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst z
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b,e}) (B:={c,d,e,f}) (u:=e)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most3 a b e
      omega
    · have h := at_most4 c d e f
      omega
    have h := add_le_add (upper_T3 pair join a b e x) (upper_T4 pair join c d e f y t)
    rw [dist_comm e x] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst t
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={c,d,f}) (B:={a,b,e,f}) (u:=f)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most3 c d f
      omega
    · have h := at_most4 a b e f
      omega
    have h := add_le_add (upper_T3 pair join c d f y) (upper_T4 pair join a b e f x z)
    rw [dist_comm f y,dist_comm f z] at h
    rw [dist_self] at hl
    linarith only [h,hl]

set_option maxHeartbeats 600000 in
lemma detached_S6 (hp : P.card = 6) (a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e,f})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w ≤ S P) :
    a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={b,a}) (B:={c,d,e,f,a}) (u:=a)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 b a
      omega
    · have h := at_most5 c d e f a
      omega
    have h := add_le_add (pair b a) (upper_T5 pair join c d e f a y z w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b}) (B:={c,d,e,f,b}) (u:=b)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 a b
      omega
    · have h := at_most5 c d e f b
      omega
    have h := add_le_add (pair a b) (upper_T5 pair join c d e f b y z w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={d,c}) (B:={a,b,e,f,c}) (u:=c)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 d c
      omega
    · have h := at_most5 a b e f c
      omega
    have h := add_le_add (pair d c) (upper_T5 pair join a b e f c x z w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={c,d}) (B:={a,b,e,f,d}) (u:=d)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 c d
      omega
    · have h := at_most5 a b e f d
      omega
    have h := add_le_add (pair c d) (upper_T5 pair join a b e f d x z w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst z
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={f,e}) (B:={a,b,c,d,e}) (u:=e)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 f e
      omega
    · have h := at_most5 a b c d e
      omega
    have h := add_le_add (pair f e) (upper_T5 pair join a b c d e x y w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst z
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={e,f}) (B:={a,b,c,d,f}) (u:=f)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 e f
      omega
    · have h := at_most5 a b c d f
      omega
    have h := add_le_add (pair e f) (upper_T5 pair join a b c d f x y w)
    rw [dist_self] at hl
    linarith only [h,hl]

set_option maxHeartbeats 600000 in
lemma detached_T7 (hp : P.card = 7) (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e,f,g})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w ≤ S P) :
    a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ t ∧ g ≠ w := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={b,a}) (B:={c,d,a,e,f,g}) (u:=a)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 b a
      omega
    · have h := at_most6 c d a e f g
      omega
    have h := add_le_add (pair b a) (upper_T6 pair join c d a e f g y z t w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b}) (B:={c,d,b,e,f,g}) (u:=b)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 a b
      omega
    · have h := at_most6 c d b e f g
      omega
    have h := add_le_add (pair a b) (upper_T6 pair join c d b e f g y z t w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={d,c}) (B:={a,b,c,f,e,g}) (u:=c)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 d c
      omega
    · have h := at_most6 a b c f e g
      omega
    have h := add_le_add (pair d c) (upper_T6 pair join a b c f e g x t z w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={c,d}) (B:={a,b,d,f,e,g}) (u:=d)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 c d
      omega
    · have h := at_most6 a b d f e g
      omega
    have h := add_le_add (pair c d) (upper_T6 pair join a b d f e g x t z w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst z
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b,e}) (B:={c,d,e,g,f}) (u:=e)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most3 a b e
      omega
    · have h := at_most5 c d e g f
      omega
    have h := add_le_add (upper_T3 pair join a b e x) (upper_T5 pair join c d e g f y w t)
    rw [dist_comm e x,dist_comm w t] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst t
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={c,d,f}) (B:={a,b,f,g,e}) (u:=f)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most3 c d f
      omega
    · have h := at_most5 a b f g e
      omega
    have h := add_le_add (upper_T3 pair join c d f y) (upper_T5 pair join a b f g e x w z)
    rw [dist_comm f y,dist_comm w z] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst w
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b,e,g}) (B:={c,d,f,g}) (u:=g)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most4 a b e g
      omega
    · have h := at_most4 c d f g
      omega
    have h := add_le_add (upper_T4 pair join a b e g x z) (upper_T4 pair join c d f g y t)
    rw [dist_comm g z,dist_comm g t] at h
    rw [dist_self] at hl
    linarith only [h,hl]

set_option maxHeartbeats 600000 in
lemma detached_S7 (hp : P.card = 7) (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e,f,g})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w ≤ S P) :
    a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ z ∧ g ≠ t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={b,a}) (B:={c,d,e,f,a,g}) (u:=a)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 b a
      omega
    · have h := at_most6 c d e f a g
      omega
    have h := add_le_add (pair b a) (upper_T6 pair join c d e f a g y z w t)
    rw [dist_comm w t] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst x
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={a,b}) (B:={c,d,e,f,b,g}) (u:=b)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 a b
      omega
    · have h := at_most6 c d e f b g
      omega
    have h := add_le_add (pair a b) (upper_T6 pair join c d e f b g y z w t)
    rw [dist_comm w t] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={d,c}) (B:={a,b,e,f,c,g}) (u:=c)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 d c
      omega
    · have h := at_most6 a b e f c g
      omega
    have h := add_le_add (pair d c) (upper_T6 pair join a b e f c g x z w t)
    rw [dist_comm w t] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst y
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={c,d}) (B:={a,b,e,f,d,g}) (u:=d)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 c d
      omega
    · have h := at_most6 a b e f d g
      omega
    have h := add_le_add (pair c d) (upper_T6 pair join a b e f d g x z w t)
    rw [dist_comm w t] at h
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst z
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={f,e}) (B:={a,b,c,d,e,g}) (u:=e)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 f e
      omega
    · have h := at_most6 a b c d e g
      omega
    have h := add_le_add (pair f e) (upper_S6 pair join a b c d e g x y t w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst z
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={e,f}) (B:={a,b,c,d,f,g}) (u:=f)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most2 e f
      omega
    · have h := at_most6 a b c d f g
      omega
    have h := add_le_add (pair e f) (upper_S6 pair join a b c d f g x y t w)
    rw [dist_self] at hl
    linarith only [h,hl]
  · intro hx
    subst t
    apply (not_le_of_gt bad)
    refine divide merge ih (A:={e,f,g}) (B:={a,b,c,d,g}) (u:=g)
      ?_ (by simp) (by simp) ?_ ?_ ?_
    · rw [he]; ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    · have h := at_most3 e f g
      omega
    · have h := at_most5 a b c d g
      omega
    have h := add_le_add (upper_T3 pair join e f g z) (upper_T5 pair join a b c d g x y w)
    rw [dist_comm g z] at h
    rw [dist_self] at hl
    linarith only [h,hl]

end

/- Rule out a collapsed internal edge by finding four nonzero outgoing arms.
First exclude coincidences spanning longer paths of junctions. -/
section
variable {S : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ}
variable (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), S {a,b} ≤ dist a b) (join : ∀ A B C : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B ∪ C → ∀ x ∈ B, x ∈ C → S A ≤ S B + S C)
include pair join

set_option maxHeartbeats 1400000 in
lemma separated_T4 (a b c d x y : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist x y ≤ S {a,b,c,d})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y) :
    x ≠ y := by
  obtain ⟨ha,hb,hc,hd⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have kxy : x ≠ y := by
    intro eq
    apply four_rays pair join ha hb hc hd eq
    have hk := keep pair join (A:={a,b,c,d})
      (step (le_refl (S {x,y,a,b,c,d})) x y (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    linarith only [hk,hl]
  exact kxy

set_option maxHeartbeats 1400000 in
lemma separated_T5 (a b c d e x y z : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z ≤ S {a,b,c,d,e})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z) :
    x ≠ z ∧ y ≠ z := by
  obtain ⟨ha,hb,hc,hd,he⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have kxy : x ≠ y := by
    intro eq
    apply four_rays pair join ha hb hc hd eq
    have hk := keep pair join (A:={a,b,c,d,e})
      (step (step (step (le_refl (S {x,y,a,b,c,d})) x z (by simp)) z e (by simp)) y z (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e] at hk
    linarith only [hk,hl]
  have kxz : x ≠ z := by
    intro eq
    apply four_rays pair join ha hb he (show y ≠ z by rw [← eq]; exact kxy.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e})
      (step (step (step (le_refl (S {x,z,a,b,e,y})) y c (by simp)) y d (by simp)) x z (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]
  have kyz : y ≠ z := by
    intro eq
    apply four_rays pair join hc hd he (show x ≠ z by rw [← eq]; exact kxy) eq
    have hk := keep pair join (A:={a,b,c,d,e})
      (step (step (step (le_refl (S {y,z,c,d,e,x})) x a (by simp)) x b (by simp)) y z (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b] at hk
    linarith only [hk,hl]
  exact ⟨kxz,kyz⟩

set_option maxHeartbeats 1400000 in
lemma separated_T6 (a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t ≤ S {a,b,c,d,e,f})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ t) :
    x ≠ z ∧ y ≠ t ∧ z ≠ t := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have kxy : x ≠ y := by
    intro eq
    apply four_rays pair join ha hb hc hd eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {x,y,a,b,c,d})) x z (by simp)) z e (by simp)) y t (by simp)) t f (by simp)) z t (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm t f] at hk
    linarith only [hk,hl]
  have kxt : x ≠ t := by
    intro eq
    apply four_rays pair join ha hb hf (show y ≠ t by rw [← eq]; exact kxy.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {x,t,a,b,f,y})) y c (by simp)) y d (by simp)) x z (by simp)) z e (by simp)) z t (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d,dist_comm z e] at hk
    linarith only [hk,hl]
  have kyz : y ≠ z := by
    intro eq
    apply four_rays pair join hc hd he (show x ≠ z by rw [← eq]; exact kxy) eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {y,z,c,d,e,x})) x a (by simp)) x b (by simp)) y t (by simp)) t f (by simp)) z t (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm t f] at hk
    linarith only [hk,hl]
  have kxz : x ≠ z := by
    intro eq
    apply four_rays pair join ha hb he (show t ≠ z by rw [← eq]; exact kxt.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {x,z,a,b,e,t})) t f (by simp)) x z (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm t z]
    linarith only [hk,hl]
  have kyt : y ≠ t := by
    intro eq
    apply four_rays pair join hc hd hf (show z ≠ t by rw [← eq]; exact kyz.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {y,t,c,d,f,z})) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) y t (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b] at hk
    linarith only [hk,hl]
  have kzt : z ≠ t := by
    intro eq
    apply four_rays pair join he (show x ≠ z by rw [eq]; exact kxt) hf (show y ≠ t by rw [← eq]; exact kyz) eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {z,t,e,x,f,y})) x a (by simp)) x b (by simp)) y c (by simp)) y d (by simp)) z t (by simp)) z (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]
  exact ⟨kxz,kyt,kzt⟩

set_option maxHeartbeats 1400000 in
lemma separated_S6 (a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w ≤ S {a,b,c,d,e,f})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ z) :
    x ≠ w ∧ y ≠ w ∧ z ≠ w := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have kxy : x ≠ y := by
    intro eq
    apply four_rays pair join ha hb hc hd eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {x,y,a,b,c,d})) x w (by simp)) y w (by simp)) w z (by simp)) z e (by simp)) z f (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w z,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]
  have kxz : x ≠ z := by
    intro eq
    apply four_rays pair join ha hb he hf eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {x,z,a,b,e,f})) x w (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) z w (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w y,dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]
  have kyz : y ≠ z := by
    intro eq
    apply four_rays pair join hc hd he hf eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {y,z,c,d,e,f})) y w (by simp)) w x (by simp)) x a (by simp)) x b (by simp)) z w (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w x,dist_comm x a,dist_comm x b] at hk
    linarith only [hk,hl]
  have kxw : x ≠ w := by
    intro eq
    apply four_rays pair join ha hb (show y ≠ w by rw [← eq]; exact kxy.symm) (show z ≠ w by rw [← eq]; exact kxz.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {x,w,a,b,y,z})) y c (by simp)) y d (by simp)) z e (by simp)) z f (by simp)) x w (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]
  have kyw : y ≠ w := by
    intro eq
    apply four_rays pair join hc hd (show x ≠ w by rw [← eq]; exact kxy) (show z ≠ w by rw [← eq]; exact kyz.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {y,w,c,d,x,z})) x a (by simp)) x b (by simp)) z e (by simp)) z f (by simp)) y w (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]
  have kzw : z ≠ w := by
    intro eq
    apply four_rays pair join he hf (show x ≠ w by rw [← eq]; exact kxz) (show y ≠ w by rw [← eq]; exact kyz) eq
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (le_refl (S {z,w,e,f,x,y})) x a (by simp)) x b (by simp)) y c (by simp)) y d (by simp)) z w (by simp)) z (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]
  exact ⟨kxw,kyw,kzw⟩

set_option maxHeartbeats 1400000 in
lemma separated_T7 (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w ≤ S {a,b,c,d,e,f,g})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ t ∧ g ≠ w) :
    x ≠ z ∧ y ≠ t ∧ z ≠ w ∧ t ≠ w := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have kxy : x ≠ y := by
    intro eq
    apply four_rays pair join ha hb hc hd eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {x,y,a,b,c,d})) x z (by simp)) z e (by simp)) y t (by simp)) t f (by simp)) z w (by simp)) w g (by simp)) t w (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm t f,dist_comm w g] at hk
    linarith only [hk,hl]
  have kxt : x ≠ t := by
    intro eq
    apply four_rays pair join ha hb hf (show y ≠ t by rw [← eq]; exact kxy.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {x,t,a,b,f,y})) y c (by simp)) y d (by simp)) x z (by simp)) z e (by simp)) z w (by simp)) w g (by simp)) t w (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d,dist_comm z e,dist_comm w g] at hk
    linarith only [hk,hl]
  have kyz : y ≠ z := by
    intro eq
    apply four_rays pair join hc hd he (show x ≠ z by rw [← eq]; exact kxy) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {y,z,c,d,e,x})) x a (by simp)) x b (by simp)) y t (by simp)) t f (by simp)) z w (by simp)) w g (by simp)) t w (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm t f,dist_comm w g] at hk
    linarith only [hk,hl]
  have kxw : x ≠ w := by
    intro eq
    apply four_rays pair join ha hb hg (show t ≠ w by rw [← eq]; exact kxt.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {x,w,a,b,g,t})) t f (by simp)) x z (by simp)) z e (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) z w (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm t f,dist_comm z e,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]
  have kyw : y ≠ w := by
    intro eq
    apply four_rays pair join hc hd hg (show z ≠ w by rw [← eq]; exact kyz.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {y,w,c,d,g,z})) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) y t (by simp)) t f (by simp)) t w (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b,dist_comm t f] at hk
    linarith only [hk,hl]
  have kzt : z ≠ t := by
    intro eq
    apply four_rays pair join he (show x ≠ z by rw [eq]; exact kxt) hf (show y ≠ t by rw [← eq]; exact kyz) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {z,t,e,x,f,y})) x a (by simp)) x b (by simp)) y c (by simp)) y d (by simp)) z w (by simp)) w g (by simp)) t w (by simp)) z (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm y c,dist_comm y d,dist_comm w g] at hk
    linarith only [hk,hl]
  have kxz : x ≠ z := by
    intro eq
    apply four_rays pair join ha hb he (show w ≠ z by rw [← eq]; exact kxw.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {x,z,a,b,e,w})) w g (by simp)) x z (by simp)) w t (by simp)) t f (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w g,dist_comm w t,dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm w z]
    linarith only [hk,hl]
  have kyt : y ≠ t := by
    intro eq
    apply four_rays pair join hc hd hf (show w ≠ t by rw [← eq]; exact kyw.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {y,t,c,d,f,w})) w g (by simp)) y t (by simp)) w z (by simp)) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w g,dist_comm w z,dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b] at hk
    rw [dist_comm w t]
    linarith only [hk,hl]
  have kzw : z ≠ w := by
    intro eq
    apply four_rays pair join he (show x ≠ z by rw [eq]; exact kxw) hg (show t ≠ w by rw [← eq]; exact kzt.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {z,w,e,x,g,t})) x a (by simp)) x b (by simp)) t f (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) z w (by simp)) z (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]
  have ktw : t ≠ w := by
    intro eq
    apply four_rays pair join hf (show y ≠ t by rw [eq]; exact kyw) hg (show z ≠ w by rw [← eq]; exact kzt) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {t,w,f,y,g,z})) y c (by simp)) y d (by simp)) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) t w (by simp)) t (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d,dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b] at hk
    linarith only [hk,hl]
  exact ⟨kxz,kyt,kzw,ktw⟩

set_option maxHeartbeats 1400000 in
lemma separated_S7 (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w ≤ S {a,b,c,d,e,f,g})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ z ∧ g ≠ t) :
    x ≠ w ∧ y ≠ w ∧ z ≠ t ∧ t ≠ w := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  have kxz : x ≠ z := by
    intro eq
    apply four_rays pair join ha hb he hf eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {x,z,a,b,e,f})) x w (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) z t (by simp)) t g (by simp)) t w (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w y,dist_comm y c,dist_comm y d,dist_comm t g] at hk
    linarith only [hk,hl]
  have kyz : y ≠ z := by
    intro eq
    apply four_rays pair join hc hd he hf eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {y,z,c,d,e,f})) y w (by simp)) w x (by simp)) x a (by simp)) x b (by simp)) z t (by simp)) t g (by simp)) t w (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w x,dist_comm x a,dist_comm x b,dist_comm t g] at hk
    linarith only [hk,hl]
  have kxy : x ≠ y := by
    intro eq
    apply four_rays pair join ha hb hc hd eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {x,y,a,b,c,d})) x w (by simp)) y w (by simp)) w t (by simp)) t g (by simp)) t z (by simp)) z e (by simp)) z f (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w t,dist_comm t g,dist_comm t z,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]
  have kxt : x ≠ t := by
    intro eq
    apply four_rays pair join ha hb hg (show z ≠ t by rw [← eq]; exact kxz.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {x,t,a,b,g,z})) z e (by simp)) z f (by simp)) x w (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) t w (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm z f,dist_comm w y,dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]
  have kyt : y ≠ t := by
    intro eq
    apply four_rays pair join hc hd hg (show z ≠ t by rw [← eq]; exact kyz.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {y,t,c,d,g,z})) z e (by simp)) z f (by simp)) y w (by simp)) w x (by simp)) x a (by simp)) x b (by simp)) t w (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm z f,dist_comm w x,dist_comm x a,dist_comm x b] at hk
    linarith only [hk,hl]
  have kzw : z ≠ w := by
    intro eq
    apply four_rays pair join he hf (show x ≠ w by rw [← eq]; exact kxz) (show y ≠ w by rw [← eq]; exact kyz) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {z,w,e,f,x,y})) x a (by simp)) x b (by simp)) y c (by simp)) y d (by simp)) z t (by simp)) t g (by simp)) t w (by simp)) z (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm y c,dist_comm y d,dist_comm t g] at hk
    linarith only [hk,hl]
  have kxw : x ≠ w := by
    intro eq
    apply four_rays pair join ha hb (show y ≠ w by rw [← eq]; exact kxy.symm) (show t ≠ w by rw [← eq]; exact kxt.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {x,w,a,b,y,t})) y c (by simp)) y d (by simp)) t g (by simp)) x w (by simp)) t z (by simp)) z e (by simp)) z f (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d,dist_comm t g,dist_comm t z,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]
  have kyw : y ≠ w := by
    intro eq
    apply four_rays pair join hc hd (show x ≠ w by rw [← eq]; exact kxy) (show t ≠ w by rw [← eq]; exact kyt.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {y,w,c,d,x,t})) x a (by simp)) x b (by simp)) t g (by simp)) y w (by simp)) t z (by simp)) z e (by simp)) z f (by simp)) y (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm t g,dist_comm t z,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]
  have kzt : z ≠ t := by
    intro eq
    apply four_rays pair join he hf hg (show w ≠ t by rw [← eq]; exact kzw.symm) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {z,t,e,f,g,w})) w x (by simp)) x a (by simp)) x b (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) z t (by simp)) z (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w x,dist_comm x a,dist_comm x b,dist_comm w y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm w t]
    linarith only [hk,hl]
  have ktw : t ≠ w := by
    intro eq
    apply four_rays pair join hg (show z ≠ t by rw [eq]; exact kzw) (show x ≠ w by rw [← eq]; exact kxt) (show y ≠ w by rw [← eq]; exact kyt) eq
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (le_refl (S {t,w,g,z,x,y})) x a (by simp)) x b (by simp)) y c (by simp)) y d (by simp)) z e (by simp)) z f (by simp)) t w (by simp)) t (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm y c,dist_comm y d,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]
  exact ⟨kxw,kyw,kzt,ktw⟩

end

/- A cheaper tripod at any one junction could be joined to the untouched edges.
This forces balance at every junction. -/
section
variable {S : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ}
variable (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), S {a,b} ≤ dist a b) (join : ∀ A B C : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B ∪ C → ∀ x ∈ B, x ∈ C → S A ≤ S B + S C)
include pair join

variable {R : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} (hR : ∀ x a : (EuclideanSpace ℝ (Fin 2)), R x a = (dist a x)⁻¹ • (a-x))
include hR

set_option maxHeartbeats 700000 in
lemma directions_T3 (a b c x : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c x ≤ S {a,b,c})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ x) :
    R x a + R x b + R x c = 0 := by
  obtain ⟨hax,hbx,hcx⟩ := hn
  exact equilibrium pair join hR hax hbx hcx hl

set_option maxHeartbeats 700000 in
lemma directions_T4 (a b c d x y : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist x y ≤ S {a,b,c,d})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ x ≠ y) :
    R x a + R x b + R x y = 0 ∧
    R y c + R y d + R y x = 0 := by
  obtain ⟨hax,hbx,hcy,hdy,hxy⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  refine ⟨?_,?_⟩
  · apply equilibrium pair join hR hax hbx hxy.symm
    have hk := keep pair join (A:={a,b,c,d})
      (step (step (le_refl (S {a,b,y})) y c (by simp)) y d (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d] at hk
    rw [dist_comm y x]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hcy hdy hxy
    have hk := keep pair join (A:={a,b,c,d})
      (step (step (le_refl (S {c,d,x})) x a (by simp)) x b (by simp)) c (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b] at hk
    linarith only [hk,hl]

set_option maxHeartbeats 700000 in
lemma directions_T5 (a b c d e x y z : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z ≤ S {a,b,c,d,e})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ x ≠ z ∧ y ≠ z) :
    R x a + R x b + R x z = 0 ∧
    R y c + R y d + R y z = 0 ∧
    R z e + R z x + R z y = 0 := by
  obtain ⟨hax,hbx,hcy,hdy,hez,hxz,hyz⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  refine ⟨?_,?_,?_⟩
  · apply equilibrium pair join hR hax hbx hxz.symm
    have hk := keep pair join (A:={a,b,c,d,e})
      (step (step (step (step (le_refl (S {a,b,z})) z e (by simp)) z y (by simp)) y c (by simp)) y d (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm z y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm z x]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hcy hdy hyz.symm
    have hk := keep pair join (A:={a,b,c,d,e})
      (step (step (step (step (le_refl (S {c,d,z})) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) c (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b] at hk
    rw [dist_comm z y]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hez hxz hyz
    have hk := keep pair join (A:={a,b,c,d,e})
      (step (step (step (step (le_refl (S {e,x,y})) x a (by simp)) x b (by simp)) y c (by simp)) y d (by simp)) e (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]

set_option maxHeartbeats 700000 in
lemma directions_T6 (a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t ≤ S {a,b,c,d,e,f})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ t ∧ x ≠ z ∧ y ≠ t ∧ z ≠ t) :
    R x a + R x b + R x z = 0 ∧
    R y c + R y d + R y t = 0 ∧
    R z e + R z x + R z t = 0 ∧
    R t f + R t y + R t z = 0 := by
  obtain ⟨hax,hbx,hcy,hdy,hez,hft,hxz,hyt,hzt⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  refine ⟨?_,?_,?_,?_⟩
  · apply equilibrium pair join hR hax hbx hxz.symm
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (step (le_refl (S {a,b,z})) z e (by simp)) z t (by simp)) t f (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm z x]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hcy hdy hyt.symm
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (step (le_refl (S {c,d,t})) t f (by simp)) t z (by simp)) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) c (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm t f,dist_comm t z,dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b] at hk
    rw [dist_comm t y]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hez hxz hzt.symm
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (step (le_refl (S {e,x,t})) x a (by simp)) x b (by simp)) t f (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) e (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm t z]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hft hyt hzt
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (step (le_refl (S {f,y,z})) y c (by simp)) y d (by simp)) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) f (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d,dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b] at hk
    linarith only [hk,hl]

set_option maxHeartbeats 700000 in
lemma directions_S6 (a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w ≤ S {a,b,c,d,e,f})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) :
    R x a + R x b + R x w = 0 ∧
    R y c + R y d + R y w = 0 ∧
    R z e + R z f + R z w = 0 ∧
    R w x + R w y + R w z = 0 := by
  obtain ⟨hax,hbx,hcy,hdy,hez,hfz,hxw,hyw,hzw⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  refine ⟨?_,?_,?_,?_⟩
  · apply equilibrium pair join hR hax hbx hxw.symm
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (step (le_refl (S {a,b,w})) w y (by simp)) y c (by simp)) y d (by simp)) w z (by simp)) z e (by simp)) z f (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w y,dist_comm y c,dist_comm y d,dist_comm w z,dist_comm z e,dist_comm z f] at hk
    rw [dist_comm w x]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hcy hdy hyw.symm
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (step (le_refl (S {c,d,w})) w x (by simp)) x a (by simp)) x b (by simp)) w z (by simp)) z e (by simp)) z f (by simp)) c (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w x,dist_comm x a,dist_comm x b,dist_comm w z,dist_comm z e,dist_comm z f] at hk
    rw [dist_comm w y]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hez hfz hzw.symm
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (step (le_refl (S {e,f,w})) w x (by simp)) x a (by simp)) x b (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) e (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w x,dist_comm x a,dist_comm x b,dist_comm w y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm w z]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hxw hyw hzw
    have hk := keep pair join (A:={a,b,c,d,e,f})
      (step (step (step (step (step (step (le_refl (S {x,y,z})) x a (by simp)) x b (by simp)) y c (by simp)) y d (by simp)) z e (by simp)) z f (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm y c,dist_comm y d,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]

set_option maxHeartbeats 700000 in
lemma directions_T7 (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w ≤ S {a,b,c,d,e,f,g})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ t ∧ g ≠ w ∧ x ≠ z ∧ y ≠ t ∧ z ≠ w ∧ t ≠ w) :
    R x a + R x b + R x z = 0 ∧
    R y c + R y d + R y t = 0 ∧
    R z e + R z x + R z w = 0 ∧
    R t f + R t y + R t w = 0 ∧
    R w g + R w z + R w t = 0 := by
  obtain ⟨hax,hbx,hcy,hdy,hez,hft,hgw,hxz,hyt,hzw,htw⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply equilibrium pair join hR hax hbx hxz.symm
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {a,b,z})) z e (by simp)) z w (by simp)) w g (by simp)) w t (by simp)) t f (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm w g,dist_comm w t,dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm z x]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hcy hdy hyt.symm
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {c,d,t})) t f (by simp)) t w (by simp)) w g (by simp)) w z (by simp)) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) c (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm t f,dist_comm w g,dist_comm w z,dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b] at hk
    rw [dist_comm t y]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hez hxz hzw.symm
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {e,x,w})) x a (by simp)) x b (by simp)) w g (by simp)) w t (by simp)) t f (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) e (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm w g,dist_comm w t,dist_comm t f,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm w z]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hft hyt htw.symm
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {f,y,w})) y c (by simp)) y d (by simp)) w g (by simp)) w z (by simp)) z e (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) f (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm y c,dist_comm y d,dist_comm w g,dist_comm w z,dist_comm z e,dist_comm z x,dist_comm x a,dist_comm x b] at hk
    rw [dist_comm w t]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hgw hzw htw
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {g,z,t})) z e (by simp)) t f (by simp)) z x (by simp)) x a (by simp)) x b (by simp)) t y (by simp)) y c (by simp)) y d (by simp)) g (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm t f,dist_comm z x,dist_comm x a,dist_comm x b,dist_comm t y,dist_comm y c,dist_comm y d] at hk
    linarith only [hk,hl]

set_option maxHeartbeats 700000 in
lemma directions_S7 (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w ≤ S {a,b,c,d,e,f,g})
    (hn : a ≠ x ∧ b ≠ x ∧ c ≠ y ∧ d ≠ y ∧ e ≠ z ∧ f ≠ z ∧ g ≠ t ∧ x ≠ w ∧ y ≠ w ∧ z ≠ t ∧ t ≠ w) :
    R x a + R x b + R x w = 0 ∧
    R y c + R y d + R y w = 0 ∧
    R z e + R z f + R z t = 0 ∧
    R t g + R t z + R t w = 0 ∧
    R w x + R w y + R w t = 0 := by
  obtain ⟨hax,hbx,hcy,hdy,hez,hfz,hgt,hxw,hyw,hzt,htw⟩ := hn
  have step {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (h : S A ≤ D) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :=
    grow pair join h x y hx
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply equilibrium pair join hR hax hbx hxw.symm
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {a,b,w})) w y (by simp)) y c (by simp)) y d (by simp)) w t (by simp)) t g (by simp)) t z (by simp)) z e (by simp)) z f (by simp)) a (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w y,dist_comm y c,dist_comm y d,dist_comm w t,dist_comm t g,dist_comm t z,dist_comm z e,dist_comm z f] at hk
    rw [dist_comm w x]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hcy hdy hyw.symm
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {c,d,w})) w x (by simp)) x a (by simp)) x b (by simp)) w t (by simp)) t g (by simp)) t z (by simp)) z e (by simp)) z f (by simp)) c (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm w x,dist_comm x a,dist_comm x b,dist_comm w t,dist_comm t g,dist_comm t z,dist_comm z e,dist_comm z f] at hk
    rw [dist_comm w y]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hez hfz hzt.symm
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {e,f,t})) t g (by simp)) t w (by simp)) w x (by simp)) x a (by simp)) x b (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) e (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm t g,dist_comm w x,dist_comm x a,dist_comm x b,dist_comm w y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm t z]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hgt hzt htw.symm
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {g,z,w})) z e (by simp)) z f (by simp)) w x (by simp)) x a (by simp)) x b (by simp)) w y (by simp)) y c (by simp)) y d (by simp)) g (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm z e,dist_comm z f,dist_comm w x,dist_comm x a,dist_comm x b,dist_comm w y,dist_comm y c,dist_comm y d] at hk
    rw [dist_comm w t]
    linarith only [hk,hl]
  · apply equilibrium pair join hR hxw hyw htw
    have hk := keep pair join (A:={a,b,c,d,e,f,g})
      (step (step (step (step (step (step (step (step (le_refl (S {x,y,t})) x a (by simp)) x b (by simp)) y c (by simp)) y d (by simp)) t g (by simp)) t z (by simp)) z e (by simp)) z f (by simp)) x (by simp) (by simp [Finset.insert_subset_iff])
    rw [dist_comm x a,dist_comm x b,dist_comm y c,dist_comm y d,dist_comm t g,dist_comm t z,dist_comm z e,dist_comm z f] at hk
    linarith only [hk,hl]

end

section
lemma order_pair {a b x A B U V : (EuclideanSpace ℝ (Fin 2))}
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1)
    (ea : a = x + dist a x • A) (eb : b = x + dist b x • B)
    (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) (hs : U+V = A+B) (hn : ‖U+V‖ = 1) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p+q = dist a x + dist b x ∧
      ({a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {x + p • U,x + q • V} := by
  rcases axis hu hv ha hb hs hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨dist a x,dist b x,dist_nonneg,dist_nonneg,rfl,?_⟩
    rw [← ea,← eb]
  · refine ⟨dist b x,dist a x,dist_nonneg,dist_nonneg,add_comm _ _,?_⟩
    rw [← ea,← eb,Finset.pair_comm]

lemma sort_arms {a b x A B U V Z : (EuclideanSpace ℝ (Fin 2))}
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1)
    (ea : a = x + dist a x • A) (eb : b = x + dist b x • B)
    (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) (hz : ‖Z‖ = 1)
    (hs : U+V+Z = 0) (h : A+B + -Z = 0) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p+q = dist a x + dist b x ∧
      ({a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {x + p • (-U),x + q • (-V)} := by
  have h₁ : -U + -V = Z := by
    rw [← neg_add,eq_neg_of_add_eq_zero_left hs,neg_neg]
  have h₂ : A+B = Z := by
    rw [eq_neg_of_add_eq_zero_left h,neg_neg]
  exact order_pair ha hb ea eb (by rw [norm_neg,hu]) (by rw [norm_neg,hv])
    (h₁.trans h₂.symm) (by rw [h₁,hz])

lemma spin {A B U V Z : (EuclideanSpace ℝ (Fin 2))}
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1)
    (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) (hz : ‖Z‖ = 1)
    (hs : U+V+Z = 0) (h : A+B + -Z = 0) :
    A = -U ∧ B = -V ∨ A = -V ∧ B = -U := by
  have h₁ : -U + -V = Z := by
    rw [← neg_add,eq_neg_of_add_eq_zero_left hs,neg_neg]
  have h₂ : A+B = Z := by
    rw [eq_neg_of_add_eq_zero_left h,neg_neg]
  exact axis (by rw [norm_neg,hu]) (by rw [norm_neg,hv]) ha hb
    (h₁.trans h₂.symm) (by rw [h₁,hz])

end

/- Specialize the four estimates to the actual edge lengths. The order of the
two terminals at an end junction is immaterial. -/
section
variable {F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ} (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b) (merge : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B)
include pair merge

lemma frame1 (bound : H1) (a b c d e f g x y z t w U V W : (EuclideanSpace ℝ (Fin 2)))
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (h0 : U + V + W = 0)
    (hx : x = w + dist x w • U)
    (hy : y = w + dist y w • V)
    (ht : t = w + dist t w • W)
    (hz : z = t + dist z t • (-U))
    (hg : g = t + dist g t • (-V))
    (ha : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist a x + dist b x ∧
      ({a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {x + r • (-V),x + s • (-W)})
    (hc : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist c y + dist d y ∧
      ({c,d} : Finset (EuclideanSpace ℝ (Fin 2))) = {y + r • (-W),y + s • (-U)})
    (he : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist e z + dist f z ∧
      ({e,f} : Finset (EuclideanSpace ℝ (Fin 2))) = {z + r • V,z + s • W}) :
    Real.sqrt 3 * F {a,b,c,d,e,f,g} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w) := by
  obtain ⟨pa,pb,na,nb,la,ua⟩ := ha
  obtain ⟨pc,pd,nc,nd,lc,uc⟩ := hc
  obtain ⟨pe,pf,ne,nf,le,ue⟩ := he
  have h := bound F pair merge w U V W hU hV hW h0
    pa pb pc pd pe pf (dist g t) (dist x w) (dist y w) (dist z t) (dist t w)
    na nb nc nd ne nf dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
  dsimp only at h
  rw [← hx,← hy,← ht,← hz,← hg,← ua,← uc,← ue] at h
  rw [show ({a,b} ∪ {c,d} ∪ {e,f} ∪ {g}) = ({a,b,c,d,e,f,g} : Finset (EuclideanSpace ℝ (Fin 2))) by
    ext p; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto] at h
  linarith only [h,la,lc,le]

lemma frame2 (bound : H2) (a b c d e f g x y z t w U V W : (EuclideanSpace ℝ (Fin 2)))
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (h0 : U + V + W = 0)
    (hz : z = w + dist z w • U)
    (ht : t = w + dist t w • V)
    (hg : g = w + dist g w • W)
    (hx : x = z + dist x z • (-V))
    (he : e = z + dist e z • (-W))
    (hy : y = t + dist y t • (-U))
    (hf : f = t + dist f t • (-W))
    (ha : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist a x + dist b x ∧
      ({a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {x + r • U,x + s • W})
    (hc : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist c y + dist d y ∧
      ({c,d} : Finset (EuclideanSpace ℝ (Fin 2))) = {y + r • V,y + s • W}) :
    Real.sqrt 3 * F {a,b,c,d,e,f,g} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w) := by
  obtain ⟨pa,pb,na,nb,la,ua⟩ := ha
  obtain ⟨pc,pd,nc,nd,lc,uc⟩ := hc
  have h := bound F pair merge w U V W hU hV hW h0
    pa pb pc pd (dist e z) (dist f t) (dist g w) (dist x z) (dist y t) (dist z w) (dist t w)
    na nb nc nd dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
  dsimp only at h
  rw [← hz,← ht,← hg,← hx,← he,← hy,← hf,← ua,← uc] at h
  rw [show ({a,b} ∪ {c,d} ∪ {e} ∪ {f} ∪ {g}) = ({a,b,c,d,e,f,g} : Finset (EuclideanSpace ℝ (Fin 2))) by
    ext p; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto] at h
  linarith only [h,la,lc]

lemma frame3 (bound : H3) (a b c d e f g x y z t w U V W : (EuclideanSpace ℝ (Fin 2)))
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (h0 : U + V + W = 0)
    (hz : z = w + dist z w • U)
    (ht : t = w + dist t w • V)
    (hg : g = w + dist g w • W)
    (hx : x = z + dist x z • (-V))
    (he : e = z + dist e z • (-W))
    (hy : y = t + dist y t • (-W))
    (hf : f = t + dist f t • (-U))
    (ha : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist a x + dist b x ∧
      ({a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {x + r • U,x + s • W})
    (hc : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist c y + dist d y ∧
      ({c,d} : Finset (EuclideanSpace ℝ (Fin 2))) = {y + r • V,y + s • U}) :
    Real.sqrt 3 * F {a,b,c,d,e,f,g} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w) := by
  obtain ⟨pa,pb,na,nb,la,ua⟩ := ha
  obtain ⟨pc,pd,nc,nd,lc,uc⟩ := hc
  have h := bound F pair merge w U V W hU hV hW h0
    pa pb pc pd (dist e z) (dist f t) (dist g w) (dist x z) (dist y t) (dist z w) (dist t w)
    na nb nc nd dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
  dsimp only at h
  rw [← hz,← ht,← hg,← hx,← he,← hy,← hf,← ua,← uc] at h
  rw [show ({a,b} ∪ {c,d} ∪ {e} ∪ {f} ∪ {g}) = ({a,b,c,d,e,f,g} : Finset (EuclideanSpace ℝ (Fin 2))) by
    ext p; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto] at h
  linarith only [h,la,lc]

lemma frame4 (bound : H4) (a b c d e f g x y z t w U V W : (EuclideanSpace ℝ (Fin 2)))
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (h0 : U + V + W = 0)
    (hz : z = w + dist z w • U)
    (ht : t = w + dist t w • V)
    (hg : g = w + dist g w • W)
    (hx : x = z + dist x z • (-W))
    (he : e = z + dist e z • (-V))
    (hy : y = t + dist y t • (-W))
    (hf : f = t + dist f t • (-U))
    (ha : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist a x + dist b x ∧
      ({a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {x + r • U,x + s • V})
    (hc : ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = dist c y + dist d y ∧
      ({c,d} : Finset (EuclideanSpace ℝ (Fin 2))) = {y + r • V,y + s • U}) :
    Real.sqrt 3 * F {a,b,c,d,e,f,g} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w) := by
  obtain ⟨pa,pb,na,nb,la,ua⟩ := ha
  obtain ⟨pc,pd,nc,nd,lc,uc⟩ := hc
  have h := bound F pair merge w U V W hU hV hW h0
    pa pb pc pd (dist e z) (dist f t) (dist g w) (dist x z) (dist y t) (dist z w) (dist t w)
    na nb nc nd dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
  dsimp only at h
  rw [← hz,← ht,← hg,← hx,← he,← hy,← hf,← ua,← uc] at h
  rw [show ({a,b} ∪ {c,d} ∪ {e} ∪ {f} ∪ {g}) = ({a,b,c,d,e,f,g} : Finset (EuclideanSpace ℝ (Fin 2))) by
    ext p; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto] at h
  linarith only [h,la,lc]

end

/- Propagate directions from the middle junction and identify the two reflected
mixed chains. -/
section
lemma outward {a b x A B U V M Z : (EuclideanSpace ℝ (Fin 2))}
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1)
    (ea : a = x + dist a x • A) (eb : b = x + dist b x • B)
    (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) (hm : ‖M‖ = 1)
    (hs : U+V+M = 0) (h : A+B + -Z = 0) (he : Z = -M) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p+q = dist a x + dist b x ∧
      ({a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {x + p • U,x + q • V} := by
  have h₁ : U+V = -M := eq_neg_of_add_eq_zero_left hs
  have h₂ : A+B = -M := by
    rw [eq_neg_of_add_eq_zero_left h,neg_neg,he]
  exact order_pair ha hb ea eb hu hv (h₁.trans h₂.symm) (by rw [h₁,norm_neg,hm])

variable {F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ} (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b) (merge : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B)
include pair merge

lemma layout_S7 (b1 : H1) (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (Dax Dbx Dcy Ddy Dez Dfz Dgt Dxw Dyw Dzt Dtw : (EuclideanSpace ℝ (Fin 2)))
    (nax : ‖Dax‖ = 1)
    (nbx : ‖Dbx‖ = 1)
    (ncy : ‖Dcy‖ = 1)
    (ndy : ‖Ddy‖ = 1)
    (nez : ‖Dez‖ = 1)
    (nfz : ‖Dfz‖ = 1)
    (ngt : ‖Dgt‖ = 1)
    (nxw : ‖Dxw‖ = 1)
    (nyw : ‖Dyw‖ = 1)
    (nzt : ‖Dzt‖ = 1)
    (ntw : ‖Dtw‖ = 1)
    (eax : a = x + dist a x • Dax)
    (ebx : b = x + dist b x • Dbx)
    (ecy : c = y + dist c y • Dcy)
    (edy : d = y + dist d y • Ddy)
    (eez : e = z + dist e z • Dez)
    (efz : f = z + dist f z • Dfz)
    (egt : g = t + dist g t • Dgt)
    (exw : x = w + dist x w • Dxw)
    (eyw : y = w + dist y w • Dyw)
    (ezt : z = t + dist z t • Dzt)
    (etw : t = w + dist t w • Dtw)
    (hx : Dax + Dbx + -Dxw = 0)
    (hy : Dcy + Ddy + -Dyw = 0)
    (hz : Dez + Dfz + -Dzt = 0)
    (ht : Dgt + Dzt + -Dtw = 0)
    (hw : Dxw + Dyw + Dtw = 0) :
    Real.sqrt 3 * F {a,b,c,d,e,f,g} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w) := by
  rcases spin nzt ngt nxw nyw ntw hw (by rw [add_comm Dzt Dgt]; exact ht) with
    ⟨kzt,kgt⟩ | ⟨kzt,kgt⟩
  · exact frame1 pair merge b1 a b c d e f g x y z t w Dxw Dyw Dtw
      nxw nyw ntw (by simpa only [add_comm,add_left_comm,add_assoc] using hw)
      exw eyw etw
      (by rw [← kzt]; exact ezt)
      (by rw [← kgt]; exact egt)
      (sort_arms nax nbx eax ebx nyw ntw nxw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hx)
      (sort_arms ncy ndy ecy edy ntw nxw nyw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hy)
      (outward nez nfz eez efz nyw ntw nxw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hz kzt)
  · have h := frame1 pair merge b1 c d a b e f g y x z t w Dyw Dxw Dtw
      nyw nxw ntw (by simpa only [add_comm,add_left_comm,add_assoc] using hw)
      eyw exw etw
      (by rw [← kzt]; exact ezt)
      (by rw [← kgt]; exact egt)
      (sort_arms ncy ndy ecy edy nxw ntw nyw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hy)
      (sort_arms nax nbx eax ebx ntw nyw nxw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hx)
      (outward nez nfz eez efz nxw ntw nyw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hz kzt)
    rw [show ({c,d,a,b,e,f,g} : Finset (EuclideanSpace ℝ (Fin 2))) = {a,b,c,d,e,f,g} by
      ext p; simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm]] at h
    linarith only [h]

lemma layout_T7 (b2 : H2) (b3 : H3) (b4 : H4) (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (Dax Dbx Dcy Ddy Dez Dft Dgw Dxz Dyt Dzw Dtw : (EuclideanSpace ℝ (Fin 2)))
    (nax : ‖Dax‖ = 1)
    (nbx : ‖Dbx‖ = 1)
    (ncy : ‖Dcy‖ = 1)
    (ndy : ‖Ddy‖ = 1)
    (nez : ‖Dez‖ = 1)
    (nft : ‖Dft‖ = 1)
    (ngw : ‖Dgw‖ = 1)
    (nxz : ‖Dxz‖ = 1)
    (nyt : ‖Dyt‖ = 1)
    (nzw : ‖Dzw‖ = 1)
    (ntw : ‖Dtw‖ = 1)
    (eax : a = x + dist a x • Dax)
    (ebx : b = x + dist b x • Dbx)
    (ecy : c = y + dist c y • Dcy)
    (edy : d = y + dist d y • Ddy)
    (eez : e = z + dist e z • Dez)
    (eft : f = t + dist f t • Dft)
    (egw : g = w + dist g w • Dgw)
    (exz : x = z + dist x z • Dxz)
    (eyt : y = t + dist y t • Dyt)
    (ezw : z = w + dist z w • Dzw)
    (etw : t = w + dist t w • Dtw)
    (hx : Dax + Dbx + -Dxz = 0)
    (hy : Dcy + Ddy + -Dyt = 0)
    (hz : Dez + Dxz + -Dzw = 0)
    (ht : Dft + Dyt + -Dtw = 0)
    (hw : Dgw + Dzw + Dtw = 0) :
    Real.sqrt 3 * F {a,b,c,d,e,f,g} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w) := by
  have left := spin nxz nez ntw ngw nzw
    (by simpa only [add_comm,add_left_comm,add_assoc] using hw) (by rw [add_comm Dxz Dez]; exact hz)
  have right := spin nyt nft nzw ngw ntw
    (by simpa only [add_comm,add_left_comm,add_assoc] using hw) (by rw [add_comm Dyt Dft]; exact ht)
  rcases left with ⟨kxz,kez⟩ | ⟨kxz,kez⟩ <;>
    rcases right with ⟨kyt,kft⟩ | ⟨kyt,kft⟩
  · exact frame2 pair merge b2 a b c d e f g x y z t w Dzw Dtw Dgw
      nzw ntw ngw (by simpa only [add_comm,add_left_comm,add_assoc] using hw)
      ezw etw egw
      (by rw [← kxz]; exact exz)
      (by rw [← kez]; exact eez)
      (by rw [← kyt]; exact eyt)
      (by rw [← kft]; exact eft)
      (outward nax nbx eax ebx nzw ngw ntw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hx kxz)
      (outward ncy ndy ecy edy ntw ngw nzw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hy kyt)
  · exact frame3 pair merge b3 a b c d e f g x y z t w Dzw Dtw Dgw
      nzw ntw ngw (by simpa only [add_comm,add_left_comm,add_assoc] using hw)
      ezw etw egw
      (by rw [← kxz]; exact exz)
      (by rw [← kez]; exact eez)
      (by rw [← kyt]; exact eyt)
      (by rw [← kft]; exact eft)
      (outward nax nbx eax ebx nzw ngw ntw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hx kxz)
      (outward ncy ndy ecy edy ntw nzw ngw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hy kyt)
  · have h := frame3 pair merge b3 c d a b f e g y x t z w Dtw Dzw Dgw
      ntw nzw ngw (by simpa only [add_comm,add_left_comm,add_assoc] using hw)
      etw ezw egw
      (by rw [← kyt]; exact eyt)
      (by rw [← kft]; exact eft)
      (by rw [← kxz]; exact exz)
      (by rw [← kez]; exact eez)
      (outward ncy ndy ecy edy ntw ngw nzw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hy kyt)
      (outward nax nbx eax ebx nzw ntw ngw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hx kxz)
    rw [show ({c,d,a,b,f,e,g} : Finset (EuclideanSpace ℝ (Fin 2))) = {a,b,c,d,e,f,g} by
      ext p; simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm]] at h
    linarith only [h]
  · exact frame4 pair merge b4 a b c d e f g x y z t w Dzw Dtw Dgw
      nzw ntw ngw (by simpa only [add_comm,add_left_comm,add_assoc] using hw)
      ezw etw egw
      (by rw [← kxz]; exact exz)
      (by rw [← kez]; exact eez)
      (by rw [← kyt]; exact eyt)
      (by rw [← kft]; exact eft)
      (outward nax nbx eax ebx nzw ntw ngw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hx kxz)
      (outward ncy ndy ecy edy ntw nzw ngw
        (by simpa only [add_comm,add_left_comm,add_assoc] using hw) hy kyt)

end

section
lemma backwards {a x A : (EuclideanSpace ℝ (Fin 2))} (h : a = x + dist a x • A) :
    x = a + dist x a • (-A) := by
  rw [dist_comm x a,smul_neg,← sub_eq_add_neg,eq_sub_iff_add_eq]
  exact h.symm

variable {F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ} (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b) (merge : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B)
include pair merge

/- Split the first terminal into two copies, assigning zero lengths
to the new arms. The directions at the new junction are the opposites
of the three directions at the old junction. -/

lemma layout_T6 (b2 : H2) (b3 : H3) (b4 : H4) (a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)))
    (Dax Dbx Dcy Ddy Dez Dft Dxz Dyt Dzt : (EuclideanSpace ℝ (Fin 2)))
    (nax : ‖Dax‖ = 1)
    (nbx : ‖Dbx‖ = 1)
    (ncy : ‖Dcy‖ = 1)
    (ndy : ‖Ddy‖ = 1)
    (nez : ‖Dez‖ = 1)
    (nft : ‖Dft‖ = 1)
    (nxz : ‖Dxz‖ = 1)
    (nyt : ‖Dyt‖ = 1)
    (nzt : ‖Dzt‖ = 1)
    (eax : a = x + dist a x • Dax)
    (ebx : b = x + dist b x • Dbx)
    (ecy : c = y + dist c y • Dcy)
    (edy : d = y + dist d y • Ddy)
    (eez : e = z + dist e z • Dez)
    (eft : f = t + dist f t • Dft)
    (exz : x = z + dist x z • Dxz)
    (eyt : y = t + dist y t • Dyt)
    (ezt : z = t + dist z t • Dzt)
    (hx : Dax + Dbx + -Dxz = 0)
    (hy : Dcy + Ddy + -Dyt = 0)
    (hz : Dez + Dxz + -Dzt = 0)
    (ht : Dft + Dyt + Dzt = 0) :
    Real.sqrt 3 * F {a,b,c,d,e,f} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t) := by
  have h := layout_T7 pair merge b2 b3 b4 c d a a f b e y a t x z
    Dcy Ddy (-Dbx) Dxz Dft Dbx Dez Dyt Dax (-Dzt) Dxz
    ncy ndy (by rw [norm_neg,nbx]) nxz nft nbx nez nyt nax (by rw [norm_neg,nzt]) nxz
    ecy edy (by simp) (by simp) eft ebx eez eyt eax (backwards ezt) exz
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hy)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using congrArg Neg.neg hx)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using ht)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hx)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hz)
  rw [show ({c,d,a,a,f,b,e} : Finset (EuclideanSpace ℝ (Fin 2))) = {a,b,c,d,e,f} by
    ext p; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto] at h
  simp only [dist_self,dist_comm t z] at h
  linarith only [h]

lemma layout_S6 (b1 : H1) (a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)))
    (Dax Dbx Dcy Ddy Dez Dfz Dxw Dyw Dzw : (EuclideanSpace ℝ (Fin 2)))
    (nax : ‖Dax‖ = 1)
    (nbx : ‖Dbx‖ = 1)
    (ncy : ‖Dcy‖ = 1)
    (ndy : ‖Ddy‖ = 1)
    (nez : ‖Dez‖ = 1)
    (nfz : ‖Dfz‖ = 1)
    (nxw : ‖Dxw‖ = 1)
    (nyw : ‖Dyw‖ = 1)
    (nzw : ‖Dzw‖ = 1)
    (eax : a = x + dist a x • Dax)
    (ebx : b = x + dist b x • Dbx)
    (ecy : c = y + dist c y • Dcy)
    (edy : d = y + dist d y • Ddy)
    (eez : e = z + dist e z • Dez)
    (efz : f = z + dist f z • Dfz)
    (exw : x = w + dist x w • Dxw)
    (eyw : y = w + dist y w • Dyw)
    (ezw : z = w + dist z w • Dzw)
    (hx : Dax + Dbx + -Dxw = 0)
    (hy : Dcy + Ddy + -Dyw = 0)
    (hz : Dez + Dfz + -Dzw = 0)
    (hw : Dxw + Dyw + Dzw = 0) :
    Real.sqrt 3 * F {a,b,c,d,e,f} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w) := by
  have h := layout_S7 pair merge b1 c d e f a a b y z a x w
    Dcy Ddy Dez Dfz (-Dbx) Dxw Dbx Dyw Dzw Dax Dxw
    ncy ndy nez nfz (by rw [norm_neg,nbx]) nxw nbx nyw nzw nax nxw
    ecy edy eez efz (by simp) (by simp) ebx eyw ezw eax exw
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hy)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hz)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using congrArg Neg.neg hx)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hx)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hw)
  rw [show ({c,d,e,f,a,a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {a,b,c,d,e,f} by
    ext p; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto] at h
  simp only [dist_self] at h
  linarith only [h]

lemma layout_T5 (b2 : H2) (b3 : H3) (b4 : H4) (a b c d e x y z : (EuclideanSpace ℝ (Fin 2)))
    (Dax Dbx Dcy Ddy Dez Dxz Dyz : (EuclideanSpace ℝ (Fin 2)))
    (nax : ‖Dax‖ = 1)
    (nbx : ‖Dbx‖ = 1)
    (ncy : ‖Dcy‖ = 1)
    (ndy : ‖Ddy‖ = 1)
    (nez : ‖Dez‖ = 1)
    (nxz : ‖Dxz‖ = 1)
    (nyz : ‖Dyz‖ = 1)
    (eax : a = x + dist a x • Dax)
    (ebx : b = x + dist b x • Dbx)
    (ecy : c = y + dist c y • Dcy)
    (edy : d = y + dist d y • Ddy)
    (eez : e = z + dist e z • Dez)
    (exz : x = z + dist x z • Dxz)
    (eyz : y = z + dist y z • Dyz)
    (hx : Dax + Dbx + -Dxz = 0)
    (hy : Dcy + Ddy + -Dyz = 0)
    (hz : Dez + Dxz + Dyz = 0) :
    Real.sqrt 3 * F {a,b,c,d,e} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z) := by
  have h := layout_T6 pair merge b2 b3 b4 c d a a e b y a z x
    Dcy Ddy (-Dbx) Dxz Dez Dbx Dyz Dax (-Dxz)
    ncy ndy (by rw [norm_neg,nbx]) nxz nez nbx nyz nax (by rw [norm_neg,nxz])
    ecy edy (by simp) (by simp) eez ebx eyz eax (backwards exz)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hy)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using congrArg Neg.neg hx)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hz)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hx)
  rw [show ({c,d,a,a,e,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {a,b,c,d,e} by
    ext p; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto] at h
  simp only [dist_self,dist_comm z x] at h
  linarith only [h]

lemma layout_T4 (b2 : H2) (b3 : H3) (b4 : H4) (a b c d x y : (EuclideanSpace ℝ (Fin 2)))
    (Dax Dbx Dcy Ddy Dxy : (EuclideanSpace ℝ (Fin 2)))
    (nax : ‖Dax‖ = 1)
    (nbx : ‖Dbx‖ = 1)
    (ncy : ‖Dcy‖ = 1)
    (ndy : ‖Ddy‖ = 1)
    (nxy : ‖Dxy‖ = 1)
    (eax : a = x + dist a x • Dax)
    (ebx : b = x + dist b x • Dbx)
    (ecy : c = y + dist c y • Dcy)
    (edy : d = y + dist d y • Ddy)
    (exy : x = y + dist x y • Dxy)
    (hx : Dax + Dbx + -Dxy = 0)
    (hy : Dcy + Ddy + Dxy = 0) :
    Real.sqrt 3 * F {a,b,c,d} ≤
      2 * (dist a x + dist b x + dist c y + dist d y + dist x y) := by
  have h := layout_T5 pair merge b2 b3 b4 c d a a b y a x
    Dcy Ddy (-Dbx) Dxy Dbx (-Dxy) Dax
    ncy ndy (by rw [norm_neg,nbx]) nxy nbx (by rw [norm_neg,nxy]) nax
    ecy edy (by simp) (by simp) ebx (backwards exy) eax
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hy)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using congrArg Neg.neg hx)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hx)
  rw [show ({c,d,a,a,b} : Finset (EuclideanSpace ℝ (Fin 2))) = {a,b,c,d} by
    ext p; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto] at h
  simp only [dist_self,dist_comm y x] at h
  linarith only [h]

lemma layout_T3 (b2 : H2) (b3 : H3) (b4 : H4) (a b c x : (EuclideanSpace ℝ (Fin 2)))
    (Dax Dbx Dcx : (EuclideanSpace ℝ (Fin 2)))
    (nax : ‖Dax‖ = 1)
    (nbx : ‖Dbx‖ = 1)
    (ncx : ‖Dcx‖ = 1)
    (eax : a = x + dist a x • Dax)
    (ebx : b = x + dist b x • Dbx)
    (ecx : c = x + dist c x • Dcx)
    (hx : Dax + Dbx + Dcx = 0) :
    Real.sqrt 3 * F {a,b,c} ≤
      2 * (dist a x + dist b x + dist c x) := by
  have h := layout_T4 pair merge b2 b3 b4 b c a a x a
    Dbx Dcx (-Dbx) (-Dcx) (-Dax)
    nbx ncx (by rw [norm_neg,nbx]) (by rw [norm_neg,ncx]) (by rw [norm_neg,nax])
    ebx ecx (by simp) (by simp) (backwards eax)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using hx)
    (by simpa only [neg_neg,neg_add,neg_zero,add_comm,add_left_comm,add_assoc] using congrArg Neg.neg hx)
  rw [show ({b,c,a,a} : Finset (EuclideanSpace ℝ (Fin 2))) = {a,b,c} by
    ext p; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto] at h
  simp only [dist_self,dist_comm x a] at h
  linarith only [h]

end

/- Apply the geometric estimates to a purported counterexample with an optimal
trivalent network. -/
section
lemma arrival {R : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} (hR : ∀ x a : (EuclideanSpace ℝ (Fin 2)), R x a = (dist a x)⁻¹ • (a-x)) (x a : (EuclideanSpace ℝ (Fin 2))) :
    a = x + dist a x • R x a := by
  rw [along hR x a]
  abel

variable {S F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (side : ∀ a b : (EuclideanSpace ℝ (Fin 2)), S {a,b} ≤ dist a b)
    (join : ∀ A B C : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B ∪ C → ∀ x ∈ B, x ∈ C → S A ≤ S B + S C)
    (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b)
    (merge : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B)
    {R : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} (hR : ∀ x a : (EuclideanSpace ℝ (Fin 2)), R x a = (dist a x)⁻¹ • (a-x))
    (ih : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ A.card → A.card < P.card → Real.sqrt 3 * F A ≤ 2 * S A)
include side join pair merge hR ih

lemma bound_T3 (b2 : H2) (b3 : H3) (b4 : H4) (hp : P.card = 3) (a b c x : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c})
    (hl : dist a x + dist b x + dist c x ≤ S P) :
    Real.sqrt 3 * F P ≤ 2 * S P := by
  by_contra! bad
  have hn := detached_T3 side merge ih bad hp a b c x he hl
  rw [he] at hl bad
  obtain ⟨nax,nbx,ncx⟩ := hn
  have kx := directions_T3 side join hR a b c x hl
    ⟨nax,nbx,ncx⟩
  have hh := layout_T3 pair merge b2 b3 b4 a b c x
    (R x a) (R x b) (R x c)
    (ray_norm hR nax) (ray_norm hR nbx) (ray_norm hR ncx)
    (arrival hR x a) (arrival hR x b) (arrival hR x c)
    kx
  linarith only [hh,hl,bad]

lemma bound_T4 (b2 : H2) (b3 : H3) (b4 : H4) (hp : P.card = 4) (a b c d x y : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d})
    (hl : dist a x + dist b x + dist c y + dist d y + dist x y ≤ S P) :
    Real.sqrt 3 * F P ≤ 2 * S P := by
  by_contra! bad
  have hn := detached_T4 side join merge ih bad hp a b c d x y he hl
  rw [he] at hl bad
  have nxy := separated_T4 side join a b c d x y hl hn
  obtain ⟨nax,nbx,ncy,ndy⟩ := hn
  obtain ⟨kx,ky⟩ := directions_T4 side join hR a b c d x y hl
    ⟨nax,nbx,ncy,ndy,nxy⟩
  have hh := layout_T4 pair merge b2 b3 b4 a b c d x y
    (R x a) (R x b) (R y c) (R y d) (R y x)
    (ray_norm hR nax) (ray_norm hR nbx) (ray_norm hR ncy) (ray_norm hR ndy) (ray_norm hR nxy)
    (arrival hR x a) (arrival hR x b) (arrival hR y c) (arrival hR y d) (arrival hR y x)
    (by simpa only [opposite hR y x] using kx)
    ky
  linarith only [hh,hl,bad]

lemma bound_T5 (b2 : H2) (b3 : H3) (b4 : H4) (hp : P.card = 5) (a b c d e x y z : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z ≤ S P) :
    Real.sqrt 3 * F P ≤ 2 * S P := by
  by_contra! bad
  have hn := detached_T5 side join merge ih bad hp a b c d e x y z he hl
  rw [he] at hl bad
  obtain ⟨nxz,nyz⟩ := separated_T5 side join a b c d e x y z hl hn
  obtain ⟨nax,nbx,ncy,ndy,nez⟩ := hn
  obtain ⟨kx,ky,kz⟩ := directions_T5 side join hR a b c d e x y z hl
    ⟨nax,nbx,ncy,ndy,nez,nxz,nyz⟩
  have hh := layout_T5 pair merge b2 b3 b4 a b c d e x y z
    (R x a) (R x b) (R y c) (R y d) (R z e) (R z x) (R z y)
    (ray_norm hR nax) (ray_norm hR nbx) (ray_norm hR ncy) (ray_norm hR ndy) (ray_norm hR nez) (ray_norm hR nxz) (ray_norm hR nyz)
    (arrival hR x a) (arrival hR x b) (arrival hR y c) (arrival hR y d) (arrival hR z e) (arrival hR z x) (arrival hR z y)
    (by simpa only [opposite hR z x] using kx)
    (by simpa only [opposite hR z y] using ky)
    kz
  linarith only [hh,hl,bad]

lemma bound_T6 (b2 : H2) (b3 : H3) (b4 : H4) (hp : P.card = 6) (a b c d e f x y z t : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e,f})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist x z + dist y t + dist z t ≤ S P) :
    Real.sqrt 3 * F P ≤ 2 * S P := by
  by_contra! bad
  have hn := detached_T6 side join merge ih bad hp a b c d e f x y z t he hl
  rw [he] at hl bad
  obtain ⟨nxz,nyt,nzt⟩ := separated_T6 side join a b c d e f x y z t hl hn
  obtain ⟨nax,nbx,ncy,ndy,nez,nft⟩ := hn
  obtain ⟨kx,ky,kz,kt⟩ := directions_T6 side join hR a b c d e f x y z t hl
    ⟨nax,nbx,ncy,ndy,nez,nft,nxz,nyt,nzt⟩
  have hh := layout_T6 pair merge b2 b3 b4 a b c d e f x y z t
    (R x a) (R x b) (R y c) (R y d) (R z e) (R t f) (R z x) (R t y) (R t z)
    (ray_norm hR nax) (ray_norm hR nbx) (ray_norm hR ncy) (ray_norm hR ndy) (ray_norm hR nez) (ray_norm hR nft) (ray_norm hR nxz) (ray_norm hR nyt) (ray_norm hR nzt)
    (arrival hR x a) (arrival hR x b) (arrival hR y c) (arrival hR y d) (arrival hR z e) (arrival hR t f) (arrival hR z x) (arrival hR t y) (arrival hR t z)
    (by simpa only [opposite hR z x] using kx)
    (by simpa only [opposite hR t y] using ky)
    (by simpa only [opposite hR t z] using kz)
    kt
  linarith only [hh,hl,bad]

lemma bound_S6 (b1 : H1) (hp : P.card = 6) (a b c d e f x y z w : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e,f})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist x w + dist y w + dist z w ≤ S P) :
    Real.sqrt 3 * F P ≤ 2 * S P := by
  by_contra! bad
  have hn := detached_S6 side join merge ih bad hp a b c d e f x y z w he hl
  rw [he] at hl bad
  obtain ⟨nxw,nyw,nzw⟩ := separated_S6 side join a b c d e f x y z w hl hn
  obtain ⟨nax,nbx,ncy,ndy,nez,nfz⟩ := hn
  obtain ⟨kx,ky,kz,kw⟩ := directions_S6 side join hR a b c d e f x y z w hl
    ⟨nax,nbx,ncy,ndy,nez,nfz,nxw,nyw,nzw⟩
  have hh := layout_S6 pair merge b1 a b c d e f x y z w
    (R x a) (R x b) (R y c) (R y d) (R z e) (R z f) (R w x) (R w y) (R w z)
    (ray_norm hR nax) (ray_norm hR nbx) (ray_norm hR ncy) (ray_norm hR ndy) (ray_norm hR nez) (ray_norm hR nfz) (ray_norm hR nxw) (ray_norm hR nyw) (ray_norm hR nzw)
    (arrival hR x a) (arrival hR x b) (arrival hR y c) (arrival hR y d) (arrival hR z e) (arrival hR z f) (arrival hR w x) (arrival hR w y) (arrival hR w z)
    (by simpa only [opposite hR w x] using kx)
    (by simpa only [opposite hR w y] using ky)
    (by simpa only [opposite hR w z] using kz)
    kw
  linarith only [hh,hl,bad]

lemma bound_T7 (b2 : H2) (b3 : H3) (b4 : H4) (hp : P.card = 7) (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e,f,g})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f t + dist g w + dist x z + dist y t + dist z w + dist t w ≤ S P) :
    Real.sqrt 3 * F P ≤ 2 * S P := by
  by_contra! bad
  have hn := detached_T7 side join merge ih bad hp a b c d e f g x y z t w he hl
  rw [he] at hl bad
  obtain ⟨nxz,nyt,nzw,ntw⟩ := separated_T7 side join a b c d e f g x y z t w hl hn
  obtain ⟨nax,nbx,ncy,ndy,nez,nft,ngw⟩ := hn
  obtain ⟨kx,ky,kz,kt,kw⟩ := directions_T7 side join hR a b c d e f g x y z t w hl
    ⟨nax,nbx,ncy,ndy,nez,nft,ngw,nxz,nyt,nzw,ntw⟩
  have hh := layout_T7 pair merge b2 b3 b4 a b c d e f g x y z t w
    (R x a) (R x b) (R y c) (R y d) (R z e) (R t f) (R w g) (R z x) (R t y) (R w z) (R w t)
    (ray_norm hR nax) (ray_norm hR nbx) (ray_norm hR ncy) (ray_norm hR ndy) (ray_norm hR nez) (ray_norm hR nft) (ray_norm hR ngw) (ray_norm hR nxz) (ray_norm hR nyt) (ray_norm hR nzw) (ray_norm hR ntw)
    (arrival hR x a) (arrival hR x b) (arrival hR y c) (arrival hR y d) (arrival hR z e) (arrival hR t f) (arrival hR w g) (arrival hR z x) (arrival hR t y) (arrival hR w z) (arrival hR w t)
    (by simpa only [opposite hR z x] using kx)
    (by simpa only [opposite hR t y] using ky)
    (by simpa only [opposite hR w z] using kz)
    (by simpa only [opposite hR w t] using kt)
    kw
  linarith only [hh,hl,bad]

lemma bound_S7 (b1 : H1) (hp : P.card = 7) (a b c d e f g x y z t w : (EuclideanSpace ℝ (Fin 2)))
    (he : P = {a,b,c,d,e,f,g})
    (hl : dist a x + dist b x + dist c y + dist d y + dist e z + dist f z + dist g t + dist x w + dist y w + dist z t + dist t w ≤ S P) :
    Real.sqrt 3 * F P ≤ 2 * S P := by
  by_contra! bad
  have hn := detached_S7 side join merge ih bad hp a b c d e f g x y z t w he hl
  rw [he] at hl bad
  obtain ⟨nxw,nyw,nzt,ntw⟩ := separated_S7 side join a b c d e f g x y z t w hl hn
  obtain ⟨nax,nbx,ncy,ndy,nez,nfz,ngt⟩ := hn
  obtain ⟨kx,ky,kz,kt,kw⟩ := directions_S7 side join hR a b c d e f g x y z t w hl
    ⟨nax,nbx,ncy,ndy,nez,nfz,ngt,nxw,nyw,nzt,ntw⟩
  have hh := layout_S7 pair merge b1 a b c d e f g x y z t w
    (R x a) (R x b) (R y c) (R y d) (R z e) (R z f) (R t g) (R w x) (R w y) (R t z) (R w t)
    (ray_norm hR nax) (ray_norm hR nbx) (ray_norm hR ncy) (ray_norm hR ndy) (ray_norm hR nez) (ray_norm hR nfz) (ray_norm hR ngt) (ray_norm hR nxw) (ray_norm hR nyw) (ray_norm hR nzt) (ray_norm hR ntw)
    (arrival hR x a) (arrival hR x b) (arrival hR y c) (arrival hR y d) (arrival hR z e) (arrival hR z f) (arrival hR t g) (arrival hR w x) (arrival hR w y) (arrival hR t z) (arrival hR w t)
    (by simpa only [opposite hR w x] using kx)
    (by simpa only [opposite hR w y] using ky)
    (by simpa only [opposite hR t z] using kz)
    (by simpa only [opposite hR w t] using kt)
    kw
  linarith only [hh,hl,bad]

end

/- Induction on the number of terminals and passage back to an actual tree. -/
lemma small_sets (b1 : H1) (b2 : H2) (b3 : H3) (b4 : H4)
    {S F : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (side : ∀ a b : (EuclideanSpace ℝ (Fin 2)), S {a,b} ≤ dist a b)
    (join : ∀ A B C : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B ∪ C → ∀ x ∈ B, x ∈ C → S A ≤ S B + S C)
    (pair : ∀ a b : (EuclideanSpace ℝ (Fin 2)), F {a,b} ≤ dist a b)
    (merge : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ A, x ∈ B → F (A ∪ B) ≤ F A + F B)
    (below : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → ∀ L : ℝ,
    (∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q → ∀ G : SimpleGraph Q, G.Connected → L ≤ treeLength Q G) →
    L ≤ S P) :
    ∀ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n → 2 ≤ n → n ≤ 7 →
      Real.sqrt 3 * F P ≤ 2 * S P := by
  let R : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun x a => (dist a x)⁻¹ • (a-x)
  have hR : ∀ x a : (EuclideanSpace ℝ (Fin 2)), R x a = (dist a x)⁻¹ • (a-x) := fun _ _ => rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n prev =>
    intro P hn hlo hhi
    have ih : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ A.card → A.card < P.card → Real.sqrt 3 * F A ≤ 2 * S A := by
      intro A ha hb
      exact prev A.card (by omega) A rfl ha (by omega)
    have hc : P.card = 2 ∨ P.card = 3 ∨ P.card = 4 ∨ P.card = 5 ∨ P.card = 6 ∨ P.card = 7 := by
      omega
    rcases hc with hp|hp|hp|hp|hp|hp
    · obtain ⟨a,b,he,hl⟩ := optimum2 below hp
      rw [he] at hl ⊢
      have h : Real.sqrt 3 ≤ 2 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      exact (mul_le_mul_of_nonneg_left (pair a b) (Real.sqrt_nonneg 3)).trans
        ((mul_le_mul_of_nonneg_right h dist_nonneg).trans (by linarith only [hl]))
    · rcases optimum3 below hp with ⟨a,b,c,x,he,hl⟩
      exact bound_T3 side join pair merge hR ih b2 b3 b4 hp a b c x he hl
    · rcases optimum4 below hp with ⟨a,b,c,d,x,y,he,hl⟩
      exact bound_T4 side join pair merge hR ih b2 b3 b4 hp a b c d x y he hl
    · rcases optimum5 below hp with ⟨a,b,c,d,e,x,y,z,he,hl⟩
      exact bound_T5 side join pair merge hR ih b2 b3 b4 hp a b c d e x y z he hl
    · rcases optimum6 below hp with ⟨a,b,c,d,e,f,x,y,z,t,he,hl⟩ | ⟨a,b,c,d,e,f,x,y,z,w,he,hl⟩
      · exact bound_T6 side join pair merge hR ih b2 b3 b4 hp a b c d e f x y z t he hl
      · exact bound_S6 side join pair merge hR ih b1 hp a b c d e f x y z w he hl
    · rcases optimum7 below hp with ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,hl⟩ | ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,hl⟩
      · exact bound_T7 side join pair merge hR ih b2 b3 b4 hp a b c d e f g x y z t w he hl
      · exact bound_S7 side join pair merge hR ih b1 hp a b c d e f g x y z t w he hl

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1.H4 := by
  intro b1 b2 b3 b4 P lo hi Q hs T ht
  obtain ⟨F,pos,pair,merge,tree⟩ := terminal_cost
  obtain ⟨S,side,join,below⟩ := free_cost F pos pair merge tree
  obtain ⟨M,hm,hl⟩ := tree P (Finset.card_pos.mp (by omega))
  refine ⟨M,hm,?_⟩
  have h := small_sets b1 b2 b3 b4 side join pair merge below P.card P rfl (by omega) hi
  have g : S P ≤ treeLength Q T := by
    have hc : P.card = 6 ∨ P.card = 7 := by omega
    rcases hc with hp|hp
    · rcases extract6 ht.connected hs hp with ⟨a,b,c,d,e,f,x,y,z,t,he,hl⟩ | ⟨a,b,c,d,e,f,x,y,z,w,he,hl⟩
      · rw [he]
        exact (upper_T6 side join a b c d e f x y z t).trans hl
      · rw [he]
        exact (upper_S6 side join a b c d e f x y z w).trans hl
    · rcases extract7 ht.connected hs hp with ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,hl⟩ | ⟨a,b,c,d,e,f,g,x,y,z,t,w,he,hl⟩
      · rw [he]
        exact (upper_T7 side join a b c d e f g x y z t w).trans hl
      · rw [he]
        exact (upper_S7 side join a b c d e f g x y z t w).trans hl
  linarith only [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg 3),h,g]

end OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1_H4_R1
end

