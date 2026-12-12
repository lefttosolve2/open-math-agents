import OMAReductions.R_opg_forcing_a_k_6_minor_R2

/-
Mader's K₆ extremal theorem, the density step of @denstu473's reduction.
The degree-seven layout argument is adapted from our proof of
opg-forcing-a-k-6-minor.R1.H1.R1.H1.R1.H2 (PR #266471).

In a minimal counterexample, deleting a vertex puts the minimum degree
between five and seven. Contracting an edge shows that its ends have at
least four common neighbors, and counting edges across a separator rules
out separating cliques of size at most three.

Take a minimum degree vertex v. For degree five its neighbors form a clique.
Otherwise we look for a K₅ minor on the neighbors, using one contracted
pair in degree six and two in degree seven. A four-clique suffices. In its
absence, a component outside the closed neighborhood must see two
nonadjacent neighbors of v. Absorbing it into one endpoint provides the
additional adjacency needed for the same layouts.
-/

open OMA.S_opg_forcing_a_k_6_minor
open SimpleGraph Finset
open scoped Classical

namespace Mader

private theorem six {α : Type} (P : α → α → Prop) (sym : ∀ x y, P x y → P y x)
    (a b c x y z : α)
    (h : (P a b ∧ P a c ∧ P a x ∧ P a y ∧ P a z) ∧
      (P b c ∧ P b x ∧ P b y ∧ P b z) ∧ (P c x ∧ P c y ∧ P c z) ∧ P x y ∧ P x z ∧ P y z) :
    Pairwise fun i j => P (![a,b,c,x,y,z] i) (![a,b,c,x,y,z] j) := by
  simp only [pairwise_fin_succ_iff, Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero]
  simp [Pairwise] at *
  grind

variable {V : Type} {G : SimpleGraph V}

private def Touch (G : SimpleGraph V) (s t : Set V) : Prop :=
  ∃ u ∈ s, ∃ w ∈ t, G.Adj u w

private theorem swapTouch {s t : Set V} (h : Touch G s t) : Touch G t s := by
  obtain ⟨u,hu,w,hw,huw⟩ := h
  exact ⟨w,hw,u,hu,huw.symm⟩

private theorem touchLeft (s t u : Set V) :
    Touch G (s ∪ t) u ↔ Touch G s u ∨ Touch G t u := by
  simp only [Touch, Set.mem_union]
  grind

private theorem touchRight (s t u : Set V) :
    Touch G s (t ∪ u) ↔ Touch G s t ∨ Touch G s u := by
  simp only [Touch, Set.mem_union]
  grind

private theorem joint {s t : Set V} (hs : (G.induce s).Connected)
    (ht : (G.induce t).Connected) (h : Touch G s t) : (G.induce (s ∪ t)).Connected := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  exact connected_induce_union hs.preconnected ht.preconnected hx hy hxy

variable {W : Type} {H : SimpleGraph W}

/-- A minor model represented by pairwise disjoint connected sets. -/
private structure Model (H : SimpleGraph W) (G : SimpleGraph V) where
  B : W → Set V
  conn : ∀ w, (G.induce (B w)).Connected
  dis : Pairwise fun w z => Disjoint (B w) (B z)
  link : ∀ w z, H.Adj w z → Touch G (B w) (B z)

private def Model.expand (M : Model H G) (s : Set W) : Set V := {v | ∃ w ∈ s, v ∈ M.B w}

private lemma Model.cont (M : Model H G) (s : Set W) (h : (H.induce s).Connected) :
    (G.induce (M.expand s)).Connected := by
  let K := G.induce (M.expand s)
  let f (w : s) : M.B w → ↥(M.expand s) := fun x => ⟨x.val,w,w.2,x.2⟩
  have inside (w : s) (x y : M.B w) : K.Reachable (f w x) (f w y) :=
    ((M.conn w).preconnected x y).map (show G.induce (M.B w) →g K from ⟨f w,fun h => h⟩)
  have follow {w z : s} (p : (H.induce s).Walk w z) (x : M.B w) (y : M.B z) :
      K.Reachable (f w x) (f z y) := by
    induction p with
    | nil => exact inside _ _ _
    | @cons u v t uv _ ih =>
      obtain ⟨a,ha,b,hb,ab⟩ := M.link u v uv
      have step : K.Adj (f u ⟨a,ha⟩) (f v ⟨b,hb⟩) := ab
      exact (inside u x _).trans (step.reachable.trans (ih ⟨b,hb⟩ y))
  obtain ⟨w⟩ := h.nonempty
  obtain ⟨x⟩ := (M.conn w).nonempty
  let : Nonempty ↥(M.expand s) := ⟨f w x⟩
  constructor
  rintro ⟨a,i,hi,ha⟩ ⟨b,j,hj,hb⟩
  obtain ⟨p⟩ := h.preconnected ⟨i,hi⟩ ⟨j,hj⟩
  exact follow p ⟨a,ha⟩ ⟨b,hb⟩

private lemma Model.lift (M : Model H G) (h : HasCompleteMinor H 6) : HasCompleteMinor G 6 := by
  obtain ⟨B,c,d,l⟩ := h
  refine ⟨fun i => M.expand (B i),fun i => M.cont _ (c i),?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro v ⟨w,hw,hv⟩ ⟨u,hu,hv'⟩
    exact Set.disjoint_left.mp (M.dis (show w ≠ u from fun e =>
      Set.disjoint_left.mp (d ne) (e ▸ hw) hu)) hv hv'
  · intro i j ne
    obtain ⟨w,hw,u,hu,hwu⟩ := l i j ne
    obtain ⟨x,hx,y,hy,xy⟩ := M.link w u hwu
    exact ⟨x,⟨w,hw,hx⟩,y,⟨u,hu,hy⟩,xy⟩

private def restrictModel (G : SimpleGraph V) (s : Set V) : Model (G.induce s) G where
  B w := {w.val}
  conn _ := Connected.of_subsingleton
  dis := by intro i j ne; exact Set.disjoint_singleton_left.mpr fun e => ne (Subtype.ext e)
  link i j h := ⟨i.val,rfl,j.val,rfl,h⟩

variable [Fintype V]

private noncomputable def edge (G : SimpleGraph V) (u v : V) : ℕ := if G.Adj u v then 1 else 0

private noncomputable def mass (G : SimpleGraph V) : ℕ := ∑ u, ∑ v, edge G u v

private lemma rowSum [DecidableRel G.Adj] (v : V) : ∑ w, edge G v w = G.degree v := by
  have he : G.neighborFinset v = univ.filter (G.Adj v) := by ext; simp
  rw [←G.card_neighborFinset_eq_degree,he,card_filter]
  apply sum_congr rfl
  intro w _
  by_cases h : G.Adj v w <;> simp [edge,h]

private lemma mass_eq [DecidableRel G.Adj] : mass G = 2 * G.edgeFinset.card := by
  simp only [mass,rowSum,G.sum_degrees_eq_twice_card_edges]

/-- A smaller model of a minimal counterexample obeys the edge bound.
We count ordered edges throughout. -/
private def Tight (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Model H G →
    5 ≤ Fintype.card W → Fintype.card W < Fintype.card V → mass H + 20 ≤ 8 * Fintype.card W

omit [Fintype V] in
private lemma edge_symm (G : SimpleGraph V) (u v : V) : edge G u v = edge G v u := by
  simp only [edge,G.adj_comm u v]

private lemma sum_sub (s : Set V) [Fintype s] (f : V → ℕ) :
    (∑ u : s, f u) = ∑ u : V, if u ∈ s then f u else 0 := by
  rw [←sum_filter, sum_subtype _ (p := fun u => u ∈ s) (by simp)]

private lemma massInd (G : SimpleGraph V) (s : Set V) [Fintype s] :
    mass (G.induce s) = ∑ u, ∑ v, if u ∈ s ∧ v ∈ s then edge G u v else 0 := by
  have eq : mass (G.induce s) = ∑ u : s, ∑ v : s, edge G u v := by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases h : G.Adj u.val v.val <;> simp [edge,h]
  rw [eq,sum_sub s (fun u => ∑ v : s, edge G u v)]
  apply sum_congr rfl
  intro u hu
  by_cases h : u ∈ s
  · rw [if_pos h,sum_sub s (edge G u)]
    simp [h]
  · simp [h]

private lemma cardOff (v : V) : Fintype.card (↥({v}ᶜ : Set V)) + 1 = Fintype.card V := by
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have e := Fintype.card_subtype_compl (fun x => x = v)
  rw [Fintype.card_subtype_eq] at e
  exact ((Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rfl))).trans e |> congrArg (· + 1)).trans (by omega)

private lemma removeMass [DecidableRel G.Adj] (v : V) :
    mass (G.induce ({v}ᶜ : Set V)) + 2 * G.degree v = mass G := by
  have eq : (∑ u, ∑ w, if u = v then edge G u w else 0) = G.degree v := by
    simp only [←ite_sum_zero,Fintype.sum_ite_eq',rowSum]
  have eq' : (∑ u, ∑ w, if w = v then edge G u w else 0) = G.degree v := by
    simp only [Fintype.sum_ite_eq',edge_symm G _ v,rowSum]
  rw [massInd, two_mul, ←eq]
  conv_lhs => arg 2; arg 2; rw [eq,←eq']
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx,hy,edge]

private lemma degBounds [DecidableRel G.Adj] (h : Tight G) (n : 6 ≤ Fintype.card V)
    (many : 8 * Fintype.card V < mass G + 20) :
    (∀ v, 5 ≤ G.degree v) ∧ ∃ v, G.degree v ≤ 7 ∧ ∀ w, G.degree v ≤ G.degree w := by
  have bound (v : V) : mass G + 28 ≤ 8 * Fintype.card V + 2 * G.degree v := by
    have c := cardOff v
    have m := removeMass (G := G) v
    have := h _ _ (restrictModel G ({v}ᶜ : Set V)) (by omega) (by omega)
    omega
  refine ⟨fun v => by have := bound v; omega,?_⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,_,hv⟩ := exists_min_image univ (fun w => G.degree w) univ_nonempty
  have low (w : V) := hv w (mem_univ _)
  refine ⟨v,?_,low⟩
  have le : Fintype.card V * G.degree v ≤ mass G := by
    simpa [mass,rowSum] using sum_le_sum (s := univ) (fun w _ => low w)
  by_contra! h8
  have := bound v
  nlinarith

private def merge (G : SimpleGraph V) (x y : V) : SimpleGraph (↥({x}ᶜ : Set V)) where
  Adj u v := G.Adj u v ∨ (u.val = y ∧ v.val ≠ y ∧ G.Adj x v) ∨
    (v.val = y ∧ u.val ≠ y ∧ G.Adj x u)
  symm := by
    constructor
    intro u v h
    rcases h with h|h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := by constructor; intro u; simp; tauto

private def mergeModel {x y : V} (h : G.Adj x y) : Model (merge G x y) G where
  B u := if u.val = y then {u.val} ∪ {x} else {u.val}
  conn u := by
    by_cases he : u.val = y
    · rw [if_pos he]
      exact joint Connected.of_subsingleton Connected.of_subsingleton
        ⟨u.val,rfl,x,rfl,by rw [he]; exact h.symm⟩
    · rw [if_neg he]; exact Connected.of_subsingleton
  dis := by
    intro u v hne
    have hu : u.val ≠ x := u.2
    have hv : v.val ≠ x := v.2
    have h : u.val ≠ v.val := fun e => hne (Subtype.ext e)
    split <;> split <;> simp <;> grind
  link u v huv := by
    have inc (w : ↥({x}ᶜ : Set V)) : w.val ∈
        (if w.val = y then {w.val} ∪ {x} else {w.val} : Set V) := by split <;> simp
    rcases huv with huv|⟨e,_,hv⟩|⟨e,_,hu⟩
    · exact ⟨_,inc u,_,inc v,huv⟩
    · exact ⟨x,by simp [e],_,inc v,hv⟩
    · exact ⟨_,inc u,x,by simp [e],hu.symm⟩

private noncomputable def gain (G : SimpleGraph V) (x y u : V) : ℕ :=
  if u ≠ y ∧ G.Adj x u ∧ ¬G.Adj y u then 1 else 0

private noncomputable def common (G : SimpleGraph V) (x y : V) :=
  univ.filter (fun u => G.Adj x u ∧ G.Adj y u)

private lemma massMerge [DecidableRel G.Adj] {x y : V} (h : G.Adj x y) :
    mass (merge G x y) + 2 * ((common G x y).card + 1) = mass G := by
  let s : Set V := {x}ᶜ
  let y' : s := ⟨y,h.ne.symm⟩
  have sumGain : (∑ u : s, gain G x y u) + ((common G x y).card + 1) = G.degree x := by
    have one : (1 : ℕ) = ∑ u : V, if u = y then 1 else 0 := by simp
    rw [sum_sub s (gain G x y), ←rowSum, common, card_filter]
    conv_lhs => arg 2; arg 2; rw [one]
    simp only [←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases he : u = y
    · subst u; simp [gain,h,edge]
    by_cases hx : u = x
    · subst u; simp [gain,h.ne,edge]
    by_cases ha : G.Adj x u <;> by_cases hb : G.Adj y u <;> simp [edge,gain,ha,hb,he,hx,s]
  have eq : (∑ u : s, ∑ v : s, if u = y' then gain G x y v else 0) =
      ∑ u : s, gain G x y u := by simp only [←ite_sum_zero,Fintype.sum_ite_eq']
  have eq' : (∑ u : s, ∑ v : s, if v = y' then gain G x y u else 0) =
      ∑ u : s, gain G x y u := by simp
  have extra : mass (merge G x y) = mass (G.induce ({x}ᶜ : Set V)) + 2 * ∑ u : s, gain G x y u := by
    rw [two_mul, ←eq]
    conv_rhs => arg 2; arg 2; rw [eq,←eq']
    unfold mass
    dsimp only [s]
    simp only [←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    have mem (w : s) : w = y' ↔ w.val = y := Subtype.ext_iff
    simp only [edge,merge,gain,mem,induce_adj]
    by_cases hu : u.val = y <;> by_cases hv : v.val = y <;>
      simp [hu,hv,G.adj_comm _ y] <;> split_ifs <;> grind
  have := removeMass (G := G) x
  omega

private lemma rich [DecidableRel G.Adj] (h : Tight G) (n : 6 ≤ Fintype.card V)
    (many : 8 * Fintype.card V < mass G + 20) (x y : V) (hxy : G.Adj x y) :
    4 ≤ (common G x y).card := by
  have c := cardOff x
  have m := massMerge hxy
  have := h _ _ (mergeModel hxy) (by omega) (by omega)
  omega

omit [Fintype V] in
private lemma cardOf (s : Set V) [Fintype s] : s.ncard = Fintype.card s := by
  simp [Set.ncard_def]

private lemma glue (G : SimpleGraph V) (s l r : Set V) [Fintype s] [Fintype l] [Fintype r] (h : s = l ∩ r)
    (cover : ∀ x y, G.Adj x y → (x ∈ l ∧ y ∈ l) ∨ (x ∈ r ∧ y ∈ r)) :
    mass G + mass (G.induce s) ≤ mass (G.induce l) + mass (G.induce r) := by
  rw [massInd,massInd,massInd]
  unfold mass
  simp only [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases he : G.Adj x y
  · have := cover x y he
    simp only [edge,if_pos he,h,Set.mem_inter_iff]
    split_ifs <;> grind
  · simp [edge,he]

omit [Fintype V] in
private lemma smallClique (G : SimpleGraph V) (S : Finset V)
    (k : S.card < 4) (h : G.IsClique (S : Set V)) :
    8 * S.card ≤ mass (G.induce (S : Set V)) + 20 := by
  have e : G.induce (S : Set V) = ⊤ := by
    ext u v
    simp only [induce_adj,top_adj]
    exact ⟨fun a h => a.ne (congrArg Subtype.val h),
      fun a => h u.2 v.2 (fun e => a (Subtype.ext e))⟩
  rw [e,mass_eq,card_edgeFinset_top_eq_card_choose_two,←cardOf,Set.ncard_coe_finset,Nat.choose_two_right]
  interval_cases S.card <;> norm_num

private lemma noCut [DecidableRel G.Adj] (t : Tight G) (n : 6 ≤ Fintype.card V)
    (many : 8 * Fintype.card V < mass G + 20) (S : Finset V)
    (k : S.card < 4) (h : G.IsClique (S : Set V)) :
    (G.induce ((S : Set V)ᶜ)).Connected := by
  let W := ((S : Set V)ᶜ)
  let H := G.induce W
  have low := (degBounds t n many).1
  have : Nonempty W := by
    apply Fintype.card_pos_iff.mp
    have hW : Fintype.card W = Fintype.card V - S.card := by
      rw [←cardOf,Set.ncard_compl,Set.ncard_coe_finset,Nat.card_eq_fintype_card]
    omega
  constructor
  intro a b
  by_contra hn
  let A (x : V) := ∃ hx : x ∈ W, H.Reachable a ⟨x,hx⟩
  let L : Set V := {x | x ∈ S ∨ A x}
  let R : Set V := {x | ¬A x}
  have closed (x y : V) (e : G.Adj x y) (hx : A x) : y ∈ L := by
    by_cases hy : y ∈ S
    · exact Or.inl hy
    obtain ⟨hw,ht⟩ := hx
    exact Or.inr ⟨hy,ht.trans (show H.Adj ⟨x,hw⟩ ⟨y,hy⟩ from e).reachable⟩
  have ha : A a.val := ⟨a.2,Reachable.refl _⟩
  have hb : ¬A b.val := by rintro ⟨_,p⟩; exact hn p
  have la : a.val ∉ R := fun h => h ha
  have rb : b.val ∉ L := fun h => Or.elim h b.2 hb
  have inter : (S : Set V) = L ∩ R := by
    ext x
    exact ⟨fun hx => ⟨Or.inl hx,fun ⟨hw,_⟩ => hw hx⟩,fun hx => hx.1.resolve_right hx.2⟩
  have uni : L ∪ R = Set.univ := by ext; simp [L,R]; tauto
  have card := Set.ncard_union_add_ncard_inter L R
  rw [uni,←inter,Set.ncard_univ,Nat.card_eq_fintype_card,Set.ncard_coe_finset,
    cardOf L,cardOf R] at card
  have sub (x : V) (s : Set V) [Fintype s] (hs : ∀ y, G.Adj x y → y ∈ s) : 5 ≤ Fintype.card s := by
    have sub' : G.neighborSet x ⊆ s := fun y hy => hs y hy
    have le := Set.ncard_le_ncard sub'
    rw [cardOf,cardOf,card_neighborSet_eq_degree] at le
    exact (low x).trans le
  have cl := t ↥L _ (restrictModel G L) (sub _ _ (fun y e => closed a y e ha))
    (Fintype.card_subtype_lt rb)
  have cr := t ↥R _ (restrictModel G R) (sub b _ (fun y e hy => rb (closed y b e.symm hy)))
    (Fintype.card_subtype_lt la)
  have edgeCover (x y : V) (e : G.Adj x y) : (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R) := by
    by_cases hx : A x
    · exact .inl ⟨.inr hx,closed x y e hx⟩
    by_cases hy : A y
    · exact .inl ⟨closed y x e.symm hy,.inr hy⟩
    · exact .inr ⟨hx,hy⟩
  have g := glue G _ L R inter edgeCover
  have hs := smallClique G S k h
  omega

end Mader

namespace Mader

variable {V : Type} {G : SimpleGraph V}

-- A walk in a graph cannot leave a set which is closed under adjacency.
private theorem closedUnder {x y : V} (h : G.Reachable x y) (P : V → Prop)
    (step : ∀ u w, G.Adj u w → P u → P w) : P x → P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (step _ _ h hu)

private theorem exterior [Fintype V] [DecidableRel G.Adj] {v x y : V}
    (low : ∀ w, G.degree v ≤ G.degree w) (hx : G.Adj v x) (hy : G.Adj v y) (hxy : x ≠ y) (hn : ¬G.Adj x y) :
    ∃ z, z ≠ v ∧ ¬G.Adj v z := by
  by_contra! h
  let W := insert v (G.neighborFinset v)
  have hw : W.card = G.degree v + 1 := by
    have hv : v ∉ G.neighborFinset v := by simp
    unfold W
    rw [Finset.card_insert_of_notMem hv, G.card_neighborFinset_eq_degree]
  have he : G.neighborFinset x = W.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      refine Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hy).ne.symm, ?_⟩
      by_cases e : y = v
      · exact Finset.mem_insert.mpr (.inl e)
      · exact Finset.mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr (h y e)))
    · rw [Finset.card_erase_of_mem (show x ∈ W from
        Finset.mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr hx))), hw,
        G.card_neighborFinset_eq_degree]
      simpa using low x
  apply hn
  rw [← G.mem_neighborFinset, he]
  exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr hy))⟩

-- Each component outside the closed neighborhood must see a nonedge in the
-- neighborhood, unless its contacts contain a clique on at least four vertices.
private theorem bridge [Fintype V] (G : SimpleGraph V) (v z : V) (hz : z ≠ v) (hnz : ¬G.Adj v z)
    (cut : ∀ S : Finset V, S.card < 4 → G.IsClique (S : Set V) →
      (G.induce ((S : Set V)ᶜ)).Connected)
    (small : ∀ S : Finset V, (∀ x ∈ S, G.Adj v x) → G.IsClique (S : Set V) → S.card < 4) :
    ∃ C : Set V, (G.induce C).Connected ∧ (∀ u ∈ C, u ≠ v ∧ ¬G.Adj v u) ∧
      ∃ x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬G.Adj x y ∧ Touch G {x} C ∧ Touch G {y} C := by
  let W : Set V := {u | u ≠ v ∧ ¬G.Adj v u}
  let D := (G.induce W).connectedComponentMk ⟨z,hz,hnz⟩
  let C : Set V := Subtype.val '' D.supp
  have hc : (G.induce C).Connected := by
    let m : D.toSimpleGraph →g G.induce C :=
      ⟨fun x => ⟨x.val.val,x.val,x.property,rfl⟩, fun h => h⟩
    apply D.connected_toSimpleGraph.map m
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩,rfl⟩
  have hw (x) (hx : x ∈ C) : x ≠ v ∧ ¬G.Adj v x := by
    obtain ⟨y,_,rfl⟩ := hx
    exact y.2
  refine ⟨C, hc, hw, ?_⟩
  let S := Finset.univ.filter fun x => G.Adj v x ∧ Touch G {x} C
  have mem (x) : x ∈ S ↔ G.Adj v x ∧ Touch G {x} C := by simp [S]
  have hs : ¬G.IsClique (S : Set V) := by
    intro hcl
    have hlen := small S (fun x hx => ((mem x).mp hx).1) hcl
    have hd := cut S hlen hcl
    have hzs : z ∉ S := fun h => hnz ((mem z).mp h).1
    have hvs : v ∉ S := fun h => ((mem v).mp h).1.ne rfl
    have p := hd.preconnected ⟨z,hzs⟩ ⟨v,hvs⟩
    have hzc : z ∈ C := ⟨⟨z,hz,hnz⟩, (D.mem_supp_iff _).mpr rfl, rfl⟩
    have hvc : v ∈ C := by
      refine closedUnder p (fun u => u.val ∈ C) ?_ hzc
      intro x y hxy hx
      have hy : y.val ∈ W := by
        have h : G.Adj x.val y.val := hxy
        constructor
        · intro he
          exact (hw _ hx).2 (he ▸ h.symm)
        · intro hvy
          exact y.2 ((mem _).mpr ⟨hvy,y.val,rfl,x.val,hx,h.symm⟩)
      obtain ⟨x',hx',ex⟩ := hx
      have h : (G.induce W).Adj x' ⟨y.val, hy⟩ := by
        change G.Adj x'.val y.val
        rw [ex]; exact hxy
      exact ⟨⟨y.val,hy⟩,(D.mem_supp_congr_adj h).mp hx',rfl⟩
    exact (hw v hvc).1 rfl
  by_contra h
  apply hs
  intro x hx y hy hxy
  obtain ⟨hvx,htx⟩ := (mem _).mp hx
  obtain ⟨hvy,hty⟩ := (mem _).mp hy
  by_contra hn
  exact h ⟨x,y,hvx,hvy,hxy,hn,htx,hty⟩

private lemma missBound [Fintype V] [DecidableRel G.Adj]
    (lo : ∀ x y, G.Adj x y → 4 ≤ (common G x y).card) {v x : V} (h : G.Adj v x)
    (D : Finset V) (hd : ∀ u ∈ D, G.Adj v u ∧ ¬G.Adj x u) : D.card + 4 ≤ G.degree v := by
  let C := common G v x
  have mem (u) : u ∈ C ↔ G.Adj v u ∧ G.Adj x u := by simp [C,common]
  have sub : D ∪ C ⊆ G.neighborFinset v := by
    intro u hu
    rw [mem_neighborFinset]
    rcases mem_union.mp hu with hu|hu
    · exact (hd u hu).1
    · exact ((mem u).mp hu).1
  have ds : Disjoint D C := by
    exact Finset.disjoint_left.mpr fun u hu hc => (hd u hu).2 ((mem u).mp hc).2
  have le := card_le_card sub
  rw [card_union_of_disjoint ds,card_neighborFinset_eq_degree] at le
  exact le_trans (Nat.add_le_add_left (lo _ _ h) _) le

/- The same argument handles degree six and seven. A four-clique of contacts
already works. Otherwise the component outside the closed neighborhood must
see a nonedge there, so absorbing it into one endpoint improves both degrees. -/
private lemma localStep [Fintype V] [DecidableRel G.Adj] {d : ℕ} (d4 : 4 ≤ d)
    (v : V) (low : ∀ w, G.degree v ≤ G.degree w)
    (cut : ∀ S : Finset V, S.card < 4 → G.IsClique (S : Set V) →
      (G.induce ((S : Set V)ᶜ)).Connected)
    (e : Fin d ≃ G.neighborSet v)
    (Fits : (Fin d → Fin d → Prop) → Prop)
    (assemble : ∀ B : Fin d → Set V,
      (∀ i, (G.induce (B i)).Connected) → (Pairwise fun i j => Disjoint (B i) (B j)) →
      (∀ i, v ∉ B i) → (∀ i, Touch G {v} (B i)) →
      Fits (fun i j => Touch G (B i) (B j)) → HasCompleteMinor G 6)
    (cl : ∀ f : Fin 4 → Fin d, Function.Injective f →
      (Pairwise fun i j => G.Adj (e (f i)).val (e (f j)).val) →
      Fits (fun i j => G.Adj (e i).val (e j).val))
    (improve : ∀ S : Fin d → Fin d → Prop, (∀ i j, S i j ↔ S j i) →
      (∀ i j, G.Adj (e i).val (e j).val → S i j) → ∀ a b, a ≠ b →
      ¬ G.Adj (e a).val (e b).val → S a b → Fits S) : HasCompleteMinor G 6 := by
  let u (i : Fin d) := (e i).val
  let R := fun i j => G.Adj (u i) (u j)
  have nei (i) : G.Adj v (u i) := (e i).2
  have inj : Function.Injective u := fun _ _ h => e.injective (Subtype.ext h)
  by_cases immediate : Fits R
  · refine assemble (fun i => {u i}) (fun i => Connected.of_subsingleton) ?_ ?_ ?_ ?_
    · intro i j h
      exact Set.disjoint_singleton_left.mpr (inj.ne h)
    · exact fun i => (nei i).ne
    · exact fun i => ⟨v,rfl,_,rfl,nei i⟩
    · have eq : (fun i j => Touch G {u i} {u j}) = R := by
        funext i j
        simp [Touch,R]
      rwa [eq]
  have small (S : Finset V) (h : ∀ x ∈ S, G.Adj v x) (hc : G.IsClique (S : Set V)) :
      S.card < 4 := by
    by_contra! le
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 4) ≤ Fintype.card (↥S) by simpa using le)
    let g (i : Fin 4) := e.symm ⟨(f i).val, h _ (f i).2⟩
    have hw (i) : u (g i) = (f i).val := by simp [g,u]
    have injf : Function.Injective g := by
      intro i j hij
      apply f.injective
      apply Subtype.ext
      rw [← hw, ← hw, hij]
    apply immediate
    refine cl g injf ?_
    intro i j hij
    change G.Adj (u (g i)) (u (g j))
    rw [hw, hw]
    exact hc (f i).2 (f j).2 (fun h => hij (f.injective (Subtype.ext h)))
  obtain ⟨i,j,ne,hn⟩ : ∃ i j, i ≠ j ∧ ¬R i j := by
    by_contra! h
    exact immediate (cl (Fin.castLE d4)
      (Fin.castLE_injective _) (fun i j hij => h _ _ ((Fin.castLE_injective _).ne hij)))
  obtain ⟨z,hz,hnz⟩ := exterior low (nei i) (nei j) (inj.ne ne) hn
  obtain ⟨C,hc,off,x,y,hvx,hvy,hxy,hnxy,tx,ty⟩ := bridge G v z hz hnz cut small
  obtain ⟨a,ha⟩ : ∃ a, u a = x := ⟨e.symm ⟨x,hvx⟩, by simp [u]⟩
  obtain ⟨b,hb⟩ : ∃ b, u b = y := ⟨e.symm ⟨y,hvy⟩, by simp [u]⟩
  subst x y
  have hab : a ≠ b := fun h => hxy (congrArg u h)
  let B (i) : Set V := if i = a then {u i} ∪ C else {u i}
  have here (i) : u i ∈ B i := by simp [B]; split <;> simp
  have outside (i) : u i ∉ C := fun h => (off _ h).2 (nei i)
  refine assemble B ?_ ?_ ?_ (fun i => ⟨v,rfl,u i,here i,nei i⟩) ?_
  · intro i
    by_cases hi : i = a
    · subst i
      rw [show B a = {u a} ∪ C by simp [B]]
      exact joint Connected.of_subsingleton hc tx
    · rw [show B i = {u i} by simp [B,hi]]
      exact Connected.of_subsingleton
  · intro i j hij
    have h : u i ≠ u j := inj.ne hij
    by_cases hi : i = a <;> by_cases hj : j = a
    · exact (hij (hi.trans hj.symm)).elim
    · rw [show B i = {u i} ∪ C by simp [B,hi],show B j = {u j} by simp [B,hj]]
      exact Set.disjoint_union_left.mpr
        ⟨Set.disjoint_singleton_left.mpr h, Set.disjoint_singleton_right.mpr (outside j)⟩
    · rw [show B i = {u i} by simp [B,hi],show B j = {u j} ∪ C by simp [B,hj]]
      exact Set.disjoint_union_right.mpr
        ⟨Set.disjoint_singleton_left.mpr h,Set.disjoint_singleton_left.mpr (outside i)⟩
    · rw [show B i = {u i} by simp [B,hi],show B j = {u j} by simp [B,hj]]
      exact Set.disjoint_singleton_left.mpr h
  · intro i
    have hv : v ∉ C := fun h => (off _ h).1 rfl
    unfold B
    split <;> simp [hv,(nei i).ne]
  · refine improve _ (fun i j => ⟨swapTouch,swapTouch⟩)
      (fun i j h => ⟨u i,here i,u j,here j,h⟩) a b hab hnxy ?_
    obtain ⟨w,hw,t,ht,h⟩ := swapTouch ty
    exact ⟨w,by simp [B,hw],t,by rwa [show B b = {u b} by simp [B,hab.symm]],h⟩


private lemma five [Fintype V] [DecidableRel G.Adj]
    (lo : ∀ x y, G.Adj x y → 4 ≤ (common G x y).card) (v : V) (deg : G.degree v = 5) :
    HasCompleteMinor G 6 := by
  let e := (Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v |>.trans deg)).symm
  let u (i : Fin 5) := (e i).val
  have nei (i) : G.Adj v (u i) := (e i).2
  have inj : Function.Injective u := fun _ _ h => e.injective (Subtype.ext h)
  have clique : Pairwise fun i j => G.Adj (u i) (u j) := by
    intro i j h
    by_contra hn
    have b := missBound lo (nei i) {u i,u j} (by simp [nei,hn])
    rw [card_pair (inj.ne h),deg] at b
    omega
  let f : Fin 6 → V := Fin.cases v u
  have all : Pairwise fun i j => G.Adj (f i) (f j) := by
    rw [pairwise_fin_succ_iff]
    exact ⟨fun i => (nei i).symm,nei,clique⟩
  refine ⟨fun i => {f i},fun i => Connected.of_subsingleton,?_,?_⟩
  · intro i j h
    exact Set.disjoint_singleton_left.mpr (all h).ne
  · exact fun i j h => ⟨f i,rfl,f j,rfl,all h⟩

namespace Six

private def Layout (R : Fin 6 → Fin 6 → Prop) (a b c d x y : Fin 6) : Prop :=
  R a b ∧ R c d ∧ R c x ∧ R c y ∧ R d x ∧ R d y ∧ R x y ∧
  (R a c ∨ R b c) ∧ (R a d ∨ R b d) ∧ (R a x ∨ R b x) ∧ (R a y ∨ R b y)

private def Fits (R : Fin 6 → Fin 6 → Prop) : Prop :=
  ∃ a b c d x y : Fin 6, [a,b,c,d,x,y].Nodup ∧ Layout R a b c d x y

private def Dense (R : Fin 6 → Fin 6 → Prop) : Prop :=
  ∀ i x y : Fin 6, [i,x,y].Nodup → R i x ∨ R i y

private def High (R : Fin 6 → Fin 6 → Prop) (a : Fin 6) : Prop :=
  ∀ x : Fin 6, a ≠ x → R a x

private lemma getC4 (R : Fin 6 → Fin 6 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (hc : R 0 1 ∧ R 0 2 ∧ R 0 3 ∧ R 1 2 ∧ R 1 3 ∧ R 2 3) : Fits R := by
  have m (i : Fin 6) (h : [i,4,5].Nodup) : R 4 i ∨ R 5 i :=
    (lo i 4 5 h).imp (sy _ _).mp (sy _ _).mp
  by_cases h : R 4 5
  · exact ⟨4,5,0,1,2,3,by decide,h,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,
      hc.2.2.2.2.2,m 0 (by decide),m 1 (by decide),m 2 (by decide),m 3 (by decide)⟩
  have f (i : Fin 6) (hi : [4,5,i].Nodup) := (lo 4 5 i hi).resolve_left h
  exact ⟨5,0,4,1,2,3,by decide,(lo 5 4 0 (by decide)).resolve_left (mt (sy 5 4).mp h),
    f 1 (by decide),f 2 (by decide),f 3 (by decide),hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2,
    Or.inr ((sy 4 0).mp (f 0 (by decide))),.inr hc.1,.inr hc.2.1,.inr hc.2.2.1⟩

private lemma getC2 (R : Fin 6 → Fin 6 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (h0 : High R 0) (h1 : High R 1) : Fits R := by
  have pair : (R 2 3 ∧ R 4 5) ∨ (R 2 4 ∧ R 3 5) := by
    have a := lo 2 3 4 (by decide)
    have b := lo 3 2 5 (by decide)
    have c := lo 4 2 5 (by decide)
    have d := lo 5 3 4 (by decide)
    have e := sy 2 3
    have f := sy 2 4
    have g := sy 3 5
    have h := sy 4 5
    tauto
  have aux (a b c d : Fin 6) (nd : [a,b,0,1,c,d].Nodup) (hab : R a b) (hcd : R c d) : Fits R := by
    simp at nd
    refine ⟨a,b,0,1,c,d,by simp; grind,hab,h0 1 (by decide),h0 c (by grind),h0 d (by grind),
      h1 c (by grind),h1 d (by grind),hcd,.inl ((sy _ _).mp (h0 a (by grind))),
      .inl ((sy _ _).mp (h1 a (by grind))),?_,?_⟩
    · exact (lo c a b (by simp; grind)).imp (sy _ _).mp (sy _ _).mp
    · exact (lo d a b (by simp; grind)).imp (sy _ _).mp (sy _ _).mp
  exact pair.elim (fun h => aux 2 3 4 5 (by decide) h.1 h.2)
    (fun h => aux 2 4 3 5 (by decide) h.1 h.2)

private theorem pull {R : Fin 6 → Fin 6 → Prop} (h : Dense R) (s : Equiv.Perm (Fin 6)) :
    Dense (fun i j => R (s i) (s j)) := by
  intro i x y hd
  exact h _ _ _ (hd.map s.injective)

private theorem push {R : Fin 6 → Fin 6 → Prop} (s : Equiv.Perm (Fin 6))
    (h : Fits (fun i j => R (s i) (s j))) : Fits R := by
  obtain ⟨a,b,c,d,x,y,hd,hl⟩ := h
  exact ⟨s a,s b,s c,s d,s x,s y,hd.map s.injective,hl⟩

private theorem withClique (R : Fin 6 → Fin 6 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (f : Fin 4 → Fin 6) (hf : Function.Injective f)
    (hc : Pairwise fun i j => R (f i) (f j)) : Fits R := by
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE (by decide : 4 ≤ 6)) f (Fin.castLE_injective _) hf
  refine push s (getC4 _ (fun i j => sy _ _) (pull lo s) ?_)
  have h (i j : Fin 4) (hij : i ≠ j) : R (s (Fin.castLE (by decide : 4 ≤ 6) i))
      (s (Fin.castLE (by decide : 4 ≤ 6) j)) := by rw [hs, hs]; exact hc hij
  exact ⟨h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),
    h 1 2 (by decide),h 1 3 (by decide),h 2 3 (by decide)⟩

private theorem improved {R S : Fin 6 → Fin 6 → Prop} (lo : Dense R)
    (inc : ∀ i j, R i j → S i j) {a b : Fin 6} (ne : a ≠ b) (hn : ¬R a b)
    (ha : S a b) : High S a := by
  intro x hd
  by_cases hx : b = x
  · exact hx ▸ ha
  exact inc a x ((lo a b x (by simp [ne,hd,hx])).resolve_left hn)

private theorem withEdge {R S : Fin 6 → Fin 6 → Prop}
    (sy : ∀ i j, R i j ↔ R j i) (sy' : ∀ i j, S i j ↔ S j i)
    (lo : Dense R) (inc : ∀ i j, R i j → S i j)
    {a b : Fin 6} (ne : a ≠ b) (hn : ¬R a b) (ha : S a b) : Fits S := by
  have hx := improved lo inc ne hn ha
  have hy := improved lo inc ne.symm (mt (sy _ _).mpr hn) ((sy' _ _).mp ha)
  have ls : Dense S := fun i x y h =>
    (lo i x y h).imp (inc i x) (inc i y)
  have inj : Function.Injective (![a,b] : Fin 2 → Fin 6) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ne]
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE (by decide : 2 ≤ 6)) _ (Fin.castLE_injective _) inj
  have hs0 : s 0 = a := hs 0
  have hs1 : s 1 = b := hs 1
  refine push s (getC2 _ (fun i j => sy' _ _) (pull ls s) ?_ ?_)
  · intro x h
    rw [hs0]
    exact hx _ (hs0 ▸ s.injective.ne h)
  · intro x h
    rw [hs1]
    exact hy _ (hs1 ▸ s.injective.ne h)

private theorem assemble (G : SimpleGraph V) (v : V) (B : Fin 6 → Set V)
    (conn : ∀ i, (G.induce (B i)).Connected) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (miss : ∀ i, v ∉ B i) (all : ∀ i, Touch G {v} (B i))
    (h : Fits (fun i j => Touch G (B i) (B j))) : HasCompleteMinor G 6 := by
  obtain ⟨a,b,c,d,x,y,hd,hl⟩ := h
  refine ⟨![{v}, B a ∪ B b, B c, B d, B x, B y], ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero]
    exact ⟨Connected.of_subsingleton,joint (conn a) (conn b) hl.1,
      conn c,conn d,conn x,conn y,fun i => Fin.elim0 i⟩
  · refine six Disjoint (fun _ _ h => h.symm) _ _ _ _ _ _ ?_
    simp only [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_singleton_left, miss]
    simp at hd
    unfold Pairwise at dis
    grind
  · refine six (Touch G) (fun _ _ => swapTouch) _ _ _ _ _ _ ?_
    simp only [touchLeft, touchRight]
    unfold Layout at hl
    grind

private lemma finish [Fintype V] [DecidableRel G.Adj] (v : V)
    (deg : G.degree v = 6) (low : ∀ w, G.degree v ≤ G.degree w)
    (cut : ∀ S : Finset V, S.card < 4 → G.IsClique (S : Set V) →
      (G.induce ((S : Set V)ᶜ)).Connected)
    (rich : ∀ x y, G.Adj x y → 4 ≤ (common G x y).card) : HasCompleteMinor G 6 := by
  let e := (Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v |>.trans deg)).symm
  let u (i : Fin 6) := (e i).val
  have nei (i) : G.Adj v (u i) := (e i).2
  have inj : Function.Injective u := fun _ _ h => e.injective (Subtype.ext h)
  let R := fun i j => G.Adj (u i) (u j)
  have sy : ∀ i j, R i j ↔ R j i := fun _ _ => G.adj_comm _ _
  have lo : Dense R := by
    intro i x y h
    unfold R
    by_contra! hn
    have b := missBound rich (nei i) {u i,u x,u y} (by simp [nei,hn])
    simp at h
    have eq : ({u i,u x,u y} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [inj.eq_iff,h]),card_pair (inj.ne h.2)]
    omega
  exact localStep (by decide) v low cut e Fits (assemble G v) (withClique R sy lo)
    (fun _ sy' inc _ _ ne hn ha => withEdge sy sy' lo inc ne hn ha)

end Six

namespace Seven

private def Layout (R : Fin 7 → Fin 7 → Prop) (a b c d x y z : Fin 7) : Prop :=
  R a b ∧ R c d ∧ R x y ∧ R x z ∧ R y z ∧
  (R a x ∨ R b x) ∧ (R a y ∨ R b y) ∧ (R a z ∨ R b z) ∧
  (R c x ∨ R d x) ∧ (R c y ∨ R d y) ∧ (R c z ∨ R d z) ∧
  (R a c ∨ R a d ∨ R b c ∨ R b d)

private def Fits (R : Fin 7 → Fin 7 → Prop) : Prop :=
  ∃ a b c d x y z : Fin 7, [a,b,c,d,x,y,z].Nodup ∧ Layout R a b c d x y z

private def Dense (R : Fin 7 → Fin 7 → Prop) : Prop :=
  ∀ i x y z : Fin 7, [i,x,y,z].Nodup → R i x ∨ R i y ∨ R i z

private def High (R : Fin 7 → Fin 7 → Prop) (a : Fin 7) : Prop :=
  ∀ x y : Fin 7, [a,x,y].Nodup → R a x ∨ R a y

/- A short list of layouts suffices in each case. Each f-clause expresses
that one edge in the indicated triple is present (or pair at a high vertex).
Each n-clause denies one of the fifteen layouts for this case. The final
propositional contradiction uses only these clauses and symmetry. -/
set_option maxHeartbeats 3500000 in
private theorem getC4 (R : Fin 7 → Fin 7 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (hc : R 0 1 ∧ R 0 2 ∧ R 0 3 ∧ R 1 2 ∧ R 1 3 ∧ R 2 3) : Fits R := by
  by_contra hn
  have fail (a b c d x y z : Fin 7) (h : [a,b,c,d,x,y,z].Nodup) : ¬Layout R a b c d x y z :=
    fun l => hn ⟨a,b,c,d,x,y,z,h,l⟩
  have s01 := sy 0 1
  have s02 := sy 0 2
  have s03 := sy 0 3
  have s04 := sy 0 4
  have s05 := sy 0 5
  have s06 := sy 0 6
  have s12 := sy 1 2
  have s13 := sy 1 3
  have s14 := sy 1 4
  have s15 := sy 1 5
  have s16 := sy 1 6
  have s23 := sy 2 3
  have s24 := sy 2 4
  have s25 := sy 2 5
  have s26 := sy 2 6
  have s34 := sy 3 4
  have s35 := sy 3 5
  have s36 := sy 3 6
  have s45 := sy 4 5
  have s46 := sy 4 6
  have s56 := sy 5 6
  have f0456 := lo 0 4 5 6 (by decide)
  have f1456 := lo 1 4 5 6 (by decide)
  have f2456 := lo 2 4 5 6 (by decide)
  have f3456 := lo 3 4 5 6 (by decide)
  have f4012 := lo 4 0 1 2 (by decide)
  have f4013 := lo 4 0 1 3 (by decide)
  have f4015 := lo 4 0 1 5 (by decide)
  have f4016 := lo 4 0 1 6 (by decide)
  have f4023 := lo 4 0 2 3 (by decide)
  have f4025 := lo 4 0 2 5 (by decide)
  have f4026 := lo 4 0 2 6 (by decide)
  have f4035 := lo 4 0 3 5 (by decide)
  have f4036 := lo 4 0 3 6 (by decide)
  have f4056 := lo 4 0 5 6 (by decide)
  have f4123 := lo 4 1 2 3 (by decide)
  have f4125 := lo 4 1 2 5 (by decide)
  have f4126 := lo 4 1 2 6 (by decide)
  have f4135 := lo 4 1 3 5 (by decide)
  have f4136 := lo 4 1 3 6 (by decide)
  have f4156 := lo 4 1 5 6 (by decide)
  have f4235 := lo 4 2 3 5 (by decide)
  have f4236 := lo 4 2 3 6 (by decide)
  have f4256 := lo 4 2 5 6 (by decide)
  have f4356 := lo 4 3 5 6 (by decide)
  have f5012 := lo 5 0 1 2 (by decide)
  have f5013 := lo 5 0 1 3 (by decide)
  have f5014 := lo 5 0 1 4 (by decide)
  have f5016 := lo 5 0 1 6 (by decide)
  have f5023 := lo 5 0 2 3 (by decide)
  have f5024 := lo 5 0 2 4 (by decide)
  have f5026 := lo 5 0 2 6 (by decide)
  have f5034 := lo 5 0 3 4 (by decide)
  have f5036 := lo 5 0 3 6 (by decide)
  have f5046 := lo 5 0 4 6 (by decide)
  have f5123 := lo 5 1 2 3 (by decide)
  have f5124 := lo 5 1 2 4 (by decide)
  have f5126 := lo 5 1 2 6 (by decide)
  have f5134 := lo 5 1 3 4 (by decide)
  have f5136 := lo 5 1 3 6 (by decide)
  have f5146 := lo 5 1 4 6 (by decide)
  have f5234 := lo 5 2 3 4 (by decide)
  have f5236 := lo 5 2 3 6 (by decide)
  have f5246 := lo 5 2 4 6 (by decide)
  have f5346 := lo 5 3 4 6 (by decide)
  have f6012 := lo 6 0 1 2 (by decide)
  have f6013 := lo 6 0 1 3 (by decide)
  have f6014 := lo 6 0 1 4 (by decide)
  have f6015 := lo 6 0 1 5 (by decide)
  have f6023 := lo 6 0 2 3 (by decide)
  have f6024 := lo 6 0 2 4 (by decide)
  have f6025 := lo 6 0 2 5 (by decide)
  have f6034 := lo 6 0 3 4 (by decide)
  have f6035 := lo 6 0 3 5 (by decide)
  have f6045 := lo 6 0 4 5 (by decide)
  have f6123 := lo 6 1 2 3 (by decide)
  have f6124 := lo 6 1 2 4 (by decide)
  have f6125 := lo 6 1 2 5 (by decide)
  have f6134 := lo 6 1 3 4 (by decide)
  have f6135 := lo 6 1 3 5 (by decide)
  have f6145 := lo 6 1 4 5 (by decide)
  have f6234 := lo 6 2 3 4 (by decide)
  have f6235 := lo 6 2 3 5 (by decide)
  have f6245 := lo 6 2 4 5 (by decide)
  have f6345 := lo 6 3 4 5 (by decide)
  have n0 := fail 2 4 5 6 0 1 3 (by decide)
  have n1 := fail 2 5 4 6 0 1 3 (by decide)
  have n2 := fail 2 6 4 5 0 1 3 (by decide)
  have n3 := fail 0 6 4 5 1 2 3 (by decide)
  have n4 := fail 0 5 4 6 1 2 3 (by decide)
  have n5 := fail 1 5 4 6 0 2 3 (by decide)
  have n6 := fail 1 4 3 6 0 2 5 (by decide)
  have n7 := fail 0 4 3 5 1 2 6 (by decide)
  have n8 := fail 1 6 4 5 0 2 3 (by decide)
  have n9 := fail 0 3 1 6 2 4 5 (by decide)
  have n10 := fail 0 4 3 6 1 2 5 (by decide)
  have n11 := fail 0 1 2 4 3 5 6 (by decide)
  have n12 := fail 0 4 2 3 1 5 6 (by decide)
  have n13 := fail 1 3 4 6 0 2 5 (by decide)
  have n14 := fail 0 3 1 5 2 4 6 (by decide)
  unfold Layout at n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  clear hn fail sy lo
  grind (splits := 50) only

set_option maxHeartbeats 3500000 in
private theorem getC2 (R : Fin 7 → Fin 7 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (h0 : High R 0) (h1 : High R 1) (he : R 0 1) : Fits R := by
  by_contra hn
  have fail (a b c d x y z : Fin 7) (h : [a,b,c,d,x,y,z].Nodup) : ¬Layout R a b c d x y z :=
    fun l => hn ⟨a,b,c,d,x,y,z,h,l⟩
  have s01 := sy 0 1
  have s02 := sy 0 2
  have s03 := sy 0 3
  have s04 := sy 0 4
  have s05 := sy 0 5
  have s06 := sy 0 6
  have s12 := sy 1 2
  have s13 := sy 1 3
  have s14 := sy 1 4
  have s15 := sy 1 5
  have s16 := sy 1 6
  have s23 := sy 2 3
  have s24 := sy 2 4
  have s25 := sy 2 5
  have s26 := sy 2 6
  have s34 := sy 3 4
  have s35 := sy 3 5
  have s36 := sy 3 6
  have s45 := sy 4 5
  have s46 := sy 4 6
  have s56 := sy 5 6
  have f023 := h0 2 3 (by decide)
  have f024 := h0 2 4 (by decide)
  have f025 := h0 2 5 (by decide)
  have f026 := h0 2 6 (by decide)
  have f034 := h0 3 4 (by decide)
  have f035 := h0 3 5 (by decide)
  have f036 := h0 3 6 (by decide)
  have f045 := h0 4 5 (by decide)
  have f046 := h0 4 6 (by decide)
  have f056 := h0 5 6 (by decide)
  have f123 := h1 2 3 (by decide)
  have f124 := h1 2 4 (by decide)
  have f125 := h1 2 5 (by decide)
  have f126 := h1 2 6 (by decide)
  have f134 := h1 3 4 (by decide)
  have f135 := h1 3 5 (by decide)
  have f136 := h1 3 6 (by decide)
  have f145 := h1 4 5 (by decide)
  have f146 := h1 4 6 (by decide)
  have f156 := h1 5 6 (by decide)
  have f2013 := lo 2 0 1 3 (by decide)
  have f2014 := lo 2 0 1 4 (by decide)
  have f2015 := lo 2 0 1 5 (by decide)
  have f2016 := lo 2 0 1 6 (by decide)
  have f2034 := lo 2 0 3 4 (by decide)
  have f2035 := lo 2 0 3 5 (by decide)
  have f2036 := lo 2 0 3 6 (by decide)
  have f2045 := lo 2 0 4 5 (by decide)
  have f2046 := lo 2 0 4 6 (by decide)
  have f2056 := lo 2 0 5 6 (by decide)
  have f2134 := lo 2 1 3 4 (by decide)
  have f2135 := lo 2 1 3 5 (by decide)
  have f2136 := lo 2 1 3 6 (by decide)
  have f2145 := lo 2 1 4 5 (by decide)
  have f2146 := lo 2 1 4 6 (by decide)
  have f2156 := lo 2 1 5 6 (by decide)
  have f2345 := lo 2 3 4 5 (by decide)
  have f2346 := lo 2 3 4 6 (by decide)
  have f2356 := lo 2 3 5 6 (by decide)
  have f2456 := lo 2 4 5 6 (by decide)
  have f3012 := lo 3 0 1 2 (by decide)
  have f3014 := lo 3 0 1 4 (by decide)
  have f3015 := lo 3 0 1 5 (by decide)
  have f3016 := lo 3 0 1 6 (by decide)
  have f3024 := lo 3 0 2 4 (by decide)
  have f3025 := lo 3 0 2 5 (by decide)
  have f3026 := lo 3 0 2 6 (by decide)
  have f3045 := lo 3 0 4 5 (by decide)
  have f3046 := lo 3 0 4 6 (by decide)
  have f3056 := lo 3 0 5 6 (by decide)
  have f3124 := lo 3 1 2 4 (by decide)
  have f3125 := lo 3 1 2 5 (by decide)
  have f3126 := lo 3 1 2 6 (by decide)
  have f3145 := lo 3 1 4 5 (by decide)
  have f3146 := lo 3 1 4 6 (by decide)
  have f3156 := lo 3 1 5 6 (by decide)
  have f3245 := lo 3 2 4 5 (by decide)
  have f3246 := lo 3 2 4 6 (by decide)
  have f3256 := lo 3 2 5 6 (by decide)
  have f3456 := lo 3 4 5 6 (by decide)
  have f4012 := lo 4 0 1 2 (by decide)
  have f4013 := lo 4 0 1 3 (by decide)
  have f4015 := lo 4 0 1 5 (by decide)
  have f4016 := lo 4 0 1 6 (by decide)
  have f4023 := lo 4 0 2 3 (by decide)
  have f4025 := lo 4 0 2 5 (by decide)
  have f4026 := lo 4 0 2 6 (by decide)
  have f4035 := lo 4 0 3 5 (by decide)
  have f4036 := lo 4 0 3 6 (by decide)
  have f4056 := lo 4 0 5 6 (by decide)
  have f4123 := lo 4 1 2 3 (by decide)
  have f4125 := lo 4 1 2 5 (by decide)
  have f4126 := lo 4 1 2 6 (by decide)
  have f4135 := lo 4 1 3 5 (by decide)
  have f4136 := lo 4 1 3 6 (by decide)
  have f4156 := lo 4 1 5 6 (by decide)
  have f4235 := lo 4 2 3 5 (by decide)
  have f4236 := lo 4 2 3 6 (by decide)
  have f4256 := lo 4 2 5 6 (by decide)
  have f4356 := lo 4 3 5 6 (by decide)
  have f5012 := lo 5 0 1 2 (by decide)
  have f5013 := lo 5 0 1 3 (by decide)
  have f5014 := lo 5 0 1 4 (by decide)
  have f5016 := lo 5 0 1 6 (by decide)
  have f5023 := lo 5 0 2 3 (by decide)
  have f5024 := lo 5 0 2 4 (by decide)
  have f5026 := lo 5 0 2 6 (by decide)
  have f5034 := lo 5 0 3 4 (by decide)
  have f5036 := lo 5 0 3 6 (by decide)
  have f5046 := lo 5 0 4 6 (by decide)
  have f5123 := lo 5 1 2 3 (by decide)
  have f5124 := lo 5 1 2 4 (by decide)
  have f5126 := lo 5 1 2 6 (by decide)
  have f5134 := lo 5 1 3 4 (by decide)
  have f5136 := lo 5 1 3 6 (by decide)
  have f5146 := lo 5 1 4 6 (by decide)
  have f5234 := lo 5 2 3 4 (by decide)
  have f5236 := lo 5 2 3 6 (by decide)
  have f5246 := lo 5 2 4 6 (by decide)
  have f5346 := lo 5 3 4 6 (by decide)
  have f6012 := lo 6 0 1 2 (by decide)
  have f6013 := lo 6 0 1 3 (by decide)
  have f6014 := lo 6 0 1 4 (by decide)
  have f6015 := lo 6 0 1 5 (by decide)
  have f6023 := lo 6 0 2 3 (by decide)
  have f6024 := lo 6 0 2 4 (by decide)
  have f6025 := lo 6 0 2 5 (by decide)
  have f6034 := lo 6 0 3 4 (by decide)
  have f6035 := lo 6 0 3 5 (by decide)
  have f6045 := lo 6 0 4 5 (by decide)
  have f6123 := lo 6 1 2 3 (by decide)
  have f6124 := lo 6 1 2 4 (by decide)
  have f6125 := lo 6 1 2 5 (by decide)
  have f6134 := lo 6 1 3 4 (by decide)
  have f6135 := lo 6 1 3 5 (by decide)
  have f6145 := lo 6 1 4 5 (by decide)
  have f6234 := lo 6 2 3 4 (by decide)
  have f6235 := lo 6 2 3 5 (by decide)
  have f6245 := lo 6 2 4 5 (by decide)
  have f6345 := lo 6 3 4 5 (by decide)
  have n0 := fail 2 3 4 6 0 1 5 (by decide)
  have n1 := fail 2 4 3 6 0 1 5 (by decide)
  have n2 := fail 2 6 3 4 0 1 5 (by decide)
  have n3 := fail 2 3 4 5 0 1 6 (by decide)
  have n4 := fail 2 4 3 5 0 1 6 (by decide)
  have n5 := fail 2 5 3 4 0 1 6 (by decide)
  have n6 := fail 2 5 3 6 0 1 4 (by decide)
  have n7 := fail 0 4 5 6 1 2 3 (by decide)
  have n8 := fail 0 2 5 6 1 3 4 (by decide)
  have n9 := fail 0 6 2 3 1 4 5 (by decide)
  have n10 := fail 0 5 2 3 1 4 6 (by decide)
  have n11 := fail 0 2 1 4 3 5 6 (by decide)
  have n12 := fail 0 3 2 4 1 5 6 (by decide)
  have n13 := fail 1 3 4 5 0 2 6 (by decide)
  have n14 := fail 0 2 1 5 3 4 6 (by decide)
  unfold Layout at n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  clear hn fail sy lo h0 h1
  grind (splits := 50) only

private theorem pull {R : Fin 7 → Fin 7 → Prop} (h : Dense R) (s : Equiv.Perm (Fin 7)) :
    Dense (fun i j => R (s i) (s j)) := by
  intro i x y z hd
  exact h _ _ _ _ (hd.map s.injective)

private theorem push {R : Fin 7 → Fin 7 → Prop} (s : Equiv.Perm (Fin 7))
    (h : Fits (fun i j => R (s i) (s j))) : Fits R := by
  obtain ⟨a,b,c,d,x,y,z,hd,hl⟩ := h
  exact ⟨s a,s b,s c,s d,s x,s y,s z,hd.map s.injective,hl⟩

private theorem withClique (R : Fin 7 → Fin 7 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (f : Fin 4 → Fin 7) (hf : Function.Injective f)
    (hc : Pairwise fun i j => R (f i) (f j)) : Fits R := by
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE (by decide : 4 ≤ 7)) f (Fin.castLE_injective _) hf
  refine push s (getC4 _ (fun i j => sy _ _) (pull lo s) ?_)
  have h (i j : Fin 4) (hij : i ≠ j) : R (s (Fin.castLE (by decide : 4 ≤ 7) i))
      (s (Fin.castLE (by decide : 4 ≤ 7) j)) := by rw [hs, hs]; exact hc hij
  exact ⟨h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),
    h 1 2 (by decide),h 1 3 (by decide),h 2 3 (by decide)⟩

private theorem improved {R S : Fin 7 → Fin 7 → Prop} (lo : Dense R)
    (inc : ∀ i j, R i j → S i j) {a b : Fin 7} (ne : a ≠ b) (hn : ¬R a b)
    (ha : S a b) : High S a := by
  intro x y hd
  by_cases hx : b = x
  · exact Or.inl (hx ▸ ha)
  by_cases hy : b = y
  · exact Or.inr (hy ▸ ha)
  have hs := lo a b x y (by simp at hd ⊢; grind)
  exact hs.resolve_left hn |>.imp (inc a x) (inc a y)

private theorem withEdge {R S : Fin 7 → Fin 7 → Prop}
    (sy : ∀ i j, R i j ↔ R j i) (sy' : ∀ i j, S i j ↔ S j i)
    (lo : Dense R) (inc : ∀ i j, R i j → S i j)
    {a b : Fin 7} (ne : a ≠ b) (hn : ¬R a b) (ha : S a b) : Fits S := by
  have hx := improved lo inc ne hn ha
  have hy := improved lo inc ne.symm (mt (sy _ _).mpr hn) ((sy' _ _).mp ha)
  have ls : Dense S := fun i x y z h =>
    (lo i x y z h).imp (inc i x) (Or.imp (inc i y) (inc i z))
  have inj : Function.Injective (![a,b] : Fin 2 → Fin 7) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ne]
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE (by decide : 2 ≤ 7)) _ (Fin.castLE_injective _) inj
  have hs0 : s 0 = a := hs 0
  have hs1 : s 1 = b := hs 1
  refine push s (getC2 _ (fun i j => sy' _ _) (pull ls s) ?_ ?_ ?_)
  · intro x y h
    have h' : [s 0,s x,s y].Nodup := h.map s.injective
    change S (s 0) (s x) ∨ S (s 0) (s y)
    rw [hs0] at h' ⊢
    exact hx _ _ h'
  · intro x y h
    have h' : [s 1,s x,s y].Nodup := h.map s.injective
    change S (s 1) (s x) ∨ S (s 1) (s y)
    rw [hs1] at h' ⊢
    exact hy _ _ h'
  · rwa [hs0,hs1]

private theorem assemble (G : SimpleGraph V) (v : V) (B : Fin 7 → Set V)
    (conn : ∀ i, (G.induce (B i)).Connected) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (miss : ∀ i, v ∉ B i) (all : ∀ i, Touch G {v} (B i))
    (h : Fits (fun i j => Touch G (B i) (B j))) : HasCompleteMinor G 6 := by
  obtain ⟨a,b,c,d,x,y,z,hd,hl⟩ := h
  refine ⟨![{v}, B a ∪ B b, B c ∪ B d, B x, B y, B z], ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero]
    exact ⟨Connected.of_subsingleton,joint (conn a) (conn b) hl.1,
      joint (conn c) (conn d) hl.2.1,conn x,conn y,conn z,fun i => Fin.elim0 i⟩
  · refine six Disjoint (fun _ _ h => h.symm) _ _ _ _ _ _ ?_
    simp only [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_singleton_left, miss]
    simp at hd
    unfold Pairwise at dis
    grind
  · refine six (Touch G) (fun _ _ => swapTouch) _ _ _ _ _ _ ?_
    simp only [touchLeft, touchRight]
    unfold Layout at hl
    grind

private lemma finish [Fintype V] [DecidableRel G.Adj] (v : V)
    (deg : G.degree v = 7) (low : ∀ w, G.degree v ≤ G.degree w)
    (cut : ∀ S : Finset V, S.card < 4 → G.IsClique (S : Set V) →
      (G.induce ((S : Set V)ᶜ)).Connected)
    (rich : ∀ x y, G.Adj x y → 4 ≤ (common G x y).card) : HasCompleteMinor G 6 := by
  let e := (Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v |>.trans deg)).symm
  let u (i : Fin 7) := (e i).val
  have nei (i) : G.Adj v (u i) := (e i).2
  have inj : Function.Injective u := fun _ _ h => e.injective (Subtype.ext h)
  let R := fun i j => G.Adj (u i) (u j)
  have sy : ∀ i j, R i j ↔ R j i := fun _ _ => G.adj_comm _ _
  have lo : Dense R := by
    intro i x y z h
    unfold R
    by_contra! hn
    have b := missBound rich (nei i) {u i,u x,u y,u z} (by simp [nei,hn])
    simp at h
    have eq : ({u i,u x,u y,u z} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [inj.eq_iff,h]),
        card_insert_of_notMem (by simp [inj.eq_iff,h]),card_pair (inj.ne h.2.2)]
    omega
  exact localStep (by decide) v low cut e Fits (assemble G v) (withClique R sy lo)
    (fun _ sy' inc _ _ ne hn ha => withEdge sy sy' lo inc ne hn ha)

end Seven

private theorem bound (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 5 ≤ n → 8 * n < mass G + 20 → HasCompleteMinor G 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G eq hn many
    subst n
    have six : 6 ≤ Fintype.card V := by
      by_contra! h
      have e : Fintype.card V = 5 := by omega
      have le := card_edgeFinset_le_card_choose_two (G := G)
      rw [e] at le
      rw [e,mass_eq] at many
      norm_num [Nat.choose_two_right] at le
      omega
    by_contra fail
    have t : Tight G := by
      intro W _ H m hw small
      by_contra! high
      exact fail (m.lift (ih _ small W H rfl hw high))
    obtain ⟨low,v,hv,least⟩ := degBounds t six many
    have hd := low v
    have lo := rich t six many
    have cut := noCut t six many
    refine fail ?_
    interval_cases e : G.degree v
    · exact five lo v e
    · exact Six.finish v e (by rw [e]; exact least) cut lo
    · exact Seven.finish v e (by rw [e]; exact least) cut lo

end Mader

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R2.H2 := by
  intro V _ G _ n h
  apply Mader.bound (Fintype.card V) V G rfl (by omega)
  rw [Mader.mass_eq]
  omega
