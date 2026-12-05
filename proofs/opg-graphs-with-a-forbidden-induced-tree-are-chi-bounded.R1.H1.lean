import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1

-- Step opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R1.H1
-- Credit: @walterreade

namespace OMA_ChiBounded_Tree4

open Classical

/-! ### Section 1: Classification of 4-vertex trees into P4 and K13 -/

def IsP4 {W : Type} (T : SimpleGraph W) (a b c d : W) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  T.Adj a b ∧ T.Adj b c ∧ T.Adj c d ∧
  ¬ T.Adj a c ∧ ¬ T.Adj a d ∧ ¬ T.Adj b d

def IsK13 {W : Type} (T : SimpleGraph W) (a b c d : W) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  T.Adj a b ∧ T.Adj a c ∧ T.Adj a d ∧
  ¬ T.Adj b c ∧ ¬ T.Adj b d ∧ ¬ T.Adj c d

private def bAdj (e01 e02 e03 e12 e13 e23 : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => e01
  | 0, 2 | 2, 0 => e02
  | 0, 3 | 3, 0 => e03
  | 1, 2 | 2, 1 => e12
  | 1, 3 | 3, 1 => e13
  | 2, 3 | 3, 2 => e23
  | _, _ => false

private def bConn (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  let adj := bAdj e01 e02 e03 e12 e13 e23
  (List.finRange 4).all fun u =>
    (List.finRange 4).all fun v =>
      u == v || adj u v ||
      (List.finRange 4).any (fun x => adj u x && adj x v) ||
      (List.finRange 4).any (fun x => (List.finRange 4).any (fun y => adj u x && adj x y && adj y v))

private def bNoC3 (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  let adj := bAdj e01 e02 e03 e12 e13 e23
  (List.finRange 4).all fun a =>
    (List.finRange 4).all fun b =>
      (List.finRange 4).all fun c =>
        !(a != b && b != c && a != c && adj a b && adj b c && adj c a)

private def bNoC4 (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  let adj := bAdj e01 e02 e03 e12 e13 e23
  (List.finRange 4).all fun a =>
    (List.finRange 4).all fun b =>
      (List.finRange 4).all fun c =>
        (List.finRange 4).all fun d =>
          !(a != b && a != c && a != d && b != c && b != d && c != d &&
            adj a b && adj b c && adj c d && adj d a)

private def bIsP4OrK13 (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  let adj := bAdj e01 e02 e03 e12 e13 e23
  (List.finRange 4).any fun a =>
    (List.finRange 4).any fun b =>
      (List.finRange 4).any fun c =>
        (List.finRange 4).any fun d =>
          a != b && a != c && a != d && b != c && b != d && c != d &&
          ((adj a b && adj b c && adj c d && !adj a c && !adj a d && !adj b d) ||
           (adj a b && adj a c && adj a d && !adj b c && !adj b d && !adj c d))

private lemma classify_bool :
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      bConn e01 e02 e03 e12 e13 e23 = true →
      bNoC3 e01 e02 e03 e12 e13 e23 = true →
      bNoC4 e01 e02 e03 e12 e13 e23 = true →
      bIsP4OrK13 e01 e02 e03 e12 e13 e23 = true := by
  decide

private lemma walk_len_le_three {T : SimpleGraph (Fin 4)} {u v : Fin 4}
    (p : T.Walk u v) (hp : p.length ≤ 3) :
    u = v ∨ T.Adj u v ∨ (∃ x, T.Adj u x ∧ T.Adj x v) ∨
      (∃ x y, T.Adj u x ∧ T.Adj x y ∧ T.Adj y v) := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ x _ hux rest =>
    cases rest with
    | nil => exact Or.inr (Or.inl hux)
    | @cons _ y _ hxy rest2 =>
      cases rest2 with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨x, hux, hxy⟩))
      | @cons _ z _ hyz rest3 =>
        cases rest3 with
        | nil => exact Or.inr (Or.inr (Or.inr ⟨x, y, hux, hxy, hyz⟩))
        | cons _ _ => exfalso; simp at hp; omega

private lemma classify_tree_fin4 (T : SimpleGraph (Fin 4)) (hT : T.IsTree) :
    ∃ a b c d : Fin 4, IsP4 T a b c d ∨ IsK13 T a b c d := by
  let e01 : Bool := decide (T.Adj 0 1)
  let e02 : Bool := decide (T.Adj 0 2)
  let e03 : Bool := decide (T.Adj 0 3)
  let e12 : Bool := decide (T.Adj 1 2)
  let e13 : Bool := decide (T.Adj 1 3)
  let e23 : Bool := decide (T.Adj 2 3)
  have hadj : ∀ i j : Fin 4, bAdj e01 e02 e03 e12 e13 e23 i j = true ↔ T.Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (simp [bAdj, e01, e02, e03, e12, e13, e23]; try exact ⟨fun h => h.symm, fun h => h.symm⟩)
  have hconn : bConn e01 e02 e03 e12 e13 e23 = true := by
    unfold bConn
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      beq_iff_eq, List.any_eq_true, Bool.and_eq_true, true_and, hadj]
    intro u v
    obtain ⟨w⟩ := hT.connected u v
    let p := w.toPath
    have hlen : p.val.length ≤ 3 := by
      have hlt := p.property.length_lt
      simp [Fintype.card_fin] at hlt
      omega
    rcases walk_len_le_three p.val hlen with h | h | ⟨x, h1, h2⟩ | ⟨x, y, h1, h2, h3⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨x, h1, h2⟩)
    · exact Or.inr ⟨x, y, ⟨h1, h2⟩, h3⟩
  have hno3 : bNoC3 e01 e02 e03 e12 e13 e23 = true := by
    unfold bNoC3
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.not_eq_true']
    intro a b c
    by_contra h
    have ht : (a != b && b != c && a != c &&
        bAdj e01 e02 e03 e12 e13 e23 a b && bAdj e01 e02 e03 e12 e13 e23 b c &&
        bAdj e01 e02 e03 e12 e13 e23 c a) = true := by
      cases hval : (a != b && b != c && a != c &&
        bAdj e01 e02 e03 e12 e13 e23 a b && bAdj e01 e02 e03 e12 e13 e23 b c &&
        bAdj e01 e02 e03 e12 e13 e23 c a)
      · exact absurd hval h
      · rfl
    simp only [Bool.and_eq_true, bne_iff_ne, hadj] at ht
    rcases ht with ⟨⟨⟨⟨⟨hab, hbc⟩, hac⟩, h1⟩, h2⟩, h3⟩
    have hc : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3 .nil))).IsCycle := by
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
        hab, hbc, hac, hab.symm, hac.symm]
    exact hT.isAcyclic _ hc
  have hno4 : bNoC4 e01 e02 e03 e12 e13 e23 = true := by
    unfold bNoC4
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.not_eq_true']
    intro a b c d
    by_contra h
    have ht : (a != b && a != c && a != d && b != c && b != d && c != d &&
        bAdj e01 e02 e03 e12 e13 e23 a b && bAdj e01 e02 e03 e12 e13 e23 b c &&
        bAdj e01 e02 e03 e12 e13 e23 c d && bAdj e01 e02 e03 e12 e13 e23 d a) = true := by
      cases hval : (a != b && a != c && a != d && b != c && b != d && c != d &&
        bAdj e01 e02 e03 e12 e13 e23 a b && bAdj e01 e02 e03 e12 e13 e23 b c &&
        bAdj e01 e02 e03 e12 e13 e23 c d && bAdj e01 e02 e03 e12 e13 e23 d a)
      · exact absurd hval h
      · rfl
    simp only [Bool.and_eq_true, bne_iff_ne, hadj] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, h1⟩, h2⟩, h3⟩, h4⟩
    have hc : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 .nil)))).IsCycle := by
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
        hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm]
    exact hT.isAcyclic _ hc
  have hres := classify_bool e01 e02 e03 e12 e13 e23 hconn hno3 hno4
  unfold bIsP4OrK13 at hres
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hres
  obtain ⟨a, b, c, d, ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, hpat⟩ := hres
  refine ⟨a, b, c, d, ?_⟩
  rcases hpat with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · left
    exact ⟨hab, hac, had, hbc, hbd, hcd, (hadj a b).mp h1, (hadj b c).mp h2, (hadj c d).mp h3,
      fun h => by rw [(hadj a c).mpr h] at h4; exact Bool.noConfusion h4,
      fun h => by rw [(hadj a d).mpr h] at h5; exact Bool.noConfusion h5,
      fun h => by rw [(hadj b d).mpr h] at h6; exact Bool.noConfusion h6⟩
  · right
    exact ⟨hab, hac, had, hbc, hbd, hcd, (hadj a b).mp h1, (hadj a c).mp h2, (hadj a d).mp h3,
      fun h => by rw [(hadj b c).mpr h] at h4; exact Bool.noConfusion h4,
      fun h => by rw [(hadj b d).mpr h] at h5; exact Bool.noConfusion h5,
      fun h => by rw [(hadj c d).mpr h] at h6; exact Bool.noConfusion h6⟩

private lemma classify_tree4 {W : Type} [Fintype W] (T : SimpleGraph W)
    (hT : T.IsTree) (hcard : Fintype.card W = 4) :
    ∃ a b c d : W, (∀ w : W, w = a ∨ w = b ∨ w = c ∨ w = d) ∧
      (IsP4 T a b c d ∨ IsK13 T a b c d) := by
  let e : Fin 4 ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let T' : SimpleGraph (Fin 4) := T.comap e
  have hiso : T' ≃g T :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hT' : T'.IsTree := hiso.symm.isTree_iff.mp hT
  obtain ⟨a, b, c, d, hpat⟩ := classify_tree_fin4 T' hT'
  have huniv : ∀ w : W, w = e a ∨ w = e b ∨ w = e c ∨ w = e d := by
    have h4 : ∀ a b c d : Fin 4,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by decide
    intro w
    have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      rcases hpat with h | h
      · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    rcases h4 a b c d hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 (e.symm w) with
      h | h | h | h
    · left; exact (e.symm_apply_eq.mp h)
    · right; left; exact (e.symm_apply_eq.mp h)
    · right; right; left; exact (e.symm_apply_eq.mp h)
    · right; right; right; exact (e.symm_apply_eq.mp h)
  refine ⟨e a, e b, e c, e d, huniv, ?_⟩
  rcases hpat with h | h
  · left
    exact ⟨e.injective.ne h.1, e.injective.ne h.2.1, e.injective.ne h.2.2.1,
      e.injective.ne h.2.2.2.1, e.injective.ne h.2.2.2.2.1, e.injective.ne h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
  · right
    exact ⟨e.injective.ne h.1, e.injective.ne h.2.1, e.injective.ne h.2.2.1,
      e.injective.ne h.2.2.2.1, e.injective.ne h.2.2.2.2.1, e.injective.ne h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma indContained_of_four {W V : Type} [Fintype W] (T : SimpleGraph W) (G : SimpleGraph V)
    {a b c d : W} (huniv : ∀ w : W, w = a ∨ w = b ∨ w = c ∨ w = d)
    (hTne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    {u v x y : V}
    (hGne : u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y)
    (huv : G.Adj u v ↔ T.Adj a b) (hux : G.Adj u x ↔ T.Adj a c)
    (huy : G.Adj u y ↔ T.Adj a d) (hvx : G.Adj v x ↔ T.Adj b c)
    (hvy : G.Adj v y ↔ T.Adj b d) (hxy : G.Adj x y ↔ T.Adj c d) :
    T.IsIndContained G := by
  let f : W → V := fun w =>
    if w = a then u else if w = b then v else if w = c then x else y
  have hfa : f a = u := by simp [f]
  have hfb : f b = v := by simp [f, hTne.1.symm]
  have hfc : f c = x := by simp [f, hTne.2.1.symm, hTne.2.2.2.1.symm]
  have hfd : f d = y := by simp [f, hTne.2.2.1.symm, hTne.2.2.2.2.1.symm, hTne.2.2.2.2.2.symm]
  have hinj : Function.Injective f := by
    intro w1 w2 hw
    rcases huniv w1 with rfl | rfl | rfl | rfl <;>
    rcases huniv w2 with rfl | rfl | rfl | rfl <;>
    simp only [hfa, hfb, hfc, hfd] at hw <;>
    first | rfl
          | exact absurd hw hGne.1 | exact absurd hw hGne.1.symm
          | exact absurd hw hGne.2.1 | exact absurd hw hGne.2.1.symm
          | exact absurd hw hGne.2.2.1 | exact absurd hw hGne.2.2.1.symm
          | exact absurd hw hGne.2.2.2.1 | exact absurd hw hGne.2.2.2.1.symm
          | exact absurd hw hGne.2.2.2.2.1 | exact absurd hw hGne.2.2.2.2.1.symm
          | exact absurd hw hGne.2.2.2.2.2 | exact absurd hw hGne.2.2.2.2.2.symm
  refine ⟨⟨f, hinj⟩, ?_⟩
  intro w1 w2
  change G.Adj (f w1) (f w2) ↔ T.Adj w1 w2
  rcases huniv w1 with rfl | rfl | rfl | rfl <;>
  rcases huniv w2 with rfl | rfl | rfl | rfl <;>
  simp only [hfa, hfb, hfc, hfd]
  · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
  · exact huv
  · exact hux
  · exact huy
  · rw [G.adj_comm, T.adj_comm]; exact huv
  · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
  · exact hvx
  · exact hvy
  · rw [G.adj_comm, T.adj_comm]; exact hux
  · rw [G.adj_comm, T.adj_comm]; exact hvx
  · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
  · exact hxy
  · rw [G.adj_comm, T.adj_comm]; exact huy
  · rw [G.adj_comm, T.adj_comm]; exact hvy
  · rw [G.adj_comm, T.adj_comm]; exact hxy
  · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)

/-! ### Section 2: P4-free graphs are perfect (Seinsche's theorem) -/

def P4Free {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v x y : V, ¬ IsP4 G u v x y

private lemma p4Free_compl {V : Type} {G : SimpleGraph V} (h : P4Free G) : P4Free Gᶜ := by
  intro u v x y hp
  apply h v y u x
  rcases hp with ⟨huv, hux, huy, hvx, hvy, hxy, e1, e2, e3, n1, n2, n3⟩
  have c1 : G.Adj v y := by
    by_contra hno; exact n3 ⟨hvy, hno⟩
  have c2 : G.Adj y u := by
    by_contra hno; exact n2 ⟨huy, fun h' => hno h'.symm⟩
  have c3 : G.Adj u x := by
    by_contra hno; exact n1 ⟨hux, hno⟩
  exact ⟨hvy, huv.symm, hvx, huy.symm, hxy.symm, hux, c1, c2, c3,
    fun h' => e1.2 h'.symm, fun h' => e2.2 h', fun h' => e3.2 h'.symm⟩

private lemma walk_crossing_edge {V : Type} {G : SimpleGraph V} {v : V} {S : Finset V}
    {x0 z : {w : V // w ∈ S}} (p : (G.induce (S : Set V)).Walk x0 z)
    (hx0 : G.Adj v x0.val) (hz : ¬ G.Adj v z.val) :
    ∃ x y : {w : V // w ∈ S}, G.Adj x.val y.val ∧ G.Adj v x.val ∧ ¬ G.Adj v y.val := by
  induction p with
  | nil => exact absurd hx0 hz
  | @cons a b c hab rest ih =>
    by_cases hb : G.Adj v b.val
    · exact ih hb hz
    · exact ⟨a, b, hab, hx0, hb⟩

private lemma exists_adj_of_connected_split {V : Type} {G : SimpleGraph V} {S A : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) (hAS : A ⊆ S) (hAne : A.Nonempty)
    (hBne : (S \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ S \ A, G.Adj a b := by
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨p⟩ := hconn ⟨a0, hAS ha0⟩ ⟨b0, (Finset.mem_sdiff.mp hb0).1⟩
  have hwalk : ∀ {x y : {w : V // w ∈ S}} (q : (G.induce (S : Set V)).Walk x y),
      x.val ∈ A → y.val ∉ A → ∃ a ∈ A, ∃ b ∈ S \ A, G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx hy
    | @cons u w z huw rest ih =>
      intro hu hz
      by_cases hw : w.val ∈ A
      · exact ih hw hz
      · exact ⟨u.val, hu, w.val, Finset.mem_sdiff.mpr ⟨w.property, hw⟩, huw⟩
  exact hwalk p ha0 (Finset.mem_sdiff.mp hb0).2

private lemma seinsche_step {V : Type} {G : SimpleGraph V} (hG : P4Free G)
    {S' : Finset V} {v : V} (hv : v ∉ S') (hS'ne : S'.Nonempty)
    (hdisc' : ¬ (G.induce (S' : Set V)).Connected)
    (hconnG : (G.induce ((insert v S' : Finset V) : Set V)).Connected)
    (hconnC : (Gᶜ.induce ((insert v S' : Finset V) : Set V)).Connected) :
    False := by
  -- v must have a non-neighbor z in S' (since Gᶜ on insert v S' is connected)
  have hv_nonnbr : ∃ z ∈ S', ¬ G.Adj v z := by
    have hAne : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
    have hBne : (insert v S' \ {v}).Nonempty := by
      obtain ⟨s0, hs0⟩ := hS'ne
      exact ⟨s0, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hs0,
        fun h => hv ((Finset.mem_singleton.mp h) ▸ hs0)⟩⟩
    obtain ⟨a, ha, b, hb, hab⟩ :=
      exists_adj_of_connected_split hconnC (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v S'))
        hAne hBne
    have hav : a = v := Finset.mem_singleton.mp ha
    subst hav
    have hbS' : b ∈ S' := by
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hb).1 with rfl | hb'
      · exact absurd (Finset.mem_singleton_self _) (Finset.mem_sdiff.mp hb).2
      · exact hb'
    exact ⟨b, hbS', hab.2⟩
  obtain ⟨z, hzS', hvz⟩ := hv_nonnbr
  -- Let K be the connected component of z in G.induce S'
  let K : Finset V := S'.filter fun u =>
    ∃ hu : u ∈ S', (G.induce (S' : Set V)).Reachable ⟨z, hzS'⟩ ⟨u, hu⟩
  let L : Finset V := S' \ K
  have hzK : z ∈ K := Finset.mem_filter.mpr ⟨hzS', hzS', SimpleGraph.Reachable.refl _⟩
  have hKS' : K ⊆ S' := Finset.filter_subset _ _
  have hLne : L.Nonempty := by
    by_contra hLe
    rw [Finset.not_nonempty_iff_eq_empty] at hLe
    apply hdisc'
    have : Nonempty {u : V // u ∈ S'} := ⟨⟨z, hzS'⟩⟩
    refine ⟨fun x y => ?_⟩
    have hxK : x.val ∈ K := by
      by_contra hx
      have : x.val ∈ L := Finset.mem_sdiff.mpr ⟨x.property, hx⟩
      rw [hLe] at this; exact Finset.notMem_empty _ this
    have hyK : y.val ∈ K := by
      by_contra hy
      have : y.val ∈ L := Finset.mem_sdiff.mpr ⟨y.property, hy⟩
      rw [hLe] at this; exact Finset.notMem_empty _ this
    obtain ⟨_, _, hrx⟩ := Finset.mem_filter.mp hxK
    obtain ⟨_, _, hry⟩ := Finset.mem_filter.mp hyK
    exact hrx.symm.trans hry
  -- No G-edges between K and L
  have hnoKL : ∀ k ∈ K, ∀ l ∈ L, ¬ G.Adj k l := by
    intro k hk l hl hkl
    obtain ⟨hkS', _, hrk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlS', hlK⟩ := Finset.mem_sdiff.mp hl
    apply hlK
    exact Finset.mem_filter.mpr ⟨hlS', hlS', hrk.trans (SimpleGraph.Adj.reachable hkl)⟩
  -- v has a neighbor x0 in K
  have hvK : ∃ x0 ∈ K, G.Adj v x0 := by
    have hKsub : K ⊆ insert v S' := hKS'.trans (Finset.subset_insert v S')
    have hBne : (insert v S' \ K).Nonempty :=
      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v S', fun h => hv (hKS' h)⟩⟩
    obtain ⟨a, haK, b, hb, hab⟩ := exists_adj_of_connected_split hconnG hKsub ⟨z, hzK⟩ hBne
    have hbv : b = v := by
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hb).1 with rfl | hbS'
      · rfl
      · exact absurd hab (hnoKL a haK b (Finset.mem_sdiff.mpr ⟨hbS', (Finset.mem_sdiff.mp hb).2⟩))
    subst hbv
    exact ⟨a, haK, hab.symm⟩
  -- v has a neighbor w in L
  have hvL : ∃ w ∈ L, G.Adj v w := by
    have hLsub : L ⊆ insert v S' := Finset.sdiff_subset.trans (Finset.subset_insert v S')
    have hBne : (insert v S' \ L).Nonempty :=
      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v S', fun h => hv (Finset.sdiff_subset h)⟩⟩
    obtain ⟨a, haL, b, hb, hab⟩ := exists_adj_of_connected_split hconnG hLsub hLne hBne
    have hbv : b = v := by
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hb).1 with rfl | hbS'
      · rfl
      · have hbK : b ∈ K := by
          by_contra hbK
          exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mpr ⟨hbS', hbK⟩)
        exact absurd hab.symm (hnoKL b hbK a haL)
    subst hbv
    exact ⟨a, haL, hab.symm⟩
  obtain ⟨x0, hx0K, hvx0⟩ := hvK
  obtain ⟨w, hwL, hvw⟩ := hvL
  obtain ⟨hx0S', _, hrx0⟩ := Finset.mem_filter.mp hx0K
  obtain ⟨p⟩ := hrx0.symm
  -- Every vertex on p lies in K
  have hp_in_K : ∀ u ∈ p.support, u.val ∈ K := by
    intro u hu
    have hru : (G.induce (S' : Set V)).Reachable ⟨x0, hx0S'⟩ u := ⟨p.takeUntil u hu⟩
    exact Finset.mem_filter.mpr ⟨u.property, u.property, hrx0.trans hru⟩
  -- Find an edge x - y along p with G.Adj v x and ¬ G.Adj v y
  have hedge : ∃ x y : {u : V // u ∈ S'}, x.val ∈ K ∧ y.val ∈ K ∧
      G.Adj x.val y.val ∧ G.Adj v x.val ∧ ¬ G.Adj v y.val := by
    have haux : ∀ {a b : {u : V // u ∈ S'}} (q : (G.induce (S' : Set V)).Walk a b),
        (∀ u ∈ q.support, u.val ∈ K) → G.Adj v a.val → ¬ G.Adj v b.val →
        ∃ x y : {u : V // u ∈ S'}, x.val ∈ K ∧ y.val ∈ K ∧
          G.Adj x.val y.val ∧ G.Adj v x.val ∧ ¬ G.Adj v y.val := by
      intro a b q
      induction q with
      | nil => intro _ ha hb; exact absurd ha hb
      | @cons u1 u2 u3 h12 rest ih =>
        intro hsup h1 h3
        by_cases h2 : G.Adj v u2.val
        · exact ih (fun u hu => hsup u (List.mem_cons_of_mem u1 hu)) h2 h3
        · exact ⟨u1, u2, hsup u1 (SimpleGraph.Walk.start_mem_support _),
            hsup u2 (List.mem_cons_of_mem u1 (SimpleGraph.Walk.start_mem_support rest)), h12, h1, h2⟩
    exact haux p hp_in_K hvx0 hvz
  obtain ⟨x, y, hxK, hyK, hxy, hvx, hvy⟩ := hedge
  have hwx : ¬ G.Adj w x.val := fun h => hnoKL x.val hxK w hwL h.symm
  have hwy : ¬ G.Adj w y.val := fun h => hnoKL y.val hyK w hwL h.symm
  have hw_ne_v : w ≠ v := fun h => hv (h ▸ (Finset.mem_sdiff.mp hwL).1)
  have hw_ne_x : w ≠ x.val := fun h => (Finset.mem_sdiff.mp hwL).2 (h ▸ hxK)
  have hw_ne_y : w ≠ y.val := fun h => (Finset.mem_sdiff.mp hwL).2 (h ▸ hyK)
  have hv_ne_x : v ≠ x.val := fun h => hv (h ▸ x.property)
  have hv_ne_y : v ≠ y.val := fun h => hv (h ▸ y.property)
  have hx_ne_y : x.val ≠ y.val := hxy.ne
  exact hG w v x.val y.val
    ⟨hw_ne_v, hw_ne_x, hw_ne_y, hv_ne_x, hv_ne_y, hx_ne_y, hvw.symm, hvx, hxy, hwx, hwy, hvy⟩

private lemma seinsche {V : Type} {G : SimpleGraph V} (hG : P4Free G) :
    ∀ S : Finset V, 2 ≤ S.card →
      ¬ ((G.induce (S : Set V)).Connected ∧ (Gᶜ.induce (S : Set V)).Connected) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro h2
    rcases Nat.eq_or_lt_of_le h2 with rfl | h3
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hn
      rintro ⟨h1, h2'⟩
      by_cases hadj : G.Adj x y
      · obtain ⟨p⟩ := h2' ⟨x, Finset.mem_insert_self _ _⟩ ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        cases p with
        | nil => exact absurd rfl hxy
        | @cons _ w _ hxw _ =>
          have hxw' : Gᶜ.Adj x w.val := hxw
          rcases Finset.mem_insert.mp w.property with hw | hw
          · exact hxw'.1 hw.symm
          · have hwy : w.val = y := Finset.mem_singleton.mp hw
            rw [hwy] at hxw'
            exact hxw'.2 hadj
      · obtain ⟨p⟩ := h1 ⟨x, Finset.mem_insert_self _ _⟩ ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        cases p with
        | nil => exact absurd rfl hxy
        | @cons _ w _ hxw _ =>
          have hxw' : G.Adj x w.val := hxw
          rcases Finset.mem_insert.mp w.property with hw | hw
          · rw [hw] at hxw'; exact G.loopless.irrefl x hxw'
          · have hwy : w.val = y := Finset.mem_singleton.mp hw
            rw [hwy] at hxw'; exact hadj hxw'
    · obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let S' := S.erase v
      have hv : v ∉ S' := Finset.notMem_erase v S
      have hS_eq : insert v S' = S := Finset.insert_erase hvS
      have hS'card : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hvS, hn]
      have hS'2 : 2 ≤ n - 1 := by omega
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hih := ih (n - 1) (by omega) S' hS'card hS'2
      rintro ⟨hconnG, hconnC⟩
      rw [← hS_eq] at hconnG hconnC
      by_cases hG' : (G.induce (S' : Set V)).Connected
      · have hC' : ¬ (Gᶜ.induce (S' : Set V)).Connected := fun h => hih ⟨hG', h⟩
        have hconnCC : ((Gᶜ)ᶜ.induce ((insert v S' : Finset V) : Set V)).Connected := by
          simpa [compl_compl] using hconnG
        exact seinsche_step (p4Free_compl hG) hv hS'ne hC' hconnC hconnCC
      · exact seinsche_step hG hv hS'ne hG' hconnG hconnC

private lemma seinsche_partition {V : Type} {G : SimpleGraph V} (hG : P4Free G)
    {S : Finset V} (h2 : 2 ≤ S.card) :
    (∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨
    (∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) := by
  have hnot := seinsche hG S h2
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  by_cases hconnG : (G.induce (S : Set V)).Connected
  · right
    have hdiscC : ¬ (Gᶜ.induce (S : Set V)).Connected := fun h => hnot ⟨hconnG, h⟩
    let A : Finset V := S.filter fun u =>
      ∃ hu : u ∈ S, (Gᶜ.induce (S : Set V)).Reachable ⟨x0, hx0⟩ ⟨u, hu⟩
    let B : Finset V := S \ A
    have hAne : A.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, hx0, SimpleGraph.Reachable.refl _⟩⟩
    have hBne : B.Nonempty := by
      by_contra hBe
      rw [Finset.not_nonempty_iff_eq_empty] at hBe
      apply hdiscC
      have : Nonempty {u : V // u ∈ S} := ⟨⟨x0, hx0⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxA : x.val ∈ A := by
        by_contra h; have : x.val ∈ B := Finset.mem_sdiff.mpr ⟨x.property, h⟩
        rw [hBe] at this; exact Finset.notMem_empty _ this
      have hyA : y.val ∈ A := by
        by_contra h; have : y.val ∈ B := Finset.mem_sdiff.mpr ⟨y.property, h⟩
        rw [hBe] at this; exact Finset.notMem_empty _ this
      exact (Finset.mem_filter.mp hxA).2.2.symm.trans (Finset.mem_filter.mp hyA).2.2
    refine ⟨A, B, hAne, hBne, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), ?_⟩
    intro a ha b hb
    obtain ⟨haS, _, hra⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hbA⟩ := Finset.mem_sdiff.mp hb
    have hab_ne : a ≠ b := fun h => hbA (h ▸ ha)
    by_contra hno
    apply hbA
    exact Finset.mem_filter.mpr ⟨hbS, hbS, hra.trans (SimpleGraph.Adj.reachable ⟨hab_ne, hno⟩)⟩
  · left
    let A : Finset V := S.filter fun u =>
      ∃ hu : u ∈ S, (G.induce (S : Set V)).Reachable ⟨x0, hx0⟩ ⟨u, hu⟩
    let B : Finset V := S \ A
    have hAne : A.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, hx0, SimpleGraph.Reachable.refl _⟩⟩
    have hBne : B.Nonempty := by
      by_contra hBe
      rw [Finset.not_nonempty_iff_eq_empty] at hBe
      apply hconnG
      have : Nonempty {u : V // u ∈ S} := ⟨⟨x0, hx0⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxA : x.val ∈ A := by
        by_contra h; have : x.val ∈ B := Finset.mem_sdiff.mpr ⟨x.property, h⟩
        rw [hBe] at this; exact Finset.notMem_empty _ this
      have hyA : y.val ∈ A := by
        by_contra h; have : y.val ∈ B := Finset.mem_sdiff.mpr ⟨y.property, h⟩
        rw [hBe] at this; exact Finset.notMem_empty _ this
      exact (Finset.mem_filter.mp hxA).2.2.symm.trans (Finset.mem_filter.mp hyA).2.2
    refine ⟨A, B, hAne, hBne, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), ?_⟩
    intro a ha b hb hab
    obtain ⟨haS, _, hra⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hbA⟩ := Finset.mem_sdiff.mp hb
    apply hbA
    exact Finset.mem_filter.mpr ⟨hbS, hbS, hra.trans (SimpleGraph.Adj.reachable hab)⟩

private lemma exists_clique_of_not_colorable {V : Type} {G : SimpleGraph V} (hG : P4Free G) :
    ∀ S : Finset V, ∃ k : ℕ,
      (G.induce (S : Set V)).Colorable k ∧
      ∃ C : Finset V, C ⊆ S ∧ G.IsClique (C : Set V) ∧ C.card = k := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases lt_or_ge n 2 with hlt | hge
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have hSe : S = ∅ := Finset.card_eq_zero.mp hn
        subst hSe
        refine ⟨0, ⟨SimpleGraph.Coloring.mk (fun x => absurd x.property (Finset.notMem_empty _))
          (fun {x} => absurd x.property (Finset.notMem_empty _))⟩, ∅, Finset.empty_subset _, by simp, rfl⟩
      · have h1 : S.card = 1 := by omega
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        refine ⟨1, ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) (fun {x y} hxy => ?_)⟩,
          {v}, subset_rfl, by simp, Finset.card_singleton v⟩
        have hx : x.val = v := Finset.mem_singleton.mp x.property
        have hy : y.val = v := Finset.mem_singleton.mp y.property
        exact absurd (Subtype.ext (hx.trans hy.symm)) hxy.ne
    · rcases seinsche_partition hG (by omega : 2 ≤ S.card) with
        ⟨A, B, hAne, hBne, hdisj, hunion, hno⟩ | ⟨A, B, hAne, hBne, hdisj, hunion, hall⟩
      · have hcard : A.card + B.card = n := by rw [← Finset.card_union_of_disjoint hdisj, hunion, hn]
        have hAlt : A.card < n := by have := hBne.card_pos; omega
        have hBlt : B.card < n := by have := hAne.card_pos; omega
        obtain ⟨kA, ⟨cA⟩, CA, hCAsub, hCAcl, hCAcard⟩ := ih A.card hAlt A rfl
        obtain ⟨kB, ⟨cB⟩, CB, hCBsub, hCBcl, hCBcard⟩ := ih B.card hBlt B rfl
        let k := max kA kB
        have hcol : (G.induce (S : Set V)).Colorable k := by
          refine ⟨SimpleGraph.Coloring.mk (fun x =>
            if hxA : x.val ∈ A then Fin.castLE (le_max_left kA kB) (cA ⟨x.val, hxA⟩)
            else Fin.castLE (le_max_right kA kB) (cB ⟨x.val, by
              have hxU : x.val ∈ A ∪ B := hunion.symm ▸ x.property
              exact (Finset.mem_union.mp hxU).resolve_left hxA⟩)) ?_⟩
          intro x y hxy
          by_cases hxA : x.val ∈ A <;> by_cases hyA : y.val ∈ A
          · simp only [hxA, hyA, ↓reduceDIte]
            intro heq
            exact cA.valid (show (G.induce (A : Set V)).Adj ⟨x.val, hxA⟩ ⟨y.val, hyA⟩ from hxy)
              (Fin.ext (by simpa using congrArg Fin.val heq))
          · have hyB : y.val ∈ B := (Finset.mem_union.mp (hunion.symm ▸ y.property)).resolve_left hyA
            exact absurd hxy (hno x.val hxA y.val hyB)
          · have hxB : x.val ∈ B := (Finset.mem_union.mp (hunion.symm ▸ x.property)).resolve_left hxA
            exact absurd hxy.symm (hno y.val hyA x.val hxB)
          · simp only [hxA, hyA, ↓reduceDIte]
            intro heq
            have hxB : x.val ∈ B := (Finset.mem_union.mp (hunion.symm ▸ x.property)).resolve_left hxA
            have hyB : y.val ∈ B := (Finset.mem_union.mp (hunion.symm ▸ y.property)).resolve_left hyA
            exact cB.valid (show (G.induce (B : Set V)).Adj ⟨x.val, hxB⟩ ⟨y.val, hyB⟩ from hxy)
              (Fin.ext (by simpa using congrArg Fin.val heq))
        rcases le_total kA kB with hle | hle
        · refine ⟨k, hcol, CB, hCBsub.trans (hunion ▸ Finset.subset_union_right), hCBcl, ?_⟩
          rw [hCBcard]; exact (max_eq_right hle).symm
        · refine ⟨k, hcol, CA, hCAsub.trans (hunion ▸ Finset.subset_union_left), hCAcl, ?_⟩
          rw [hCAcard]; exact (max_eq_left hle).symm
      · have hcard : A.card + B.card = n := by rw [← Finset.card_union_of_disjoint hdisj, hunion, hn]
        have hAlt : A.card < n := by have := hBne.card_pos; omega
        have hBlt : B.card < n := by have := hAne.card_pos; omega
        obtain ⟨kA, ⟨cA⟩, CA, hCAsub, hCAcl, hCAcard⟩ := ih A.card hAlt A rfl
        obtain ⟨kB, ⟨cB⟩, CB, hCBsub, hCBcl, hCBcard⟩ := ih B.card hBlt B rfl
        have hcol : (G.induce (S : Set V)).Colorable (kA + kB) := by
          refine ⟨SimpleGraph.Coloring.mk (fun x =>
            if hxA : x.val ∈ A then Fin.castAdd kB (cA ⟨x.val, hxA⟩)
            else Fin.natAdd kA (cB ⟨x.val, by
              have hxU : x.val ∈ A ∪ B := hunion.symm ▸ x.property
              exact (Finset.mem_union.mp hxU).resolve_left hxA⟩)) ?_⟩
          intro x y hxy
          by_cases hxA : x.val ∈ A <;> by_cases hyA : y.val ∈ A
          · simp only [hxA, hyA, ↓reduceDIte]
            intro heq
            exact cA.valid (show (G.induce (A : Set V)).Adj ⟨x.val, hxA⟩ ⟨y.val, hyA⟩ from hxy)
              (Fin.ext (by simpa using congrArg Fin.val heq))
          · simp only [hxA, hyA, ↓reduceDIte]
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := (cA ⟨x.val, hxA⟩).isLt
            omega
          · simp only [hxA, hyA, ↓reduceDIte]
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := (cA ⟨y.val, hyA⟩).isLt
            omega
          · simp only [hxA, hyA, ↓reduceDIte]
            intro heq
            have hxB : x.val ∈ B := (Finset.mem_union.mp (hunion.symm ▸ x.property)).resolve_left hxA
            have hyB : y.val ∈ B := (Finset.mem_union.mp (hunion.symm ▸ y.property)).resolve_left hyA
            have hv := congrArg Fin.val heq
            simp only [Fin.val_natAdd] at hv
            exact cB.valid (show (G.induce (B : Set V)).Adj ⟨x.val, hxB⟩ ⟨y.val, hyB⟩ from hxy)
              (Fin.ext (by omega))
        have hdisjC : Disjoint CA CB := Disjoint.mono hCAsub hCBsub hdisj
        have hclU : G.IsClique ((CA ∪ CB : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
          rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
          · exact hCAcl hxA hyA hxy
          · exact hall x (hCAsub hxA) y (hCBsub hyB)
          · exact (hall y (hCAsub hyA) x (hCBsub hxB)).symm
          · exact hCBcl hxB hyB hxy
        refine ⟨kA + kB, hcol, CA ∪ CB,
          Finset.union_subset (hCAsub.trans (hunion ▸ Finset.subset_union_left))
            (hCBsub.trans (hunion ▸ Finset.subset_union_right)),
          hclU, ?_⟩
        rw [Finset.card_union_of_disjoint hdisjC, hCAcard, hCBcard]

private lemma p4Free_chromaticNumber_le {V : Type} [Fintype V] (G : SimpleGraph V) (hG : P4Free G) :
    G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) := by
  obtain ⟨k, ⟨c⟩, C, _, hCcl, hCcard⟩ := exists_clique_of_not_colorable hG Finset.univ
  have hkle : k ≤ G.cliqueNum := by
    rw [← hCcard]
    exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hCcl)
  have hcolG : G.Colorable k :=
    ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) (fun huv => c.valid huv)⟩
  exact (hcolG.mono hkle).chromaticNumber_le

/-! ### Section 3: Claw-free graphs have bounded degree in terms of ω(G) -/

def K13Free {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v x y : V, ¬ IsK13 G u v x y

private lemma ramsey_three_bound {V : Type} (G : SimpleGraph V) :
    ∀ (m : ℕ) (S : Finset V),
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
        G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) →
      (∀ C : Finset V, C ⊆ S → G.IsClique (C : Set V) → C.card ≤ m) →
      S.card ≤ m * (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro S _ hcl
    have hSe : S = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 := hcl {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
      simp at h1
    simp [hSe]
  | succ m ih =>
    intro S hind hcl
    by_cases hSe : S = ∅
    · simp [hSe]
    · obtain ⟨u, huS⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
      let R := S.erase u
      let N := R.filter (fun x => G.Adj u x)
      let M := R.filter (fun x => ¬ G.Adj u x)
      have hNsub : N ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hMsub : M ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hN_card : N.card ≤ m * (m + 1) := by
        apply ih N
        · intro x hx y hy z hz hxy hxz hyz
          exact hind x (hNsub hx) y (hNsub hy) z (hNsub hz) hxy hxz hyz
        · intro C hCN hCcl
          have huC : u ∉ C := fun hu =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (hCN hu)).1).1 rfl
          have hcl' : G.IsClique ((insert u C : Finset V) : Set V) := by
            intro a ha b hb hab
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact absurd rfl hab
            · exact (Finset.mem_filter.mp (hCN hb)).2
            · exact (Finset.mem_filter.mp (hCN ha)).2.symm
            · exact hCcl ha hb hab
          have hle := hcl (insert u C) (Finset.insert_subset huS (hCN.trans hNsub)) hcl'
          rw [Finset.card_insert_of_notMem huC] at hle
          omega
      have hM_cl : G.IsClique (M : Set V) := by
        intro x hx y hy hxy
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hux : u ≠ x := (Finset.mem_erase.mp hx'.1).1.symm
        have huy : u ≠ y := (Finset.mem_erase.mp hy'.1).1.symm
        rcases hind u huS x (hMsub hx) y (hMsub hy) hux huy hxy with h | h | h
        · exact absurd h hx'.2
        · exact absurd h hy'.2
        · exact h
      have hM_card : M.card ≤ m + 1 := hcl M hMsub hM_cl
      have hNM : N.card + M.card = R.card :=
        Finset.card_filter_add_card_filter_not (s := R) (p := fun x => G.Adj u x)
      have hR_card : R.card + 1 = S.card := by
        rw [Finset.card_erase_of_mem huS]
        have : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
        omega
      nlinarith

private lemma greedy_colorable {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hdeg : ∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ D) :
    G.Colorable (D + 1) := by
  have hind : ∀ S : Finset V, (G.induce (S : Set V)).Colorable (D + 1) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨SimpleGraph.Coloring.mk (fun x => absurd x.property (Finset.notMem_empty _))
        (fun {x} => absurd x.property (Finset.notMem_empty _))⟩
    | @insert v S hv ih =>
      obtain ⟨c⟩ := ih
      let used : Finset (Fin (D + 1)) :=
        (S.filter (fun u => G.Adj v u)).attach.image (fun u => c ⟨u.val, (Finset.mem_filter.mp u.property).1⟩)
      have hused_lt : used.card < (Finset.univ : Finset (Fin (D + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc used.card ≤ (S.filter (fun u => G.Adj v u)).attach.card := Finset.card_image_le
          _ = (S.filter (fun u => G.Adj v u)).card := Finset.card_attach
          _ ≤ (Finset.univ.filter (fun u => G.Adj v u)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
          _ ≤ D := hdeg v
          _ < D + 1 := Nat.lt_succ_self D
      obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨SimpleGraph.Coloring.mk (fun x =>
        if hx : x.val = v then col
        else c ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩) ?_⟩
      intro x y hxy
      have hxy' : G.Adj x.val y.val := hxy
      by_cases hx : x.val = v <;> by_cases hy : y.val = v
      · exact absurd (Subtype.ext (hx.trans hy.symm)) hxy.ne
      · simp only [hx, hy, ↓reduceDIte]
        intro heq
        apply hcol_not
        have hyS : y.val ∈ S := (Finset.mem_insert.mp y.property).resolve_left hy
        have hvy : G.Adj v y.val := by rwa [hx] at hxy'
        exact Finset.mem_image.mpr
          ⟨⟨y.val, Finset.mem_filter.mpr ⟨hyS, hvy⟩⟩, Finset.mem_attach _ _, heq.symm⟩
      · simp only [hx, hy, ↓reduceDIte]
        intro heq
        apply hcol_not
        have hxS : x.val ∈ S := (Finset.mem_insert.mp x.property).resolve_left hx
        have hvx : G.Adj v x.val := by have h := hxy'.symm; rwa [hy] at h
        exact Finset.mem_image.mpr
          ⟨⟨x.val, Finset.mem_filter.mpr ⟨hxS, hvx⟩⟩, Finset.mem_attach _ _, heq⟩
      · simp only [hx, hy, ↓reduceDIte]
        have hxS : x.val ∈ S := (Finset.mem_insert.mp x.property).resolve_left hx
        have hyS : y.val ∈ S := (Finset.mem_insert.mp y.property).resolve_left hy
        exact c.valid (show (G.induce (S : Set V)).Adj ⟨x.val, hxS⟩ ⟨y.val, hyS⟩ from hxy)
  obtain ⟨c⟩ := hind Finset.univ
  exact ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) (fun huv => c.valid huv)⟩

private lemma k13Free_chromaticNumber_le {V : Type} [Fintype V] (G : SimpleGraph V) (hG : K13Free G) :
    G.chromaticNumber ≤ ((G.cliqueNum * (G.cliqueNum + 1) + 1 : ℕ) : ℕ∞) := by
  have hdeg : ∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card ≤
      G.cliqueNum * (G.cliqueNum + 1) := by
    intro v
    apply ramsey_three_bound G G.cliqueNum (Finset.univ.filter (fun u => G.Adj v u))
    · intro x hx y hy z hz hxy hxz hyz
      have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
      have hvy : G.Adj v y := (Finset.mem_filter.mp hy).2
      have hvz : G.Adj v z := (Finset.mem_filter.mp hz).2
      by_contra hnone
      push Not at hnone
      exact hG v x y z ⟨hvx.ne, hvy.ne, hvz.ne, hxy, hxz, hyz,
        hvx, hvy, hvz, hnone.1, hnone.2.1, hnone.2.2⟩
    · intro C _ hCcl
      exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hCcl)
  exact (greedy_colorable G _ hdeg).chromaticNumber_le

end OMA_ChiBounded_Tree4

theorem OMA.solution : OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1.H1 := by
  intro W _ T hT hcard
  obtain ⟨a, b, c, d, huniv, hpat⟩ := OMA_ChiBounded_Tree4.classify_tree4 T hT hcard
  refine ⟨fun w => w * (w + 1) + 1, fun V _ G hfree => ?_⟩
  rcases hpat with hp4 | hk13
  · have hP4 : OMA_ChiBounded_Tree4.P4Free G := by
      intro u v x y hG4
      apply hfree
      exact OMA_ChiBounded_Tree4.indContained_of_four T G huniv
        ⟨hp4.1, hp4.2.1, hp4.2.2.1, hp4.2.2.2.1, hp4.2.2.2.2.1, hp4.2.2.2.2.2.1⟩
        ⟨hG4.1, hG4.2.1, hG4.2.2.1, hG4.2.2.2.1, hG4.2.2.2.2.1, hG4.2.2.2.2.2.1⟩
        (iff_of_true hG4.2.2.2.2.2.2.1 hp4.2.2.2.2.2.2.1)
        (iff_of_false hG4.2.2.2.2.2.2.2.2.2.1 hp4.2.2.2.2.2.2.2.2.2.1)
        (iff_of_false hG4.2.2.2.2.2.2.2.2.2.2.1 hp4.2.2.2.2.2.2.2.2.2.2.1)
        (iff_of_true hG4.2.2.2.2.2.2.2.1 hp4.2.2.2.2.2.2.2.1)
        (iff_of_false hG4.2.2.2.2.2.2.2.2.2.2.2 hp4.2.2.2.2.2.2.2.2.2.2.2)
        (iff_of_true hG4.2.2.2.2.2.2.2.2.1 hp4.2.2.2.2.2.2.2.2.1)
    have hle := OMA_ChiBounded_Tree4.p4Free_chromaticNumber_le G hP4
    have hnat : G.cliqueNum ≤ G.cliqueNum * (G.cliqueNum + 1) + 1 := by nlinarith
    exact le_trans hle (Nat.cast_le.mpr hnat)
  · have hK13 : OMA_ChiBounded_Tree4.K13Free G := by
      intro u v x y hGk
      apply hfree
      exact OMA_ChiBounded_Tree4.indContained_of_four T G huniv
        ⟨hk13.1, hk13.2.1, hk13.2.2.1, hk13.2.2.2.1, hk13.2.2.2.2.1, hk13.2.2.2.2.2.1⟩
        ⟨hGk.1, hGk.2.1, hGk.2.2.1, hGk.2.2.2.1, hGk.2.2.2.2.1, hGk.2.2.2.2.2.1⟩
        (iff_of_true hGk.2.2.2.2.2.2.1 hk13.2.2.2.2.2.2.1)
        (iff_of_true hGk.2.2.2.2.2.2.2.1 hk13.2.2.2.2.2.2.2.1)
        (iff_of_true hGk.2.2.2.2.2.2.2.2.1 hk13.2.2.2.2.2.2.2.2.1)
        (iff_of_false hGk.2.2.2.2.2.2.2.2.2.1 hk13.2.2.2.2.2.2.2.2.2.1)
        (iff_of_false hGk.2.2.2.2.2.2.2.2.2.2.1 hk13.2.2.2.2.2.2.2.2.2.2.1)
        (iff_of_false hGk.2.2.2.2.2.2.2.2.2.2.2 hk13.2.2.2.2.2.2.2.2.2.2.2)
    exact OMA_ChiBounded_Tree4.k13Free_chromaticNumber_le G hK13
