import OMAReductions.R_arxiv_2603_05100_R1

/-!
# Step `arxiv-2603.05100.R1.H2`: clique orderings of noncomplete chordal graphs

Every finite chordal graph has an ordering of its maximal cliques with the running
intersection property (Dirac 1961, Blair and Peyton 1993).

Outline of the proof.

* `no_path`: a vertex `v` with two nonadjacent neighbours `x`, `y` that are joined by a walk
  whose inner vertices avoid the closed neighbourhood of `v` gives an induced cycle of
  length at least four (take a shortest such walk and add `v`).
* `dirac`: on every vertex set `S`, the induced graph is complete or has two nonadjacent
  simplicial vertices. Induction on the size of `S`, through a component of the vertices
  that are far from a chosen vertex.
* `clique_in_bag`: with the running intersection property, every nonempty clique whose
  vertices and edges are covered lies in one bag.
* `bags_exist`: remove a simplicial vertex, order the cliques of the rest, then enlarge one
  bag or append one bag.
-/

namespace OMA.Aux_2603_05100

/-- Subtraction in `Fin N` equals one exactly for cyclic successors. -/
theorem fin_sub_val_eq_one {N : ℕ} (hN : 2 ≤ N) (u v : Fin N) :
    (u - v).val = 1 ↔ (u.val = v.val + 1 ∨ u.val + N = v.val + 1) := by
  have hu := u.isLt
  have hv := v.isLt
  rw [Fin.val_sub]
  rcases Nat.lt_or_ge u.val v.val with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have e : N - v.val + u.val = (u.val - v.val) + N := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A walk of `n` steps from `x` to `y` whose inner vertices are neither `v` nor
neighbours of `v`. -/
abbrev PathData {V : Type*} (G : SimpleGraph V) (v x y : V) (n : ℕ) : Prop :=
  ∃ p : ℕ → V, p 0 = x ∧ p n = y ∧
    (∀ i, i < n → G.Adj (p i) (p (i + 1))) ∧
    (∀ i, 0 < i → i < n → p i ≠ v ∧ ¬ G.Adj v (p i))

/-- Cut `d` consecutive vertices out of a walk, when the two ends of the gap fit. -/
theorem splice {V : Type*} (G : SimpleGraph V) (v x y : V) (p : ℕ → V) (n c d : ℕ)
    (h0 : p 0 = x) (hn : p n = y)
    (hstep : ∀ i, i < n → G.Adj (p i) (p (i + 1)))
    (hint : ∀ i, 0 < i → i < n → p i ≠ v ∧ ¬ G.Adj v (p i))
    (hcd : c + d ≤ n)
    (hj0 : c = 0 → p d = x)
    (hj1 : 0 < c → G.Adj (p (c - 1)) (p (c + d))) :
    PathData G v x y (n - d) := by
  refine ⟨fun k => if k < c then p k else p (k + d), ?_, ?_, ?_, ?_⟩
  · show (if 0 < c then p 0 else p (0 + d)) = x
    by_cases h : 0 < c
    · rw [if_pos h]
      exact h0
    · rw [if_neg h, Nat.zero_add]
      exact hj0 (by omega)
  · show (if n - d < c then p (n - d) else p (n - d + d)) = y
    rw [if_neg (by omega), Nat.sub_add_cancel (by omega)]
    exact hn
  · intro i hi
    show G.Adj (if i < c then p i else p (i + d))
      (if i + 1 < c then p (i + 1) else p (i + 1 + d))
    by_cases h1 : i + 1 < c
    · rw [if_pos (by omega), if_pos h1]
      exact hstep i (by omega)
    · by_cases h2 : i < c
      · rw [if_pos h2, if_neg h1]
        have key := hj1 (by omega)
        have e1 : c - 1 = i := by omega
        have e2 : c + d = i + 1 + d := by omega
        rw [e1, e2] at key
        exact key
      · rw [if_neg h2, if_neg h1]
        have e : i + 1 + d = i + d + 1 := by omega
        rw [e]
        exact hstep (i + d) (by omega)
  · intro i hi0 hi
    show (if i < c then p i else p (i + d)) ≠ v ∧
      ¬ G.Adj v (if i < c then p i else p (i + d))
    by_cases h : i < c
    · rw [if_pos h]
      exact hint i hi0 (by omega)
    · rw [if_neg h]
      exact hint (i + d) (by omega) (by omega)

/-- In a chordal graph, two nonadjacent neighbours of `v` are not joined by a walk whose
inner vertices avoid the closed neighbourhood of `v`. -/
theorem no_path {V : Type*} (G : SimpleGraph V)
    (hch : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    (v x y : V) (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    ∀ n, ¬ PathData G v x y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro ⟨p, h0, hn, hstep, hint⟩
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hcase : n = 0 ∨ n = 1 := by omega
      rcases hcase with h | h
      · rw [h] at hn
        exact hxy (h0.symm.trans hn)
      · rw [h] at hn
        have hs := hstep 0 (by omega)
        rw [Nat.zero_add, h0, hn] at hs
        exact hnadj hs
    have hchord : ∀ i j, i + 1 < j → j ≤ n → ¬ G.Adj (p i) (p j) := by
      intro i j hij hj hadj
      refine ih (n - (j - i - 1)) (by omega) ?_
      refine splice G v x y p n (i + 1) (j - i - 1) h0 hn hstep hint (by omega)
        (fun h => absurd h (Nat.succ_ne_zero i)) ?_
      intro _
      have e1 : i + 1 - 1 = i := by omega
      have e2 : i + 1 + (j - i - 1) = j := by omega
      rw [e1, e2]
      exact hadj
    have hinj : ∀ i j, i < j → j ≤ n → p i ≠ p j := by
      intro i j hij hj heq
      refine ih (n - (j - i)) (by omega) ?_
      refine splice G v x y p n i (j - i) h0 hn hstep hint (by omega) ?_ ?_
      · intro hi
        rw [hi] at heq
        rw [hi, Nat.sub_zero, ← heq]
        exact h0
      · intro hi
        have e2 : i + (j - i) = j := by omega
        rw [e2, ← heq]
        have hs := hstep (i - 1) (by omega)
        have e1 : i - 1 + 1 = i := by omega
        rw [e1] at hs
        exact hs
    have hpv : ∀ i, i ≤ n → p i ≠ v := by
      intro i hi
      by_cases hi0 : i = 0
      · rw [hi0, h0]
        exact (G.ne_of_adj hvx).symm
      · by_cases hin : i = n
        · rw [hin, hn]
          exact (G.ne_of_adj hvy).symm
        · exact (hint i (by omega) (by omega)).1
    have hadjv : ∀ i, i ≤ n → (G.Adj v (p i) ↔ (i = 0 ∨ i = n)) := by
      intro i hi
      constructor
      · intro h
        by_contra hcon
        exact (hint i (by omega) (by omega)).2 h
      · rintro (h | h)
        · rw [h, h0]
          exact hvx
        · rw [h, hn]
          exact hvy
    have hadjp : ∀ i j, i ≤ n → j ≤ n →
        (G.Adj (p i) (p j) ↔ (i + 1 = j ∨ j + 1 = i)) := by
      intro i j hi hj
      constructor
      · intro h
        by_contra hcon
        rcases Nat.lt_trichotomy i j with h1 | h1 | h1
        · exact hchord i j (by omega) hj h
        · rw [h1] at h
          exact G.irrefl h
        · exact hchord j i (by omega) hi h.symm
      · rintro (h | h)
        · rw [← h]
          exact hstep i (by omega)
        · rw [← h]
          exact (hstep j (by omega)).symm
    have hinjf : Function.Injective
        (fun a : Fin (n + 2) => if a.val ≤ n then p a.val else v) := by
      intro a b hab
      have ha := a.isLt
      have hb := b.isLt
      apply Fin.ext
      change (if a.val ≤ n then p a.val else v) = (if b.val ≤ n then p b.val else v) at hab
      by_cases ha' : a.val ≤ n
      · by_cases hb' : b.val ≤ n
        · rw [if_pos ha', if_pos hb'] at hab
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact hinj _ _ h hb' hab
          · exact hinj _ _ h ha' hab.symm
        · rw [if_pos ha', if_neg hb'] at hab
          exact absurd hab (hpv _ ha')
      · by_cases hb' : b.val ≤ n
        · rw [if_neg ha', if_pos hb'] at hab
          exact absurd hab.symm (hpv _ hb')
        · omega
    have hmap : ∀ a b : Fin (n + 2),
        G.Adj (if a.val ≤ n then p a.val else v) (if b.val ≤ n then p b.val else v) ↔
          (SimpleGraph.cycleGraph (n + 2)).Adj a b := by
      intro a b
      have ha := a.isLt
      have hb := b.isLt
      rw [SimpleGraph.cycleGraph_adj', fin_sub_val_eq_one (by omega),
        fin_sub_val_eq_one (by omega)]
      by_cases ha' : a.val ≤ n
      · by_cases hb' : b.val ≤ n
        · rw [if_pos ha', if_pos hb', hadjp _ _ ha' hb']
          omega
        · rw [if_pos ha', if_neg hb', G.adj_comm (p a.val) v, hadjv _ ha']
          omega
      · by_cases hb' : b.val ≤ n
        · rw [if_neg ha', if_pos hb', hadjv _ hb']
          omega
        · rw [if_neg ha', if_neg hb']
          constructor
          · intro h
            exact absurd h G.irrefl
          · intro h
            omega
    exact (hch (n + 2) (by omega)).false
      ⟨⟨fun a : Fin (n + 2) => if a.val ≤ n then p a.val else v, hinjf⟩, hmap _ _⟩

/-- A chain for a relation gives an indexed sequence. -/
theorem seq_of_rtg {V : Type*} (R : V → V → Prop) (a b : V)
    (h : Relation.ReflTransGen R a b) :
    ∃ (n : ℕ) (p : ℕ → V), p 0 = a ∧ p n = b ∧ ∀ i, i < n → R (p i) (p (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, p, h0, hn, hs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then p i else c, ?_, ?_, ?_⟩
    · show (if 0 ≤ n then p 0 else c) = a
      rw [if_pos (Nat.zero_le n)]
      exact h0
    · show (if n + 1 ≤ n then p (n + 1) else c) = c
      exact if_neg (by omega)
    · intro i hi
      show R (if i ≤ n then p i else c) (if i + 1 ≤ n then p (i + 1) else c)
      by_cases h1 : i + 1 ≤ n
      · rw [if_pos (by omega), if_pos h1]
        exact hs i (by omega)
      · have hin : i = n := by omega
        rw [if_pos (by omega), if_neg h1, hin, hn]
        exact hbc

/-- The reverse of a chain for a symmetric relation. -/
theorem rtg_symm {V : Type*} (R : V → V → Prop) (hR : ∀ a b, R a b → R b a) (a b : V)
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

/-- Chordality in the form used below: two neighbours of `v` that are joined through
vertices far from `v` are adjacent. -/
theorem chordal_rtg {V : Type*} (G : SimpleGraph V)
    (hch : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    (R : V → V → Prop) (v x y c1 c2 : V)
    (hR : ∀ a b, R a b → G.Adj a b ∧ b ≠ v ∧ ¬ G.Adj v b)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y)
    (hx : G.Adj x c1) (hy : G.Adj c2 y) (hc1 : c1 ≠ v ∧ ¬ G.Adj v c1)
    (hc : Relation.ReflTransGen R c1 c2) : G.Adj x y := by
  by_contra hnadj
  obtain ⟨n, p, h0, hn, hs⟩ := seq_of_rtg R c1 c2 hc
  have hall : ∀ i, i ≤ n → p i ≠ v ∧ ¬ G.Adj v (p i) := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0, h0]
      exact hc1
    · have h := (hR _ _ (hs (i - 1) (by omega))).2
      have e : i - 1 + 1 = i := by omega
      rw [e] at h
      exact h
  refine no_path G hch v x y hvx hvy hxy hnadj (n + 2)
    ⟨(fun i => match i with
      | 0 => x
      | k + 1 => if k ≤ n then p k else y), rfl, ?_, ?_, ?_⟩
  · show (if n + 1 ≤ n then p (n + 1) else y) = y
    exact if_neg (by omega)
  · intro i hi
    cases i with
    | zero =>
      show G.Adj x (if 0 ≤ n then p 0 else y)
      rw [if_pos (Nat.zero_le n), h0]
      exact hx
    | succ k =>
      show G.Adj (if k ≤ n then p k else y) (if k + 1 ≤ n then p (k + 1) else y)
      rw [if_pos (by omega)]
      by_cases hk : k + 1 ≤ n
      · rw [if_pos hk]
        exact (hR _ _ (hs k (by omega))).1
      · have hkn : k = n := by omega
        rw [if_neg hk, hkn, hn]
        exact hy
  · intro i hi0 hi
    cases i with
    | zero => exact absurd hi0 (Nat.lt_irrefl 0)
    | succ k =>
      show (if k ≤ n then p k else y) ≠ v ∧ ¬ G.Adj v (if k ≤ n then p k else y)
      rw [if_pos (by omega)]
      exact hall k (by omega)

/-- `s` is simplicial in the graph induced on `S`. -/
abbrev SimplicialIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (s : V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj s x → G.Adj s y → x ≠ y → G.Adj x y

/-- The graph induced on `S` is complete or has two nonadjacent simplicial vertices. -/
abbrev DiracProp {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∨
  ∃ s1 ∈ S, ∃ s2 ∈ S, s1 ≠ s2 ∧ ¬ G.Adj s1 s2 ∧ SimplicialIn G S s1 ∧ SimplicialIn G S s2

/-- Vertices of `S` outside the closed neighbourhood of `v`. -/
abbrev Far {V : Type*} (G : SimpleGraph V) (S : Finset V) (v u : V) : Prop :=
  u ∈ S ∧ u ≠ v ∧ ¬ G.Adj v u

/-- Adjacency between far vertices. -/
abbrev FarAdj {V : Type*} (G : SimpleGraph V) (S : Finset V) (v a b : V) : Prop :=
  G.Adj a b ∧ Far G S v a ∧ Far G S v b

/-- The component of `w0` among the far vertices. -/
abbrev InComp {V : Type*} (G : SimpleGraph V) (S : Finset V) (v w0 u : V) : Prop :=
  Relation.ReflTransGen (FarAdj G S v) w0 u

/-- The vertices of `S` outside the component that have a neighbour in it. -/
abbrev InNbr {V : Type*} (G : SimpleGraph V) (S : Finset V) (v w0 u : V) : Prop :=
  u ∈ S ∧ ¬ InComp G S v w0 u ∧ ∃ c, InComp G S v w0 c ∧ G.Adj c u

/-- A vertex `v` of `S` with a far vertex has a far simplicial vertex. -/
theorem dirac_step {V : Type*} (G : SimpleGraph V)
    (hch : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    (N : ℕ) (ih : ∀ S : Finset V, S.card ≤ N → DiracProp G S)
    (S : Finset V) (hS : S.card ≤ N + 1) (v : V) (hv : v ∈ S)
    (w0 : V) (hw0 : w0 ∈ S) (hw0v : w0 ≠ v) (hw0adj : ¬ G.Adj v w0) :
    ∃ s ∈ S, s ≠ v ∧ ¬ G.Adj v s ∧ SimplicialIn G S s := by
  have hW0 : Far G S v w0 := ⟨hw0, hw0v, hw0adj⟩
  have hCW : ∀ u, InComp G S v w0 u → Far G S v u := by
    intro u hu
    cases hu with
    | refl => exact hW0
    | tail _ h => exact h.2.2
  have hKv : ∀ u, InNbr G S v w0 u → G.Adj v u := by
    rintro u ⟨huS, huC, c, hc, hcu⟩
    by_contra hvu
    by_cases huv : u = v
    · rw [huv] at hcu
      exact (hCW c hc).2.2 hcu.symm
    · exact huC (Relation.ReflTransGen.tail hc ⟨hcu, hCW c hc, huS, huv, hvu⟩)
  have hKK : ∀ a b, InNbr G S v w0 a → InNbr G S v w0 b → a ≠ b → G.Adj a b := by
    intro a b ha hb hab
    have hva := hKv a ha
    have hvb := hKv b hb
    obtain ⟨_, _, c1, hc1, hc1a⟩ := ha
    obtain ⟨_, _, c2, hc2, hc2b⟩ := hb
    exact chordal_rtg G hch (FarAdj G S v) v a b c1 c2
      (fun _ _ h => ⟨h.1, h.2.2.2⟩) hva hvb hab hc1a.symm hc2b (hCW c1 hc1).2
      ((rtg_symm _ (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩) _ _ hc1).trans hc2)
  have hvnot : ¬ (InComp G S v w0 v ∨ InNbr G S v w0 v) := by
    rintro (h | h)
    · exact (hCW v h).2.1 rfl
    · exact G.irrefl (hKv v h)
  obtain ⟨S', hS'⟩ : ∃ S' : Finset V,
      ∀ u, u ∈ S' ↔ (u ∈ S ∧ (InComp G S v w0 u ∨ InNbr G S v w0 u)) := by
    classical
    exact ⟨S.filter (fun u => InComp G S v w0 u ∨ InNbr G S v w0 u),
      fun u => Finset.mem_filter⟩
  have hcard : S'.card < S.card :=
    Finset.card_lt_card
      ⟨fun u hu => ((hS' u).mp hu).1, fun hsub => hvnot ((hS' v).mp (hsub hv)).2⟩
  have hnb : ∀ c, InComp G S v w0 c → ∀ x ∈ S, G.Adj c x → x ∈ S' := by
    intro c hc x hx hcx
    rw [hS']
    refine ⟨hx, ?_⟩
    by_cases hxc : InComp G S v w0 x
    · exact Or.inl hxc
    · exact Or.inr ⟨hx, hxc, c, hc, hcx⟩
  have huse : ∀ s, SimplicialIn G S' s → InComp G S v w0 s →
      ∃ s ∈ S, s ≠ v ∧ ¬ G.Adj v s ∧ SimplicialIn G S s := by
    intro s hsimp hsC
    have hF := hCW s hsC
    refine ⟨s, hF.1, hF.2.1, hF.2.2, ?_⟩
    intro x hx y hy hsx hsy hxy
    exact hsimp x (hnb s hsC x hx hsx) y (hnb s hsC y hy hsy) hsx hsy hxy
  rcases ih S' (by omega) with hcomp | ⟨s1, hs1, s2, hs2, hne, hnadj, hsimp1, hsimp2⟩
  · refine ⟨w0, hw0, hw0v, hw0adj, ?_⟩
    intro x hx y hy hwx hwy hxy
    exact hcomp x (hnb w0 Relation.ReflTransGen.refl x hx hwx)
      y (hnb w0 Relation.ReflTransGen.refl y hy hwy) hxy
  · rcases ((hS' s1).mp hs1).2 with h1 | h1
    · exact huse s1 hsimp1 h1
    · rcases ((hS' s2).mp hs2).2 with h2 | h2
      · exact huse s2 hsimp2 h2
      · exact absurd (hKK s1 s2 h1 h2 hne) hnadj

/-- Dirac: every induced subgraph of a chordal graph is complete or has two nonadjacent
simplicial vertices. -/
theorem dirac {V : Type*} (G : SimpleGraph V)
    (hch : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) :
    ∀ (N : ℕ) (S : Finset V), S.card ≤ N → DiracProp G S := by
  intro N
  induction N with
  | zero =>
    intro S hS
    left
    intro x hx
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    rw [hS0] at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ N ih =>
    intro S hS
    by_cases hcomp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y
    · exact Or.inl hcomp
    · right
      obtain ⟨a, ha, b, hb, hab, hnab⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
        by_contra hcon
        apply hcomp
        intro x hx y hy hxy
        by_contra hadj
        exact hcon ⟨x, hx, y, hy, hxy, hadj⟩
      obtain ⟨s, hs, hsa, hsadj, hsimp⟩ :=
        dirac_step G hch N ih S hS a ha b hb hab.symm hnab
      obtain ⟨s', hs', hs's, hs'adj, hsimp'⟩ :=
        dirac_step G hch N ih S hS s hs a ha hsa.symm (fun h => hsadj h.symm)
      exact ⟨s, hs, s', hs', hs's.symm, hs'adj, hsimp, hsimp'⟩

/-- A nonempty vertex set of a chordal graph has a simplicial vertex. -/
theorem exists_simplicial {V : Type*} (G : SimpleGraph V)
    (hch : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    (S : Finset V) (hS : S.Nonempty) : ∃ s ∈ S, SimplicialIn G S s := by
  rcases dirac G hch S.card S le_rfl with h | ⟨s1, hs1, _, _, _, _, h1, _⟩
  · obtain ⟨s, hs⟩ := hS
    exact ⟨s, hs, fun x hx y hy _ _ hxy => h x hx y hy hxy⟩
  · exact ⟨s1, hs1, h1⟩

/-- With the running intersection property, a nonempty clique whose vertices and edges are
covered by the first `t` bags lies in one of them. -/
theorem clique_in_bag {V : Type*} [DecidableEq V] (bag : ℕ → Finset V) (m : ℕ)
    (hrip : ∀ i, i < m → 0 < i → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j) :
    ∀ t, t ≤ m → ∀ N : Finset V, N.Nonempty →
      (∀ x ∈ N, ∃ k, k < t ∧ x ∈ bag k) →
      (∀ x ∈ N, ∀ y ∈ N, x ≠ y → ∃ k, k < t ∧ x ∈ bag k ∧ y ∈ bag k) →
      ∃ r, r < t ∧ N ⊆ bag r := by
  intro t
  induction t with
  | zero =>
    intro _ N hN hv _
    obtain ⟨x, hx⟩ := hN
    obtain ⟨k, hk, _⟩ := hv x hx
    exact absurd hk (Nat.not_lt_zero k)
  | succ t ih =>
    intro ht N hN hv he
    by_cases hsub : N ⊆ bag t
    · exact ⟨t, Nat.lt_succ_self t, hsub⟩
    · obtain ⟨z, hzN, hzt⟩ := Finset.not_subset.mp hsub
      have hv' : ∀ x ∈ N, ∃ k, k < t ∧ x ∈ bag k := by
        intro x hx
        by_cases hxz : x = z
        · obtain ⟨k, hk, hxk⟩ := hv x hx
          have hkt : k ≠ t := by
            intro hkt
            rw [hkt, hxz] at hxk
            exact hzt hxk
          exact ⟨k, by omega, hxk⟩
        · obtain ⟨k, hk, hxk, hzk⟩ := he x hx z hzN hxz
          have hkt : k ≠ t := by
            intro hkt
            rw [hkt] at hzk
            exact hzt hzk
          exact ⟨k, by omega, hxk⟩
      have he' : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ∃ k, k < t ∧ x ∈ bag k ∧ y ∈ bag k := by
        intro x hx y hy hxy
        obtain ⟨k, hk, hxk, hyk⟩ := he x hx y hy hxy
        by_cases hkt : k = t
        · obtain ⟨kx, hkx, hxkx⟩ := hv' x hx
          obtain ⟨ky, hky, hyky⟩ := hv' y hy
          obtain ⟨j, hj, hjk⟩ := hrip t (by omega) (by omega)
          rw [hkt] at hxk hyk
          exact ⟨j, hj, hjk kx hkx (Finset.mem_inter.mpr ⟨hxk, hxkx⟩),
            hjk ky hky (Finset.mem_inter.mpr ⟨hyk, hyky⟩)⟩
        · exact ⟨k, by omega, hxk, hyk⟩
      obtain ⟨r, hr, hrN⟩ := ih (by omega) N hN hv' he'
      exact ⟨r, by omega, hrN⟩

/-- An ordered family of `m` clique bags on the vertex set `S`: the bags are cliques inside
`S`, they cover the edges and vertices of `S`, none contains another, and each bag after
the first meets the earlier bags inside one earlier bag. -/
abbrev BagProp {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (m : ℕ)
    (bag : ℕ → Finset V) : Prop :=
  (∀ i, i < m → bag i ⊆ S) ∧
  (∀ i, i < m → ∀ x ∈ bag i, ∀ y ∈ bag i, x ≠ y → G.Adj x y) ∧
  (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ i, i < m ∧ x ∈ bag i ∧ y ∈ bag i) ∧
  (∀ x ∈ S, ∃ i, i < m ∧ x ∈ bag i) ∧
  (∀ i, i < m → ∀ j, j < m → i ≠ j → ¬ bag i ⊆ bag j) ∧
  (∀ i, i < m → 0 < i → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j)

theorem bags_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∃ (m : ℕ) (bag : ℕ → Finset V), BagProp G ∅ m bag := by
  refine ⟨0, fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro x hx
    exact absurd hx (Finset.notMem_empty x)
  · intro x hx
    exact absurd hx (Finset.notMem_empty x)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)

/-- Put a simplicial vertex `v` of `S` back into a bag family of `S.erase v`. -/
theorem bags_extend {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V)
    (hvS : v ∈ S) (hsimp : SimplicialIn G S v) (m : ℕ) (bag : ℕ → Finset V)
    (h : BagProp G (S.erase v) m bag) :
    ∃ (m' : ℕ) (bag' : ℕ → Finset V), BagProp G S m' bag' := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h
  obtain ⟨Nv, hNv⟩ : ∃ Nv : Finset V, ∀ u, u ∈ Nv ↔ (u ∈ S ∧ G.Adj v u) := by
    classical
    exact ⟨S.filter (fun u => G.Adj v u), fun u => Finset.mem_filter⟩
  have hNvS : ∀ u ∈ Nv, u ∈ S.erase v := by
    intro u hu
    have h := (hNv u).mp hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj h.2).symm, h.1⟩
  have hNvcl : ∀ x ∈ Nv, ∀ y ∈ Nv, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    exact hsimp x ((hNv x).mp hx).1 y ((hNv y).mp hy).1 ((hNv x).mp hx).2
      ((hNv y).mp hy).2 hxy
  have hvbag : ∀ i, i < m → v ∉ bag i := by
    intro i hi hv
    exact (Finset.mem_erase.mp (ha i hi hv)).1 rfl
  have hInsCl : ∀ x ∈ insert v Nv, ∀ y ∈ insert v Nv, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hx | hx
    · rcases Finset.mem_insert.mp hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · rw [hx]
        exact ((hNv y).mp hy).2
    · rcases Finset.mem_insert.mp hy with hy | hy
      · rw [hy]
        exact ((hNv x).mp hx).2.symm
      · exact hNvcl x hx y hy hxy
  have hInsS : insert v Nv ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      exact hvS
    · exact ((hNv x).mp hx).1
  have hpar : 0 < m → ∃ j, j < m ∧ Nv ⊆ bag j := by
    intro hm
    rcases Nv.eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, hm, ?_⟩
      rw [h0]
      exact Finset.empty_subset _
    · exact clique_in_bag bag m hf m le_rfl Nv hne
        (fun x hx => hd x (hNvS x hx))
        (fun x hx y hy hxy => hc x (hNvS x hx) y (hNvS y hy) (hNvcl x hx y hy hxy))
  by_cases hEq : ∃ r, r < m ∧ bag r = Nv
  · -- the neighbourhood of `v` is a bag: add `v` to that bag
    obtain ⟨r, hr, hrN⟩ := hEq
    obtain ⟨bag', hb'r, hb'o⟩ : ∃ bag' : ℕ → Finset V,
        bag' r = insert v (bag r) ∧ ∀ i, i ≠ r → bag' i = bag i :=
      ⟨fun i => if i = r then insert v (bag r) else bag i, if_pos rfl, fun i hi => if_neg hi⟩
    have h1 : ∀ i x, x ∈ bag i → x ∈ bag' i := by
      intro i x hx
      by_cases hi : i = r
      · rw [hi] at hx
        rw [hi, hb'r]
        exact Finset.mem_insert_of_mem hx
      · rw [hb'o i hi]
        exact hx
    have h2 : ∀ i x, x ∈ bag' i → x = v ∨ x ∈ bag i := by
      intro i x hx
      by_cases hi : i = r
      · rw [hi, hb'r] at hx
        rw [hi]
        exact Finset.mem_insert.mp hx
      · rw [hb'o i hi] at hx
        exact Or.inr hx
    have h3 : ∀ i, v ∈ bag' i → i < m → i = r := by
      intro i hv hi
      by_contra hne
      rw [hb'o i hne] at hv
      exact hvbag i hi hv
    have h4 : v ∈ bag' r := by
      rw [hb'r]
      exact Finset.mem_insert_self v _
    refine ⟨m, bag', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi x hx
      rcases h2 i x hx with h | h
      · rw [h]
        exact hvS
      · exact Finset.mem_of_mem_erase (ha i hi h)
    · intro i hi x hx y hy hxy
      rcases h2 i x hx with hxv | hxb
      · have hir : i = r := h3 i (by rw [← hxv]; exact hx) hi
        rcases h2 i y hy with hyv | hyb
        · exact absurd (hxv.trans hyv.symm) hxy
        · rw [hir, hrN] at hyb
          rw [hxv]
          exact ((hNv y).mp hyb).2
      · rcases h2 i y hy with hyv | hyb
        · have hir : i = r := h3 i (by rw [← hyv]; exact hy) hi
          rw [hir, hrN] at hxb
          rw [hyv]
          exact ((hNv x).mp hxb).2.symm
        · exact hb i hi x hxb y hyb hxy
    · intro x hx y hy hxy
      by_cases hxv : x = v
      · refine ⟨r, hr, ?_, ?_⟩
        · rw [hxv]
          exact h4
        · apply h1
          rw [hrN]
          exact (hNv y).mpr ⟨hy, by rw [← hxv]; exact hxy⟩
      · by_cases hyv : y = v
        · refine ⟨r, hr, ?_, ?_⟩
          · apply h1
            rw [hrN]
            exact (hNv x).mpr ⟨hx, by rw [← hyv]; exact hxy.symm⟩
          · rw [hyv]
            exact h4
        · obtain ⟨i, hi, hxi, hyi⟩ :=
            hc x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
          exact ⟨i, hi, h1 i x hxi, h1 i y hyi⟩
    · intro x hx
      by_cases hxv : x = v
      · exact ⟨r, hr, by rw [hxv]; exact h4⟩
      · obtain ⟨i, hi, hxi⟩ := hd x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        exact ⟨i, hi, h1 i x hxi⟩
    · intro i hi j hj hij hsub
      apply he i hi j hj hij
      intro x hx
      rcases h2 j x (hsub (h1 i x hx)) with h | h
      · rw [h] at hx
        exact absurd hx (hvbag i hi)
      · exact h
    · intro i hi hi0
      obtain ⟨j, hji, hjk⟩ := hf i hi hi0
      refine ⟨j, hji, ?_⟩
      intro k hk x hx
      obtain ⟨hxi, hxk⟩ := Finset.mem_inter.mp hx
      rcases h2 i x hxi with hxv | hxbi
      · exfalso
        rw [hxv] at hxi hxk
        have e1 := h3 i hxi hi
        have e2 := h3 k hxk (by omega)
        omega
      · rcases h2 k x hxk with hxv | hxbk
        · exfalso
          rw [hxv] at hxbi
          exact hvbag i hi hxbi
        · exact h1 j x (hjk k hk (Finset.mem_inter.mpr ⟨hxbi, hxbk⟩))
  · -- otherwise append the closed neighbourhood of `v` as a new last bag
    obtain ⟨bag', hb'm, hb'o⟩ : ∃ bag' : ℕ → Finset V,
        bag' m = insert v Nv ∧ ∀ i, i ≠ m → bag' i = bag i :=
      ⟨fun i => if i = m then insert v Nv else bag i, if_pos rfl, fun i hi => if_neg hi⟩
    have hnsub : ∀ k, k < m → ¬ bag k ⊆ Nv := by
      intro k hk hsub
      obtain ⟨j, hj, hNj⟩ := hpar (by omega)
      by_cases hkj : k = j
      · apply hEq
        refine ⟨k, hk, Finset.Subset.antisymm hsub ?_⟩
        rw [hkj]
        exact hNj
      · exact he k hk j hj hkj (fun x hx => hNj (hsub hx))
    refine ⟨m + 1, bag', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases him : i = m
      · rw [him, hb'm]
        exact hInsS
      · rw [hb'o i him]
        exact fun x hx => Finset.mem_of_mem_erase (ha i (by omega) hx)
    · intro i hi
      by_cases him : i = m
      · rw [him, hb'm]
        exact hInsCl
      · rw [hb'o i him]
        exact hb i (by omega)
    · intro x hx y hy hxy
      by_cases hxv : x = v
      · refine ⟨m, by omega, ?_, ?_⟩
        · rw [hb'm, hxv]
          exact Finset.mem_insert_self v Nv
        · rw [hb'm]
          exact Finset.mem_insert_of_mem ((hNv y).mpr ⟨hy, by rw [← hxv]; exact hxy⟩)
      · by_cases hyv : y = v
        · refine ⟨m, by omega, ?_, ?_⟩
          · rw [hb'm]
            exact Finset.mem_insert_of_mem
              ((hNv x).mpr ⟨hx, by rw [← hyv]; exact hxy.symm⟩)
          · rw [hb'm, hyv]
            exact Finset.mem_insert_self v Nv
        · obtain ⟨i, hi, hxi, hyi⟩ :=
            hc x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
          refine ⟨i, by omega, ?_, ?_⟩
          · rw [hb'o i (by omega)]
            exact hxi
          · rw [hb'o i (by omega)]
            exact hyi
    · intro x hx
      by_cases hxv : x = v
      · exact ⟨m, by omega, by rw [hb'm, hxv]; exact Finset.mem_insert_self v Nv⟩
      · obtain ⟨i, hi, hxi⟩ := hd x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        exact ⟨i, by omega, by rw [hb'o i (by omega)]; exact hxi⟩
    · intro i hi j hj hij hsub
      by_cases him : i = m
      · have hjm : j ≠ m := by omega
        rw [him, hb'm, hb'o j hjm] at hsub
        exact hvbag j (by omega) (hsub (Finset.mem_insert_self v Nv))
      · by_cases hjm : j = m
        · rw [hb'o i him, hjm, hb'm] at hsub
          apply hnsub i (by omega)
          intro x hx
          rcases Finset.mem_insert.mp (hsub hx) with h | h
          · rw [h] at hx
            exact absurd hx (hvbag i (by omega))
          · exact h
        · rw [hb'o i him, hb'o j hjm] at hsub
          exact he i (by omega) j (by omega) hij hsub
    · intro i hi hi0
      by_cases him : i = m
      · obtain ⟨j, hj, hNj⟩ := hpar (by omega)
        refine ⟨j, by omega, ?_⟩
        intro k hk x hx
        rw [him, hb'm, hb'o k (by omega)] at hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        rw [hb'o j (by omega)]
        rcases Finset.mem_insert.mp hx1 with h | h
        · rw [h] at hx2
          exact absurd hx2 (hvbag k (by omega))
        · exact hNj h
      · obtain ⟨j, hji, hjk⟩ := hf i (by omega) hi0
        refine ⟨j, hji, ?_⟩
        intro k hk
        rw [hb'o i him, hb'o k (by omega), hb'o j (by omega)]
        exact hjk k hk

/-- Every vertex set of a chordal graph has an ordered family of clique bags. -/
theorem bags_exist {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hch : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) :
    ∀ (N : ℕ) (S : Finset V), S.card ≤ N →
      ∃ (m : ℕ) (bag : ℕ → Finset V), BagProp G S m bag := by
  intro N
  induction N with
  | zero =>
    intro S hS
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    rw [hS0]
    exact bags_empty G
  | succ N ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · rw [hS0]
      exact bags_empty G
    · obtain ⟨v, hvS, hsimp⟩ := exists_simplicial G hch S hSne
      obtain ⟨m, bag, hbag⟩ := ih (S.erase v) (by
        rw [Finset.card_erase_of_mem hvS]
        omega)
      exact bags_extend G S v hvS hsimp m bag hbag

end OMA.Aux_2603_05100

theorem OMA.solution : OMA.R_arxiv_2603_05100_R1.H2 := by
  intro n G hne hch
  obtain ⟨m, bag, _, hb, hc, hd, he, hf⟩ :=
    OMA.Aux_2603_05100.bags_exist G hch (Finset.univ : Finset (Fin n)).card Finset.univ le_rfl
  have hm : 2 ≤ m := by
    by_contra hlt
    apply hne
    ext x y
    rw [SimpleGraph.top_adj]
    constructor
    · exact G.ne_of_adj
    · intro hxy
      obtain ⟨i, hi, hxi⟩ := hd x (Finset.mem_univ x)
      obtain ⟨j, hj, hyj⟩ := hd y (Finset.mem_univ y)
      have hij : i = j := by omega
      rw [← hij] at hyj
      exact hb i hi x hxi y hyj hxy
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  refine ⟨m', fun i => bag i.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx y hy hxy
    exact hb i.val i.isLt x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  · intro x y hxy
    obtain ⟨i, hi, hxi, hyi⟩ := hc x (Finset.mem_univ x) y (Finset.mem_univ y) hxy
    exact ⟨⟨i, hi⟩, hxi, hyi⟩
  · intro x
    obtain ⟨i, hi, hxi⟩ := hd x (Finset.mem_univ x)
    exact ⟨⟨i, hi⟩, hxi⟩
  · intro i j hij
    exact he i.val i.isLt j.val j.isLt (fun h => hij (Fin.ext h))
  · intro i hi
    obtain ⟨j, hji, hjk⟩ := hf i.val i.isLt hi
    exact ⟨⟨j, Nat.lt_trans hji i.isLt⟩, Fin.lt_def.mpr hji,
      fun k hk => hjk k.val (Fin.lt_def.mp hk)⟩
