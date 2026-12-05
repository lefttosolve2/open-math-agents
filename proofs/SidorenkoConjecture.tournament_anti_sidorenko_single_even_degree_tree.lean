import FormalConjectures.Wikipedia.SidorenkoConjecture

/-!
# Tournament Anti-Sidorenko Property for Trees with One Even-Degree Vertex

We prove that every finite tree `T` having a unique vertex `r` of even degree admits an
orientation `D` such that for every finite nonempty tournament `G`,
`Digraph.homDensity D G ≤ (1 / 2) ^ T.edgeFinset.card`.

By strong induction on `|V|`, we construct an orientation `D` of any rooted tree `(T, r)` whose
root `r` has even degree and whose non-root vertices all have odd degree, satisfying the stronger
pointwise integer bound
`2 ^ (|V| - 1) * |{f : D →g G | f r = x}| ≤ |W| ^ (|V| - 1)`
for every finite tournament `G` on `W` and every `x : W`.
Deleting `r` decomposes `T` into `2k = deg_T(r)` rooted subtrees `(T_c, c)` (`c ∈ N_T(r)`), each
inheriting the exact parity hypothesis. Orienting `k` incident edges outward from `r` and `k` inward
to `r` yields the pointwise bound via AM–GM on the disjoint out- and in-neighborhoods of `x` in
the tournament `G`: `4 * d^+(x) * d^-(x) ≤ (d^+(x) + d^-(x))^2 ≤ |W|^2`.
Summing over `x : W` gives `2 ^ e(T) * homCount D G ≤ |W| ^ |V|`.
-/

-- Problem: TAS Trees Conjecture: Trees with a single even-degree vertex.
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/SidorenkoConjecture.lean:189 (declaration SidorenkoConjecture.tournament_anti_sidorenko_single_even_degree_tree)
-- Credit: @TheWaler (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace TASTreesSingleEvenProof

open SimpleGraph Finset
open scoped Classical

/- ### Section 1: Homomorphism counting helpers -/

private noncomputable def q1 {V W : Type*} [Fintype V] [Fintype W]
    (D : Digraph V) (G : Digraph W) : Finset (V → W) :=
  Finset.univ.filter (fun f : V → W => ∀ u v, D.Adj u v → G.Adj (f u) (f v))

private noncomputable def homsAt {V W : Type*} [Fintype V] [Fintype W]
    (D : Digraph V) (G : Digraph W) (r : V) (x : W) : Finset (V → W) :=
  Finset.univ.filter (fun f : V → W => (∀ u v, D.Adj u v → G.Adj (f u) (f v)) ∧ f r = x)

private noncomputable def q2 {V W : Type*} [Fintype V] [Fintype W]
    (D : Digraph V) (G : Digraph W) (c : V) (x : W) (isOut : Bool) : Finset (V → W) :=
  Finset.univ.filter (fun f : V → W =>
    (∀ a b, D.Adj a b → G.Adj (f a) (f b)) ∧
    (if isOut then G.Adj x (f c) else G.Adj (f c) x))

private lemma q3 {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {G : Digraph W} {f : V → W} :
    f ∈ q1 D G ↔ ∀ u v, D.Adj u v → G.Adj (f u) (f v) := by
  simp [q1]

private lemma q4 {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {G : Digraph W} {r : V} {x : W} {f : V → W} :
    f ∈ homsAt D G r x ↔ (∀ u v, D.Adj u v → G.Adj (f u) (f v)) ∧ f r = x := by
  simp [homsAt]

private lemma q5 {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {G : Digraph W} {c : V} {x : W} {isOut : Bool} {f : V → W} :
    f ∈ q2 D G c x isOut ↔
      (∀ a b, D.Adj a b → G.Adj (f a) (f b)) ∧
      (if isOut then G.Adj x (f c) else G.Adj (f c) x) := by
  simp [q2]

private lemma homCount_eq_card_allHoms {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (D : Digraph V) (G : Digraph W) [DecidableRel D.Adj] [DecidableRel G.Adj] :
    Digraph.homCount D G = (q1 D G).card := by
  unfold Digraph.homCount
  let e : (D →g G) ≃ ↥(q1 D G) :=
    { toFun := fun φ => ⟨φ.toFun, q3.mpr (fun u v z49 => φ.map_adj' z49)⟩
      invFun := fun f => ⟨f.1, fun {u v} z49 => (q3.mp f.2) u v z49⟩
      left_inv := fun φ => by cases φ; rfl
      right_inv := fun f => by cases f; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

private lemma card_allHoms_eq_sum_homsAt {V W : Type*} [Fintype V] [Fintype W]
    (D : Digraph V) (G : Digraph W) (r : V) :
    (q1 D G).card = ∑ x : W, (homsAt D G r x).card := by
  have z16 : q1 D G = Finset.univ.biUnion (fun x : W => homsAt D G r x) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, q3, q4]
    exact ⟨fun hf => ⟨f r, hf, rfl⟩, fun ⟨_, hf, _⟩ => hf⟩
  have z12 : Set.PairwiseDisjoint (Finset.univ : Finset W) (fun x => homsAt D G r x) := by
    intro x _ y _ z66
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f z110 z111
    exact z66 ((q4.mp z110).2.symm.trans (q4.mp z111).2)
  rw [z16, Finset.card_biUnion z12]

private lemma q6 {V W : Type*} [Fintype V] [Fintype W]
    (D : Digraph V) (G : Digraph W) (c : V) (x : W) :
    (q2 D G c x true).card =
      ∑ y ∈ Finset.univ.filter (fun y : W => G.Adj x y), (homsAt D G c y).card := by
  let P : Finset W := Finset.univ.filter (fun y : W => G.Adj x y)
  have z16 : q2 D G c x true = P.biUnion (fun y => homsAt D G c y) := by
    ext f
    simp only [P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      q5, q4, ↓reduceIte]
    exact ⟨fun ⟨h1, h2⟩ => ⟨f c, h2, h1, rfl⟩, fun ⟨_, hy, h1, z28⟩ => ⟨h1, z28 ▸ hy⟩⟩
  have z12 : Set.PairwiseDisjoint (P : Set W) (fun y => homsAt D G c y) := by
    intro y₁ _ y₂ _ z6
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact z6 ((q4.mp h1).2.symm.trans (q4.mp h2).2)
  rw [z16, Finset.card_biUnion z12]

private lemma q7 {V W : Type*} [Fintype V] [Fintype W]
    (D : Digraph V) (G : Digraph W) (c : V) (x : W) :
    (q2 D G c x false).card =
      ∑ y ∈ Finset.univ.filter (fun y : W => G.Adj y x), (homsAt D G c y).card := by
  let M : Finset W := Finset.univ.filter (fun y : W => G.Adj y x)
  have z16 : q2 D G c x false = M.biUnion (fun y => homsAt D G c y) := by
    ext f
    simp only [M, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      q5, q4, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h1, h2⟩ => ⟨f c, h2, h1, rfl⟩, fun ⟨_, hy, h1, z28⟩ => ⟨h1, z28 ▸ hy⟩⟩
  have z12 : Set.PairwiseDisjoint (M : Set W) (fun y => homsAt D G c y) := by
    intro y₁ _ y₂ _ z6
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact z6 ((q4.mp h1).2.symm.trans (q4.mp h2).2)
  rw [z16, Finset.card_biUnion z12]

private lemma q8 {W : Type*} [Fintype W]
    (G : Digraph W) (hG : G.IsTournament) (x : W) :
    4 * ((Finset.univ.filter (fun y : W => G.Adj x y)).card *
      (Finset.univ.filter (fun y : W => G.Adj y x)).card) ≤ (Fintype.card W) ^ 2 := by
  let P : Finset W := Finset.univ.filter (fun y : W => G.Adj x y)
  let M : Finset W := Finset.univ.filter (fun y : W => G.Adj y x)
  have z12 : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro y z84 z96
    simp only [P, M, Finset.mem_filter, Finset.mem_univ, true_and] at z84 z96
    by_cases z66 : x = y
    · subst z66
      exact hG.1 x z84
    · exact ((hG.2 x y z66).mp z84) z96
  have z102 : P.card + M.card ≤ Fintype.card W := by
    rw [← Finset.card_union_of_disjoint z12]
    exact Finset.card_le_univ (P ∪ M)
  have h4 : 4 * (P.card * M.card) ≤ (P.card + M.card) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((P.card : ℤ) - (M.card : ℤ))]
  exact le_trans h4 (Nat.pow_le_pow_left z102 2)

/- ### Section 2: Walk and acyclicity helpers for rooted tree decomposition -/

private lemma q9 {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.head? = some u := by
  cases p <;> rfl

private lemma q10 {V : Type*} {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (h : p.support = q.support) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at h
  | cons z38 p' ih =>
    cases q with
    | nil => simp at h
    | cons z120 q' =>
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at h
      have z63 : _ = _ := congrArg List.head? h.2
      rw [q9, q9, Option.some.injEq] at z63
      subst z63
      congr 1
      exact ih h.2

private lemma q11 {V : Type*} (T : SimpleGraph V) (hA : T.IsAcyclic) (S : Set V) :
    (T.induce S).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_subsingleton_path]
  intro u v
  refine ⟨fun p q => ?_⟩
  let z22 : T.induce S ↪g T := SimpleGraph.Embedding.induce S
  let p' : T.Walk u.1 v.1 := p.1.map z22.toHom
  let q' : T.Walk u.1 v.1 := q.1.map z22.toHom
  have z29 : p'.support = p.1.support.map Subtype.val :=
    SimpleGraph.Walk.support_map z22.toHom p.1
  have z31 : q'.support = q.1.support.map Subtype.val :=
    SimpleGraph.Walk.support_map z22.toHom q.1
  have z112 : p'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, z29]
    exact p.2.support_nodup.map Subtype.val_injective
  have hq' : q'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, z31]
    exact q.2.support_nodup.map Subtype.val_injective
  have z28 : (⟨p', z112⟩ : T.Path u.1 v.1) = ⟨q', hq'⟩ :=
    (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hA u.1 v.1).elim _ _
  have z64 : p'.support = q'.support := congrArg (fun x => x.1.support) z28
  rw [z29, z31] at z64
  have z83 : p.1.support = q.1.support :=
    (List.map_injective_iff.mpr Subtype.val_injective) z64
  exact Subtype.ext (q10 z83)

private lemma q12 {V : Type*} (T : SimpleGraph V) (S : Set V) :
    ∀ {a b : V} (w : T.Walk a b), (∀ z ∈ w.support, z ∈ S) →
      ∃ (ha : a ∈ S) (hb : b ∈ S), (T.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro a b w
  induction w with
  | @nil u =>
    intro hS
    have hu : u ∈ S := hS u (by simp)
    exact ⟨hu, hu, SimpleGraph.Reachable.refl _⟩
  | @cons u v z z49 w' ih =>
    intro hS
    have hu : u ∈ S := hS u (by simp)
    have z105 : ∀ t ∈ w'.support, t ∈ S := fun t ht => hS t (by simp [ht])
    obtain ⟨hv, hz, hreach⟩ := ih z105
    have z38 : (T.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := z49
    exact ⟨hu, hz, z38.reachable.trans hreach⟩

/- ### Section 3: Gluing subtree orientations around the root -/

private lemma glue_orientations.{u, v} {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (r : V) (N_r : Finset V) (z0 : V → Finset V)
    (z3 : ∀ b : V, b ∈ N_r ↔ T.Adj r b)
    (hc_mem : ∀ c ∈ N_r, c ∈ z0 c)
    (z1 : ∀ c : V, r ∉ z0 c)
    (z5 : ∀ w : V, w ≠ r → ∃ c ∈ N_r, w ∈ z0 c)
    (z2 : ∀ c₁ ∈ N_r, ∀ c₂ ∈ N_r, c₁ ≠ c₂ → Disjoint (z0 c₁) (z0 c₂))
    (z15 : ∀ c₁ ∈ N_r, ∀ c₂ ∈ N_r, ∀ a ∈ z0 c₁, ∀ b ∈ z0 c₂, T.Adj a b → c₁ = c₂)
    (Out : Finset V) (hOut_sub : Out ⊆ N_r) (k : ℕ)
    (z23 : N_r.card = 2 * k) (hOut_card : Out.card = k)
    (Dc : ∀ c : ↥N_r, Digraph ↥(z0 c.1 : Set V))
    (hDc_ori : ∀ c : ↥N_r, (Dc c).IsOrientation (T.induce (z0 c.1 : Set V)))
    (hDc_bd : ∀ (c : ↥N_r) {W : Type v} [Fintype W] (G : Digraph W),
      G.IsTournament → ∀ y : W,
        2 ^ ((z0 c.1).card - 1) * (homsAt (Dc c) G ⟨c.1, hc_mem c.1 c.2⟩ y).card ≤
          (Fintype.card W) ^ ((z0 c.1).card - 1)) :
    ∃ (D : Digraph V),
      D.IsOrientation T ∧
      ∀ {W : Type v} [Fintype W] (G : Digraph W),
        G.IsTournament →
        ∀ x : W,
          2 ^ (Fintype.card V - 1) * (homsAt D G r x).card ≤
            (Fintype.card W) ^ (Fintype.card V - 1) := by
  have z9 : ∀ c : V, ∀ w ∈ z0 c, w ≠ r := fun c w hw h => z1 c (h ▸ hw)
  have z50 : (N_r \ Out).card = k := by
    have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff : Disjoint Out (N_r \ Out))
    rw [Finset.union_sdiff_of_subset hOut_sub] at h
    omega
  let D : Digraph V :=
    { Adj := fun a b =>
        (a = r ∧ b ∈ Out) ∨
        (b = r ∧ a ∈ N_r \ Out) ∨
        (∃ (c : ↥N_r) (ha : a ∈ z0 c.1) (hb : b ∈ z0 c.1),
          (Dc c).Adj ⟨a, ha⟩ ⟨b, hb⟩) }
  have z74 : D.IsOrientation T := by
    constructor
    · intro a b z8
      rcases z8 with ⟨z18, hb⟩ | ⟨z10, ha⟩ | ⟨c, ha, hb, h⟩
      · rw [z18]; exact (z3 b).mp (hOut_sub hb)
      · rw [z10]; exact ((z3 a).mp (Finset.mem_sdiff.mp ha).1).symm
      · exact (hDc_ori c).1 ⟨a, ha⟩ ⟨b, hb⟩ h
    · intro a b z8
      by_cases z18 : a = r
      · rw [z18] at z8 ⊢
        have z39 : b ≠ r := (T.ne_of_adj z8).symm
        have z25 : b ∈ N_r := (z3 b).mpr z8
        have h1 : D.Adj r b ↔ b ∈ Out := by
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨c, hr, _⟩)
            · exact h
            · exact absurd h z39
            · exact absurd hr (z1 c.1)
          · exact fun h => Or.inl ⟨rfl, h⟩
        have h2 : D.Adj b r ↔ b ∈ N_r \ Out := by
          constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨c, _, hr, _⟩)
            · exact absurd h z39
            · exact h
            · exact absurd hr (z1 c.1)
          · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
        rw [h1, h2]
        simp [z25]
      · by_cases z10 : b = r
        · rw [z10] at z8 ⊢
          have z14 : a ∈ N_r := (z3 a).mpr z8.symm
          have h1 : D.Adj a r ↔ a ∈ N_r \ Out := by
            constructor
            · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨c, _, hr, _⟩)
              · exact absurd h z18
              · exact h
              · exact absurd hr (z1 c.1)
            · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
          have h2 : D.Adj r a ↔ a ∈ Out := by
            constructor
            · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨c, hr, _⟩)
              · exact h
              · exact absurd h z18
              · exact absurd hr (z1 c.1)
            · exact fun h => Or.inl ⟨rfl, h⟩
          rw [h1, h2]
          simp [z14]
        · obtain ⟨c₁, hc₁, ha₁⟩ := z5 a z18
          obtain ⟨c₂, hc₂, hb₂⟩ := z5 b z10
          have z55 : c₁ = c₂ := z15 c₁ hc₁ c₂ hc₂ a ha₁ b hb₂ z8
          subst z55
          let c : ↥N_r := ⟨c₁, hc₁⟩
          have h1 : D.Adj a b ↔ (Dc c).Adj ⟨a, ha₁⟩ ⟨b, hb₂⟩ := by
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨c', z42, z43, h⟩)
              · exact absurd h z18
              · exact absurd h z10
              · have z78 : c' = c := by
                  apply Subtype.ext
                  by_contra z6
                  exact Finset.disjoint_left.mp (z2 c'.1 c'.2 c.1 c.2 z6) z42 ha₁
                subst z78
                exact h
            · exact fun h => Or.inr (Or.inr ⟨c, ha₁, hb₂, h⟩)
          have h2 : D.Adj b a ↔ (Dc c).Adj ⟨b, hb₂⟩ ⟨a, ha₁⟩ := by
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨c', z43, z42, h⟩)
              · exact absurd h z10
              · exact absurd h z18
              · have z78 : c' = c := by
                  apply Subtype.ext
                  by_contra z6
                  exact Finset.disjoint_left.mp (z2 c'.1 c'.2 c.1 c.2 z6) z43 hb₂
                subst z78
                exact h
            · exact fun h => Or.inr (Or.inr ⟨c, hb₂, ha₁, h⟩)
          rw [h1, h2]
          exact (hDc_ori c).2 ⟨a, ha₁⟩ ⟨b, hb₂⟩ z8
  refine ⟨D, z74, fun {W} _ G hG x => ?_⟩
  let P : Finset W := Finset.univ.filter (fun y : W => G.Adj x y)
  let M : Finset W := Finset.univ.filter (fun y : W => G.Adj y x)
  let L : ∀ c : ↥N_r, Finset (↥(z0 c.1 : Set V) → W) :=
    fun c => q2 (Dc c) G ⟨c.1, hc_mem c.1 c.2⟩ x (decide (c.1 ∈ Out))
  -- Bijection between homsAt D G r x and ∏ c : N_r, L c
  have z40 : (homsAt D G r x).card = ∏ c : ↥N_r, (L c).card := by
    let z97 : ↥(homsAt D G r x) → ∀ c : ↥N_r, ↥(L c) := fun f c =>
      ⟨fun a => f.1 a.1, by
        have hf := q4.mp f.2
        rw [q5]
        refine ⟨fun a b z8 => hf.1 a.1 b.1 (Or.inr (Or.inr ⟨c, a.2, b.2, z8⟩)), ?_⟩
        by_cases hOut : c.1 ∈ Out
        · simp only [hOut, decide_true, ↓reduceIte]
          have h1 := hf.1 r c.1 (Or.inl ⟨rfl, hOut⟩)
          rwa [hf.2] at h1
        · simp only [hOut, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h1 := hf.1 c.1 r (Or.inr (Or.inl ⟨rfl, Finset.mem_sdiff.mpr ⟨c.2, hOut⟩⟩))
          rwa [hf.2] at h1⟩
    let z7 : (∀ c : ↥N_r, ↥(L c)) → (V → W) := fun g w =>
      if hw : w = r then x
      else
        let c0 := Classical.choose (z5 w hw)
        let z26 := Classical.choose_spec (z5 w hw)
        (g ⟨c0, z26.1⟩).1 ⟨w, z26.2⟩
    have z4 : ∀ (g : ∀ c : ↥N_r, ↥(L c)) (c : ↥N_r) (a : ↥(z0 c.1 : Set V)),
        z7 g a.1 = (g c).1 a := by
      intro g c a
      have z6 : a.1 ≠ r := z9 c.1 a.1 a.2
      simp only [z7, dif_neg z6]
      have z26 := Classical.choose_spec (z5 a.1 z6)
      have z55 : (⟨Classical.choose (z5 a.1 z6), z26.1⟩ : ↥N_r) = c := by
        apply Subtype.ext
        by_contra hdiff
        exact Finset.disjoint_left.mp
          (z2 (Classical.choose (z5 a.1 z6)) z26.1 c.1 c.2 hdiff) z26.2 a.2
      have z103 : ∀ (c₁ c₂ : ↥N_r) (w : V) (h₁ : w ∈ z0 c₁.1) (h₂ : w ∈ z0 c₂.1),
          c₁ = c₂ → (g c₁).1 ⟨w, h₁⟩ = (g c₂).1 ⟨w, h₂⟩ := by
        rintro c₁ c₂ w h₁ h₂ rfl; rfl
      exact z103 _ c a.1 z26.2 a.2 z55
    let z85 : (∀ c : ↥N_r, ↥(L c)) → ↥(homsAt D G r x) := fun g =>
      ⟨z7 g, by
        rw [q4]
        refine ⟨fun a b z8 => ?_, by simp [z7]⟩
        rcases z8 with ⟨z18, z62⟩ | ⟨z10, z76⟩ | ⟨c, ha, hb, h⟩
        · rw [z18]
          have z25 : b ∈ N_r := hOut_sub z62
          let cb : ↥N_r := ⟨b, z25⟩
          have z109 : z7 g b = (g cb).1 ⟨b, hc_mem b z25⟩ :=
            z4 g cb ⟨b, hc_mem b z25⟩
          have z79 : z7 g r = x := by simp [z7]
          rw [z79, z109]
          have hg := (q5.mp (g cb).2).2
          simpa [cb, z62] using hg
        · rw [z10]
          have z14 : a ∈ N_r := (Finset.mem_sdiff.mp z76).1
          have z53 : a ∉ Out := (Finset.mem_sdiff.mp z76).2
          let ca : ↥N_r := ⟨a, z14⟩
          have z108 : z7 g a = (g ca).1 ⟨a, hc_mem a z14⟩ :=
            z4 g ca ⟨a, hc_mem a z14⟩
          have z79 : z7 g r = x := by simp [z7]
          rw [z79, z108]
          have hg := (q5.mp (g ca).2).2
          simpa [ca, z53] using hg
        · rw [z4 g c ⟨a, ha⟩, z4 g c ⟨b, hb⟩]
          exact (q5.mp (g c).2).1 ⟨a, ha⟩ ⟨b, hb⟩ h⟩
    let e : ↥(homsAt D G r x) ≃ ∀ c : ↥N_r, ↥(L c) :=
      { toFun := z97
        invFun := z85
        left_inv := fun f => by
          apply Subtype.ext
          ext w
          by_cases hw : w = r
          · rw [hw]
            simpa [z85, z7] using (q4.mp f.2).2.symm
          · obtain ⟨c, hc, hwc⟩ := z5 w hw
            exact z4 (z97 f) ⟨c, hc⟩ ⟨w, hwc⟩
        right_inv := fun g => by
          ext c a
          exact z4 g c a }
    rw [← Fintype.card_coe (homsAt D G r x), Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun c _ => Fintype.card_coe (L c)
  -- Bound each factor 2 ^ (|comp c| - 1) * |L c|
  have z70 : ∀ c : ↥N_r,
      2 ^ ((z0 c.1).card - 1) * (L c).card ≤
        (if c.1 ∈ Out then P.card else M.card) * (Fintype.card W) ^ ((z0 c.1).card - 1) := by
    intro c
    by_cases hOut : c.1 ∈ Out
    · simp only [L, hOut, decide_true, ↓reduceIte]
      rw [q6, Finset.mul_sum]
      calc ∑ y ∈ P, 2 ^ ((z0 c.1).card - 1) *
              (homsAt (Dc c) G ⟨c.1, hc_mem c.1 c.2⟩ y).card
          ≤ ∑ _y ∈ P, (Fintype.card W) ^ ((z0 c.1).card - 1) :=
            Finset.sum_le_sum fun y _ => hDc_bd c G hG y
        _ = P.card * (Fintype.card W) ^ ((z0 c.1).card - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
    · simp only [L, hOut, decide_false, ↓reduceIte]
      rw [q7, Finset.mul_sum]
      calc ∑ y ∈ M, 2 ^ ((z0 c.1).card - 1) *
              (homsAt (Dc c) G ⟨c.1, hc_mem c.1 c.2⟩ y).card
          ≤ ∑ _y ∈ M, (Fintype.card W) ^ ((z0 c.1).card - 1) :=
            Finset.sum_le_sum fun y _ => hDc_bd c G hG y
        _ = M.card * (Fintype.card W) ^ ((z0 c.1).card - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
  -- Sum of component sizes: |V| - 1 = 2 * k + ∑ c : N_r, (|comp c| - 1)
  let S_rem : ℕ := ∑ c : ↥N_r, ((z0 c.1).card - 1)
  have z75 : Fintype.card V - 1 = 2 * k + S_rem := by
    have z90 : (Finset.univ : Finset V) = insert r (N_r.biUnion z0) := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, true_iff]
      by_cases hw : w = r
      · exact Or.inl hw
      · exact Or.inr (z5 w hw)
    have z48 : r ∉ N_r.biUnion z0 := by
      simp only [Finset.mem_biUnion]
      rintro ⟨c, _, z81⟩
      exact z1 c z81
    have z115 : Set.PairwiseDisjoint (N_r : Set V) z0 :=
      fun c₁ hc₁ c₂ hc₂ z6 => z2 c₁ hc₁ c₂ hc₂ z6
    have z104 : Fintype.card V = 1 + ∑ c ∈ N_r, (z0 c).card := by
      rw [← Finset.card_univ, z90, Finset.card_insert_of_notMem z48,
        Finset.card_biUnion z115, add_comm]
    have z88 : ∑ c ∈ N_r, (z0 c).card =
        N_r.card + ∑ c : ↥N_r, ((z0 c.1).card - 1) := by
      rw [← Finset.sum_coe_sort N_r (fun c => (z0 c).card)]
      have z89 : ∀ c : ↥N_r, (z0 c.1).card = 1 + ((z0 c.1).card - 1) := by
        intro c
        have z122 : 1 ≤ (z0 c.1).card := Finset.card_pos.mpr ⟨c.1, hc_mem c.1 c.2⟩
        omega
      rw [Finset.sum_congr rfl fun c _ => z89 c, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
    omega
  -- Multiply all factors together and apply AM-GM (4 * P.card * M.card ≤ |W|^2)
  have z30 :
      (∏ c : ↥N_r, 2 ^ ((z0 c.1).card - 1)) * (homsAt D G r x).card ≤
        (∏ c : ↥N_r, if c.1 ∈ Out then P.card else M.card) *
          (∏ c : ↥N_r, (Fintype.card W) ^ ((z0 c.1).card - 1)) := by
    rw [z40, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun c _ => z70 c
  have z56 : (∏ c : ↥N_r, if c.1 ∈ Out then P.card else M.card) =
      P.card ^ k * M.card ^ k := by
    rw [Finset.prod_coe_sort N_r (fun c => if c ∈ Out then P.card else M.card)]
    rw [← Finset.union_sdiff_of_subset hOut_sub,
      Finset.prod_union (Finset.disjoint_sdiff : Disjoint Out (N_r \ Out))]
    have hP : ∏ c ∈ Out, (if c ∈ Out then P.card else M.card) = P.card ^ k := by
      rw [Finset.prod_congr rfl fun c hc => if_pos hc, Finset.prod_const, hOut_card]
    have hM : ∏ c ∈ N_r \ Out, (if c ∈ Out then P.card else M.card) = M.card ^ k := by
      rw [Finset.prod_congr rfl fun c hc => if_neg (Finset.mem_sdiff.mp hc).2,
        Finset.prod_const, z50]
    rw [hP, hM]
  have z71 : (∏ c : ↥N_r, 2 ^ ((z0 c.1).card - 1)) = 2 ^ S_rem := by
    rw [Finset.prod_pow_eq_pow_sum]
  have z72 : (∏ c : ↥N_r, (Fintype.card W) ^ ((z0 c.1).card - 1)) =
      (Fintype.card W) ^ S_rem := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [z71, z56, z72] at z30
  have z86 : 4 * (P.card * M.card) ≤ (Fintype.card W) ^ 2 :=
    q8 G hG x
  have z47 : 2 ^ (2 * k) * (P.card ^ k * M.card ^ k) ≤ (Fintype.card W) ^ (2 * k) := by
    calc 2 ^ (2 * k) * (P.card ^ k * M.card ^ k)
        = (2 ^ 2) ^ k * (P.card * M.card) ^ k := by rw [pow_mul, mul_pow]
      _ = (4 * (P.card * M.card)) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ ((Fintype.card W) ^ 2) ^ k := Nat.pow_le_pow_left z86 k
      _ = (Fintype.card W) ^ (2 * k) := by rw [← pow_mul]
  rw [z75, pow_add, pow_add, mul_assoc]
  calc 2 ^ (2 * k) * (2 ^ S_rem * (homsAt D G r x).card)
      ≤ 2 ^ (2 * k) * (P.card ^ k * M.card ^ k * (Fintype.card W) ^ S_rem) :=
        Nat.mul_le_mul_left _ z30
    _ = (2 ^ (2 * k) * (P.card ^ k * M.card ^ k)) * (Fintype.card W) ^ S_rem := by ring
    _ ≤ (Fintype.card W) ^ (2 * k) * (Fintype.card W) ^ S_rem :=
        Nat.mul_le_mul_right _ z47

/- ### Section 4: Main strong induction on tree size -/

private lemma exists_good_orientation.{u, v} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj],
      T.IsTree →
      ∀ (r : V), Even (T.degree r) → (∀ x, x ≠ r → Odd (T.degree x)) →
      Fintype.card V = n →
      ∃ (D : Digraph V),
        D.IsOrientation T ∧
        ∀ {W : Type v} [Fintype W] (G : Digraph W),
          G.IsTournament →
          ∀ x : W,
            2 ^ (Fintype.card V - 1) * (homsAt D G r x).card ≤
              (Fintype.card W) ^ (Fintype.card V - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ T _ z37 r z73 z61 z87
    let N_r : Finset V := T.neighborFinset r
    let S_del : Set V := { w : V | w ≠ r }
    let T_del : SimpleGraph ↥S_del := T.induce S_del
    let z0 : V → Finset V := fun c =>
      Finset.univ.filter (fun w => ∃ (hw : w ≠ r) (hc : c ≠ r), T_del.Reachable ⟨c, hc⟩ ⟨w, hw⟩)
    have z3 : ∀ b : V, b ∈ N_r ↔ T.Adj r b := fun b => mem_neighborFinset T r b
    have z24 : ∀ c ∈ N_r, c ≠ r := fun c hc => (T.ne_of_adj ((z3 c).mp hc)).symm
    have hc_mem : ∀ c ∈ N_r, c ∈ z0 c := by
      intro c hc
      simp only [z0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨z24 c hc, z24 c hc, SimpleGraph.Reachable.refl _⟩
    have z1 : ∀ c : V, r ∉ z0 c := by
      intro c h
      simp only [z0, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨z99, _⟩ := h
      exact z99 rfl
    have z9 : ∀ c : V, ∀ w ∈ z0 c, w ≠ r := fun c w hw h => z1 c (h ▸ hw)
    have z5 : ∀ w : V, w ≠ r → ∃ c ∈ N_r, w ∈ z0 c := by
      intro w hw
      obtain ⟨p, hp, _⟩ := z37.existsUnique_path r w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ c _ z81 p' =>
        have z98 : c ∈ N_r := (z3 c).mpr z81
        have z33 : r ∉ p'.support := by
          have z45 := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at z45
          exact z45.1
        have z67 : ∀ z ∈ p'.support, z ∈ S_del := fun z hz z119 =>
          z33 (z119 ▸ hz)
        obtain ⟨z107, hw', hreach⟩ := q12 T S_del p' z67
        refine ⟨c, z98, ?_⟩
        simp only [z0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw', z107, hreach⟩
    have z2 : ∀ c₁ ∈ N_r, ∀ c₂ ∈ N_r, c₁ ≠ c₂ → Disjoint (z0 c₁) (z0 c₂) := by
      intro c₁ hc₁ c₂ hc₂ z6
      rw [Finset.disjoint_left]
      intro w z94 z95
      simp only [z0, Finset.mem_filter, Finset.mem_univ, true_and] at z94 z95
      obtain ⟨z121, hc₁_ne, hr₁⟩ := z94
      obtain ⟨_, hc₂_ne, hr₂⟩ := z95
      have hreach : T_del.Reachable ⟨c₁, hc₁_ne⟩ ⟨c₂, hc₂_ne⟩ := hr₁.trans hr₂.symm
      obtain ⟨z92⟩ := hreach
      let z21 := z92.toPath
      let z22 : T_del ↪g T := SimpleGraph.Embedding.induce S_del
      let q : T.Walk c₁ c₂ := z21.1.map z22.toHom
      have z36 : q.support = z21.1.support.map Subtype.val :=
        SimpleGraph.Walk.support_map z22.toHom z21.1
      have z57 : q.support.Nodup := by
        rw [z36]
        exact z21.2.support_nodup.map Subtype.val_injective
      have z58 : r ∉ q.support := by
        rw [z36, List.mem_map]
        rintro ⟨z, _, hz⟩
        exact z.2 hz
      have z101 : T.Adj r c₁ := (z3 c₁).mp hc₁
      have z82 : T.Adj r c₂ := (z3 c₂).mp hc₂
      let z19 : T.Walk r c₂ := SimpleGraph.Walk.cons z82 SimpleGraph.Walk.nil
      let z20 : T.Walk r c₂ := SimpleGraph.Walk.cons z101 q
      have z113 : z19.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [z19, z82.ne]
      have z114 : z20.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [z20, List.nodup_cons, z58, z57]
      have z100 : z19 = z20 :=
        (z37.existsUnique_path r c₂).unique z113 z114
      have z60 := congrArg SimpleGraph.Walk.support z100
      have z13 := congrArg (fun l => l.tail.head?) z60
      simp only [z19, z20, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.head?_cons] at z13
      rw [q9, Option.some.injEq] at z13
      exact z6 z13.symm
    have z11 : ∀ c ∈ N_r, ∀ a ∈ z0 c, ∀ b : V, b ≠ r → T.Adj a b → b ∈ z0 c := by
      intro c _ a ha b hb z8
      simp only [z0, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨ha_ne, hc_ne, hreach⟩ := ha
      have z38 : T_del.Adj ⟨a, ha_ne⟩ ⟨b, hb⟩ := z8
      exact ⟨hb, hc_ne, hreach.trans z38.reachable⟩
    have z15 : ∀ c₁ ∈ N_r, ∀ c₂ ∈ N_r, ∀ a ∈ z0 c₁, ∀ b ∈ z0 c₂, T.Adj a b → c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ a ha b hb z8
      by_contra z6
      have z106 : b ∈ z0 c₁ := z11 c₁ hc₁ a ha b (z9 c₂ b hb) z8
      exact Finset.disjoint_left.mp (z2 c₁ hc₁ c₂ hc₂ z6) z106 hb
    have z32 : ∀ c ∈ N_r, ∀ a ∈ z0 c, T.Adj r a → a = c := by
      intro c hc a ha hra
      have z14 : a ∈ N_r := (z3 a).mpr hra
      by_contra z6
      exact Finset.disjoint_left.mp (z2 a z14 c hc z6) (hc_mem a z14) ha
    -- Apply strong IH to each subtree (T_c, c)
    have z34 : ∀ c : ↥N_r,
        ∃ (Dc : Digraph ↥(z0 c.1 : Set V)),
          Dc.IsOrientation (T.induce (z0 c.1 : Set V)) ∧
          ∀ {W : Type v} [Fintype W] (G : Digraph W),
            G.IsTournament →
            ∀ y : W,
              2 ^ ((z0 c.1).card - 1) *
                (homsAt Dc G ⟨c.1, hc_mem c.1 c.2⟩ y).card ≤
                (Fintype.card W) ^ ((z0 c.1).card - 1) := by
      intro c
      let Tc : SimpleGraph ↥(z0 c.1 : Set V) := T.induce (z0 c.1 : Set V)
      have z35 : Fintype.card ↥(z0 c.1 : Set V) = (z0 c.1).card := Fintype.card_coe (z0 c.1)
      have z54 : (z0 c.1).card < n := by
        rw [← z87]
        have z116 : z0 c.1 ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun z28 => z1 c.1 (z28 ▸ Finset.mem_univ r)⟩
        exact Finset.card_lt_card z116
      have : Nonempty ↥(z0 c.1 : Set V) := ⟨⟨c.1, hc_mem c.1 c.2⟩⟩
      have z51 : Tc.Connected :=
        SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
          have z42 := ha
          have z43 := hb
          simp only [Finset.mem_coe, z0, Finset.mem_filter, Finset.mem_univ, true_and] at z42 z43
          obtain ⟨ha_ne, hc_ne, hra⟩ := z42
          obtain ⟨z39, _, hrb⟩ := z43
          obtain ⟨w⟩ := hra.symm.trans hrb
          have z91 : ∀ z ∈ (w.map (SimpleGraph.Embedding.induce S_del).toHom).support,
              z ∈ (z0 c.1 : Set V) := by
            intro z hz
            have z118 : (w.map (SimpleGraph.Embedding.induce S_del).toHom).support =
                w.support.map Subtype.val := by
              rw [SimpleGraph.Walk.support_map]; rfl
            rw [z118, List.mem_map] at hz
            obtain ⟨z', hz', rfl⟩ := hz
            have z59 : T_del.Reachable ⟨a, ha_ne⟩ z' :=
              (w.takeUntil z' hz').reachable
            simp only [Finset.mem_coe, z0, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨z'.2, hc_ne, hra.trans z59⟩
          obtain ⟨_, _, hreach_c⟩ :=
            q12 T (z0 c.1 : Set V)
              (w.map (SimpleGraph.Embedding.induce S_del).toHom) z91
          exact hreach_c
      have z52 : Tc.IsTree := ⟨z51, q11 T z37.isAcyclic _⟩
      have z27 : ∀ u : ↥(z0 c.1 : Set V), u ≠ ⟨c.1, hc_mem c.1 c.2⟩ →
          Tc.degree u = T.degree u.1 := by
        intro u hu
        rw [SimpleGraph.degree, SimpleGraph.degree]
        refine Finset.card_bij (fun w _ => w.1)
          (fun w hw => (mem_neighborFinset T u.1 w.1).mpr ((mem_neighborFinset Tc u w).mp hw))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ?_)
        have z65 : T.Adj u.1 b := (mem_neighborFinset T u.1 b).mp hb
        have z68 : b ≠ r := by
          intro z10
          rw [z10] at z65
          exact hu (Subtype.ext (z32 c.1 c.2 u.1 u.2 z65.symm))
        have z17 : b ∈ z0 c.1 := z11 c.1 c.2 u.1 u.2 b z68 z65
        exact ⟨⟨b, z17⟩, (mem_neighborFinset Tc u ⟨b, z17⟩).mpr z65, rfl⟩
      have z44 : Tc.degree ⟨c.1, hc_mem c.1 c.2⟩ + 1 = T.degree c.1 := by
        let c' : ↥(z0 c.1 : Set V) := ⟨c.1, hc_mem c.1 c.2⟩
        have z80 : T.neighborFinset c.1 =
            insert r ((Tc.neighborFinset c').image Subtype.val) := by
          ext b
          simp only [Finset.mem_insert, Finset.mem_image, mem_neighborFinset]
          constructor
          · intro z93
            by_cases z10 : b = r
            · exact Or.inl z10
            · right
              have z17 : b ∈ z0 c.1 :=
                z11 c.1 c.2 c.1 (hc_mem c.1 c.2) b z10 z93
              exact ⟨⟨b, z17⟩, z93, rfl⟩
          · rintro (z10 | ⟨w, hw, rfl⟩)
            · rw [z10]
              exact ((z3 c.1).mp c.2).symm
            · exact hw
        have z41 : r ∉ (Tc.neighborFinset c').image Subtype.val := by
          simp only [Finset.mem_image]
          rintro ⟨w, _, z117⟩
          exact z1 c.1 (z117 ▸ w.2)
        change (Tc.neighborFinset c').card + 1 = (T.neighborFinset c.1).card
        rw [z80, Finset.card_insert_of_notMem z41,
          Finset.card_image_of_injective _ Subtype.val_injective]
      have z69 : Even (Tc.degree ⟨c.1, hc_mem c.1 c.2⟩) := by
        have z46 : Odd (T.degree c.1) := z61 c.1 (z24 c.1 c.2)
        rw [← z44] at z46
        obtain ⟨m, hm⟩ := z46
        exact ⟨m, by omega⟩
      have z77 : ∀ u : ↥(z0 c.1 : Set V), u ≠ ⟨c.1, hc_mem c.1 c.2⟩ → Odd (Tc.degree u) := by
        intro u hu
        rw [z27 u hu]
        exact z61 u.1 (z9 c.1 u.1 u.2)
      obtain ⟨Dc, hDc_ori, hDc_bd⟩ :=
        ih (z0 c.1).card z54 Tc z52 ⟨c.1, hc_mem c.1 c.2⟩ z69 z77 z35
      refine ⟨Dc, hDc_ori, fun {W} _ G hG y => ?_⟩
      simpa [z35] using hDc_bd G hG y
    choose Dc hDc_ori hDc_bd using z34
    obtain ⟨k, hk⟩ := z73
    have z23 : N_r.card = 2 * k := by
      change T.degree r = 2 * k
      omega
    obtain ⟨Out, hOut_sub, hOut_card⟩ :=
      Finset.exists_subset_card_eq (show k ≤ N_r.card by omega)
    exact glue_orientations T r N_r z0 z3 hc_mem z1 z5 z2 z15
      Out hOut_sub k z23 hOut_card Dc hDc_ori hDc_bd

end TASTreesSingleEvenProof

theorem OMA.solution :
    type_of% @SidorenkoConjecture.tournament_anti_sidorenko_single_even_degree_tree := by
  classical
  intro V _ _ T _ z1 z7
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp z7
  have z2 : Even (T.degree r) := by
    have : r ∈ Finset.univ.filter (fun v => Even (T.degree v)) := by rw [hr_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have z8 : ∀ u : V, u ≠ r → Odd (T.degree u) := by
    intro u hu
    rw [← Nat.not_even_iff_odd]
    intro z11
    have z6 : u ∈ Finset.univ.filter (fun v => Even (T.degree v)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, z11⟩
    rw [hr_eq, Finset.mem_singleton] at z6
    exact hu z6
  obtain ⟨D, hD_ori, hD_bd⟩ :=
    TASTreesSingleEvenProof.exists_good_orientation (Fintype.card V) T z1 r z2 z8 rfl
  refine ⟨D, hD_ori, fun {W} _ _ _ G _ hG => ?_⟩
  have z4 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr z1.connected.nonempty
  have z9 : T.edgeFinset.card = Fintype.card V - 1 := by
    have h := z1.card_edgeFinset
    omega
  have z10 : 2 ^ T.edgeFinset.card * Digraph.homCount D G ≤ (Fintype.card W) ^ (Fintype.card V) := by
    rw [z9, TASTreesSingleEvenProof.homCount_eq_card_allHoms,
      TASTreesSingleEvenProof.card_allHoms_eq_sum_homsAt, Finset.mul_sum]
    calc ∑ x : W, 2 ^ (Fintype.card V - 1) *
            (TASTreesSingleEvenProof.homsAt D G r x).card
        ≤ ∑ _x : W, (Fintype.card W) ^ (Fintype.card V - 1) :=
          Finset.sum_le_sum fun x _ => hD_bd G hG x
      _ = Fintype.card W * (Fintype.card W) ^ (Fintype.card V - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (Fintype.card W) ^ (Fintype.card V) := by
          rw [← pow_succ', Nat.sub_add_cancel z4]
  unfold Digraph.homDensity
  have z0 : (0 : ℝ) < (Fintype.card W : ℝ) := by positivity
  have z5 : (0 : ℝ) < (Fintype.card W : ℝ) ^ (Fintype.card V) := pow_pos z0 _
  have z3 : (0 : ℝ) < (2 : ℝ) ^ T.edgeFinset.card := by positivity
  rw [one_div, inv_pow, div_le_iff₀ z5, inv_mul_eq_div, le_div_iff₀ z3, mul_comm]
  exact_mod_cast z10
