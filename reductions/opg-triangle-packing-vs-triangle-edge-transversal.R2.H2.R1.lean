import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R2

/-!
In a graph resisting the parent reduction's local exchanges, the edges of a
four-clique without an external common neighbor form a matching. If `ab` and
`ac` have no external common neighbor, the two edges `ad` and `bc` meet every
triangle sharing an edge with `abc`, where `d` is the fourth clique vertex.
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H2_R1

open SimpleGraph

private theorem external_triangle_of_incident_pair {V : Type} [DecidableEq V]
    (G : SimpleGraph V)
    (exchange : ∀ P : Finset (Finset V), P.Nonempty → P.card ≤ 2 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
        ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
          ∃ t ∈ P, 1 < (t ∩ u).card)
    {Q : Finset V} (hQ : G.IsNClique 4 Q) {a b c : V}
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ z ∉ Q, G.Adj a z ∧ G.Adj b z) ∨ (∃ z ∉ Q, G.Adj a z ∧ G.Adj c z) := by
  classical
  by_contra hnone
  have hnotB : ¬ ∃ z ∉ Q, G.Adj a z ∧ G.Adj b z := fun h => hnone (Or.inl h)
  have hnotC : ¬ ∃ z ∉ Q, G.Adj a z ∧ G.Adj c z := fun h => hnone (Or.inr h)
  let t : Finset V := {a, b, c}
  have htcard : t.card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have htQ : t ⊆ Q := by
    intro x hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨d, hd, hdt⟩ : ∃ d ∈ Q, d ∉ t := by
    by_contra! h
    have hcard := Finset.card_le_card (show Q ⊆ t from h)
    rw [hQ.card_eq, htcard] at hcard
    omega
  have hQeq : insert d t = Q :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hd htQ)
      (by rw [Finset.card_insert_of_notMem hdt, htcard, hQ.card_eq])
  let X : Finset (Sym2 V) := {s(a, d), s(b, c)}
  have hX : X.card ≤ 2 := by
    dsimp [X]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have ht : G.IsNClique 3 t := ⟨fun _ hx _ hy hxy => hQ.1 (htQ hx) (htQ hy) hxy, htcard⟩
  obtain ⟨u, hu, p, hp, hoverlap⟩ := exchange {t} (by simp) (by simp)
    (by simpa only [Finset.mem_singleton, forall_eq])
    (by simp) X (by simpa using hX)
  have hpEq : p = t := Finset.mem_singleton.mp hp
  subst p
  have hdeleted {x y : V} (hx : x ∈ u) (hy : y ∈ u) (hn : x ≠ y)
      (hxy : s(x, y) ∈ X) : False :=
    (SimpleGraph.deleteEdges_adj.mp (hu.1 hx hy hn)).2 hxy
  have had : a ≠ d := fun e => hdt (e ▸ (show a ∈ t by simp [t]))
  have hpair (p q : V) (hp : p ∈ Q) (hpq : p ≠ q) (hau : a ∈ u) (hpu : p ∈ u)
      (hno : ¬ ∃ z ∉ Q, G.Adj a z ∧ G.Adj p z)
      (hclass : ∀ z ∈ Q, z = a ∨ z = p ∨ z = q ∨ z = d)
      (hdel : s(p, q) ∈ X) : False := by
    have hu2 : u ⊆ {a, p} := by
      intro z hz
      have hzQ : z ∈ Q := by
        by_contra hzQ
        have hza' : a ≠ z := fun e => hzQ (e ▸ ha)
        have hzp : p ≠ z := fun e => hzQ (e ▸ hp)
        exact hno ⟨z, hzQ, (SimpleGraph.deleteEdges_adj.mp (hu.1 hau hz hza')).1,
          (SimpleGraph.deleteEdges_adj.mp (hu.1 hpu hz hzp)).1⟩
      rcases hclass z hzQ with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact (hdeleted hpu hz hpq hdel).elim
      · exact (hdeleted hau hz had (by simp [X])).elim
    have hcard := Finset.card_le_card hu2
    rw [hu.card_eq] at hcard
    have hpairCard : ({a, p} : Finset V).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hclass (z : V) (hz : z ∈ Q) : z = a ∨ z = b ∨ z = c ∨ z = d := by
    rw [← hQeq] at hz
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hz
    tauto
  have hconflict : (t ∩ u).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hxt, hxu⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyt, hyu⟩ := Finset.mem_inter.mp hy
    have hab' (hau : a ∈ u) (hbu : b ∈ u) : False :=
      hpair b c hb hbc hau hbu hnotB hclass (by simp [X])
    have hac' (hau : a ∈ u) (hcu : c ∈ u) : False :=
      hpair c b hc hbc.symm hau hcu hnotC
        (fun z hz => by have h := hclass z hz; tauto) (by rw [Sym2.eq_swap]; simp [X])
    have hbc' (hbu : b ∈ u) (hcu : c ∈ u) : False :=
      hdeleted hbu hcu hbc (by simp [X])
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hxt hyt
    rcases hxt with rfl | rfl | rfl <;> rcases hyt with rfl | rfl | rfl <;> first
    | rfl
    | exact (hab' hxu hyu).elim
    | exact (hab' hyu hxu).elim
    | exact (hac' hxu hyu).elim
    | exact (hac' hyu hxu).elim
    | exact (hbc' hxu hyu).elim
    | exact (hbc' hyu hxu).elim
  exact (Nat.not_lt_of_ge hconflict) hoverlap

/-- Every edge in every four-clique extends to a triangle with a vertex outside the clique. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    ¬ G.CliqueFree 4 →
    (∀ P : Finset (Finset V), P.Nonempty → P.card ≤ 2 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
        ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
          ∃ t ∈ P, 1 < (t ∩ u).card) →
    (∀ Q : Finset V, G.IsNClique 4 Q → ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
      ∃ z ∉ Q, G.Adj a z ∧ G.Adj b z) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- Some four-clique has an edge with no outside extension. Within every four-clique,
any two such edges are disjoint. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    (∀ P : Finset (Finset V), P.Nonempty → P.card ≤ 2 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
        ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
          ∃ t ∈ P, 1 < (t ∩ u).card) →
    (∃ Q : Finset V, G.IsNClique 4 Q ∧ ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧
      ¬ ∃ z ∉ Q, G.Adj a z ∧ G.Adj b z) →
    (∀ Q : Finset V, G.IsNClique 4 Q → ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      a ≠ b → a ≠ c → b ≠ c →
      (∃ z ∉ Q, G.Adj a z ∧ G.Adj b z) ∨ (∃ z ∉ Q, G.Adj a z ∧ G.Adj c z)) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2.H2 := by
  classical
  intro hall hsome V _ _ G k hfour exchange hpack
  by_cases hext : ∀ Q : Finset V, G.IsNClique 4 Q → ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
      ∃ z ∉ Q, G.Adj a z ∧ G.Adj b z
  · exact hall V G k hfour exchange hext hpack
  · apply hsome V G k exchange ?_ ?_ hpack
    · by_contra hbad
      apply hext
      intro Q hQ a ha b hb hab
      by_contra hno
      exact hbad ⟨Q, hQ, a, ha, b, hb, hab, hno⟩
    · intro Q hQ a ha b hb c hc hab hac hbc
      exact external_triangle_of_incident_pair G exchange hQ ha hb hc hab hac hbc

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H2_R1
