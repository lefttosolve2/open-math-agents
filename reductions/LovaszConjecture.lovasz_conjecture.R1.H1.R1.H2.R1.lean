import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R1_H1_R1

/-!
# Hamiltonian paths in a transitive system of prime blocks

For connected graphs, a transitive system of prime-size blocks with a prime number of blocks
and a kernel transitive on each block yields a spanning path whenever any block contains an
edge. By symmetry every block then has an edge. Its induced graph is vertex-transitive and,
in prime order, the sizes of equal components force it to be connected. Turner's prime-order
theorem gives a spanning path in each block and in the quotient. Transitivity of the kernel
lets us join the paths across the prescribed quotient edges.

The two remaining cases are an independent-block system of this type and graphs admitting
no such system. The auxiliary lifting argument works for arbitrary finite block sizes when
the induced and quotient Hamiltonian paths are already given.
-/

-- Credit: @ThomasMWWalker

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R1_H1_R1_H2_R1

open LovaszConjecture

variable {V I : Type} (G : SimpleGraph V) (block : V → I)

lemma chainThroughBlocks
    (inside : ∀ u, (∃ L : List V, L.head? = some u ∧ L.IsChain G.Adj ∧ L.Nodup ∧
      ∀ v, v ∈ L ↔ block v = block u))
    (i : I) (rest : List I) (u : V) (hu : block u = i)
    (distinct : (i :: rest).Nodup)
    (linked : (i :: rest).IsChain
      (fun i j => ∀ v, block v = i → ∃ w, block w = j ∧ G.Adj v w)) :
    ∃ L : List V, L.head? = some u ∧ L.IsChain G.Adj ∧ L.Nodup ∧
      ∀ v, v ∈ L ↔ block v ∈ i :: rest := by
  induction rest generalizing i u with
  | nil =>
    obtain ⟨L, h, c, nd, mem⟩ := inside u
    exact ⟨L, h, c, nd, fun v => by simpa [hu] using mem v⟩
  | cons j tail ih =>
    obtain ⟨L, h, c, nd, mem⟩ := inside u
    have hn : L ≠ [] := by rintro rfl; simp at h
    let last := L.getLast hn
    have lastBlock : block last = i := ((mem _).mp (List.getLast_mem hn)).trans hu
    obtain ⟨w, hw, edge⟩ := (List.isChain_cons_cons.mp linked).1 last lastBlock
    obtain ⟨R, hr, cr, nr, mr⟩ := ih j w hw (List.nodup_cons.mp distinct).2 (List.isChain_cons_cons.mp linked).2
    refine ⟨L ++ R, ?_, c.append cr ?_, List.nodup_append'.mpr ⟨nd, nr, ?_⟩, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hn, h]
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hn] at hx
      rw [hr] at hy
      have ex : x = last := (Option.some.inj hx).symm
      have ey : y = w := (Option.some.inj hy).symm
      simpa [ex, ey] using edge
    · intro v hv hv'
      have hb := (mem v).mp hv
      exact (List.nodup_cons.mp distinct).1 (by simpa [hb, hu] using (mr v).mp hv')
    · intro v
      simp only [List.mem_append, mem, mr, hu, List.mem_cons]

lemma hamiltonianOfBlockPath [Fintype V] [DecidableEq V]
    (inside : ∀ u, (∃ L : List V, L.head? = some u ∧ L.IsChain G.Adj ∧ L.Nodup ∧
      ∀ v, v ∈ L ↔ block v = block u)) (u : V) (rest : List I)
    (distinct : (block u :: rest).Nodup)
    (linked : (block u :: rest).IsChain
      (fun i j => ∀ v, block v = i → ∃ w, block w = j ∧ G.Adj v w))
    (covers : ∀ v, block v ∈ block u :: rest) : LovaszConjecture.HasHamiltonianPath G := by
  obtain ⟨L, headL, chainL, ndL, memL⟩ := chainThroughBlocks G block inside _ rest u rfl distinct linked
  exact OMA.R_LovaszConjecture_lovasz_conjecture_R1_H1_R1.ham_of_list G L
    (by rintro rfl; simp at headL) chainL ndL (fun v => (memL v).mpr (covers v))

lemma translatePath
    (trans : ∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x)
    {a u : V} (same : block a = block u)
    (path : (∃ L : List V, L.head? = some a ∧ L.IsChain G.Adj ∧ L.Nodup ∧
      ∀ v, v ∈ L ↔ block v = block a)) : (∃ L : List V, L.head? = some u ∧ L.IsChain G.Adj ∧ L.Nodup ∧
      ∀ v, v ∈ L ↔ block v = block u) := by
  obtain ⟨σ, entry, fixed⟩ := trans a u same
  obtain ⟨L, hd, chain, nodup, mem⟩ := path
  refine ⟨L.map σ, ?_, List.isChain_map_of_isChain _ (fun _ _ h => σ.map_adj_iff.mpr h) chain,
    nodup.map σ.injective, ?_⟩
  · simp [List.head?_map, hd, entry]
  · intro v
    constructor
    · rintro hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact (fixed x).trans (((mem x).mp hx).trans same)
    · intro hv
      apply List.mem_map.mpr
      refine ⟨σ.symm v, (mem _).mpr ?_, σ.apply_symm_apply v⟩
      rw [← fixed (σ.symm v), σ.apply_symm_apply, hv, same]

lemma crossOfEdge
    (trans : ∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x)
    {i j : I}
    (edge : ∃ a b, block a = i ∧ block b = j ∧ G.Adj a b) : ∀ v, block v = i → ∃ w, block w = j ∧ G.Adj v w := by
  obtain ⟨a, b, ha, hb, adj⟩ := edge
  intro v hv
  obtain ⟨σ, he, fixed⟩ := trans a v (ha.trans hv.symm)
  exact ⟨σ b, (fixed b).trans hb, he ▸ σ.map_adj_iff.mpr adj⟩

/-- One local path per inhabited block and one edge per consecutive block suffice. -/
theorem hamiltonianOfSymmetricBlocks [Fintype V] [DecidableEq V]
    (trans : ∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x)
    (localPath : ∀ i, (∃ v, block v = i) → ∃ a, block a = i ∧
      (∃ L : List V, L.head? = some a ∧ L.IsChain G.Adj ∧ L.Nodup ∧
      ∀ v, v ∈ L ↔ block v = i))
    (u : V) (rest : List I) (distinct : (block u :: rest).Nodup)

    (linked : (block u :: rest).IsChain
      (fun i j => ∃ a b, block a = i ∧ block b = j ∧ G.Adj a b))
    (covers : ∀ v, block v ∈ block u :: rest) : LovaszConjecture.HasHamiltonianPath G := by
  apply hamiltonianOfBlockPath G block _ u rest distinct
    (linked.imp (fun _ _ => crossOfEdge G block trans)) covers
  intro v
  obtain ⟨a, ha, path⟩ := localPath (block v) ⟨v, rfl⟩
  exact translatePath G block trans ha (ha.symm ▸ path)

/-- Restricting block-fixing automorphisms gives transitivity of the induced graph. -/
lemma inducedTransitive
    (trans : ∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x)
    (i : I) :
    IsVertexTransitive (G.induce {v | block v = i}) := by
  intro a b
  obtain ⟨σ, hab, fixed⟩ := trans a b (a.property.trans b.property.symm)
  have maps : Set.BijOn σ {v | block v = i} {v | block v = i} := by
    refine ⟨fun x hx => (fixed x).trans hx, σ.injective.injOn, ?_⟩
    intro y hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    exact (fixed _).symm.trans (by simpa using hy)
  exact ⟨σ.induce maps, Subtype.ext hab⟩

/-- Project a Hamiltonian path in an induced graph back to the original vertices. -/
lemma pathFromInduced [DecidableEq V] (i : I)
    (hh : LovaszConjecture.HasHamiltonianPath (G.induce {v | block v = i})) :
    ∃ a, block a = i ∧
      (∃ L : List V, L.head? = some a ∧ L.IsChain G.Adj ∧ L.Nodup ∧
      ∀ v, v ∈ L ↔ block v = i) := by
  obtain ⟨a, b, walk, hw⟩ := hh
  refine ⟨a, a.property, walk.support.map Subtype.val, ?_,
    List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) walk.isChain_adj_support,
    hw.isPath.support_nodup.map Subtype.val_injective, ?_⟩
  · cases walk <;> simp
  · intro v
    constructor
    · intro hv
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
      exact z.property
    · intro hv
      exact List.mem_map.mpr ⟨⟨v, hv⟩, hw.mem_support _, rfl⟩

/-- Lift a Hamiltonian path from a quotient graph whose edges have representatives in G. -/
theorem liftQuotientPath [Fintype V] [DecidableEq V] [DecidableEq I]
    (Q : SimpleGraph I) (onto : Function.Surjective block)
    (trans : ∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x)
    (localPath : ∀ i, LovaszConjecture.HasHamiltonianPath (G.induce {v | block v = i}))
    (quotPath : LovaszConjecture.HasHamiltonianPath Q)
    (liftEdge : ∀ i j, Q.Adj i j → ∃ a b, block a = i ∧ block b = j ∧ G.Adj a b) :
    LovaszConjecture.HasHamiltonianPath G := by
  obtain ⟨i, j, walk, hw⟩ := quotPath
  obtain ⟨u, hu⟩ := onto i
  apply hamiltonianOfSymmetricBlocks G block trans
    (fun k _ => pathFromInduced G block k (localPath k)) u walk.support.tail
  · simpa only [hu, walk.cons_tail_support] using hw.isPath.support_nodup
  · simpa only [hu, walk.cons_tail_support] using walk.isChain_adj_support.imp liftEdge
  · intro v
    simpa only [hu, walk.cons_tail_support] using hw.mem_support (block v)

theorem hamiltonianOfPrimeBlocks [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (Q : SimpleGraph I) (onto : Function.Surjective block)
    (trans : ∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x)
    (orderQ : (Fintype.card I).Prime) (connectedQ : Q.Connected) (symQ : IsVertexTransitive Q)
    (orderB : ∀ i, (Nat.card (↑{v | block v = i} : Type)).Prime)
    (connectedB : ∀ i, (G.induce {v | block v = i}).Connected)
    (liftEdge : ∀ i j, Q.Adj i j → ∃ a b, block a = i ∧ block b = j ∧ G.Adj a b) :
    LovaszConjecture.HasHamiltonianPath G := by
  classical
  apply liftQuotientPath G block Q onto trans _
    (OMA.R_LovaszConjecture_lovasz_conjecture_R1.turner Q orderQ connectedQ symQ) liftEdge
  intro i
  apply OMA.R_LovaszConjecture_lovasz_conjecture_R1.turner _ _
    (connectedB i) (inducedTransitive G block trans i)
  simpa only [Nat.card_eq_fintype_card] using orderB i

/-- In prime order, equal component sizes force any vertex-transitive graph with an edge
to be connected. -/
lemma connectedOfPrimeEdge [Fintype V] (hp : (Fintype.card V).Prime)
    (trans : IsVertexTransitive G) {a b : V} (edge : G.Adj a b) : G.Connected := by
  classical
  let C := G.connectedComponentMk a
  let fiber := fun c : G.ConnectedComponent => {v // G.connectedComponentMk v = c}
  let := Fintype.ofFinite G.ConnectedComponent
  have equalSize (c : G.ConnectedComponent) : Fintype.card (fiber c) = Fintype.card (fiber C) := by
    obtain ⟨v, rfl⟩ := c.exists_rep
    obtain ⟨σ, moved⟩ := trans v a
    have iso := SimpleGraph.ConnectedComponent.isoEquivSupp σ (G.connectedComponentMk v)
    change (G.connectedComponentMk v).supp ≃ (G.connectedComponentMk (σ v)).supp at iso
    rw [moved] at iso
    exact Fintype.card_congr iso
  have size : Fintype.card V = Fintype.card G.ConnectedComponent * Fintype.card (fiber C) := by
    calc
      _ = Fintype.card (Σ c, fiber c) := Fintype.card_congr (Equiv.sigmaFiberEquiv _).symm
      _ = _ := by simp [Fintype.card_sigma, equalSize]
  have two : 1 < Fintype.card (fiber C) := by
    by_contra! h
    have he := Fintype.card_le_one_iff.mp h
      (⟨a, rfl⟩ : fiber C) ⟨b, SimpleGraph.ConnectedComponent.sound edge.symm.reachable⟩
    exact edge.ne (congrArg Subtype.val he)
  have d : Fintype.card G.ConnectedComponent ∣ Fintype.card V := ⟨_, size⟩
  have one := (hp.eq_one_or_self_of_dvd _ d).resolve_right (by
    intro h
    rw [h] at size
    have := hp.pos
    nlinarith)
  have : Nonempty V := ⟨a⟩
  exact ⟨fun x y => SimpleGraph.ConnectedComponent.exact
    (Fintype.card_le_one_iff.mp one.le (G.connectedComponentMk x) (G.connectedComponentMk y))⟩

theorem hamiltonianOfPrimeBlocksWithEdges [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (Q : SimpleGraph I) (onto : Function.Surjective block)
    (trans : ∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x)
    (orderQ : (Fintype.card I).Prime) (connectedQ : Q.Connected) (symQ : IsVertexTransitive Q)
    (orderB : ∀ i, (Nat.card (↑{v | block v = i} : Type)).Prime)
    (edges : ∀ i, ∃ a b, block a = i ∧ block b = i ∧ G.Adj a b)
    (liftEdge : ∀ i j, Q.Adj i j → ∃ a b, block a = i ∧ block b = j ∧ G.Adj a b) :
    LovaszConjecture.HasHamiltonianPath G := by
  classical
  apply hamiltonianOfPrimeBlocks G block Q onto trans orderQ connectedQ symQ orderB _ liftEdge
  intro i
  obtain ⟨a, b, ha, hb, adj⟩ := edges i
  apply connectedOfPrimeEdge _ _ (inducedTransitive G block trans i)
    (show (G.induce {v | block v = i}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from adj)
  simpa only [Nat.card_eq_fintype_card] using orderB i

lemma reachableOnBlocks {a b : V} (w : G.Walk a b) :
    (G.map block).Reachable (block a) (block b) := by
  induction w with
  | nil => exact .rfl
  | @cons a b c edge _ ih =>
    by_cases h : block a = block b
    · simpa only [h] using ih
    · exact (SimpleGraph.map_adj_apply' edge h).reachable.trans ih

lemma connectedOnBlocks (onto : Function.Surjective block) (hc : G.Connected) :
    (G.map block).Connected := by
  have : Nonempty I := hc.nonempty.map block
  refine ⟨fun i j => ?_⟩
  obtain ⟨x, rfl⟩ := onto i
  obtain ⟨y, rfl⟩ := onto j
  obtain ⟨w⟩ := hc.preconnected x y
  exact reachableOnBlocks G block w

lemma respectsMapEdge (σ : G ≃g G) (τ : Equiv.Perm I)
    (eqv : ∀ x, block (σ x) = τ (block x)) {i j : I} (edge : (G.map block).Adj i j) :
    (G.map block).Adj (τ i) (τ j) := by
  obtain ⟨ne, a, b, adj, rfl, rfl⟩ := edge
  exact ⟨τ.injective.ne ne, σ a, σ b, σ.map_adj_iff.mpr adj, eqv a, eqv b⟩

lemma transitiveOnBlocks
    (exchange : ∀ i j, ∃ (σ : G ≃g G) (τ : Equiv.Perm I),
      τ i = j ∧ ∀ x, block (σ x) = τ (block x)) : IsVertexTransitive (G.map block) := by
  intro i j
  obtain ⟨σ, τ, moved, eqv⟩ := exchange i j
  have inv (x : V) : block (σ.symm x) = τ.symm (block x) := by
    apply τ.injective
    simpa using (eqv (σ.symm x)).symm
  refine ⟨{ toEquiv := τ, map_rel_iff' := ?_ }, moved⟩
  intro a b
  exact ⟨fun h => by simpa using respectsMapEdge G block σ.symm τ.symm inv h,
    respectsMapEdge G block σ τ eqv⟩

/-- A transitive system of prime-size blocks with prime quotient and transitive kernel
lifts a Hamiltonian path as soon as one edge lies inside a block. -/
theorem liftInternalEdge [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (onto : Function.Surjective block) (hc : G.Connected)
    (trans : ∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x)
    (exchange : ∀ i j, ∃ (σ : G ≃g G) (τ : Equiv.Perm I),
      τ i = j ∧ ∀ x, block (σ x) = τ (block x))
    (orderQ : (Fintype.card I).Prime)
    (orderB : ∀ i, (Nat.card (↑{v | block v = i} : Type)).Prime)
    {a b : V} (same : block a = block b) (edge : G.Adj a b) : HasHamiltonianPath G := by
  apply hamiltonianOfPrimeBlocksWithEdges G block (G.map block) onto trans orderQ
    (connectedOnBlocks G block onto hc) (transitiveOnBlocks G block exchange) orderB
  · intro i
    obtain ⟨σ, τ, move, eqv⟩ := exchange (block a) i
    exact ⟨σ a, σ b, (eqv a).trans move, (eqv b).trans (same ▸ move), σ.map_adj_iff.mpr edge⟩
  · rintro i j ⟨_, a, b, adj, ha, hb⟩
    exact ⟨a, b, ha, hb, adj⟩

/-- The remaining imprimitive case with no edges inside the chosen blocks. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ Fintype.card V = p * q) →
    G.Connected → IsVertexTransitive G →
    (¬ ∃ A : Subgroup (G ≃g G), (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∀ u w : V, ∃ a ∈ A, a u = w) →
    ∀ (n : ℕ) (block : V → Fin n),
      n.Prime →
      Function.Surjective block →
      (∀ i, (Nat.card (↑{v | block v = i} : Type)).Prime) →
      (∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x) →
      (∀ i j, ∃ (σ : G ≃g G) (τ : Equiv.Perm (Fin n)),
        τ i = j ∧ ∀ x, block (σ x) = τ (block x)) →
      (∀ a b, G.Adj a b → block a ≠ block b) → HasHamiltonianPath G

/-- Graphs admitting no transitive prime block system with a transitive kernel. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ Fintype.card V = p * q) →
    G.Connected → IsVertexTransitive G →
    (¬ ∃ A : Subgroup (G ≃g G), (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∀ u w : V, ∃ a ∈ A, a u = w) →
    (¬ ∃ (n : ℕ) (block : V → Fin n),
      n.Prime ∧
      Function.Surjective block ∧
      (∀ i, (Nat.card (↑{v | block v = i} : Type)).Prime) ∧
      (∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x) ∧
      (∀ i j, ∃ (σ : G ≃g G) (τ : Equiv.Perm (Fin n)),
        τ i = j ∧ ∀ x, block (σ x) = τ (block x))) → HasHamiltonianPath G

theorem main : H1 → H2 → OMA.R_LovaszConjecture_lovasz_conjecture_R1_H1_R1.H2 := by
  classical
  intro sparse noSystem V _ _ G _ ord hc vt na
  by_cases sys : ∃ (n : ℕ) (block : V → Fin n),
      n.Prime ∧
      Function.Surjective block ∧
      (∀ i, (Nat.card (↑{v | block v = i} : Type)).Prime) ∧
      (∀ a v, block a = block v → ∃ σ : G ≃g G, σ a = v ∧ ∀ x, block (σ x) = block x) ∧
      (∀ i j, ∃ (σ : G ≃g G) (τ : Equiv.Perm (Fin n)),
        τ i = j ∧ ∀ x, block (σ x) = τ (block x))
  · obtain ⟨n, block, hn, onto, sizes, ker, ex⟩ := sys
    by_cases he : ∃ a b, block a = block b ∧ G.Adj a b
    · obtain ⟨a, b, same, adj⟩ := he
      exact liftInternalEdge G block onto hc ker ex (by simpa using hn) sizes same adj
    · exact sparse G ord hc vt na n block hn onto sizes ker ex
        (fun a b adj same => he ⟨a, b, same, adj⟩)
  · exact noSystem G ord hc vt na sys

end OMA.R_LovaszConjecture_lovasz_conjecture_R1_H1_R1_H2_R1
