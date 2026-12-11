import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1

/-!
A host with an induced subdigraph of minimum semidegree at least `k - 1`
contains every oriented tree of order `k`: delete a leaf, embed the smaller
tree and extend to an unused neighbor in the required direction.
On the remaining hosts simultaneous arc reversal lets us assume that the
maximum outdegree of the target is at least its maximum indegree. The
residuals separate antidirected trees from trees with a directed two-edge path.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H2_R1

open Finset OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical

private theorem unused_neighbor {X V : Type} [DecidableEq V]
    (U : Finset X) (f : X → V) (N : Finset V) (v : X) (hv : v ∈ U)
    (hvN : f v ∉ N) (hcard : U.card ≤ N.card) : ∃ w ∈ N, w ∉ U.image f := by
  by_contra! h
  have hsub : insert (f v) N ⊆ U.image f :=
    insert_subset (mem_image_of_mem f hv) h
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_insert_of_notMem hvN] at hc
  omega

private theorem embed_tree_of_semidegree {V : Type} {k : ℕ}
    (D : Digraph V) (T : Digraph (Fin k)) (ht : IsOrientedTree T)
    (S : Finset V) (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, k - 1 ≤ (S.filter fun w => w ≠ v ∧ D.Adj v w).card ∧
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D.Adj w v).card) : ContainsSubdigraph D T := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  let G := SimpleGraph.fromRel T.Adj
  have loopless (x : Fin k) : ¬ T.Adj x x := fun h => ht.1 x x h h
  have adj {x y : Fin k} (h : T.Adj x y) : G.Adj x y :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => loopless x (e ▸ h), Or.inl h⟩
  have embed (U : Finset (Fin k)) (hconn : (G.induce (U : Set (Fin k))).Connected) :
      ∃ f : Fin k → V, Set.InjOn f (U : Set (Fin k)) ∧ (∀ a ∈ U, f a ∈ S) ∧
        ∀ a ∈ U, ∀ b ∈ U, T.Adj a b → D.Adj (f a) (f b) := by
    induction U using Finset.strongInduction with
    | _ U ih =>
      by_cases hsmall : U.card ≤ 1
      · refine ⟨fun _ => v₀, fun a ha b hb _ => card_le_one.mp hsmall a ha b hb,
          fun _ _ => hv₀, ?_⟩
        intro a ha b hb hab
        obtain rfl := card_le_one.mp hsmall a ha b hb
        exact (loopless a hab).elim
      let J := G.induce (U : Set (Fin k))
      have htJ : J.IsTree := ⟨hconn, ht.2.isAcyclic.induce _⟩
      have hU : 1 < Fintype.card ↥U := by simpa using Nat.lt_of_not_ge hsmall
      have : Nontrivial ↥U := Fintype.one_lt_card_iff_nontrivial.mp hU
      obtain ⟨a, ha⟩ := htJ.exists_vert_degree_one_of_nontrivial
      obtain ⟨b, hab, hb⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ha
      have hba : b.val ≠ a.val := fun e => hab.ne (Subtype.ext e.symm)
      let W := U.erase a.val
      have hbW : b.val ∈ W := mem_erase.mpr ⟨hba, b.property⟩
      have hWconn : (G.induce (W : Set (Fin k))).Connected := by
        let φ : J.induce ({a}ᶜ : Set ↥U) →g G.induce (W : Set (Fin k)) :=
          { toFun := fun x => ⟨x.val.val, mem_erase.mpr
              ⟨fun e => x.property (Set.mem_singleton_iff.mpr (Subtype.ext e)), x.val.property⟩⟩
            map_rel' := fun h => h }
        apply (hconn.induce_compl_singleton_of_degree_eq_one ha).map φ
        intro x
        obtain ⟨hx, hxU⟩ := mem_erase.mp x.property
        exact ⟨⟨⟨x.val, hxU⟩, fun e => hx (congrArg Subtype.val (Set.mem_singleton_iff.mp e))⟩, rfl⟩
      obtain ⟨f, hf, hfS, hfadj⟩ := ih W (erase_ssubset a.property) hWconn
      have hWcard : W.card ≤ k - 1 := by
        have h := U.card_le_univ
        rw [Fintype.card_fin] at h
        dsimp [W]
        rw [card_erase_of_mem a.property]
        omega
      have available (P : V → Prop)
          (hP : k - 1 ≤ (S.filter fun w => w ≠ f b.val ∧ P w).card) :
          ∃ w ∈ S, w ∉ W.image f ∧ P w := by
        let N := S.filter fun w => w ≠ f b.val ∧ P w
        have hn : f b.val ∉ N := by simp [N]
        obtain ⟨w, hw, hnew⟩ := unused_neighbor W f N b.val hbW hn (hWcard.trans hP)
        exact ⟨w, (mem_filter.mp hw).1, hnew, (mem_filter.mp hw).2.2⟩
      have hab' : T.Adj a.val b.val ∨ T.Adj b.val a.val :=
        ((SimpleGraph.fromRel_adj _ _ _).mp (show G.Adj a.val b.val from hab)).2
      obtain ⟨w, hwS, hw, hwout, hwin⟩ : ∃ w ∈ S, w ∉ W.image f ∧
          (T.Adj a.val b.val → D.Adj w (f b.val)) ∧
          (T.Adj b.val a.val → D.Adj (f b.val) w) := by
        rcases hab' with h | h
        · obtain ⟨w, hwS, hw, hed⟩ := available (fun w => D.Adj w (f b.val)) (hdeg _ (hfS _ hbW)).2
          exact ⟨w, hwS, hw, fun _ => hed, fun h' => (ht.1 _ _ h h').elim⟩
        · obtain ⟨w, hwS, hw, hed⟩ := available (D.Adj (f b.val)) (hdeg _ (hfS _ hbW)).1
          exact ⟨w, hwS, hw, fun h' => (ht.1 _ _ h h').elim, fun _ => hed⟩
      let g (x : Fin k) := if x = a.val then w else f x
      have fresh {x : Fin k} (hx : x ∈ U) (hne : x ≠ a.val) : w ≠ f x :=
        fun e => hw (e.symm ▸ mem_image_of_mem f (mem_erase.mpr ⟨hne, hx⟩ : x ∈ W))
      have only {x : Fin k} (hx : x ∈ U) (hadj : G.Adj a.val x) : x = b.val :=
        congrArg Subtype.val (hb ⟨x, hx⟩ hadj)
      refine ⟨g, ?_, ?_, ?_⟩
      · intro x hx y hy he
        change x ∈ U at hx
        change y ∈ U at hy
        by_cases hxa : x = a.val <;> by_cases hya : y = a.val
        · exact hxa.trans hya.symm
        · exact (fresh hy hya (by simpa [g, hxa, hya] using he)).elim
        · exact (fresh hx hxa (by simpa [g, hxa, hya] using he.symm)).elim
        · exact hf (mem_erase.mpr ⟨hxa, hx⟩) (mem_erase.mpr ⟨hya, hy⟩)
            (by simpa [g, hxa, hya] using he)
      · intro x hx
        by_cases hxa : x = a.val
        · simpa [g, hxa] using hwS
        · simpa [g, hxa] using hfS x (mem_erase.mpr ⟨hxa, hx⟩)
      · intro x hx y hy hxy
        by_cases hxa : x = a.val
        · subst x
          obtain rfl := only hy (adj hxy)
          simpa [g, hba] using hwout hxy
        · by_cases hya : y = a.val
          · subst y
            obtain rfl := only hx (adj hxy).symm
            simpa [g, hba] using hwin hxy
          · simpa [g, hxa, hya] using hfadj x (mem_erase.mpr ⟨hxa, hx⟩)
              y (mem_erase.mpr ⟨hya, hy⟩) hxy
  have hconn : (G.induce ((univ : Finset (Fin k)) : Set (Fin k))).Connected := by
    rw [coe_univ]
    exact ht.2.connected.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
  obtain ⟨f, hf, _, hpres⟩ := embed univ hconn
  exact ⟨f, fun _ _ => hf (mem_univ _) (mem_univ _),
    fun a b => hpres a (mem_univ _) b (mem_univ _)⟩

private theorem fromRel_swap {V : Type} (r : V → V → Prop) :
    SimpleGraph.fromRel (fun a b => r b a) = SimpleGraph.fromRel r := by
  ext a b
  simp [SimpleGraph.fromRel_adj, or_comm]

private theorem directed_path_of_reverse {k : ℕ} {T : Digraph (Fin k)}
    (σ : Equiv.Perm (Fin k)) (hσ : ∀ a b, T.Adj b a → (σ b).val = (σ a).val + 1) :
    ∃ ρ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (ρ b).val = (ρ a).val + 1 := by
  refine ⟨σ.trans Fin.revPerm, ?_⟩
  intro a b h
  have he := hσ b a h
  have ha := (σ a).isLt
  have hb := (σ b).isLt
  change k - ((σ b).val + 1) = k - ((σ a).val + 1) + 1
  omega

/-- The antidirected family on hosts having no induced high-semidegree subdigraph. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    (¬ ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S,
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D.Adj v w).card ∧
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D.Adj w v).card) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
      (¬ ((∃ r, ∀ v, Relation.ReflTransGen T.Adj r v) ∨
          (∃ r, ∀ v, Relation.ReflTransGen T.Adj v r))) →
      (univ.sup fun v => (univ.filter fun w => T.Adj w v).card) ≤
        (univ.sup fun v => (univ.filter fun w => T.Adj v w).card) →
      (∀ a b c, T.Adj a b → ¬ T.Adj b c) → ContainsSubdigraph D T

/-- Trees having a directed two-edge path on hosts with no such subdigraph. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    (¬ ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S,
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D.Adj v w).card ∧
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D.Adj w v).card) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
      (¬ ((∃ r, ∀ v, Relation.ReflTransGen T.Adj r v) ∨
          (∃ r, ∀ v, Relation.ReflTransGen T.Adj v r))) →
      (univ.sup fun v => (univ.filter fun w => T.Adj w v).card) ≤
        (univ.sup fun v => (univ.filter fun w => T.Adj v w).card) →
      (∃ a b c, T.Adj a b ∧ T.Adj b c) → ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.H2 := by
  classical
  intro hanti hmix k hk V _ D hχ T ht hp hr
  by_cases hcore : ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S,
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D.Adj v w).card ∧
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D.Adj w v).card
  · obtain ⟨S, hS, hdeg⟩ := hcore
    exact embed_tree_of_semidegree D T ht S hS hdeg
  have finish (D' : Digraph V) (χ' : ((2 * k - 2 : ℕ) : ℕ∞) ≤
      (SimpleGraph.fromRel D'.Adj).chromaticNumber)
      (hc' : ¬ ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S,
        k - 1 ≤ (S.filter fun w => w ≠ v ∧ D'.Adj v w).card ∧
        k - 1 ≤ (S.filter fun w => w ≠ v ∧ D'.Adj w v).card)
      (T' : Digraph (Fin k)) (ht' : IsOrientedTree T')
      (hp' : ¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T'.Adj a b → (σ b).val = (σ a).val + 1)
      (hr' : ¬ ((∃ r, ∀ v, Relation.ReflTransGen T'.Adj r v) ∨
          (∃ r, ∀ v, Relation.ReflTransGen T'.Adj v r)))
      (hd' : (univ.sup fun v => (univ.filter fun w => T'.Adj w v).card) ≤
        (univ.sup fun v => (univ.filter fun w => T'.Adj v w).card)) : ContainsSubdigraph D' T' := by
    by_cases hm : ∃ a b c, T'.Adj a b ∧ T'.Adj b c
    · exact hmix k hk V D' χ' hc' T' ht' hp' hr' hd' hm
    · exact hanti k hk V D' χ' hc' T' ht' hp' hr' hd' (fun a b c hab hbc => hm ⟨a, b, c, hab, hbc⟩)
  by_cases hd : (univ.sup fun v => (univ.filter fun w => T.Adj w v).card) ≤
      (univ.sup fun v => (univ.filter fun w => T.Adj v w).card)
  · exact finish D hχ hcore T ht hp hr hd
  let D' : Digraph V := ⟨fun a b => D.Adj b a⟩
  let T' : Digraph (Fin k) := ⟨fun a b => T.Adj b a⟩
  have χ' : ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D'.Adj).chromaticNumber := by
    simpa [D', fromRel_swap] using hχ
  have ht' : IsOrientedTree T' := by
    refine ⟨fun a b h => ht.1 b a h, ?_⟩
    change (SimpleGraph.fromRel (fun a b => T.Adj b a)).IsTree
    rw [fromRel_swap]
    exact ht.2
  have hc' : ¬ ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S,
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D'.Adj v w).card ∧
      k - 1 ≤ (S.filter fun w => w ≠ v ∧ D'.Adj w v).card := by
    rintro ⟨S, hS, hdeg⟩
    exact hcore ⟨S, hS, fun v hv => (hdeg v hv).symm⟩
  have hp' : ¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T'.Adj a b → (σ b).val = (σ a).val + 1 := by
    rintro ⟨σ, hσ⟩
    exact hp (directed_path_of_reverse σ hσ)
  have hr' : ¬ ((∃ r, ∀ v, Relation.ReflTransGen T'.Adj r v) ∨
      (∃ r, ∀ v, Relation.ReflTransGen T'.Adj v r)) := by
    intro h
    apply hr
    rcases h with ⟨r, h⟩ | ⟨r, h⟩
    · exact Or.inr ⟨r, fun v => (Relation.reflTransGen_swap.mp (h v))⟩
    · exact Or.inl ⟨r, fun v => (Relation.reflTransGen_swap.mp (h v))⟩
  obtain ⟨f, hf, h⟩ := finish D' χ' hc' T' ht' hp' hr' (le_of_not_ge hd)
  exact ⟨f, hf, fun a b hab => h b a hab⟩

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H2_R1
