import OMAReductions.R_opg_linial_berge_path_partition_duality_R3

-- Reduction opg-linial-berge-path-partition-duality.R3.H2.R1 of step opg-linial-berge-path-partition-duality.R3.H2
-- Credit: @para1lel

namespace OMA.R_opg_linial_berge_path_partition_duality_R3_H2_R1

open OMA.S_opg_linial_berge_path_partition_duality

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d155d817ff5a3de22c260c640c164400c2e78bd4/proofs/opg-directed-cycle-of-length-twice-the-minimum-outdegree.R1.H1.lean#L18-L43 (via LTS Wiki)
private lemma insert_path {V : Type} (R : V → V → Prop) (a : V) : ∀ l : List V, List.IsChain R l →
    (∀ x ∈ l, R a x ∨ R x a) →
    ∃ l' : List V, List.IsChain R l' ∧ l'.Perm (a :: l) ∧
      (l'.head? = some a ∨ l'.head? = l.head?) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨[a], List.isChain_singleton a, List.Perm.refl _, Or.inl rfl⟩
  | cons b t ih =>
    intro hl hab
    rcases hab b List.mem_cons_self with h | h
    · refine ⟨a :: b :: t, ?_, List.Perm.refl _, Or.inl rfl⟩
      exact List.isChain_cons_cons.2 ⟨h, hl⟩
    · have hl' := List.isChain_cons.1 hl
      obtain ⟨l'', hc, hp, hh⟩ := ih hl'.2 (fun x hx => hab x (List.mem_cons_of_mem b hx))
      refine ⟨b :: l'', ?_, ?_, Or.inr rfl⟩
      · refine List.isChain_cons.2 ⟨?_, hc⟩
        intro y hy
        rcases hh with hh | hh
        · rw [hh, Option.mem_some_iff] at hy
          subst hy
          exact h
        · rw [hh] at hy
          exact hl'.1 y hy
      · exact (hp.cons b).trans (List.Perm.swap a b t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d155d817ff5a3de22c260c640c164400c2e78bd4/proofs/opg-directed-cycle-of-length-twice-the-minimum-outdegree.R1.H1.lean#L45-L61 (via LTS Wiki)
private lemma ham_path {V : Type} (R : V → V → Prop) (htour : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∀ L : List V, L.Nodup → ∃ l : List V, List.IsChain R l ∧ l.Perm L := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨[], List.isChain_nil, List.Perm.refl _⟩
  | cons x L ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨l, hc, hp⟩ := ih hnd.2
    have hx : ∀ y ∈ l, R x y ∨ R y x := by
      intro y hy
      have hyL : y ∈ L := hp.subset hy
      exact htour x y (fun hxy => hnd.1 (hxy ▸ hyL))
    obtain ⟨l', hc', hp', -⟩ := insert_path R x l hc hx
    exact ⟨l', hc', hp'.trans (hp.cons x)⟩

private lemma nonadjacent_of_no_hamiltonian {V : Type} [Fintype V] (D : Digraph V)
    (hV : 0 < Fintype.card V)
    (hham : ¬ ∃ l : ℕ, ∃ q : Fin (l + 1) → V,
      IsDirectedPath D q ∧ l + 1 = Fintype.card V) :
    ∃ x y : V, x ≠ y ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x := by
  classical
  by_contra! hn
  apply hham
  have htour (x y : V) (hxy : x ≠ y) : D.Adj x y ∨ D.Adj y x := by
    by_cases h : D.Adj x y
    · exact Or.inl h
    · exact Or.inr (hn x y hxy h)
  obtain ⟨L, hchain, hperm⟩ := ham_path D.Adj htour (Finset.univ : Finset V).toList
    (Finset.nodup_toList _)
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  let l := Fintype.card V - 1
  have hl : l + 1 = Fintype.card V := by dsimp [l]; omega
  refine ⟨l, fun i => L[i.val]'(by omega), ⟨?_, ?_⟩, hl⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  · intro i
    exact (List.isChain_iff_getElem.mp hchain) i.val (by omega)

/-- Use a single shared color on a nonadjacent pair and distinct colors on the other vertices. -/
private lemma extra_vertex_coloring {V : Type} [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v) {k : ℕ} (hk : 0 < k) (hcard : k < Fintype.card V)
    {x y : V} (hxy : x ≠ y) (hno : ¬ D.Adj x y) (hon : ¬ D.Adj y x) :
    ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧ S.card = k + 1 := by
  classical
  obtain ⟨S, hpair, _, hS⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({x, y} : Finset V)) (n := k + 1)
    (by simpa [hxy] using (show 2 ≤ k + 1 by omega)) (by simpa using Nat.succ_le_of_lt hcard)
  have hx : x ∈ S := hpair (by simp)
  have hy : y ∈ S := hpair (by simp)
  have hU : Fintype.card ↥(S.erase y) = k := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hy, hS, Nat.add_sub_cancel]
  let e := Fintype.equivFinOfCardEq hU
  let merge (v : V) := if v = y then x else v
  have hmerge (v : V) (hv : v ∈ S) : merge v ∈ S.erase y := by
    by_cases h : v = y
    · simp [merge, h, hxy, hx]
    · simp [merge, h, hv]
  let c (v : V) : Fin k := if h : merge v ∈ S.erase y then e ⟨merge v, h⟩ else ⟨0, hk⟩
  refine ⟨S, c, ?_, hS⟩
  intro u hu v hv huv heq
  have he : merge u = merge v := by
    simpa only [c, dif_pos (hmerge u hu), dif_pos (hmerge v hv), e.injective.eq_iff,
      Subtype.mk.injEq] using heq
  by_cases hu' : u = y <;> by_cases hv' : v = y
  · exact hloop y (by simpa [hu', hv'] using huv)
  · have hxv : x = v := by simpa [merge, hu', hv'] using he
    exact hon (by simpa [hu', ← hxv] using huv)
  · have hux : u = x := by simpa [merge, hu', hv'] using he
    exact hno (by simpa [hux, hv'] using huv)
  · have huv' : u = v := by simpa [merge, hu', hv'] using he
    exact hloop v (by simpa [huv'] using huv)

/-- A spanning path with one vertex omitted extends to a partition by adding a singleton. -/
private lemma near_hamiltonian_solution {V : Type} [Fintype V] (D : Digraph V)
    {k l : ℕ} (q : Fin (l + 1) → V)
    (hq : IsDirectedPath D q) (hl : l + 2 = Fintype.card V)
    (S : Finset V) (c : V → Fin k) (hc : IsProperOn D S c) (hS : S.card = k + 1) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! z : (Σ j, Fin (len j + 1)), p z.1 z.2 = v) ∧
      ∃ (T : Finset V) (d : V → Fin k), IsProperOn D T d ∧
        ∑ j, min (len j + 1) k ≤ T.card := by
  classical
  have hsurj : ¬ Function.Surjective q := by
    intro h
    have hle := Fintype.card_le_of_surjective q h
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨a, ha⟩ := not_forall.mp hsurj
  let len : Fin 2 → ℕ := Fin.cases l (fun _ => 0)
  let p : ∀ j : Fin 2, Fin (len j + 1) → V := Fin.cases q (fun _ _ => a)
  let f (z : Σ j : Fin 2, Fin (len j + 1)) := p z.1 z.2
  have hinj : Function.Injective f := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    revert u v
    fin_cases i <;> fin_cases j
    · intro u v huv
      have huv' := hq.1 (show q u = q v from huv)
      exact congrArg (Sigma.mk (0 : Fin 2)) huv'
    · exact fun u _ huv => (ha ⟨u, huv⟩).elim
    · exact fun _ v huv => (ha ⟨v, huv.symm⟩).elim
    · intro u v _
      have huv : (show Fin 1 from u) = (show Fin 1 from v) := Subsingleton.elim _ _
      exact congrArg (Sigma.mk (1 : Fin 2)) huv
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_two]
    change l + 1 + (0 + 1) = Fintype.card V
    omega⟩
  refine ⟨2, len, p, ?_, ?_, S, c, hc, ?_⟩
  · intro j
    fin_cases j
    · exact hq
    · change IsDirectedPath D (fun _ : Fin 1 => a)
      exact ⟨fun u v _ => @Subsingleton.elim (Fin 1) inferInstance u v, Fin.elim0⟩
  · intro v
    obtain ⟨z, hz⟩ := hf.surjective v
    exact ⟨z, hz, fun w hw => hinj (hw.trans hz.symm)⟩
  · rw [Fin.sum_univ_two, hS]
    change min (l + 1) k + min 1 k ≤ k + 1
    exact Nat.add_le_add (Nat.min_le_right _ _) (Nat.min_le_left _ _)

/-- The two-color case after removing paths that miss at most one vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V), (∀ v, ¬ D.Adj v v) →
    (∀ u v, D.Adj u v → ¬ D.Adj v u) → 3 < Fintype.card V →
    (∀ (l : ℕ) (q : Fin (l + 1) → V), Fintype.card V ≤ l + 2 → ¬ IsDirectedPath D q) →
    (¬ ∃ c : V → Fin 2, ∀ u v, (D.Adj u v ∨ D.Adj v u) → c u ≠ c v) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! z : (Σ j, Fin (len j + 1)), p z.1 z.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin 2), IsProperOn D S c ∧
        ∑ j, min (len j + 1) 2 ≤ S.card

/-- The acyclic case with at least three colors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V), (∀ v, ¬ D.Adj v v) →
    (∀ u v, D.Adj u v → ¬ D.Adj v u) → ∀ k : ℕ, 3 ≤ k → k + 1 < Fintype.card V →
    (∀ (l : ℕ) (q : Fin (l + 1) → V), Fintype.card V ≤ l + 2 → ¬ IsDirectedPath D q) →
    (¬ ∃ c : V → Fin k, ∀ u v, (D.Adj u v ∨ D.Adj v u) → c u ≠ c v) →
    (∀ v, ¬ Relation.TransGen D.Adj v v) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! z : (Σ j, Fin (len j + 1)), p z.1 z.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card

/-- The remaining cyclic case with at least three colors. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V), (∀ v, ¬ D.Adj v v) →
    (∀ u v, D.Adj u v → ¬ D.Adj v u) → ∀ k : ℕ, 3 ≤ k → k + 1 < Fintype.card V →
    (∀ (l : ℕ) (q : Fin (l + 1) → V), Fintype.card V ≤ l + 2 → ¬ IsDirectedPath D q) →
    (¬ ∃ c : V → Fin k, ∀ u v, (D.Adj u v ∨ D.Adj v u) → c u ≠ c v) →
    (∃ v, Relation.TransGen D.Adj v v) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! z : (Σ j, Fin (len j + 1)), p z.1 z.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card

theorem main : H1 → H2 → H3 → OMA.R_opg_linial_berge_path_partition_duality_R3.H2 := by
  classical
  intro two acyclic cyclic V _ D hloop hor k hk hcard hham hnocol
  obtain ⟨x, y, hxy, hno, hon⟩ := nonadjacent_of_no_hamiltonian D (by omega) hham
  obtain ⟨S, c, hc, hS⟩ := extra_vertex_coloring D hloop (by omega) hcard hxy hno hon
  have hsmall : k + 1 < Fintype.card V := by
    by_contra! h
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
    rw [huniv] at hc
    apply hnocol
    refine ⟨c, fun u v huv => ?_⟩
    rcases huv with huv | hvu
    · exact hc u (Finset.mem_univ _) v (Finset.mem_univ _) huv
    · exact (hc v (Finset.mem_univ _) u (Finset.mem_univ _) hvu).symm
  by_cases hnear : ∃ (l : ℕ) (q : Fin (l + 1) → V), l + 2 = Fintype.card V ∧ IsDirectedPath D q
  · obtain ⟨l, q, hl, hq⟩ := hnear
    exact near_hamiltonian_solution D q hq hl S c hc hS
  have hpaths (l : ℕ) (q : Fin (l + 1) → V) (hl : Fintype.card V ≤ l + 2)
      (hq : IsDirectedPath D q) : False := by
    have hi := Fintype.card_le_of_injective q hq.1
    rw [Fintype.card_fin] at hi
    by_cases he : l + 1 = Fintype.card V
    · exact hham ⟨l, q, hq, he⟩
    · exact hnear ⟨l, q, by omega, hq⟩
  by_cases he : k = 2
  · subst k
    exact two V D hloop hor hsmall hpaths hnocol
  · by_cases hcyc : ∃ v, Relation.TransGen D.Adj v v
    · exact cyclic V D hloop hor k (by omega) hsmall hpaths hnocol hcyc
    · exact acyclic V D hloop hor k (by omega) hsmall hpaths hnocol (fun v hv => hcyc ⟨v, hv⟩)

end OMA.R_opg_linial_berge_path_partition_duality_R3_H2_R1
