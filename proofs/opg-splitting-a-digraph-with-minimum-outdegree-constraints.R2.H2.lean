import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2
import Mathlib

/-!
# Proof of opg-splitting-a-digraph-with-minimum-outdegree-constraints.R2.H2

We prove that if `F(2, 2)` exists then `F(d, d)` exists for every `d : ℕ`, following the
neighborhood-splitting amplification step of Christoph, Petrova, and Steiner (arXiv:2310.08449).

Specifically, for any `d ≥ 1`, if `F(d, d)` holds with outdegree bound `f`, then `F(d * d, d * d)`
holds with outdegree bound `f * f`: given a loopless digraph `D` on `V` with minimum outdegree
at least `f * f`, we partition `f * f` out-neighbors of each vertex `v` into `f` disjoint blocks
of size `f`, introduce an intermediate vertex `(v, j)` for each block `j : Fin f`, and form a
bipartite loopless digraph `D'` on `V ⊕ (V × Fin f)` of minimum outdegree at least `f`.
Applying `F(d, d)` to `D'` yields a bipartition whose restriction to `V` is nonempty on both
sides and has induced minimum outdegree at least `d * d` on both sides.

Iterating this squaring step from `d = 2` yields `F(2 ^ (2 ^ k), 2 ^ (2 ^ k))` for all `k`,
and monotonicity in `d` gives `F(d, d)` for every `d : ℕ`.
-/

namespace OMA.Proof_opg_splitting_R2_H2

private def HasSplit (d : ℕ) : Prop :=
  ∃ f : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) → (∀ v, f ≤ (Finset.univ.filter (fun w => D.Adj v w)).card) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

private lemma hasSplit_mono {d1 d2 : ℕ} (hle : d1 ≤ d2) (h : HasSplit d2) : HasSplit d1 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun V _ _ _ D _ hloop hdeg => ?_⟩
  obtain ⟨A, hA, hAc, h1, h2⟩ := hf V D hloop hdeg
  exact ⟨A, hA, hAc, fun v hv => le_trans hle (h1 v hv), fun v hv => le_trans hle (h2 v hv)⟩

private lemma hasSplit_sq {d : ℕ} (hd : 1 ≤ d) (h : HasSplit d) : HasSplit (d * d) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f * f, ?_⟩
  intro V _ _ _ D _ _ hdeg
  classical
  have hg_ex : ∀ v : V, ∃ g : Fin f × Fin f → V,
      Function.Injective g ∧ ∀ p, D.Adj v (g p) := by
    intro v
    let N : Finset V := Finset.univ.filter (fun w => D.Adj v w)
    have hcard : f * f ≤ N.card := hdeg v
    let eN : ↥N ≃ Fin N.card := (Fintype.equivFin ↥N).trans (finCongr (Fintype.card_coe N))
    let g : Fin f × Fin f → V := fun p =>
      (eN.symm (Fin.castLE hcard (finProdFinEquiv p))).1
    refine ⟨g, ?_, ?_⟩
    · intro p q hpq
      have hsub : eN.symm (Fin.castLE hcard (finProdFinEquiv p)) =
          eN.symm (Fin.castLE hcard (finProdFinEquiv q)) := Subtype.ext hpq
      have hfin : Fin.castLE hcard (finProdFinEquiv p) =
          Fin.castLE hcard (finProdFinEquiv q) := eN.symm.injective hsub
      have hval : finProdFinEquiv p = finProdFinEquiv q := Fin.castLE_injective hcard hfin
      exact finProdFinEquiv.injective hval
    · intro p
      have hmem : g p ∈ N := (eN.symm (Fin.castLE hcard (finProdFinEquiv p))).2
      exact (Finset.mem_filter.mp hmem).2
  choose g hg_inj hg_adj using hg_ex
  let V' : Type := V ⊕ (V × Fin f)
  have : Nonempty V' := ⟨Sum.inl (Classical.arbitrary V)⟩
  let adj' : V' → V' → Prop := fun x y =>
    match x, y with
    | Sum.inl v, Sum.inr p => p.1 = v
    | Sum.inr p, Sum.inl u => ∃ l : Fin f, g p.1 (p.2, l) = u
    | _, _ => False
  let D' : Digraph V' := { Adj := adj' }
  have hloop' : ∀ x : V', ¬ D'.Adj x x := by
    intro x
    cases x with
    | inl v => exact id
    | inr p => exact id
  have hdeg' : ∀ x : V', f ≤ (Finset.univ.filter (fun y => D'.Adj x y)).card := by
    intro x
    cases x with
    | inl v =>
      let im : Finset V' := Finset.univ.image (fun j : Fin f => Sum.inr (v, j))
      have hsub : im ⊆ Finset.univ.filter (fun y => D'.Adj (Sum.inl v) y) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hcard : im.card = f := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro j1 j2 heq
          have h1 := Sum.inr.inj heq
          exact (Prod.mk.inj h1).2
      exact hcard.symm.le.trans (Finset.card_le_card hsub)
    | inr p =>
      rcases p with ⟨v, j⟩
      let im : Finset V' := Finset.univ.image (fun l : Fin f => Sum.inl (g v (j, l)))
      have hsub : im ⊆ Finset.univ.filter (fun y => D'.Adj (Sum.inr (v, j)) y) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, rfl⟩⟩
      have hcard : im.card = f := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro l1 l2 heq
          have h1 : g v (j, l1) = g v (j, l2) := Sum.inl.inj heq
          exact (Prod.mk.inj (hg_inj v h1)).2
      exact hcard.symm.le.trans (Finset.card_le_card hsub)
  obtain ⟨A', hA'ne, hA'cne, hA'deg, hA'cdeg⟩ := hf V' D' hloop' hdeg'
  have extract : ∀ S' : Finset V', S'.Nonempty →
      (∀ x ∈ S', d ≤ (S'.filter (fun y => D'.Adj x y)).card) →
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ S')
      S.Nonempty ∧ ∀ v ∈ S, d * d ≤ (S.filter (fun w => D.Adj v w)).card := by
    intro S' hS'ne hS'deg
    dsimp only
    let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ S')
    constructor
    · obtain ⟨x, hx⟩ := hS'ne
      cases x with
      | inl v =>
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩⟩
      | inr p =>
        have hpos : 0 < (S'.filter (fun y => D'.Adj (Sum.inr p) y)).card :=
          lt_of_lt_of_le (by omega) (hS'deg (Sum.inr p) hx)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hyS', hadj⟩ := Finset.mem_filter.mp hy
        cases y with
        | inl u =>
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hyS'⟩⟩
        | inr q =>
          exact False.elim hadj
    · intro v hvS
      have hvS' : Sum.inl v ∈ S' := (Finset.mem_filter.mp hvS).2
      let J : Finset (Fin f) := Finset.univ.filter (fun j => Sum.inr (v, j) ∈ S')
      have hJ : d ≤ J.card := by
        have hsub : S'.filter (fun y => D'.Adj (Sum.inl v) y) ⊆
            J.image (fun j => Sum.inr (v, j)) := by
          intro y hy
          obtain ⟨hyS', hadj⟩ := Finset.mem_filter.mp hy
          cases y with
          | inl u => exact False.elim hadj
          | inr p =>
            rcases p with ⟨w, j⟩
            change w = v at hadj
            subst hadj
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyS'⟩, rfl⟩
        exact (hS'deg (Sum.inl v) hvS').trans
          ((Finset.card_le_card hsub).trans Finset.card_image_le)
      let L (j : Fin f) : Finset (Fin f) :=
        Finset.univ.filter (fun l => Sum.inl (g v (j, l)) ∈ S')
      have hL : ∀ j ∈ J, d ≤ (L j).card := by
        intro j hj
        have hpS' : Sum.inr (v, j) ∈ S' := (Finset.mem_filter.mp hj).2
        have hsub : S'.filter (fun y => D'.Adj (Sum.inr (v, j)) y) ⊆
            (L j).image (fun l => Sum.inl (g v (j, l))) := by
          intro y hy
          obtain ⟨hyS', hadj⟩ := Finset.mem_filter.mp hy
          cases y with
          | inl u =>
            rcases hadj with ⟨l, rfl⟩
            exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hyS'⟩, rfl⟩
          | inr q => exact False.elim hadj
        exact (hS'deg (Sum.inr (v, j)) hpS').trans
          ((Finset.card_le_card hsub).trans Finset.card_image_le)
      let P : Finset (Σ _ : Fin f, Fin f) := J.sigma L
      have hPcard : d * d ≤ P.card := by
        rw [Finset.card_sigma]
        calc
          d * d ≤ J.card * d := Nat.mul_le_mul_right d hJ
          _ = ∑ _j ∈ J, d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ j ∈ J, (L j).card := Finset.sum_le_sum hL
      have hPle : P.card ≤ (S.filter (fun w => D.Adj v w)).card := by
        refine Finset.card_le_card_of_injOn (fun p => g v (p.1, p.2)) ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_sigma] at hp
          have hl : Sum.inl (g v (p.1, p.2)) ∈ S' := (Finset.mem_filter.mp hp.2).2
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, hg_adj v (p.1, p.2)⟩
        · intro p1 _ p2 _ heq
          have hpair := hg_inj v heq
          rcases p1 with ⟨j1, l1⟩
          rcases p2 with ⟨j2, l2⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          rfl
      exact hPcard.trans hPle
  let A : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ A')
  have hAc_eq : Aᶜ = Finset.univ.filter (fun v => Sum.inl v ∈ A'ᶜ) := by
    ext v
    simp [A]
  obtain ⟨hAne, hAdeg⟩ := extract A' hA'ne hA'deg
  obtain ⟨hAcne, hAcdeg⟩ := extract A'ᶜ hA'cne hA'cdeg
  refine ⟨A, hAne, ?_, hAdeg, ?_⟩
  · rwa [hAc_eq]
  · rw [hAc_eq]
    exact hAcdeg

private lemma hasSplit_tower (h2 : HasSplit 2) : ∀ k : ℕ, HasSplit (2 ^ (2 ^ k)) := by
  intro k
  induction k with
  | zero =>
    simpa using h2
  | succ k ih =>
    have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [pow_succ, mul_two, pow_add]
    rw [hpow]
    exact hasSplit_sq (Nat.one_le_pow _ _ (by omega)) ih

private theorem h2_proof : OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2.H2 := by
  intro h2 d
  have hd : d ≤ 2 ^ (2 ^ d) := by
    have h1 : d ≤ 2 ^ d := le_of_lt Nat.lt_two_pow_self
    have h2' : 2 ^ d ≤ 2 ^ (2 ^ d) := Nat.pow_le_pow_right (by omega) h1
    exact h1.trans h2'
  exact hasSplit_mono hd (hasSplit_tower h2 d)

end OMA.Proof_opg_splitting_R2_H2

theorem OMA.solution : OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2.H2 :=
  OMA.Proof_opg_splitting_R2_H2.h2_proof
