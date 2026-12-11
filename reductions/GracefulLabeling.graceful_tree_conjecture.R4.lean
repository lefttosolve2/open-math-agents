import FormalConjectures.Wikipedia.GracefulLabeling

-- Reduction GracefulLabeling.graceful_tree_conjecture.R4 of Graceful Tree Conjecture
-- Credit: @meat-daemon-404
-- Reduces arbitrary finite trees to canonical Fin n trees split into paths (deg <= 2), small branched trees (n <= 35), and large branched trees (n > 35).

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R4

open SimpleGraph

def IsGraceful {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  let m := T.edgeFinset.card
  ∃ f : V → ℕ,
    Function.Injective f ∧
    (∀ v, f v ≤ m) ∧
    T.edgeFinset.image (fun e =>
      e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
              fun u v => by
                show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m

private lemma isGraceful_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    {U : SimpleGraph W} [DecidableRel U.Adj]
    (e : T ≃g U) (hU : IsGraceful U) : IsGraceful T := by
  classical
  rcases hU with ⟨g, hginj, hgbound, hgimg⟩
  have hcard : T.edgeFinset.card = U.edgeFinset.card := by
    refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_edgeFinset] at hx ⊢
      induction x using Sym2.ind with
      | _ u v =>
        simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr hx
    · intro x _ y _ hxy
      exact Sym2.map.injective e.injective hxy
    · intro y hy
      rw [SimpleGraph.mem_edgeFinset] at hy
      refine ⟨Sym2.map e.symm y, ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        induction y using Sym2.ind with
        | _ u v =>
          simpa [SimpleGraph.mem_edgeSet] using e.symm.map_rel_iff.mpr hy
      · simp [Sym2.map_map]
  refine ⟨g ∘ e, hginj.comp e.injective, ?_, ?_⟩
  · intro v
    rw [hcard]
    exact hgbound (e v)
  · rw [hcard, ← hgimg]
    ext k
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Sym2.map e x, ?_, ?_⟩
      · induction x using Sym2.ind with
        | _ u v =>
          simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr hx
      · induction x using Sym2.ind with
        | _ u v => rfl
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Sym2.map e.symm y, ?_, ?_⟩
      · induction y using Sym2.ind with
        | _ u v =>
          simpa [SimpleGraph.mem_edgeSet] using e.symm.map_rel_iff.mpr hy
      · induction y using Sym2.ind with
        | _ u v =>
          simp [Function.comp]

-- H1: Every path tree on Fin n (maximum degree <= 2) admits a graceful labeling (Rosa 1967).
def H1 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
    T.IsTree → (∀ v : Fin n, T.degree v ≤ 2) → IsGraceful T

-- H2: Every branched tree on Fin n with n <= 35 admits a graceful labeling (Fang 2010).
def H2 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
    T.IsTree → (∃ v : Fin n, 3 ≤ T.degree v) → n ≤ 35 → IsGraceful T

-- H3: Every branched tree on Fin n with n > 35 admits a graceful labeling.
def H3 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
    T.IsTree → (∃ v : Fin n, 3 ≤ T.degree v) → 35 < n → IsGraceful T

theorem main : H1 → H2 → H3 → type_of% @GracefulLabeling.graceful_tree_conjecture := by
  intro h1 h2 h3 V _ _ T _ hT
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let U : SimpleGraph (Fin (Fintype.card V)) := T.map eV.toEmbedding
  let e : T ≃g U := SimpleGraph.Iso.map eV T
  have hUtree : U.IsTree := e.isTree_iff.mp hT
  have hU : IsGraceful U := by
    by_cases hbranch : ∃ v : Fin (Fintype.card V), 3 ≤ U.degree v
    · by_cases hsmall : Fintype.card V ≤ 35
      · exact h2 (Fintype.card V) U hUtree hbranch hsmall
      · exact h3 (Fintype.card V) U hUtree hbranch (Nat.lt_of_not_ge hsmall)
    · push Not at hbranch
      have hdeg : ∀ v : Fin (Fintype.card V), U.degree v ≤ 2 := fun v => by
        have := hbranch v
        omega
      exact h1 (Fintype.card V) U hUtree hdeg
  exact isGraceful_of_iso e hU

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R4
