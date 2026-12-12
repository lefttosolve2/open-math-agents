import FormalConjectures.Wikipedia.GracefulLabeling

/-!
Reduction of `GracefulLabeling.graceful_tree_conjecture`:
1. Unconditionally discharges trees with at most one vertex (`|V| ≤ 1`).
2. Transfers any finite tree across arbitrary universes to a canonical tree on `Fin n`,
   splitting `2 ≤ n ≤ 35` (`H1`) from `36 ≤ n` (`H2`).
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R4

open SimpleGraph

/-- Graceful tree conjecture on canonical vertex sets `Fin n` for `2 ≤ n ≤ 35`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → n ≤ 35 →
    ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
      let m := T.edgeFinset.card
      ∃ f : Fin n → ℕ,
        Function.Injective f ∧
        (∀ v, f v ≤ m) ∧
        T.edgeFinset.image (fun e =>
          e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                  fun u v => by
                    show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                    rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m

/-- Graceful tree conjecture on canonical vertex sets `Fin n` for `36 ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 36 ≤ n →
    ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
      let m := T.edgeFinset.card
      ∃ f : Fin n → ℕ,
        Function.Injective f ∧
        (∀ v, f v ≤ m) ∧
        T.edgeFinset.image (fun e =>
          e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                  fun u v => by
                    show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                    rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m

theorem main : H1 → H2 → type_of% @GracefulLabeling.graceful_tree_conjecture := by
  intro h1 h2 V _ _ T _ hT
  classical
  let n := Fintype.card V
  by_cases hn1 : n ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    have hedge : T.edgeFinset = ∅ := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ u v =>
        intro huv
        exact T.ne_of_adj huv (Subsingleton.elim u v)
    refine ⟨fun _ => 0, fun u v _ => Subsingleton.elim u v, fun _ => Nat.zero_le _, ?_⟩
    simp [hedge]
  · let e : V ≃ Fin n := Fintype.equivFin V
    let T' : SimpleGraph (Fin n) := T.comap e.symm
    let iso : T ≃g T' :=
      { toEquiv := e
        map_rel_iff' := by
          intro u v
          simp [T', SimpleGraph.comap_adj] }
    have hT' : T'.IsTree := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine ⟨SimpleGraph.Connected.mk fun a b => ?_, ?_⟩
      · obtain ⟨w⟩ := hT.connected (e.symm a) (e.symm b)
        exact ⟨(w.map iso.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩
      · intro v p hp
        exact hT.isAcyclic (p.map iso.symm.toHom) (hp.map iso.symm.injective)
    have hsol :
        let m' := T'.edgeFinset.card
        ∃ f' : Fin n → ℕ,
          Function.Injective f' ∧
          (∀ v, f' v ≤ m') ∧
          T'.edgeFinset.image (fun ed =>
            ed.lift ⟨fun u v => Int.natAbs ((f' u : ℤ) - (f' v : ℤ)),
                    fun u v => by
                      show ((f' u : ℤ) - f' v).natAbs = ((f' v : ℤ) - f' u).natAbs
                      rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m' := by
      by_cases h35 : n ≤ 35
      · exact h1 n (by omega) h35 T' hT'
      · exact h2 n (by omega) T' hT'
    obtain ⟨f', hf'inj, hf'le, hf'img⟩ := hsol
    let emb : Sym2 V ↪ Sym2 (Fin n) := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
    have hedge_eq : T'.edgeFinset = T.edgeFinset.map emb := by
      ext ed
      induction ed using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map, emb, Function.Embedding.coeFn_mk,
          SimpleGraph.mem_edgeSet]
        constructor
        · intro hab
          refine ⟨s(e.symm a, e.symm b), hab, ?_⟩
          simp
        · rintro ⟨ed0, hed0, hEq⟩
          induction ed0 using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [T', SimpleGraph.comap_adj] using hed0
            · simpa [T', SimpleGraph.comap_adj] using hed0.symm
    have hcard_eq : T'.edgeFinset.card = T.edgeFinset.card := by
      rw [hedge_eq, Finset.card_map]
    refine ⟨f' ∘ e, hf'inj.comp e.injective, fun v => hcard_eq ▸ hf'le (e v), ?_⟩
    rw [← hcard_eq, ← hf'img, hedge_eq]
    ext d
    simp only [Finset.mem_image, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨ed, hed, rfl⟩
      refine ⟨Sym2.map e ed, ⟨ed, hed, rfl⟩, ?_⟩
      induction ed using Sym2.ind with
      | _ u v => rfl
    · rintro ⟨_, ⟨ed, hed, rfl⟩, rfl⟩
      refine ⟨ed, hed, ?_⟩
      induction ed using Sym2.ind with
      | _ u v => rfl

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R4
