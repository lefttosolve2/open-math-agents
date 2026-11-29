import OMAStatements.S_mo_95849
import Mathlib

open Finset Polynomial SimpleGraph

namespace OMA

open OMA.S_mo_95849

theorem m95849_walk {V β : Type*} {G : SimpleGraph V} (f : V → β)
    (hf : ∀ u v, G.Adj u v → f u = f v) {v w : V} (p : G.Walk v w) : f v = f w := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hf _ _ h).trans ih

theorem m95849_card_fun {n t : ℕ} (E : Finset (Sym2 (Fin n))) :
    Nat.card {f : Fin n → Fin t // ∀ u v : Fin n,
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Adj u v → f u = f v}
      = t ^ components E := by
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have e : (G.ConnectedComponent → Fin t) ≃
      {f : Fin n → Fin t // ∀ u v : Fin n, G.Adj u v → f u = f v} :=
    { toFun := fun g => ⟨fun v => g (G.connectedComponentMk v), fun u v h =>
        congrArg g (SimpleGraph.ConnectedComponent.eq.mpr h.reachable)⟩
      invFun := fun f => SimpleGraph.ConnectedComponent.lift f.1
        (fun v w p _ => m95849_walk f.1 f.2 p)
      left_inv := by
        intro g
        funext C
        induction C using SimpleGraph.ConnectedComponent.ind with
        | h v => rfl
      right_inv := by
        intro f
        rfl }
  rw [← Nat.card_congr e, Nat.card_fun]
  simp [components, G]

theorem m95849_sub_mono_iff {n t : ℕ} (E : Finset (Sym2 (Fin n))) (hE : E ⊆ pairs n)
    (f : Fin n → Fin t) :
    E ⊆ monochromatic f ↔ ∀ u v : Fin n,
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Adj u v → f u = f v := by
  constructor
  · intro h u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    have := h (Finset.mem_coe.mp huv.1)
    simp only [monochromatic, Finset.mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff] at this
    exact this.2
  · intro h e he
    induction e using Sym2.ind with
    | h u v =>
      have hp := hE he
      simp only [monochromatic, Finset.mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff]
      refine ⟨hp, h u v ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨Finset.mem_coe.mpr he, ?_⟩
      simpa [pairs] using hp

theorem m95849_colourTotal (n m t : ℕ) :
    colourTotal n m t = ∑ E ∈ samples n m, t ^ components E := by
  classical
  unfold colourTotal
  have h1 : ∀ f : Fin n → Fin t, (monochromatic f).card.choose m
      = ∑ E ∈ samples n m, if E ⊆ monochromatic f then 1 else 0 := by
    intro f
    rw [← Finset.card_powersetCard, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext E
    simp only [Finset.mem_powersetCard, Finset.mem_filter, samples]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (Finset.filter_subset _ _), h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun E hE => ?_)
  have hE' : E ⊆ pairs n := (Finset.mem_powersetCard.mp hE).1
  rw [Finset.sum_boole, Nat.cast_id, ← m95849_card_fun E,
    ← Nat.card_congr (Equiv.subtypeEquivRight (fun f => m95849_sub_mono_iff E hE' f)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem m95849_comp_le {n : ℕ} (E : Finset (Sym2 (Fin n))) : components E ≤ n := by
  unfold components
  have := Nat.card_le_card_of_surjective
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).connectedComponentMk
    (fun C => SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) C)
  simpa using this

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_95849.main := by
  intro n m c _
  classical
  set P : Polynomial ℚ := ∑ E ∈ OMA.S_mo_95849.samples n m,
    (Polynomial.X : Polynomial ℚ) ^ OMA.S_mo_95849.components E with hPdef
  have hdeg : P.degree < ((Finset.range (n + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le
      (Polynomial.natDegree_sum_le_of_forall_le (n := n) _ _ (fun E _ => ?_))) ?_
    · rw [Polynomial.natDegree_X_pow]; exact OMA.m95849_comp_le E
    · exact_mod_cast Nat.lt_succ_self n
  have hP : OMA.S_mo_95849.distribution n m = P := by
    unfold OMA.S_mo_95849.distribution
    symm
    apply Lagrange.eq_interpolate_of_eval_eq
    · intro a _ b _ h; exact Nat.cast_injective h
    · exact hdeg
    · intro t _
      simp only [OMA.m95849_colourTotal, P, Polynomial.eval_finsetSum, Polynomial.eval_pow,
        Polynomial.eval_X, Nat.cast_sum, Nat.cast_pow]
  have hcoeff : P.coeff c =
      (((OMA.S_mo_95849.samples n m).filter fun E => OMA.S_mo_95849.components E = c).card : ℚ) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    rw [Finset.sum_boole]
    congr 2
    ext E
    simp [eq_comm]
  have hcard : ((OMA.S_mo_95849.samples n m).card : ℚ) = ((n.choose 2).choose m : ℚ) := by
    unfold OMA.S_mo_95849.samples OMA.S_mo_95849.pairs
    rw [Finset.card_powersetCard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  unfold OMA.S_mo_95849.componentProbability
  rw [hP, hcoeff, hcard]
