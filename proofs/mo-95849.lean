import OMAStatements.S_mo_95849
import Mathlib

open OMA.S_mo_95849
open Finset Polynomial SimpleGraph

/- TRUE. Count pairs (E, f) with E a sample, f : Fin n to Fin t, and every edge of E
monochromatic for f: summing over f gives colourTotal n m t; summing over E gives the sum of
t ^ (components E), since the f constant on every edge of E are exactly the functions of the
connected components. So colourTotal n m t is the value at t of the polynomial
P = sum over samples E of X ^ (components E), of degree at most n; Lagrange interpolation at the
n + 1 points 0, ..., n returns P itself, and the coefficient of X ^ c in P counts the samples with
c components. Finally the number of samples is choose (choose n 2) m. -/

lemma hv_walk {n t : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin t)
    (hf : ∀ v w, G.Adj v w → f v = f w) {v w : Fin n} (p : G.Walk v w) : f v = f w := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hf _ _ h).trans ih

lemma hv_count {n : ℕ} (t : ℕ) (E : Finset (Sym2 (Fin n))) (hE : E ⊆ pairs n) :
    (univ.filter (fun f : Fin n → Fin t => E ⊆ monochromatic f)).card = t ^ components E := by
  classical
  set G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) with hG
  have hiff : ∀ f : Fin n → Fin t, E ⊆ monochromatic f ↔ ∀ v w, G.Adj v w → f v = f w := by
    intro f
    constructor
    · intro h v w hvw
      rw [hG, SimpleGraph.fromEdgeSet_adj] at hvw
      have := h hvw.1
      simp only [monochromatic, mem_filter, Sym2.map_pair_eq, Sym2.mk_isDiag_iff] at this
      exact this.2
    · intro h e he
      simp only [monochromatic, mem_filter]
      refine ⟨hE he, ?_⟩
      induction e using Sym2.ind with
      | h v w =>
        rw [Sym2.map_pair_eq, Sym2.mk_isDiag_iff]
        by_cases hvw : v = w
        · rw [hvw]
        · apply h
          rw [hG, SimpleGraph.fromEdgeSet_adj]
          exact ⟨he, hvw⟩
  let e : {f : Fin n → Fin t // ∀ v w, G.Adj v w → f v = f w} ≃ (G.ConnectedComponent → Fin t) :=
    { toFun := fun f => SimpleGraph.ConnectedComponent.lift f.1 (fun v w p _ => hv_walk G f.1 f.2 p)
      invFun := fun g => ⟨fun v => g (G.connectedComponentMk v),
        fun v w h => congrArg g (SimpleGraph.ConnectedComponent.eq.2 h.reachable)⟩
      left_inv := fun f => rfl
      right_inv := fun g => by
        funext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h v => rfl }
  have h1 : (univ.filter (fun f : Fin n → Fin t => E ⊆ monochromatic f)).card =
      Nat.card {f : Fin n → Fin t // ∀ v w, G.Adj v w → f v = f w} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and]
    exact hiff f
  rw [h1, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

lemma hv_total (n m t : ℕ) :
    colourTotal n m t = ∑ E ∈ samples n m, t ^ components E := by
  classical
  unfold colourTotal
  have h1 : ∀ f : Fin n → Fin t, (monochromatic f).card.choose m =
      ∑ E ∈ samples n m, if E ⊆ monochromatic f then 1 else 0 := by
    intro f
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext E
    simp only [mem_powersetCard, samples, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (filter_subset _ _), h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
  rw [Finset.sum_congr rfl (fun f _ => h1 f), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E hE
  rw [← card_filter]
  have hE' : E ⊆ pairs n := (mem_powersetCard.1 hE).1
  exact hv_count t E hE'

lemma hv_comp_le {n : ℕ} (E : Finset (Sym2 (Fin n))) : components E ≤ n := by
  unfold components
  have := Nat.card_le_card_of_surjective
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).connectedComponentMk
    (by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩)
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_95849.main := by
  intro n m c _
  classical
  let P : ℚ[X] := ∑ E ∈ samples n m, X ^ components E
  have hdeg : P.degree < (range (n + 1)).card := by
    rw [card_range]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro E _
    simp only [degree_X_pow]
    exact_mod_cast Nat.lt_succ_of_le (hv_comp_le E)
  have heval : ∀ t : ℕ, P.eval (t : ℚ) = (colourTotal n m t : ℚ) := by
    intro t
    rw [hv_total, Nat.cast_sum]
    simp only [P, eval_finsetSum, eval_pow, eval_X, Nat.cast_pow]
  have hP : distribution n m = P := by
    unfold distribution
    rw [Lagrange.eq_interpolate (s := range (n + 1)) (v := fun t : ℕ => (t : ℚ))
      (Nat.cast_injective.injOn) hdeg]
    congr 1
    funext t
    exact (heval t).symm
  have hcoeff : P.coeff c = (((samples n m).filter fun E => components E = c).card : ℚ) := by
    simp only [P, finsetSum_coeff, coeff_X_pow]
    rw [card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro E _
    by_cases h : c = components E
    · simp [h]
    · have h' : ¬ components E = c := fun h'' => h h''.symm
      simp [h, h']
  have hcard : (samples n m).card = (n.choose 2).choose m := by
    unfold samples pairs
    rw [card_powersetCard, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  unfold componentProbability
  rw [hP, hcoeff, hcard]
