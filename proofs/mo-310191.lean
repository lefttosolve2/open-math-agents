import OMAStatements.S_mo_310191

/-!
# Proof of the independent-set formula for the Tutte polynomial

We prove the Fortuin–Kasteleyn identity expressing the random-cluster polynomial
`randomCluster G q v` as a sum over all `q`-colorings of `G` of `(1 + v)` raised
to the number of monochromatic non-independent pairs.
-/

namespace OMA.P_mo_310191

open scoped BigOperators
open OMA.S_mo_310191

private lemma not_independent_pair_iff {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    ¬ independent G {a, b} ↔ G.Adj a b := by
  constructor
  · intro h
    unfold independent at h
    push Not at h
    rcases h with ⟨x, hx, y, hy, hxy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (G.ne_of_adj hxy rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (G.ne_of_adj hxy rfl).elim
  · intro hab hind
    exact hind a (by simp) b (by simp) hab

private lemma monochromaticNonIndependentPairs_eq {n q : ℕ}
    (G : SimpleGraph (Fin n)) (c : Fin n → Fin q) :
    monochromaticNonIndependentPairs G c = (edges G).filter fun e => c e.1 = c e.2 := by
  ext e
  simp only [monochromaticNonIndependentPairs, edges, Finset.mem_filter, Finset.mem_univ,
    true_and, not_independent_pair_iff, and_assoc]

private lemma one_add_pow_card {α R : Type*} [DecidableEq α] [CommSemiring R]
    (S : Finset α) (v : R) :
    (1 + v) ^ S.card = ∑ F ∈ S.powerset, v ^ F.card := by
  calc
    (1 + v) ^ S.card = ∏ _ ∈ S, (v + 1) := by rw [add_comm, Finset.prod_const]
    _ = ∑ F ∈ S.powerset, (∏ _ ∈ F, v) * ∏ _ ∈ S \ F, (1 : R) := Finset.prod_add _ _ _
    _ = ∑ F ∈ S.powerset, v ^ F.card := by simp

private lemma powerset_filter_eq {α : Type*} [DecidableEq α]
    (E : Finset α) (P : α → Prop) [DecidablePred P] :
    (E.filter P).powerset = E.powerset.filter fun F => ∀ e ∈ F, P e := by
  ext F
  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff]
  exact ⟨fun h => ⟨fun e he => (h he).1, fun e he => (h he).2⟩,
    fun ⟨h1, h2⟩ e he => ⟨h1 he, h2 e he⟩⟩

private lemma eq_of_edgeGraph_reachable {n q : ℕ} {F : Finset (Fin n × Fin n)}
    {c : Fin n → Fin q} (hc : ∀ e ∈ F, c e.1 = c e.2)
    {u w : Fin n} (h : (edgeGraph F).Reachable u w) : c u = c w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b d hadj _ ih =>
    have hab : c a = c b := by
      rcases hadj.2 with h1 | h2
      · exact hc (a, b) h1
      · exact (hc (b, a) h2).symm
    exact hab.trans ih

private def locallyConstantEquiv {n q : ℕ} (F : Finset (Fin n × Fin n)) :
    {c : Fin n → Fin q // ∀ e ∈ F, c e.1 = c e.2} ≃
      ((edgeGraph F).ConnectedComponent → Fin q) where
  toFun c := Quot.lift c.1 fun _ _ h => eq_of_edgeGraph_reachable c.2 h
  invFun g := ⟨fun i => g ((edgeGraph F).connectedComponentMk i), by
    intro e he
    by_cases h : e.1 = e.2
    · rw [h]
    · have hadj : (edgeGraph F).Adj e.1 e.2 := ⟨h, Or.inl he⟩
      exact congrArg g (Quot.sound hadj.reachable)⟩
  left_inv c := by
    ext i
    rfl
  right_inv g := by
    funext x
    induction x using Quot.ind with
    | _ i => rfl

private lemma card_locally_constant {n q : ℕ} (F : Finset (Fin n × Fin n)) :
    (Finset.univ.filter fun c : Fin n → Fin q => ∀ e ∈ F, c e.1 = c e.2).card =
      q ^ Nat.card (edgeGraph F).ConnectedComponent := by
  classical
  let _ : Fintype (edgeGraph F).ConnectedComponent := Fintype.ofFinite _
  rw [← Fintype.card_subtype, Fintype.card_congr (locallyConstantEquiv F),
    Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

end OMA.P_mo_310191

open scoped BigOperators in
open OMA.S_mo_310191 OMA.P_mo_310191 in
theorem OMA.solution : type_of% @OMA.S_mo_310191.main := by
  intro n q G v
  symm
  calc
    ∑ c : Fin n → Fin q, (1 + v) ^ (monochromaticNonIndependentPairs G c).card
        = ∑ c : Fin n → Fin q,
            ∑ F ∈ ((edges G).filter fun e => c e.1 = c e.2).powerset, v ^ F.card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [monochromaticNonIndependentPairs_eq, one_add_pow_card]
    _ = ∑ c : Fin n → Fin q,
          ∑ F ∈ (edges G).powerset, if ∀ e ∈ F, c e.1 = c e.2 then v ^ F.card else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [powerset_filter_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun F _ => by split_ifs <;> rfl
    _ = ∑ F ∈ (edges G).powerset,
          ∑ c : Fin n → Fin q, if ∀ e ∈ F, c e.1 = c e.2 then v ^ F.card else 0 :=
          Finset.sum_comm
    _ = ∑ F ∈ (edges G).powerset,
          ((Finset.univ.filter fun c : Fin n → Fin q => ∀ e ∈ F, c e.1 = c e.2).card :
            Polynomial ℤ) * v ^ F.card := by
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = randomCluster G q v := by
          unfold randomCluster
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [card_locally_constant, Nat.cast_pow]
