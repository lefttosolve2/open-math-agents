import OMAStatements.S_mo_310191

/-!
# The Tutte polynomial from independent pairs

The right side uses only the two-element members of the independent-set
family. A coloring contributes a factor 1+v for every monochromatic pair
that is not independent. Expanding makes each edge subset contribute once
per coloring constant on its components. That number is q to the number
of components, by passing to the quotient of vertices by reachability.

This is the Fortuin–Kasteleyn expansion, as surveyed by Alan D. Sokal
(https://arxiv.org/abs/math/0503607), applied to MathOverflow 310191
(https://mathoverflow.net/questions/310191). In a comment on that question,
Gordon Royle notes that the independent pairs recover the nonedges.
-/

namespace OMA.S_mo_310191

open scoped BigOperators

private theorem independent_pair_iff {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    independent G {a, b} ↔ ¬ G.Adj a b := by
  constructor
  · intro h
    exact h a (by simp) b (by simp)
  · intro h x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact G.irrefl
    · exact h
    · exact fun hba => h hba.symm
    · exact G.irrefl

private theorem monochromatic_eq_filter {n q : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin q) :
    monochromaticNonIndependentPairs G c = (edges G).filter (fun e => c e.1 = c e.2) := by
  classical
  ext e
  simp [monochromaticNonIndependentPairs, edges, independent_pair_iff, and_assoc]

private def Consistent {n q : ℕ} (F : Finset (Fin n × Fin n)) (c : Fin n → Fin q) :=
  ∀ e ∈ F, c e.1 = c e.2

private noncomputable instance {n q : ℕ} (F : Finset (Fin n × Fin n)) (c : Fin n → Fin q) :
    Decidable (Consistent F c) := Classical.propDecidable _

private theorem consistent_walk {n q : ℕ} (F : Finset (Fin n × Fin n)) (c : Fin n → Fin q)
    (hc : Consistent F c) {a b : Fin n} (w : (edgeGraph F).Walk a b) : c a = c b := by
  induction w with
  | nil => rfl
  | @cons a b d h _ ih =>
    apply Eq.trans _ ih
    rw [edgeGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with hab | hba
    · exact hc (a, b) hab
    · exact (hc (b, a) hba).symm

private noncomputable def consistentEquiv {n q : ℕ} (F : Finset (Fin n × Fin n))
    (hF : ∀ e ∈ F, e.1 < e.2) :
    {c : Fin n → Fin q // Consistent F c} ≃ ((edgeGraph F).ConnectedComponent → Fin q) where
  toFun c :=
    SimpleGraph.ConnectedComponent.lift c.1 fun _ _ w _ => consistent_walk F c.1 c.2 w
  invFun d := ⟨fun a => d ((edgeGraph F).connectedComponentMk a), fun e he => by
    apply congrArg d
    apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨(hF e he).ne, Or.inl he⟩⟩
  left_inv c := by
    apply Subtype.ext
    funext a
    rfl
  right_inv d := by
    funext a
    induction a using SimpleGraph.ConnectedComponent.ind with
    | h a => rfl

private theorem color_count {n q : ℕ} (F : Finset (Fin n × Fin n))
    (hF : ∀ e ∈ F, e.1 < e.2) :
    ((Finset.univ.filter fun c : Fin n → Fin q => Consistent F c).card) =
      q ^ Nat.card (edgeGraph F).ConnectedComponent := by
  classical
  let : Fintype (edgeGraph F).ConnectedComponent := Fintype.ofFinite _
  rw [← Fintype.card_subtype, Fintype.card_congr (consistentEquiv F hF),
    Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

private theorem one_plus_pow {R : Type*} [CommSemiring R] {n q : ℕ}
    (G : SimpleGraph (Fin n)) (c : Fin n → Fin q) (v : R) :
    (1 + v) ^ (monochromaticNonIndependentPairs G c).card =
      ∑ F ∈ (edges G).powerset, if Consistent F c then v ^ F.card else 0 := by
  classical
  let es := monochromaticNonIndependentPairs G c
  calc
    (1 + v) ^ es.card = ∏ _ ∈ es, (1 + v) := (Finset.prod_const _).symm
    _ = ∑ F ∈ es.powerset, v ^ F.card := by
      rw [Finset.prod_one_add]
      simp only [Finset.prod_const]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext F
      simp only [Finset.mem_filter, Finset.mem_powerset]
      change (F ⊆ monochromaticNonIndependentPairs G c) ↔
        F ⊆ edges G ∧ Consistent F c
      rw [monochromatic_eq_filter]
      constructor
      · intro h
        exact ⟨fun e he => (Finset.mem_filter.mp (h he)).1,
          fun e he => (Finset.mem_filter.mp (h he)).2⟩
      · rintro ⟨h₁, h₂⟩ e he
        exact Finset.mem_filter.mpr ⟨h₁ he, h₂ e he⟩

theorem independentPairs_randomCluster {R : Type*} [CommSemiring R]
    (n q : ℕ) (G : SimpleGraph (Fin n)) (v : R) :
    randomCluster G q v =
      ∑ c : Fin n → Fin q, (1 + v) ^ (monochromaticNonIndependentPairs G c).card := by
  classical
  simp_rw [one_plus_pow]
  rw [Finset.sum_comm]
  unfold randomCluster
  apply Finset.sum_congr rfl
  intro F hF
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have he : ∀ e ∈ F, e.1 < e.2 := by
    intro e hm
    have hb := Finset.mem_powerset.mp hF hm
    exact (Finset.mem_filter.mp hb).2.1
  rw [color_count F he, Nat.cast_pow]

end OMA.S_mo_310191

theorem OMA.solution : type_of% @OMA.S_mo_310191.main :=
  OMA.S_mo_310191.independentPairs_randomCluster
