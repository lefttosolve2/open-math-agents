import OMAStatements.S_mo_199128
import Mathlib

namespace OMA.Proof_mo_199128

open OMA.S_mo_199128

private def L4 : Finset (Finset (Fin 4)) :=
  Finset.univ.filter (fun e : Finset (Fin 4) => e.card = 2)

private lemma L4_linear : IsLinearHypergraph L4 := by
  constructor
  · intro e he
    have h2 : e.card = 2 := (Finset.mem_filter.mp he).2
    omega
  · intro e₁ he₁ e₂ he₂ hne
    have h1 : e₁.card = 2 := (Finset.mem_filter.mp he₁).2
    have h2 : e₂.card = 2 := (Finset.mem_filter.mp he₂).2
    by_contra hgt
    have hge : 2 ≤ (e₁ ∩ e₂).card := by omega
    have hsub1 : e₁ ∩ e₂ ⊆ e₁ := Finset.inter_subset_left
    have hsub2 : e₁ ∩ e₂ ⊆ e₂ := Finset.inter_subset_right
    have heq1 : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : e₁ ∩ e₂ = e₂ := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hne (heq1.symm.trans heq2)

private lemma linearIntersectionNumber_le_four :
    linearIntersectionNumber (assocGraph L4) ≤ 4 := by
  unfold linearIntersectionNumber
  apply Nat.sInf_le
  exact ⟨by decide, L4, L4_linear, ⟨SimpleGraph.Iso.refl⟩⟩

private lemma deg_L4 (v : L4) : 4 ≤ ((⊤ : (assocGraph L4).Subgraph).neighborSet v).ncard := by
  have hcheck : ∀ e : Finset (Fin 4), e ∈ L4 →
      4 ≤ (L4.filter (fun f => f ≠ e ∧ (e ∩ f).Nonempty)).card := by
    decide
  have hv_deg := hcheck v.1 v.2
  let S : Finset L4 := Finset.univ.filter (fun w : L4 => w ≠ v ∧ ((v : Finset (Fin 4)) ∩ w).Nonempty)
  have hScard : S.card = (L4.filter (fun f => f ≠ v.1 ∧ (v.1 ∩ f).Nonempty)).card := by
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_filter.mpr ⟨w.2, fun h => hw.1 (Subtype.ext h), hw.2⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro f hf
      simp only [Finset.mem_filter] at hf
      refine ⟨⟨f, hf.1⟩, ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hf.2.1 (congr_arg Subtype.val h), hf.2.2⟩
  have hset : (⊤ : (assocGraph L4).Subgraph).neighborSet v = (S : Set L4) := by
    ext w
    simp only [SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Subgraph.top_adj, assocGraph,
      SimpleGraph.fromRel_adj, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne.symm, h⟩
      · exact ⟨hne.symm, by rwa [Finset.inter_comm]⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne.symm, Or.inl h⟩
  rw [hset, Set.ncard_coe_finset, hScard]
  exact hv_deg

private lemma coloringNumber_ge_five : 5 ≤ coloringNumber (assocGraph L4) := by
  unfold coloringNumber
  have h4 : 4 ≤ sSup {d : ℕ | ∃ H : (assocGraph L4).Subgraph, H.verts.Nonempty ∧
      ∀ v ∈ H.verts, d ≤ (H.neighborSet v).ncard} := by
    apply le_csSup
    · refine ⟨Fintype.card L4, ?_⟩
      rintro d ⟨H, ⟨v, hv⟩, hd⟩
      have h1 := hd v hv
      have h2 : (H.neighborSet v).ncard ≤ Fintype.card L4 := by
        calc
          (H.neighborSet v).ncard ≤ (Set.univ : Set L4).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = Fintype.card L4 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      exact le_trans h1 h2
    · refine ⟨⊤, ⟨⟨{0, 1}, by decide⟩, trivial⟩, fun v _ => deg_L4 v⟩
  omega

private lemma main_proof : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    linearIntersectionNumber G < coloringNumber G := by
  refine ⟨L4, inferInstance, assocGraph L4, ?_⟩
  have h1 := linearIntersectionNumber_le_four
  have h2 := coloringNumber_ge_five
  omega

end OMA.Proof_mo_199128

theorem OMA.solution : type_of% @OMA.S_mo_199128.main :=
  OMA.Proof_mo_199128.main_proof
