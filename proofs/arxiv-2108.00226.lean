import OMAStatements.S_arxiv_2108_00226

/-!
# Proof of arxiv-2108.00226

Proves the dual Cauchy identity for elementary and monomial symmetric functions (Eynard--Lewański
eq. (103)):
- Expand `∏ j : Fin m, (1 + p j * x)` via `Finset.prod_one_add`, group subsets `t ⊆ univ` by
  cardinality `k : Fin (m + 1)` via `Finset.sum_fiberwise_of_maps_to`, and identify each fiber sum
  with `Multiset.esymm ((univ : Finset (Fin m)).val.map p) k * x ^ k`.
- Apply `Fintype.prod_sum` over `i : Fin n`, rewrite the product of `esymm` factors along
  `k : Fin n → Fin (m + 1)` as `elementaryProduct p (parts k)`, and group the outer sum by `parts`
  via `Finset.sum_fiberwise`.
-/

namespace OMA.P_arxiv_2108_00226

open OMA.S_arxiv_2108_00226 Finset

private lemma prod_one_add_mul {R : Type*} [CommSemiring R] {m : ℕ}
    (p : Fin m → R) (x : R) :
    (∏ j : Fin m, (1 + p j * x)) =
      ∑ k : Fin (m + 1),
        ((univ : Finset (Fin m)).val.map p).esymm (k : ℕ) * x ^ (k : ℕ) := by
  classical
  rw [Finset.prod_one_add]
  have hfib : (∑ t ∈ (univ : Finset (Fin m)).powerset, ∏ j ∈ t, (p j * x)) =
      ∑ k ∈ range (m + 1),
        ∑ t ∈ (univ : Finset (Fin m)).powerset with t.card = k, ∏ j ∈ t, (p j * x) := by
    refine (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m)).powerset)
      (t := range (m + 1)) (g := Finset.card) (fun t _ => ?_) _).symm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ t).trans_eq (Fintype.card_fin m)))
  rw [hfib, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : (univ : Finset (Fin m)).powerset.filter (fun t => t.card = (k : ℕ)) =
      (univ : Finset (Fin m)).powersetCard (k : ℕ) := by
    ext t
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hterm : ∀ t ∈ (univ : Finset (Fin m)).powersetCard (k : ℕ),
      (∏ j ∈ t, p j * x) = (∏ j ∈ t, p j) * x ^ (k : ℕ) := by
    intro t ht
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  have hmap : ((univ : Finset (Fin m)).powersetCard (k : ℕ)).val.map Finset.val =
      (univ : Finset (Fin m)).val.powersetCard (k : ℕ) := by
    refine (Multiset.Nodup.ext ?_ ?_).mpr ?_
    · exact Multiset.Nodup.map Finset.val_injective (Finset.nodup _)
    · exact Multiset.Nodup.powersetCard (Finset.nodup _)
    · intro s
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Multiset.mem_powersetCard]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Finset.val_le_iff_val_subset.mpr (Finset.subset_univ t), ht⟩
      · rintro ⟨hsle, hscard⟩
        have hsnd : s.Nodup := Multiset.nodup_of_le hsle (Finset.nodup _)
        exact ⟨⟨s, hsnd⟩, hscard, rfl⟩
  rw [Multiset.esymm, Multiset.powersetCard_map, ← hmap, Multiset.map_map, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  congr 1

private lemma elementaryProduct_parts {R : Type*} [CommSemiring R] {m n : ℕ}
    (p : Fin m → R) (k : Fin n → Fin (m + 1)) :
    (∏ i : Fin n, ((univ : Finset (Fin m)).val.map p).esymm (k i : ℕ)) =
      elementaryProduct p (parts k) := by
  rw [Finset.prod_eq_multiset_prod]
  dsimp [elementaryProduct, parts]
  rw [Multiset.map_map]
  rfl

end OMA.P_arxiv_2108_00226

open OMA.S_arxiv_2108_00226 OMA.P_arxiv_2108_00226 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00226.main := by
  intro R _ m n p v
  symm
  calc
    ∏ i : Fin n, ∏ j : Fin m, (1 + p j * v i)
      = ∏ i : Fin n, ∑ k : Fin (m + 1),
          ((univ : Finset (Fin m)).val.map p).esymm (k : ℕ) * v i ^ (k : ℕ) := by
          refine Finset.prod_congr rfl fun i _ => prod_one_add_mul p (v i)
    _ = ∑ k : Fin n → Fin (m + 1),
          ∏ i : Fin n, (((univ : Finset (Fin m)).val.map p).esymm (k i : ℕ) * v i ^ (k i : ℕ)) :=
          Fintype.prod_sum _
    _ = ∑ k : Fin n → Fin (m + 1),
          elementaryProduct p (parts k) * ∏ i : Fin n, v i ^ (k i : ℕ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.prod_mul_distrib, elementaryProduct_parts]
    _ = ∑ μ ∈ (univ : Finset (Fin n → Fin (m + 1))).image parts,
          ∑ k ∈ (univ : Finset (Fin n → Fin (m + 1))).filter (fun k => parts k = μ),
            elementaryProduct p (parts k) * ∏ i : Fin n, v i ^ (k i : ℕ) := by
          refine (Finset.sum_fiberwise_of_maps_to
            (s := (univ : Finset (Fin n → Fin (m + 1))))
            (t := (univ : Finset (Fin n → Fin (m + 1))).image parts)
            (g := parts) (fun k hk => Finset.mem_image_of_mem parts hk)
            (fun k => elementaryProduct p (parts k) * ∏ i : Fin n, v i ^ (k i : ℕ))).symm
    _ = ∑ μ ∈ (univ : Finset (Fin n → Fin (m + 1))).image parts,
          elementaryProduct p μ * monomialSymmetric (m := m) v μ := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          dsimp [monomialSymmetric]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [(Finset.mem_filter.mp hk).2]
