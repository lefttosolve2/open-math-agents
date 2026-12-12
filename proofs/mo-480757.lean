import OMAStatements.S_mo_480757

namespace OMA.S_mo_480757

private lemma neg_one_pow_add_two_mul {R : Type*} [CommRing R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_succ_add {R : Type*} [CommRing R] (a : ℕ) :
    (-1 : R) ^ (a + 1) = -((-1 : R) ^ a) := by
  rw [pow_succ, mul_neg_one]

private lemma posIn_union_disjoint {n : ℕ} (j : Fin n) {S T : Finset (Fin n)}
    (hST : Disjoint S T) :
    posIn j (S ∪ T) = posIn j S + posIn j T := by
  unfold posIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hST

private lemma posIn_add_gt_card {n : ℕ} (j : Fin n) {S : Finset (Fin n)} (hj : j ∉ S) :
    posIn j S + (S.filter (fun s => j < s)).card = S.card := by
  unfold posIn
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext s
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      have hne : s ≠ j := fun h => hj (h ▸ hs)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hs, hlt⟩
      · exact Or.inr ⟨hs, hgt⟩
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact lt_asymm (Finset.mem_filter.mp hs1).2 (Finset.mem_filter.mp hs2).2

private lemma invCount_insert_left {n : ℕ} {j : Fin n} {S T : Finset (Fin n)} (hjS : j ∉ S) :
    invCount (insert j S) T = invCount S T + posIn j T := by
  unfold invCount posIn
  change ((insert j S ×ˢ T).filter (fun p => p.2 < p.1)).card =
    ((S ×ˢ T).filter (fun p => p.2 < p.1)).card + (T.filter (fun t => t < j)).card
  have hprod : insert j S ×ˢ T = (({j} : Finset (Fin n)) ×ˢ T) ∪ (S ×ˢ T) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint (({j} : Finset (Fin n)) ×ˢ T) (S ×ˢ T) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hjS (h1.1 ▸ h2.1)
  rw [hprod, Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj), add_comm]
  congr 1
  have himg : ((({j} : Finset (Fin n)) ×ˢ T).filter (fun p => p.2 < p.1)) =
      (T.filter (fun t => t < j)).image (fun t => (j, t)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨rfl, hb⟩, hlt⟩
      exact ⟨b, ⟨hb, hlt⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hlt⟩, h⟩
      cases h
      exact ⟨⟨rfl, ht⟩, hlt⟩
  rw [himg, Finset.card_image_of_injective]
  intro t1 t2 h
  exact (Prod.mk.inj h).2

private lemma invCount_insert_right {n : ℕ} {j : Fin n} {S T : Finset (Fin n)} (hjT : j ∉ T) :
    invCount S (insert j T) = invCount S T + (S.filter (fun s => j < s)).card := by
  unfold invCount
  change ((S ×ˢ insert j T).filter (fun p => p.2 < p.1)).card =
    ((S ×ˢ T).filter (fun p => p.2 < p.1)).card + (S.filter (fun s => j < s)).card
  have hprod : S ×ˢ insert j T = (S ×ˢ ({j} : Finset (Fin n))) ∪ (S ×ˢ T) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint (S ×ˢ ({j} : Finset (Fin n))) (S ×ˢ T) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hjT (h1.2 ▸ h2.2)
  rw [hprod, Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj), add_comm]
  congr 1
  have himg : ((S ×ˢ ({j} : Finset (Fin n))).filter (fun p => p.2 < p.1)) =
      (S.filter (fun s => j < s)).image (fun s => (s, j)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, rfl⟩, hlt⟩
      exact ⟨a, ⟨ha, hlt⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hlt⟩, h⟩
      cases h
      exact ⟨⟨hs, rfl⟩, hlt⟩
  rw [himg, Finset.card_image_of_injective]
  intro s1 s2 h
  exact (Prod.mk.inj h).1

private lemma posIn_insert_of_lt {n : ℕ} {j k : Fin n} {S : Finset (Fin n)}
    (hjk : j < k) (hj : j ∉ S) :
    posIn k (insert j S) = posIn k S + 1 := by
  unfold posIn
  rw [Finset.filter_insert, if_pos hjk, Finset.card_insert_of_notMem]
  intro hm
  exact hj (Finset.mem_filter.mp hm).1

private lemma posIn_insert_of_gt {n : ℕ} {j k : Fin n} {S : Finset (Fin n)}
    (hkj : k < j) :
    posIn k (insert j S) = posIn k S := by
  unfold posIn
  rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hkj))]

private lemma contract_wedge_homog {R : Type*} [CommRing R] {n : ℕ}
    (X : Fin n → R) (p : ℕ) (α β : Finset (Fin n) → R)
    (hα : ∀ S, S.card ≠ p → α S = 0) :
    contract X (wedge α β) =
      wedge (contract X α) β + fun U => (-1 : R) ^ p * wedge α (contract X β) U := by
  funext U
  simp only [Pi.add_apply, contract, wedge]
  have hLHS :
      (∑ j : Fin n, if j ∈ U then 0 else
        X j * (-1 : R) ^ posIn j U *
          ∑ S' ∈ (insert j U).powerset,
            (-1 : R) ^ invCount S' (insert j U \ S') * α S' * β (insert j U \ S')) =
      (∑ S ∈ U.powerset, ∑ j : Fin n, if j ∈ U then 0 else
        (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) +
      (∑ S ∈ U.powerset, ∑ j : Fin n, if j ∈ U then 0 else
        (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
          (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S))))) := by
    rw [Finset.sum_comm (s := U.powerset), Finset.sum_comm (s := U.powerset), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hjU : j ∈ U
    · simp [hjU]
    · simp only [hjU, ↓reduceIte, ← Finset.sum_add_distrib]
      have hpow : (insert j U).powerset =
          (U.powerset.image (insert j)) ∪ U.powerset := by
        ext S'
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hS'
          by_cases hjS' : j ∈ S'
          · refine Or.inl ⟨S'.erase j, ?_, Finset.insert_erase hjS'⟩
            intro x hx
            have hx1 := Finset.mem_erase.mp hx
            rcases Finset.mem_insert.mp (hS' hx1.2) with rfl | hxU
            · exact absurd rfl hx1.1
            · exact hxU
          · refine Or.inr (fun x hx => ?_)
            rcases Finset.mem_insert.mp (hS' hx) with rfl | hxU
            · exact absurd hx hjS'
            · exact hxU
        · rintro (⟨S, hSU, rfl⟩ | hSU)
          · exact Finset.insert_subset_insert j hSU
          · exact Finset.Subset.trans hSU (Finset.subset_insert j U)
      have hdisj : Disjoint (U.powerset.image (insert j)) U.powerset := by
        rw [Finset.disjoint_left]
        intro S' h1 h2
        rcases Finset.mem_image.mp h1 with ⟨S, _, rfl⟩
        exact hjU (Finset.mem_powerset.mp h2 (Finset.mem_insert_self j S))
      have hinj : Set.InjOn (insert j) (U.powerset : Set (Finset (Fin n))) := by
        intro S1 h1 S2 h2 heq
        have hj1 : j ∉ S1 := fun h => hjU (Finset.mem_powerset.mp h1 h)
        have hj2 : j ∉ S2 := fun h => hjU (Finset.mem_powerset.mp h2 h)
        have := congrArg (fun A => A.erase j) heq
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj, mul_add,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      have hjS : j ∉ S := fun h => hjU (hSU h)
      have hjUS : j ∉ U \ S := fun h => hjU (Finset.mem_sdiff.mp h).1
      have hdiff1 : insert j U \ insert j S = U \ S := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxU, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hxU, fun hxS => hnot (Or.inr hxS)⟩
        · rintro ⟨hxU, hxS⟩
          refine ⟨Or.inr hxU, ?_⟩
          rintro (rfl | hxS')
          · exact hjU hxU
          · exact hxS hxS'
      have hdiff2 : insert j U \ S = insert j (U \ S) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxU, hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxU, hxS⟩
        · rintro (rfl | ⟨hxU, hxS⟩)
          · exact ⟨Or.inl rfl, hjS⟩
          · exact ⟨Or.inr hxU, hxS⟩
      have hUnion : U = S ∪ (U \ S) := (Finset.union_sdiff_of_subset hSU).symm
      have hDisjSU : Disjoint S (U \ S) := Finset.disjoint_sdiff
      have hposU : posIn j U = posIn j S + posIn j (U \ S) := by
        conv_lhs => rw [hUnion]
        exact posIn_union_disjoint j hDisjSU
      congr 1
      · rw [hdiff1, invCount_insert_left hjS]
        have hsign : (-1 : R) ^ posIn j U * (-1 : R) ^ (invCount S (U \ S) + posIn j (U \ S)) =
            (-1 : R) ^ invCount S (U \ S) * (-1 : R) ^ posIn j S := by
          rw [hposU, ← pow_add, ← pow_add]
          have hexp : posIn j S + posIn j (U \ S) + (invCount S (U \ S) + posIn j (U \ S)) =
              (invCount S (U \ S) + posIn j S) + 2 * posIn j (U \ S) := by omega
          rw [hexp, neg_one_pow_add_two_mul]
        calc
          X j * (-1 : R) ^ posIn j U * ((-1 : R) ^ (invCount S (U \ S) + posIn j (U \ S)) *
              α (insert j S) * β (U \ S))
              = X j * ((-1 : R) ^ posIn j U * (-1 : R) ^ (invCount S (U \ S) + posIn j (U \ S))) *
                  α (insert j S) * β (U \ S) := by ac_rfl
          _ = X j * ((-1 : R) ^ invCount S (U \ S) * (-1 : R) ^ posIn j S) *
                  α (insert j S) * β (U \ S) := by rw [hsign]
          _ = (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) *
                  β (U \ S) := by ac_rfl
      · rw [hdiff2]
        by_cases hcard : S.card = p
        · rw [invCount_insert_right hjUS]
          have hsign : (-1 : R) ^ posIn j U *
              (-1 : R) ^ (invCount S (U \ S) + (S.filter (fun s => j < s)).card) =
              (-1 : R) ^ p * (-1 : R) ^ invCount S (U \ S) * (-1 : R) ^ posIn j (U \ S) := by
            rw [hposU, ← pow_add, ← pow_add, ← pow_add]
            have hpart := posIn_add_gt_card j hjS
            congr 1
            omega
          calc
            X j * (-1 : R) ^ posIn j U *
                ((-1 : R) ^ (invCount S (U \ S) + (S.filter (fun s => j < s)).card) *
                  α S * β (insert j (U \ S)))
                = X j * ((-1 : R) ^ posIn j U *
                    (-1 : R) ^ (invCount S (U \ S) + (S.filter (fun s => j < s)).card)) *
                    α S * β (insert j (U \ S)) := by ac_rfl
            _ = X j * ((-1 : R) ^ p * (-1 : R) ^ invCount S (U \ S) * (-1 : R) ^ posIn j (U \ S)) *
                    α S * β (insert j (U \ S)) := by rw [hsign]
            _ = (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
                    (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S)))) := by ac_rfl
        · simp [hα S hcard]
  have hRHS :
      (∑ S ∈ U.powerset, (-1 : R) ^ invCount S (U \ S) *
        (∑ j : Fin n, if j ∈ S then 0 else X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) +
      (-1 : R) ^ p * (∑ S ∈ U.powerset, (-1 : R) ^ invCount S (U \ S) * α S *
        (∑ j : Fin n, if j ∈ U \ S then 0 else X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S)))) =
      ((∑ S ∈ U.powerset, ∑ j : Fin n, if j ∈ U then 0 else
          (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) +
       (∑ S ∈ U.powerset, ∑ j : Fin n, if j ∈ U then 0 else
          (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
            (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S)))))) +
      ((∑ S ∈ U.powerset, ∑ j ∈ U \ S,
          (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) +
       (∑ S ∈ U.powerset, ∑ j ∈ S,
          (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
            (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S)))))) := by
    have hA : (∑ S ∈ U.powerset, (-1 : R) ^ invCount S (U \ S) *
        (∑ j : Fin n, if j ∈ S then 0 else X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) =
        (∑ S ∈ U.powerset, ∑ j : Fin n, if j ∈ U then 0 else
          (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) +
        (∑ S ∈ U.powerset, ∑ j ∈ U \ S,
          (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      rw [Finset.mul_sum, Finset.sum_mul]
      have hsplit : ∀ j : Fin n,
          (-1 : R) ^ invCount S (U \ S) *
            (if j ∈ S then 0 else X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S) =
          (if j ∈ U then 0 else
            (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) +
          (if j ∈ U \ S then
            (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S) else 0) := by
        intro j
        by_cases hjS : j ∈ S
        · have hjU : j ∈ U := hSU hjS
          have hjUS : j ∉ U \ S := fun h => (Finset.mem_sdiff.mp h).2 hjS
          simp [hjS, hjU, hjUS]
        · by_cases hjU : j ∈ U
          · have hjUS : j ∈ U \ S := Finset.mem_sdiff.mpr ⟨hjU, hjS⟩
            simp [hjS, hjU, hjUS]
          · have hjUS : j ∉ U \ S := fun h => hjU (Finset.mem_sdiff.mp h).1
            simp [hjS, hjU, hjUS]
      rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    have hB : (-1 : R) ^ p * (∑ S ∈ U.powerset, (-1 : R) ^ invCount S (U \ S) * α S *
        (∑ j : Fin n, if j ∈ U \ S then 0 else X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S)))) =
        (∑ S ∈ U.powerset, ∑ j : Fin n, if j ∈ U then 0 else
          (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
            (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S))))) +
        (∑ S ∈ U.powerset, ∑ j ∈ S,
          (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
            (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S))))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      rw [Finset.mul_sum, Finset.mul_sum]
      have hsplit : ∀ j : Fin n,
          (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
            (if j ∈ U \ S then 0 else X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S)))) =
          (if j ∈ U then 0 else
            (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
              (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S))))) +
          (if j ∈ S then
            (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
              (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S)))) else 0) := by
        intro j
        by_cases hjS : j ∈ S
        · have hjU : j ∈ U := hSU hjS
          have hjUS : j ∉ U \ S := fun h => (Finset.mem_sdiff.mp h).2 hjS
          simp [hjS, hjU, hjUS]
        · by_cases hjU : j ∈ U
          · have hjUS : j ∈ U \ S := Finset.mem_sdiff.mpr ⟨hjU, hjS⟩
            simp [hjS, hjU, hjUS]
          · have hjUS : j ∉ U \ S := fun h => hjU (Finset.mem_sdiff.mp h).1
            simp [hjS, hjU, hjUS]
      rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [hA, hB, add_add_add_comm]
  have hcancel :
      (∑ S ∈ U.powerset, ∑ j ∈ U \ S,
        (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) +
      (∑ S ∈ U.powerset, ∑ j ∈ S,
        (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
          (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S))))) = 0 := by
    have hrew1 :
        (∑ S ∈ U.powerset, ∑ j ∈ U \ S,
          (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) =
        ∑ j ∈ U, ∑ S ∈ (U.erase j).powerset,
          (-1 : R) ^ invCount S (insert j (U.erase j \ S)) *
            (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (insert j (U.erase j \ S)) := by
      have h1 : (∑ S ∈ U.powerset, ∑ j ∈ U \ S,
          (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S)) =
          ∑ S ∈ U.powerset, ∑ j ∈ U, if j ∈ S then 0 else
            (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S) := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        trans (∑ j ∈ U, if ¬ j ∈ S then
            (-1 : R) ^ invCount S (U \ S) * (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (U \ S) else 0)
        · rw [← Finset.sum_filter]
          congr 1
          ext j
          simp [Finset.mem_sdiff]
        · refine Finset.sum_congr rfl (fun j _ => by by_cases hj : j ∈ S <;> simp [hj])
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j hjU => ?_)
      trans (∑ x ∈ U.powerset, if ¬ j ∈ x then
          (-1 : R) ^ invCount x (U \ x) * (X j * (-1 : R) ^ posIn j x * α (insert j x)) * β (U \ x) else 0)
      · refine Finset.sum_congr rfl (fun x _ => by by_cases hj : j ∈ x <;> simp [hj])
      rw [← Finset.sum_filter]
      have hflt : U.powerset.filter (fun S => ¬ j ∈ S) = (U.erase j).powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hSU, hjS⟩ x hx
          exact Finset.mem_erase.mpr ⟨fun h => hjS (h ▸ hx), hSU hx⟩
        · intro hS
          refine ⟨Finset.Subset.trans hS (Finset.erase_subset j U), fun hjS => ?_⟩
          exact (Finset.mem_erase.mp (hS hjS)).1 rfl
      rw [hflt]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hS' : S ⊆ U.erase j := Finset.mem_powerset.mp hS
      have hdiff : U \ S = insert j (U.erase j \ S) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxU, hxS⟩
          by_cases hxj : x = j
          · exact Or.inl hxj
          · exact Or.inr ⟨⟨hxj, hxU⟩, hxS⟩
        · rintro (rfl | ⟨⟨_, hxU⟩, hxS⟩)
          · exact ⟨hjU, fun hjS => (Finset.mem_erase.mp (hS' hjS)).1 rfl⟩
          · exact ⟨hxU, hxS⟩
      rw [hdiff]
    have hrew2 :
        (∑ S ∈ U.powerset, ∑ j ∈ S,
          (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
            (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S))))) =
        ∑ j ∈ U, ∑ S ∈ (U.erase j).powerset,
          (-1 : R) ^ p * ((-1 : R) ^ invCount (insert j S) (U.erase j \ S) * α (insert j S) *
            (X j * (-1 : R) ^ posIn j (U.erase j \ S) * β (insert j (U.erase j \ S)))) := by
      have h2 : (∑ S ∈ U.powerset, ∑ j ∈ S,
          (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
            (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S))))) =
          ∑ S ∈ U.powerset, ∑ j ∈ U, if j ∈ S then
            (-1 : R) ^ p * ((-1 : R) ^ invCount S (U \ S) * α S *
              (X j * (-1 : R) ^ posIn j (U \ S) * β (insert j (U \ S)))) else 0 := by
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hSU : S ⊆ U := Finset.mem_powerset.mp hS
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter]
        exact ⟨fun hj => ⟨hSU hj, hj⟩, fun h => h.2⟩
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j hjU => ?_)
      rw [← Finset.sum_filter]
      have hflt : U.powerset.filter (fun S => j ∈ S) = (U.erase j).powerset.image (insert j) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨hSU, hjS⟩
          refine ⟨S.erase j, fun x hx => ?_, Finset.insert_erase hjS⟩
          have hx' := Finset.mem_erase.mp hx
          exact Finset.mem_erase.mpr ⟨hx'.1, hSU hx'.2⟩
        · rintro ⟨T, hTU, rfl⟩
          refine ⟨Finset.insert_subset hjU (Finset.Subset.trans hTU (Finset.erase_subset j U)),
            Finset.mem_insert_self j T⟩
      have hinj : Set.InjOn (insert j) ((U.erase j).powerset : Set (Finset (Fin n))) := by
        intro S1 h1 S2 h2 heq
        have hj1 : j ∉ S1 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp h1 h)).1 rfl
        have hj2 : j ∉ S2 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp h2 h)).1 rfl
        have := congrArg (fun A => A.erase j) heq
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      rw [hflt, Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hdiff : U \ insert j S = U.erase j \ S := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [hdiff]
    rw [hrew1, hrew2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun S hS => ?_)
    have hS' : S ⊆ U.erase j := Finset.mem_powerset.mp hS
    have hjS : j ∉ S := fun h => (Finset.mem_erase.mp (hS' h)).1 rfl
    have hjT : j ∉ U.erase j \ S := fun h =>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    by_cases hcard : (insert j S).card = p
    · have hp_eq : p = S.card + 1 := by
        rw [← hcard, Finset.card_insert_of_notMem hjS]
      rw [invCount_insert_right hjT, invCount_insert_left hjS]
      have hsign1 : (-1 : R) ^ (invCount S (U.erase j \ S) + (S.filter (fun s => j < s)).card) *
          (-1 : R) ^ posIn j S = (-1 : R) ^ (invCount S (U.erase j \ S) + S.card) := by
        rw [← pow_add]
        have hpart := posIn_add_gt_card j hjS
        congr 1
        omega
      have hsign2 : (-1 : R) ^ p * (-1 : R) ^ (invCount S (U.erase j \ S) + posIn j (U.erase j \ S)) *
          (-1 : R) ^ posIn j (U.erase j \ S) =
          -((-1 : R) ^ (invCount S (U.erase j \ S) + S.card)) := by
        rw [hp_eq, ← pow_add, ← pow_add]
        have hexp : S.card + 1 + (invCount S (U.erase j \ S) + posIn j (U.erase j \ S)) +
            posIn j (U.erase j \ S) =
            (invCount S (U.erase j \ S) + S.card + 1) + 2 * posIn j (U.erase j \ S) := by omega
        rw [hexp, neg_one_pow_add_two_mul, neg_one_pow_succ_add]
      calc
        (-1 : R) ^ (invCount S (U.erase j \ S) + (S.filter (fun s => j < s)).card) *
            (X j * (-1 : R) ^ posIn j S * α (insert j S)) * β (insert j (U.erase j \ S)) +
          (-1 : R) ^ p * ((-1 : R) ^ (invCount S (U.erase j \ S) + posIn j (U.erase j \ S)) *
            α (insert j S) * (X j * (-1 : R) ^ posIn j (U.erase j \ S) * β (insert j (U.erase j \ S))))
            = ((-1 : R) ^ (invCount S (U.erase j \ S) + (S.filter (fun s => j < s)).card) *
                (-1 : R) ^ posIn j S +
               (-1 : R) ^ p * (-1 : R) ^ (invCount S (U.erase j \ S) + posIn j (U.erase j \ S)) *
                (-1 : R) ^ posIn j (U.erase j \ S)) *
                (X j * α (insert j S) * β (insert j (U.erase j \ S))) := by
              rw [add_mul]
              congr 1 <;> ac_rfl
        _ = 0 := by rw [hsign1, hsign2, add_neg_cancel, zero_mul]
    · simp [hα (insert j S) hcard]
  rw [hLHS, hRHS, hcancel, add_zero]

private lemma contract_contract {R : Type*} [CommRing R] {n : ℕ}
    (X : Fin n → R) (ω : Finset (Fin n) → R) :
    contract X (contract X ω) = 0 := by
  funext S
  simp only [Pi.zero_apply, contract]
  let F : Fin n → Fin n → R := fun j k =>
    if j ∈ S then 0 else if k ∈ insert j S then 0 else
      X j * (-1 : R) ^ posIn j S * (X k * (-1 : R) ^ posIn k (insert j S) * ω (insert k (insert j S)))
  have hsum : (∑ j : Fin n, if j ∈ S then 0 else
      X j * (-1 : R) ^ posIn j S *
        ∑ k : Fin n, if k ∈ insert j S then 0 else
          X k * (-1 : R) ^ posIn k (insert j S) * ω (insert k (insert j S))) =
      ∑ j : Fin n, ∑ k : Fin n, F j k := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : j ∈ S
    · simp [hj, F]
    · simp only [hj, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k ∈ insert j S
      · simp only [F, if_neg hj, if_pos hk, mul_zero]
      · simp only [F, if_neg hj, if_neg hk]
  rw [hsum]
  have hdiag : ∀ j : Fin n, F j j = 0 := by
    intro j
    dsimp only [F]
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj]
  have hskew : ∀ j k : Fin n, j < k → F j k + F k j = 0 := by
    intro j k hjk
    dsimp only [F]
    by_cases hj : j ∈ S
    · by_cases hk : k ∈ S
      · simp [hj, hk]
      · have hjk_mem : j ∈ insert k S := Finset.mem_insert_of_mem hj
        simp [hj, hk, hjk_mem]
    · by_cases hk : k ∈ S
      · have hkj_mem : k ∈ insert j S := Finset.mem_insert_of_mem hk
        simp [hj, hk, hkj_mem]
      · have hkj_not : k ∉ insert j S := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_gt hjk, hk⟩
        have hjk_not : j ∉ insert k S := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_lt hjk, hj⟩
        simp only [hj, hk, hkj_not, hjk_not, ↓reduceIte]
        rw [posIn_insert_of_lt hjk hj, posIn_insert_of_gt hjk, Finset.insert_comm]
        rw [neg_one_pow_succ_add]
        have h1 : X j * (-1 : R) ^ posIn j S *
            (X k * -((-1 : R) ^ posIn k S) * ω (insert j (insert k S))) =
            -(X k * (-1 : R) ^ posIn k S *
              (X j * (-1 : R) ^ posIn j S * ω (insert j (insert k S)))) := by
          simp only [mul_neg, neg_mul]
          congr 1
          ac_rfl
        rw [h1, neg_add_cancel]
  have hsplit : (∑ j : Fin n, ∑ k : Fin n, F j k) =
      (∑ j : Fin n, ∑ k : Fin n, if j < k then F j k else 0) +
      (∑ j : Fin n, ∑ k : Fin n, if k < j then F j k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hdiag j]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  rw [hsplit]
  have hswap : (∑ j : Fin n, ∑ k : Fin n, if k < j then F j k else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if j < k then F k j else 0 := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hjk : j < k
  · simp [hjk, hskew j k hjk]
  · simp [hjk]

private lemma contract_zero {R : Type*} [CommRing R] {n : ℕ} (X : Fin n → R) :
    contract X (0 : Finset (Fin n) → R) = 0 := by
  funext S
  simp [contract]

private lemma contract_add {R : Type*} [CommRing R] {n : ℕ} (X : Fin n → R)
    (α β : Finset (Fin n) → R) :
    contract X (α + β) = contract X α + contract X β := by
  funext S
  simp only [Pi.add_apply, contract, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs
  · rw [add_zero]
  · rw [mul_add]

private lemma contract_smul {R : Type*} [CommRing R] {n : ℕ} (X : Fin n → R)
    (r : R) (ω : Finset (Fin n) → R) :
    contract X (fun S => r * ω S) = fun S => r * contract X ω S := by
  funext S
  simp only [contract, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs
  · rw [mul_zero]
  · ac_rfl

private lemma contract_homogPart {R : Type*} [CommRing R] {n : ℕ} (X : Fin n → R)
    (p : ℕ) (ω : Finset (Fin n) → R) :
    contract X (homogPart p ω) =
      if p = 0 then 0 else homogPart (p - 1) (contract X ω) := by
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte]
    funext S
    simp only [Pi.zero_apply, contract, homogPart]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    split_ifs with hj hcard
    · rfl
    · exfalso
      have := Finset.card_insert_of_notMem hj
      omega
    · simp
  · simp only [hp, ↓reduceIte]
    funext S
    simp only [contract, homogPart]
    by_cases hS : S.card = p - 1
    · simp only [hS, ↓reduceIte]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j ∈ S
      · simp [hj]
      · have hc : (insert j S).card = p := by
          rw [Finset.card_insert_of_notMem hj]
          omega
        simp [hj, hc]
    · simp only [hS, ↓reduceIte]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases hj : j ∈ S
      · simp [hj]
      · have hc : (insert j S).card ≠ p := by
          rw [Finset.card_insert_of_notMem hj]
          omega
        simp only [hj, ↓reduceIte, hc, mul_zero]

private lemma wedge_zero_left {R : Type*} [CommRing R] {n : ℕ} (β : Finset (Fin n) → R) :
    wedge (0 : Finset (Fin n) → R) β = 0 := by
  funext U
  simp [wedge]

private lemma wedge_add_left {R : Type*} [CommRing R] {n : ℕ} (α₁ α₂ β : Finset (Fin n) → R) :
    wedge (α₁ + α₂) β = wedge α₁ β + wedge α₂ β := by
  funext U
  simp only [Pi.add_apply, wedge, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S _ => by rw [mul_add, add_mul])

private lemma wedge_smul_left {R : Type*} [CommRing R] {n : ℕ} (r : R)
    (α β : Finset (Fin n) → R) :
    wedge (fun S => r * α S) β = fun U => r * wedge α β U := by
  funext U
  simp only [wedge, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => by ac_rfl)

private lemma wedge_sum_left {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Finset (Fin n) → R) (β : Finset (Fin n) → R) :
    wedge (fun U => ∑ i ∈ s, f i U) β = fun U => ∑ i ∈ s, wedge (f i) β U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext U
    simp only [Finset.sum_empty]
    exact congrFun (wedge_zero_left β) U
  | insert a t ha ih =>
    have h1 : (fun U => ∑ i ∈ insert a t, f i U) = f a + (fun U => ∑ i ∈ t, f i U) := by
      funext U
      simp [Finset.sum_insert ha]
    rw [h1, wedge_add_left, ih]
    funext U
    simp [Finset.sum_insert ha]

private lemma sum_homogPart {R : Type*} [CommRing R] {n : ℕ} (ω : Finset (Fin n) → R) :
    ω = fun U => ∑ p ∈ Finset.range (n + 1), homogPart p ω U := by
  funext U
  have hlt : U.card < n + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ U)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlt)]
  have hrest : (∑ p ∈ (Finset.range (n + 1)).erase U.card, homogPart p ω U) = 0 := by
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have hne : U.card ≠ p := Ne.symm (Finset.mem_erase.mp hp).1
    simp [homogPart, hne]
  rw [hrest, add_zero]
  simp [homogPart]

private lemma homogIdeal_finset_sum {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}
    {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I)
    (s : Finset ι) (f : ι → Finset (Fin n) → R) (hf : ∀ i ∈ s, f i ∈ I) :
    (fun U => ∑ i ∈ s, f i U) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change (0 : Finset (Fin n) → R) ∈ I
    exact hI.1
  | insert a t ha ih =>
    have h1 : (fun U => ∑ i ∈ insert a t, f i U) = f a + (fun U => ∑ i ∈ t, f i U) := by
      funext U
      simp [Finset.sum_insert ha]
    rw [h1]
    exact hI.2.1 _ _ (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma contract_finset_sum {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}
    (X : Fin n → R) (s : Finset ι) (f : ι → Finset (Fin n) → R) :
    contract X (fun U => ∑ i ∈ s, f i U) = fun U => ∑ i ∈ s, contract X (f i) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext U
    simp only [Finset.sum_empty]
    exact congrFun (contract_zero X) U
  | insert a t ha ih =>
    have h1 : (fun U => ∑ i ∈ insert a t, f i U) = f a + (fun U => ∑ i ∈ t, f i U) := by
      funext U
      simp [Finset.sum_insert ha]
    rw [h1, contract_add, ih]
    funext U
    simp [Finset.sum_insert ha]

private lemma homogPart_isHomog {R : Type*} [CommRing R] {n : ℕ} (p : ℕ)
    (ω : Finset (Fin n) → R) : ∀ S, S.card ≠ p → homogPart p ω S = 0 := by
  intro S hS
  simp [homogPart, hS]

private lemma symbolicPow_isHomogIdeal {R : Type*} [CommRing R] {n : ℕ}
    {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I) :
    ∀ k ≥ 1, IsHomogIdeal (symbolicPow I k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hI
    | succ k' =>
      have hk1 : IsHomogIdeal (symbolicPow I (k' + 1)) := ih (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨hk1.1, fun X => by rw [contract_zero]; exact hk1.1⟩
      · intro α β hα hβ
        exact ⟨hk1.2.1 α β hα.1 hβ.1, fun X => by
          rw [contract_add]
          exact hk1.2.1 _ _ (hα.2 X) (hβ.2 X)⟩
      · intro r α hα
        exact ⟨hk1.2.2.1 r α hα.1, fun X => by
          rw [contract_smul]
          exact hk1.2.2.1 r _ (hα.2 X)⟩
      · intro α β hα
        refine ⟨hk1.2.2.2.1 α β hα.1, fun X => ?_⟩
        rw [sum_homogPart α, wedge_sum_left]
        rw [contract_finset_sum]
        refine homogIdeal_finset_sum hk1 (Finset.range (n + 1)) _ (fun p _ => ?_)
        rw [contract_wedge_homog X p (homogPart p α) β (homogPart_isHomog p α)]
        refine hk1.2.1 _ _ ?_ ?_
        · refine hk1.2.2.2.1 _ _ ?_
          rw [contract_homogPart]
          split_ifs
          · exact hk1.1
          · exact hk1.2.2.2.2.2 _ (hα.2 X) (p - 1)
        · exact hk1.2.2.1 _ _ (hk1.2.2.2.1 _ _ (hk1.2.2.2.2.2 α hα.1 p))
      · intro α β hβ
        refine ⟨hk1.2.2.2.2.1 α β hβ.1, fun X => ?_⟩
        rw [sum_homogPart α, wedge_sum_left]
        rw [contract_finset_sum]
        refine homogIdeal_finset_sum hk1 (Finset.range (n + 1)) _ (fun p _ => ?_)
        rw [contract_wedge_homog X p (homogPart p α) β (homogPart_isHomog p α)]
        refine hk1.2.1 _ _ ?_ ?_
        · exact hk1.2.2.2.2.1 _ _ hβ.1
        · exact hk1.2.2.1 _ _ (hk1.2.2.2.2.1 _ _ (hβ.2 X))
      · intro α hα p
        refine ⟨hk1.2.2.2.2.2 α hα.1 p, fun X => ?_⟩
        rw [contract_homogPart]
        split_ifs
        · exact hk1.1
        · exact hk1.2.2.2.2.2 _ (hα.2 X) (p - 1)

private lemma symbolicPow_iff_iterContract {R : Type*} [CommRing R] {n : ℕ}
    (I : Set (Finset (Fin n) → R)) :
    ∀ k ≥ 1, ∀ ω, ω ∈ symbolicPow I k ↔
      ∀ Xs : List (Fin n → R), Xs.length < k → iterContract Xs ω ∈ I := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro ω
      constructor
      · intro hω Xs hlen
        cases Xs with
        | nil => exact hω
        | cons _ _ => simp at hlen
      · intro h
        exact h [] (by simp)
    | succ k' =>
      have hk1 := ih (by omega)
      intro ω
      change (ω ∈ symbolicPow I (k' + 1) ∧ ∀ X, contract X ω ∈ symbolicPow I (k' + 1)) ↔ _
      rw [hk1 ω]
      constructor
      · rintro ⟨h1, h2⟩ Xs hlen
        cases Xs with
        | nil => exact h1 [] (by simp)
        | cons X Xs' =>
          have hlen' : Xs'.length < k' + 1 := by simpa using hlen
          exact (hk1 (contract X ω)).mp (h2 X) Xs' hlen'
      · intro h
        refine ⟨fun Xs hlen => h Xs (by omega), fun X => (hk1 (contract X ω)).mpr ?_⟩
        intro Xs hlen
        exact h (X :: Xs) (by simpa using hlen)

private lemma symbolicPow_mul {R : Type*} [CommRing R] {n : ℕ}
    {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I) :
    ∀ m : ℕ, ∀ a b : ℕ, a + b = m → 1 ≤ a → 1 ≤ b → ∀ α β,
      α ∈ symbolicPow I a → β ∈ symbolicPow I b → wedge α β ∈ symbolicPow I (a + b) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hab ha hb α β hα hβ
    have hm2 : 2 ≤ a + b := by omega
    have hstep : ∃ r, a + b = r + 2 := ⟨a + b - 2, by omega⟩
    rcases hstep with ⟨r, hr⟩
    have hsym_ab1 : IsHomogIdeal (symbolicPow I (r + 1)) :=
      symbolicPow_isHomogIdeal hI (r + 1) (by omega)
    rw [hr]
    change wedge α β ∈ symbolicPow I (r + 1) ∧ ∀ X, contract X (wedge α β) ∈ symbolicPow I (r + 1)
    have hbase : wedge α β ∈ symbolicPow I (r + 1) := by
      cases a with
      | zero => omega
      | succ a' =>
        cases a' with
        | zero =>
          have hbr : b = r + 1 := by omega
          rw [← hbr]
          exact (symbolicPow_isHomogIdeal hI b hb).2.2.2.2.1 α β hβ
        | succ a'' =>
          have hα1 : α ∈ symbolicPow I (a'' + 1) := hα.1
          have hsum : (a'' + 1) + b = r + 1 := by omega
          rw [← hsum]
          exact ih ((a'' + 1) + b) (by omega) (a'' + 1) b rfl (by omega) hb α β hα1 hβ
    refine ⟨hbase, fun X => ?_⟩
    rw [sum_homogPart α, wedge_sum_left]
    rw [contract_finset_sum]
    refine homogIdeal_finset_sum hsym_ab1 (Finset.range (n + 1)) _ (fun p _ => ?_)
    rw [contract_wedge_homog X p (homogPart p α) β (homogPart_isHomog p α)]
    have hαp : homogPart p α ∈ symbolicPow I a :=
      (symbolicPow_isHomogIdeal hI a ha).2.2.2.2.2 α hα p
    refine hsym_ab1.2.1 _ _ ?_ ?_
    · cases a with
      | zero => omega
      | succ a' =>
        cases a' with
        | zero =>
          have hbr : b = r + 1 := by omega
          rw [← hbr]
          exact (symbolicPow_isHomogIdeal hI b hb).2.2.2.2.1 _ β hβ
        | succ a'' =>
          have hsum : (a'' + 1) + b = r + 1 := by omega
          rw [← hsum]
          exact ih ((a'' + 1) + b) (by omega) (a'' + 1) b rfl (by omega) hb _ β (hαp.2 X) hβ
    · refine hsym_ab1.2.2.1 _ _ ?_
      cases b with
      | zero => omega
      | succ b' =>
        cases b' with
        | zero =>
          have har : a = r + 1 := by omega
          rw [← har]
          exact (symbolicPow_isHomogIdeal hI a ha).2.2.2.1 _ _ hαp
        | succ b'' =>
          have hsum : a + (b'' + 1) = r + 1 := by omega
          rw [← hsum]
          exact ih (a + (b'' + 1)) (by omega) a (b'' + 1) rfl ha (by omega) _ _ hαp (hβ.2 X)

private lemma inIdealPow_subset_symbolicPow {R : Type*} [CommRing R] {n : ℕ}
    {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I) :
    ∀ k ≥ 1, ∀ ω, InIdealPow I k ω → ω ∈ symbolicPow I k := by
  intro k hk ω hω
  induction hω with
  | base hα => exact hα
  | @zero k' => exact (symbolicPow_isHomogIdeal hI k' hk).1
  | @add k' α β _ _ ihα ihβ =>
    exact (symbolicPow_isHomogIdeal hI k' hk).2.1 α β (ihα hk) (ihβ hk)
  | @mul k' α β hα hβ ihβ =>
    cases k' with
    | zero =>
      exact hI.2.2.2.1 α β hα
    | succ k'' =>
      have hmul := symbolicPow_mul hI (1 + (k'' + 1)) 1 (k'' + 1) rfl (le_refl 1) (by omega)
        α β hα (ihβ (by omega))
      simpa [add_comm] using hmul

private lemma inIdealPow_smul {R : Type*} [CommRing R] {n : ℕ}
    {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I)
    (r : R) {k : ℕ} {ω : Finset (Fin n) → R} (hω : InIdealPow I k ω) :
    InIdealPow I k (fun S => r * ω S) := by
  induction hω with
  | base hα => exact InIdealPow.base (hI.2.2.1 r _ hα)
  | zero =>
    have : (fun S : Finset (Fin n) => r * (0 : Finset (Fin n) → R) S) = 0 := by
      funext S
      simp
    rw [this]
    exact InIdealPow.zero
  | @add k' α β _ _ ih1 ih2 =>
    have : (fun S => r * (α + β) S) = (fun S => r * α S) + (fun S => r * β S) := by
      funext S
      simp [mul_add]
    rw [this]
    exact InIdealPow.add ih1 ih2
  | mul hα hβ _ =>
    rw [← wedge_smul_left]
    exact InIdealPow.mul (hI.2.2.1 r _ hα) hβ

private lemma inIdealPow_finset_sum {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}
    {I : Set (Finset (Fin n) → R)} (k : ℕ) (s : Finset ι)
    (f : ι → Finset (Fin n) → R) (hf : ∀ i ∈ s, InIdealPow I k (f i)) :
    InIdealPow I k (fun U => ∑ i ∈ s, f i U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change InIdealPow I k 0
    exact InIdealPow.zero
  | insert a t ha ih =>
    have h1 : (fun U => ∑ i ∈ insert a t, f i U) = f a + (fun U => ∑ i ∈ t, f i U) := by
      funext U
      simp [Finset.sum_insert ha]
    rw [h1]
    exact InIdealPow.add (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private def basisForm (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    Finset (Fin n) → R :=
  fun T => if T = S then 1 else 0

private lemma wedge_basisForm {R : Type*} [CommRing R] {n : ℕ}
    {S T : Finset (Fin n)} (hST : Disjoint S T) :
    wedge (basisForm R S) (basisForm R T) =
      fun U => (-1 : R) ^ invCount S T * basisForm R (S ∪ T) U := by
  funext U
  simp only [wedge, basisForm]
  by_cases hU : U = S ∪ T
  · subst hU
    simp only [↓reduceIte, mul_one]
    have hSmem : S ∈ (S ∪ T).powerset := Finset.mem_powerset.mpr Finset.subset_union_left
    rw [← Finset.add_sum_erase _ _ hSmem]
    have hrest : (∑ A ∈ (S ∪ T).powerset.erase S,
        (-1 : R) ^ invCount A ((S ∪ T) \ A) * (if A = S then (1 : R) else 0) *
          (if (S ∪ T) \ A = T then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun A hA => ?_)
      have hne : A ≠ S := (Finset.mem_erase.mp hA).1
      simp [hne]
    have hdiff : (S ∪ T) \ S = T := Finset.union_sdiff_cancel_left hST
    rw [hrest, add_zero, hdiff]
    simp
  · simp only [hU, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero (fun A hA => ?_)
    by_cases hAS : A = S
    · subst hAS
      have hneT : U \ A ≠ T := by
        intro hT
        apply hU
        rw [← hT, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hA)]
      simp [hneT]
    · simp [hAS]

private lemma basisForm_of_disjoint_wedge {R : Type*} [CommRing R] {n : ℕ}
    {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I) {k : ℕ}
    {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hS : basisForm R S ∈ I) (hT : InIdealPow I k (basisForm R T)) :
    InIdealPow I (k + 1) (basisForm R (S ∪ T)) := by
  have hw := InIdealPow.mul hS hT
  rw [wedge_basisForm hST] at hw
  have hsm := inIdealPow_smul hI ((-1 : R) ^ invCount S T) hw
  have heq : (fun U => (-1 : R) ^ invCount S T *
      ((-1 : R) ^ invCount S T * basisForm R (S ∪ T) U)) = basisForm R (S ∪ T) := by
    funext U
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [heq] at hsm
  exact hsm

private lemma form_eq_sum_basis {R : Type*} [CommRing R] {n : ℕ} (ω : Finset (Fin n) → R) :
    ω = fun U => ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      ω S * basisForm R S U := by
  funext U
  have hU : U ∈ (Finset.univ : Finset (Fin n)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ U)
  rw [← Finset.add_sum_erase _ _ hU]
  have hrest : (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase U,
      ω S * basisForm R S U) = 0 := by
    refine Finset.sum_eq_zero (fun S hS => ?_)
    have hne : U ≠ S := Ne.symm (Finset.mem_erase.mp hS).1
    simp [basisForm, hne]
  rw [hrest, add_zero]
  simp [basisForm]

private lemma contract_coord {R : Type*} [CommRing R] {n : ℕ} (j : Fin n)
    (ω : Finset (Fin n) → R) {S : Finset (Fin n)} (hj : j ∉ S) :
    contract (fun i => if i = j then (1 : R) else 0) ω S =
      (-1 : R) ^ posIn j S * ω (insert j S) := by
  unfold contract
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : (∑ i ∈ Finset.univ.erase j,
      if i ∈ S then 0 else (if i = j then (1 : R) else 0) * (-1 : R) ^ posIn i S * ω (insert i S)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [hne]
  rw [hrest, add_zero]
  dsimp only
  rw [if_neg hj, if_pos rfl, one_mul]

private lemma pfaffianIdeal_isHomogIdeal (R : Type*) [CommRing R] (n r : ℕ) :
    IsHomogIdeal (pfaffianIdeal R n r) := by
  refine ⟨fun _ _ => rfl,
    fun α β hα hβ S hS => by simp [hα S hS, hβ S hS],
    fun c α hα S hS => by simp [hα S hS],
    fun α β hα U hU => ?_,
    fun α β hβ U hU => ?_,
    fun α hα p S hS => by simp [homogPart, hα S hS]⟩
  · refine Finset.sum_eq_zero (fun S hS => ?_)
    have hSU : S ⊆ U := Finset.mem_powerset.mp hS
    have hSc : (S.filter (fun i => i.val < r)).card = 0 :=
      Nat.eq_zero_of_le_zero (hU ▸ Finset.card_le_card (Finset.filter_subset_filter _ hSU))
    simp [hα S hSc]
  · refine Finset.sum_eq_zero (fun S hS => ?_)
    have hUS : U \ S ⊆ U := Finset.sdiff_subset
    have hSc : ((U \ S).filter (fun i => i.val < r)).card = 0 :=
      Nat.eq_zero_of_le_zero (hU ▸ Finset.card_le_card (Finset.filter_subset_filter _ hUS))
    simp [hβ (U \ S) hSc]

private lemma pfaffian_symbolicPow {R : Type*} [CommRing R] (n r : ℕ) :
    ∀ k ≥ 1, ∀ ω : Finset (Fin n) → R,
      ω ∈ symbolicPow (pfaffianIdeal R n r) k ↔
      ∀ S : Finset (Fin n), (S.filter (fun i => i.val < r)).card < k → ω S = 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro ω
      constructor
      · intro hω S hS
        exact hω S (by omega)
      · intro hω S hS
        exact hω S (by omega)
    | succ k' =>
      have hk1 := ih (by omega)
      intro ω
      change (ω ∈ symbolicPow (pfaffianIdeal R n r) (k' + 1) ∧
        ∀ X, contract X ω ∈ symbolicPow (pfaffianIdeal R n r) (k' + 1)) ↔ _
      rw [hk1 ω]
      constructor
      · rintro ⟨h1, h2⟩ S hS
        by_cases hlt : (S.filter (fun i => i.val < r)).card < k' + 1
        · exact h1 S hlt
        · have hpos : 0 < (S.filter (fun i => i.val < r)).card := by omega
          rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
          have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
          have hjr : j.val < r := (Finset.mem_filter.mp hj).2
          have hcard_er : ((S.erase j).filter (fun i => i.val < r)).card < k' + 1 := by
            have heq : (S.erase j).filter (fun i => i.val < r) =
                (S.filter (fun i => i.val < r)).erase j := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_erase]
              tauto
            rw [heq, Finset.card_erase_of_mem hj]
            omega
          let ej : Fin n → R := fun i => if i = j then 1 else 0
          have h0 : contract ej ω (S.erase j) = 0 := (hk1 (contract ej ω)).mp (h2 ej) (S.erase j) hcard_er
          rw [contract_coord j ω (Finset.notMem_erase j S), Finset.insert_erase hjS] at h0
          have hmul := congrArg (fun x => (-1 : R) ^ posIn j (S.erase j) * x) h0
          simp only [mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
            one_pow, one_mul] at hmul
          exact hmul
      · intro hω
        refine ⟨fun S hS => hω S (by omega), fun X => (hk1 (contract X ω)).mpr ?_⟩
        intro S hS
        unfold contract
        refine Finset.sum_eq_zero (fun j _ => ?_)
        by_cases hj : j ∈ S
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hcard : ((insert j S).filter (fun i => i.val < r)).card < k' + 2 := by
            rw [Finset.filter_insert]
            split_ifs
            · have := Finset.card_insert_le j (S.filter (fun i => i.val < r))
              omega
            · omega
          rw [hω (insert j S) hcard, mul_zero]

private lemma pfaffian_basis_inIdealPow {R : Type*} [CommRing R] {n r : ℕ} :
    ∀ k ≥ 1, ∀ S : Finset (Fin n), k ≤ (S.filter (fun i => i.val < r)).card →
      InIdealPow (pfaffianIdeal R n r) k (basisForm R S) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro S hS
      refine InIdealPow.base ?_
      intro T hT
      simp only [basisForm]
      split_ifs with hTS
      · subst hTS
        omega
      · rfl
    | succ k' =>
      intro S hS
      have hpos : 0 < (S.filter (fun i => i.val < r)).card := by omega
      rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
      have hjr : j.val < r := (Finset.mem_filter.mp hj).2
      have hT : k' + 1 ≤ ((S.erase j).filter (fun i => i.val < r)).card := by
        have heq : (S.erase j).filter (fun i => i.val < r) =
            (S.filter (fun i => i.val < r)).erase j := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [heq, Finset.card_erase_of_mem hj]
        omega
      have hdisj : Disjoint ({j} : Finset (Fin n)) (S.erase j) := by
        simp [Finset.disjoint_singleton_left]
      have hunion : ({j} : Finset (Fin n)) ∪ S.erase j = S := by
        rw [Finset.singleton_union, Finset.insert_erase hjS]
      have hmem : basisForm R ({j} : Finset (Fin n)) ∈ pfaffianIdeal R n r := by
        intro T hT0
        simp only [basisForm]
        split_ifs with hTj
        · subst hTj
          have h1 : (({j} : Finset (Fin n)).filter (fun i => i.val < r)).card = 1 := by
            rw [Finset.filter_singleton, if_pos hjr, Finset.card_singleton]
          omega
        · rfl
      rw [← hunion]
      exact basisForm_of_disjoint_wedge (pfaffianIdeal_isHomogIdeal R n r) hdisj hmem
        (ih (by omega) (S.erase j) hT)

private lemma degIdeal_isHomogIdeal (R : Type*) [CommRing R] (n d : ℕ) :
    IsHomogIdeal (degIdeal R n d) := by
  refine ⟨fun _ _ => rfl,
    fun α β hα hβ S hS => by simp [hα S hS, hβ S hS],
    fun c α hα S hS => by simp [hα S hS],
    fun α β hα U hU => ?_,
    fun α β hβ U hU => ?_,
    fun α hα p S hS => by simp [homogPart, hα S hS]⟩
  · refine Finset.sum_eq_zero (fun S hS => ?_)
    have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
    simp [hα S (lt_of_le_of_lt hle hU)]
  · refine Finset.sum_eq_zero (fun S _ => ?_)
    have hle : (U \ S).card ≤ U.card := Finset.card_le_card Finset.sdiff_subset
    simp [hβ (U \ S) (lt_of_le_of_lt hle hU)]

private lemma degIdeal_symbolicPow {R : Type*} [CommRing R] (n d : ℕ) (hd : 1 ≤ d) :
    ∀ k ≥ 1, ∀ ω : Finset (Fin n) → R,
      ω ∈ symbolicPow (degIdeal R n d) k ↔ ω ∈ degIdeal R n (d + k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro ω
      have : d + 1 - 1 = d := by omega
      rw [this]
      rfl
    | succ k' =>
      have hk1 := ih (by omega)
      intro ω
      change (ω ∈ symbolicPow (degIdeal R n d) (k' + 1) ∧
        ∀ X, contract X ω ∈ symbolicPow (degIdeal R n d) (k' + 1)) ↔ _
      rw [hk1 ω]
      constructor
      · rintro ⟨h1, h2⟩ S hS
        by_cases hlt : S.card < d + (k' + 1) - 1
        · exact h1 S hlt
        · have hpos : 0 < S.card := by omega
          rcases Finset.card_pos.mp hpos with ⟨j, hjS⟩
          have hcard_er : (S.erase j).card < d + (k' + 1) - 1 := by
            rw [Finset.card_erase_of_mem hjS]
            omega
          let ej : Fin n → R := fun i => if i = j then 1 else 0
          have h0 : contract ej ω (S.erase j) = 0 :=
            (hk1 (contract ej ω)).mp (h2 ej) (S.erase j) hcard_er
          rw [contract_coord j ω (Finset.notMem_erase j S), Finset.insert_erase hjS] at h0
          have hmul := congrArg (fun x => (-1 : R) ^ posIn j (S.erase j) * x) h0
          simp only [mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
            one_pow, one_mul] at hmul
          exact hmul
      · intro hω
        refine ⟨fun S hS => hω S (by omega), fun X => (hk1 (contract X ω)).mpr ?_⟩
        intro S hS
        unfold contract
        refine Finset.sum_eq_zero (fun j _ => ?_)
        by_cases hj : j ∈ S
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hcard : (insert j S).card < d + (k' + 2) - 1 := by
            rw [Finset.card_insert_of_notMem hj]
            omega
          rw [hω (insert j S) hcard, mul_zero]

private lemma degIdeal_inIdealPow_subset {R : Type*} [CommRing R] {n d : ℕ} :
    ∀ k ≥ 1, ∀ ω : Finset (Fin n) → R,
      InIdealPow (degIdeal R n d) k ω → ω ∈ degIdeal R n (k * d) := by
  intro k hk ω hω
  induction hω with
  | base hα => simpa using hα
  | zero => exact fun _ _ => rfl
  | add _ _ ih1 ih2 =>
    intro S hS
    simp [ih1 hk S hS, ih2 hk S hS]
  | @mul k' α β hα _ ihβ =>
    cases k' with
    | zero =>
      simpa using (degIdeal_isHomogIdeal R n d).2.2.2.1 α β hα
    | succ k'' =>
      have hβ' : β ∈ degIdeal R n ((k'' + 1) * d) := ihβ (by omega)
      intro U hU
      refine Finset.sum_eq_zero (fun S hS => ?_)
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      by_cases hSd : S.card < d
      · simp [hα S hSd]
      · have hdiff : (U \ S).card < (k'' + 1) * d := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSU]
          have hle : S.card ≤ U.card := Finset.card_le_card hSU
          have hkd : (k'' + 1 + 1) * d = (k'' + 1) * d + d := by rw [Nat.add_mul, one_mul]
          omega
        simp [hβ' (U \ S) hdiff]

private lemma degIdeal_basis_inIdealPow {R : Type*} [CommRing R] {n d : ℕ} :
    ∀ k ≥ 1, ∀ S : Finset (Fin n), k * d ≤ S.card →
      InIdealPow (degIdeal R n d) k (basisForm R S) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro S hS
      refine InIdealPow.base ?_
      intro T hT
      simp only [basisForm]
      split_ifs with hTS
      · subst hTS
        omega
      · rfl
    | succ k' =>
      intro S hS
      have hdS : d ≤ S.card := by
        have h1 : 1 * d ≤ (k' + 1 + 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      rcases Finset.exists_subset_card_eq hdS with ⟨A, hAS, hAc⟩
      have hrem : (k' + 1) * d ≤ (S \ A).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hAc]
        have hkd : (k' + 1 + 1) * d = (k' + 1) * d + d := by rw [Nat.add_mul, one_mul]
        omega
      have hdisj : Disjoint A (S \ A) := Finset.disjoint_sdiff
      have hunion : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset hAS
      have hmem : basisForm R A ∈ degIdeal R n d := by
        intro T hT
        simp only [basisForm]
        split_ifs with hTA
        · subst hTA
          omega
        · rfl
      rw [← hunion]
      exact basisForm_of_disjoint_wedge (degIdeal_isHomogIdeal R n d) hdisj hmem
        (ih (by omega) (S \ A) hrem)

theorem solution :
    ∀ {R : Type*} [CommRing R] (n : ℕ),
      (∀ (X : Fin n → R) (p : ℕ) (α β : Finset (Fin n) → R),
        (∀ S, S.card ≠ p → α S = 0) →
        contract X (wedge α β) =
          wedge (contract X α) β + fun U => (-1 : R) ^ p * wedge α (contract X β) U) ∧
      (∀ (X : Fin n → R) (ω : Finset (Fin n) → R), contract X (contract X ω) = 0) ∧
      (∀ (I : Set (Finset (Fin n) → R)), IsHomogIdeal I →
        (∀ k ≥ 1, IsHomogIdeal (symbolicPow I k)) ∧
        (∀ k ≥ 1, ∀ ω, ω ∈ symbolicPow I k ↔
          ∀ Xs : List (Fin n → R), Xs.length < k → iterContract Xs ω ∈ I) ∧
        (∀ a ≥ 1, ∀ b ≥ 1, ∀ α β,
          α ∈ symbolicPow I a → β ∈ symbolicPow I b → wedge α β ∈ symbolicPow I (a + b)) ∧
        (∀ k ≥ 1, ∀ ω, InIdealPow I k ω → ω ∈ symbolicPow I k)) ∧
      (∀ (r k : ℕ), r ≤ n → 1 ≤ k →
        IsHomogIdeal (pfaffianIdeal R n r) ∧
        (∀ ω, ω ∈ symbolicPow (pfaffianIdeal R n r) k ↔
          ∀ S : Finset (Fin n), (S.filter (fun i => i.val < r)).card < k → ω S = 0) ∧
        (∀ ω, ω ∈ symbolicPow (pfaffianIdeal R n r) k ↔ InIdealPow (pfaffianIdeal R n r) k ω)) ∧
      (∀ (d k : ℕ), 1 ≤ d → 1 ≤ k →
        IsHomogIdeal (degIdeal R n d) ∧
        (∀ ω, ω ∈ symbolicPow (degIdeal R n d) k ↔ ω ∈ degIdeal R n (d + k - 1)) ∧
        (∀ ω, InIdealPow (degIdeal R n d) k ω ↔ ω ∈ degIdeal R n (k * d)) ∧
        (Nontrivial R → 2 ≤ d → 2 ≤ k → d + k - 1 ≤ n →
          ∃ ω, ω ∈ symbolicPow (degIdeal R n d) k ∧ ¬ InIdealPow (degIdeal R n d) k ω)) := by
  intro R _ n
  refine ⟨fun X p α β hα => contract_wedge_homog X p α β hα,
    fun X ω => contract_contract X ω,
    fun I hI => ⟨symbolicPow_isHomogIdeal hI, symbolicPow_iff_iterContract I,
      fun a ha b hb α β hα hβ => symbolicPow_mul hI (a + b) a b rfl ha hb α β hα hβ,
      inIdealPow_subset_symbolicPow hI⟩,
    fun r k _ hk => ?_,
    fun d k hd hk => ?_⟩
  · have hP : IsHomogIdeal (pfaffianIdeal R n r) := pfaffianIdeal_isHomogIdeal R n r
    refine ⟨hP, pfaffian_symbolicPow n r k hk, fun ω => ⟨fun hω => ?_,
      inIdealPow_subset_symbolicPow hP k hk ω⟩⟩
    have hvan := (pfaffian_symbolicPow n r k hk ω).mp hω
    rw [form_eq_sum_basis ω]
    refine inIdealPow_finset_sum k _ _ (fun S _ => ?_)
    by_cases hlt : (S.filter (fun i => i.val < r)).card < k
    · have : (fun U => ω S * basisForm R S U) = 0 := by
        funext U
        simp [hvan S hlt]
      rw [this]
      exact InIdealPow.zero
    · exact inIdealPow_smul hP (ω S) (pfaffian_basis_inIdealPow k hk S (not_lt.mp hlt))
  · have hD : IsHomogIdeal (degIdeal R n d) := degIdeal_isHomogIdeal R n d
    have hPow : ∀ ω, InIdealPow (degIdeal R n d) k ω ↔ ω ∈ degIdeal R n (k * d) := by
      intro ω
      refine ⟨degIdeal_inIdealPow_subset k hk ω, fun hω => ?_⟩
      rw [form_eq_sum_basis ω]
      refine inIdealPow_finset_sum k _ _ (fun S _ => ?_)
      by_cases hlt : S.card < k * d
      · have : (fun U => ω S * basisForm R S U) = 0 := by
          funext U
          simp [hω S hlt]
        rw [this]
        exact InIdealPow.zero
      · exact inIdealPow_smul hD (ω S) (degIdeal_basis_inIdealPow k hk S (not_lt.mp hlt))
    refine ⟨hD, degIdeal_symbolicPow n d hd k hk, hPow, fun hnt hd2 hk2 hle => ?_⟩
    have hcard_univ : d + k - 1 ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa using hle
    rcases Finset.exists_subset_card_eq hcard_univ with ⟨S₀, _, hS₀c⟩
    refine ⟨basisForm R S₀, (degIdeal_symbolicPow n d hd k hk _).mpr ?_, ?_⟩
    · intro T hT
      simp only [basisForm]
      split_ifs with hTS
      · subst hTS
        omega
      · rfl
    · intro hin
      have hdeg := (hPow _).mp hin
      have hlt : S₀.card < k * d := by
        rw [hS₀c]
        have h1 : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk2
        have h2 : (k - 1) * (d - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
        have h3 : (k - 1) * (d - 1) + (d + k - 1) = k * d := by
          have hk1 : k = (k - 1) + 1 := by omega
          have hd1 : d = (d - 1) + 1 := by omega
          conv_rhs => rw [hk1, hd1]
          rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
          omega
        omega
      have h0 := hdeg S₀ hlt
      simp [basisForm] at h0

end OMA.S_mo_480757

theorem OMA.solution : type_of% @OMA.S_mo_480757.main :=
  OMA.S_mo_480757.solution
