import OMAStatements.S_mo_214784

open OMA.S_mo_214784 Polynomial Finset

private theorem residue_sum {n : ℕ} (hn : 0 < n) (z : ℂ) (hz : z ^ n = 1)
    (S : Finset (Fin n)) (k : ℕ) :
    (∑ r : Fin n, (residueCount S k r : ℂ) * z ^ r.val) =
      ∑ T ∈ S.powersetCard k, z ^ (∑ a ∈ T, a.val) := by
  let residue (T : Finset (Fin n)) : Fin n := ⟨(∑ a ∈ T, a.val) % n, Nat.mod_lt _ hn⟩
  calc
    _ = ∑ r : Fin n, ∑ T ∈ (S.powersetCard k).filter (fun T => residue T = r), z ^ r.val := by
      apply sum_congr rfl
      intro r _
      rw [sum_const, nsmul_eq_mul]
      have hf : (S.powersetCard k).filter (fun T => residue T = r) =
          (S.powersetCard k).filter (fun T => (∑ a ∈ T, a.val) % n = r.val) := by
        ext T
        simp [residue, Fin.ext_iff]
      rw [hf]
      rfl
    _ = ∑ T ∈ S.powersetCard k, z ^ (residue T).val :=
      sum_fiberwise' _ residue _
    _ = _ := sum_congr rfl (fun T _ => (pow_eq_pow_mod _ hz).symm)

private theorem coeff_by_card {n : ℕ} (z : ℂ) (S : Finset (Fin n)) {k : ℕ}
    (hk : k ≤ S.card) :
    (rootProduct z S).coeff (S.card - k) =
      (-1 : ℂ) ^ k * ∑ T ∈ S.powersetCard k, z ^ (∑ a ∈ T, a.val) := by
  classical
  rw [rootProduct, prod_sub, finsetSum_coeff, mul_sum]
  have hfilter : S.powersetCard k = S.powerset.filter (fun T => T.card = k) := by
    ext T
    simp [mem_powersetCard, and_comm]
  rw [hfilter, sum_filter]
  apply sum_congr rfl
  intro T hT
  have hsub := mem_powerset.mp hT
  have hcard := card_le_card hsub
  rw [prod_const, card_sdiff_of_subset hsub, ← map_prod, prod_pow_eq_pow_sum]
  rw [show (-1 : ℂ[X]) ^ T.card = C ((-1 : ℂ) ^ T.card) by simp]
  rw [mul_right_comm, ← map_mul, coeff_C_mul_X_pow]
  by_cases h : T.card = k
  · simp [h]
  · rw [if_neg h, if_neg (show S.card - k ≠ S.card - T.card by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_214784.main := by
  intro n hn z hz S
  have hc (k : ℕ) (hk : k ≤ S.card) :=
    (coeff_by_card z S hk).trans (congrArg (((-1 : ℂ) ^ k) * ·)
      (residue_sum hn z hz.pow_eq_one S k).symm)
  constructor
  · intro h k hk
    simpa only [← hc k hk] using h (S.card - k)
  · intro h j
    by_cases hj : j ≤ S.card
    · have ht := hc (S.card - j) (Nat.sub_le _ _)
      rw [show S.card - (S.card - j) = j by omega] at ht
      simpa only [← ht] using h (S.card - j) (Nat.sub_le _ _)
    · have hd : (rootProduct z S).natDegree = S.card := by
        rw [rootProduct, natDegree_prod_of_monic S _ (fun a _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
      exact ⟨0, le_rfl, by
        simpa using coeff_eq_zero_of_natDegree_lt (p := rootProduct z S)
          (show (rootProduct z S).natDegree < j by omega)⟩
