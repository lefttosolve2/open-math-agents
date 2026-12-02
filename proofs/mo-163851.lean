import OMAStatements.S_mo_163851
import Mathlib

open OMA.S_mo_163851

theorem OMA.ne163851 {m : ℕ} (z : Fin m → ℂ) (hz : Function.Injective z) (k : Fin m) :
    b z k ≠ 0 := by
  unfold b
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hz h)

theorem OMA.zero163851 {m : ℕ} (z : Fin m → ℂ) (p q : Fin m) (hpq : p ≠ q) (h : z p = z q) :
    b z p = 0 := by
  unfold b
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩)
    (sub_eq_zero.2 h.symm)

theorem OMA.coeff163851 {m : ℕ} (z : Fin m → ℂ) (j : Fin m) :
    (Lagrange.basis Finset.univ z j).coeff (m - 1)
      = ∏ i ∈ Finset.univ.erase j, (z j - z i)⁻¹ := by
  unfold Lagrange.basis
  have hcard : (Finset.univ.erase j).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have h := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ.erase j)
    (fun i => Lagrange.basisDivisor (z j) (z i)) 1 (fun i _ => by
      unfold Lagrange.basisDivisor
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _))
  rw [hcard, mul_one] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Lagrange.basisDivisor
  simp [Polynomial.coeff_X_one]

theorem OMA.sum163851 {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℂ) (hz : Function.Injective z) :
    ∑ k, (b z k)⁻¹ = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h1 := Lagrange.sum_basis (s := Finset.univ) (v := z) hz.injOn Finset.univ_nonempty
  have h2 := congrArg (fun p : Polynomial ℂ => p.coeff (m - 1)) h1
  simp only [Polynomial.finsetSum_coeff, OMA.coeff163851] at h2
  have h3 : (1 : Polynomial ℂ).coeff (m - 1) = 0 := by
    rw [Polynomial.coeff_one]
    exact if_neg (by omega)
  rw [h3] at h2
  have hb : ∀ k, (b z k)⁻¹ = (-1) ^ (m - 1) * ∏ i ∈ Finset.univ.erase k, (z k - z i)⁻¹ := by
    intro k
    unfold b
    rw [← Finset.prod_inv_distrib]
    have e : ∀ i, (z i - z k)⁻¹ = -(z k - z i)⁻¹ := fun i => by rw [← neg_sub, inv_neg]
    simp only [e]
    rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl fun k _ => hb k, ← Finset.mul_sum, h2, mul_zero]

theorem OMA.b3163851 (z : Fin 3 → ℂ) :
    b z 0 = (z 1 - z 0) * (z 2 - z 0) ∧ b z 1 = (z 0 - z 1) * (z 2 - z 1)
      ∧ b z 2 = (z 0 - z 2) * (z 1 - z 2) := by
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold b
    rw [e0, Finset.prod_pair (by decide)]
  · unfold b
    rw [e1, Finset.prod_pair (by decide)]
  · unfold b
    rw [e2, Finset.prod_pair (by decide)]

theorem OMA.b4163851 (z : Fin 4 → ℂ) :
    b z 0 = (z 1 - z 0) * ((z 2 - z 0) * (z 3 - z 0))
      ∧ b z 1 = (z 0 - z 1) * ((z 2 - z 1) * (z 3 - z 1))
      ∧ b z 2 = (z 0 - z 2) * ((z 1 - z 2) * (z 3 - z 2))
      ∧ b z 3 = (z 0 - z 3) * ((z 1 - z 3) * (z 2 - z 3)) := by
  have e0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have e1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have e2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have e3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold b
    rw [e0, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  · unfold b
    rw [e1, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  · unfold b
    rw [e2, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  · unfold b
    rw [e3, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]

theorem OMA.sub163851 (m : ℕ) (hm : 2 ≤ m) : Set.range (b (m := m)) ⊆ Allowed m := by
  rintro β ⟨z, rfl⟩
  by_cases hz : Function.Injective z
  · exact Or.inl ⟨fun k => OMA.ne163851 z hz k, OMA.sum163851 hm z hz⟩
  · obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.1 hz
    exact Or.inr ⟨p, q, hne, OMA.zero163851 z p q hne hpq, OMA.zero163851 z q p hne.symm hpq.symm⟩

/-- Four distinct points never give alternating signs. -/
theorem OMA.four163851 (z : Fin 4 → ℂ) (hz : Function.Injective z) (c : ℂ)
    (h0 : b z 0 = c) (h1 : b z 1 = -c) (h2 : b z 2 = c) (h3 : b z 3 = -c) (hc : c ≠ 0) :
    False := by
  obtain ⟨e0, e1, e2, e3⟩ := OMA.b4163851 z
  have d01 : z 0 - z 1 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d02 : z 0 - z 2 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d03 : z 0 - z 3 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d12 : z 1 - z 2 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d13 : z 1 - z 3 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d23 : z 2 - z 3 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d10 : z 1 - z 0 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d20 : z 2 - z 0 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d30 : z 3 - z 0 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d21 : z 2 - z 1 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d31 : z 3 - z 1 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have d32 : z 3 - z 2 ≠ 0 := sub_ne_zero.2 fun h => by simpa using hz h
  have L1 : z 0 / ((z 1 - z 0) * ((z 2 - z 0) * (z 3 - z 0)))
      + z 1 / ((z 0 - z 1) * ((z 2 - z 1) * (z 3 - z 1)))
      + z 2 / ((z 0 - z 2) * ((z 1 - z 2) * (z 3 - z 2)))
      + z 3 / ((z 0 - z 3) * ((z 1 - z 3) * (z 2 - z 3))) = 0 := by
    field_simp
    ring
  have L2 : z 0 ^ 2 / ((z 1 - z 0) * ((z 2 - z 0) * (z 3 - z 0)))
      + z 1 ^ 2 / ((z 0 - z 1) * ((z 2 - z 1) * (z 3 - z 1)))
      + z 2 ^ 2 / ((z 0 - z 2) * ((z 1 - z 2) * (z 3 - z 2)))
      + z 3 ^ 2 / ((z 0 - z 3) * ((z 1 - z 3) * (z 2 - z 3))) = 0 := by
    field_simp
    ring
  rw [← e0, ← e1, ← e2, ← e3, h0, h1, h2, h3] at L1 L2
  have S1 : z 0 - z 1 + z 2 - z 3 = 0 := by
    field_simp at L1
    linear_combination L1
  have S2 : z 0 ^ 2 - z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2 = 0 := by
    field_simp at L2
    linear_combination L2
  have hprod : (z 0 - z 1) * (z 0 - z 3) = 0 := by
    have h2' : 2 * ((z 0 - z 1) * (z 0 - z 3)) = 0 := by
      linear_combination S2 - (z 1 + z 3 - z 0 + z 2) * S1
    exact (mul_eq_zero.1 h2').resolve_left two_ne_zero
  rcases mul_eq_zero.1 hprod with h | h
  · exact d01 h
  · exact d03 h

theorem OMA.solution : type_of% @OMA.S_mo_163851.main := by
  refine ⟨fun m hm z hz => ⟨fun k => OMA.ne163851 z hz k, OMA.sum163851 hm z hz⟩,
    fun m hm => OMA.sub163851 m hm, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm (OMA.sub163851 3 (by norm_num))
    rintro β (⟨hne, hsum⟩ | ⟨p, q, hpq, hp, hq⟩)
    · rw [Fin.sum_univ_three] at hsum
      have h0 := hne 0
      have h1 := hne 1
      have h2 := hne 2
      have hcond : β 1 * β 2 + β 0 * β 2 + β 0 * β 1 = 0 := by
        field_simp at hsum
        linear_combination hsum
      have h01 : β 0 + β 1 ≠ 0 := by
        intro h
        have h4 : β 0 * β 1 = 0 := by linear_combination hcond - β 2 * h
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact h0 h5
        · exact h1 h5
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (β 0 + β 1) (n := 2) (by norm_num)
      have hu0 : u ≠ 0 := by
        rintro rfl
        apply h01
        rw [← hu]
        ring
      have hx : u * (β 0 / u) = β 0 := by field_simp
      have hq2 : (β 0 / u) ^ 2 = β 0 + β 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hu0)]
        linear_combination (-(β 0 + β 2)) * hu - hcond
      refine ⟨![0, u, β 0 / u], ?_⟩
      obtain ⟨e0, e1, e2⟩ := OMA.b3163851 ![0, u, β 0 / u]
      funext k
      fin_cases k
      · show b ![0, u, β 0 / u] 0 = β 0
        rw [e0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        linear_combination hx
      · show b ![0, u, β 0 / u] 1 = β 1
        rw [e1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        linear_combination (-1 : ℂ) * hx + hu
      · show b ![0, u, β 0 / u] 2 = β 2
        rw [e2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        linear_combination (-1 : ℂ) * hx + hq2
    · have h3 : ∀ p q : Fin 3, p ≠ q → ∃ r : Fin 3, ∀ k : Fin 3, k ≠ r → k = p ∨ k = q := by
        decide
      have h3' : ∀ k r : Fin 3, k ≠ r → ∃ k' : Fin 3, k' ≠ k ∧ k' ≠ r := by decide
      obtain ⟨r, hr⟩ := h3 p q hpq
      have hβ : ∀ k, k ≠ r → β k = 0 := by
        intro k hk
        rcases hr k hk with rfl | rfl
        · exact hp
        · exact hq
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β r) (n := 2) (by norm_num)
      refine ⟨fun k => if k = r then w else 0, ?_⟩
      funext k
      by_cases hk : k = r
      · subst hk
        unfold b
        have hc : ∀ j ∈ Finset.univ.erase k,
            ((fun k' : Fin 3 => if k' = k then w else 0) j - (fun k' : Fin 3 => if k' = k then w else 0) k)
              = -w := by
          intro j hj
          simp [Finset.ne_of_mem_erase hj]
        rw [Finset.prod_congr rfl hc, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, ← hw]
        ring
      · obtain ⟨k', hk'k, hk'r⟩ := h3' k r hk
        rw [hβ k hk]
        apply OMA.zero163851 _ k k' hk'k.symm
        simp [hk, hk'r]
  · rintro ⟨z, c, hz, hc⟩
    have hb := fun k => OMA.ne163851 z hz k
    have c0 := hc 0
    have c1 := hc 1
    have c2 := hc 2
    have c3 := hc 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
    have hcne : c ≠ 0 := by
      rintro rfl
      rw [zero_mul] at c0
      exact one_ne_zero c0
    refine OMA.four163851 z hz c ?_ ?_ ?_ ?_ hcne
    · have := hb 0
      field_simp at c0
      linear_combination c0
    · have := hb 1
      field_simp at c1
      linear_combination -c1
    · have := hb 2
      field_simp at c2
      linear_combination c2
    · have := hb 3
      field_simp at c3
      linear_combination -c3
  · rintro ⟨z, hzb⟩
    have c0 := congrFun hzb 0
    have c1 := congrFun hzb 1
    have c2 := congrFun hzb 2
    have c3 := congrFun hzb 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
    by_cases hz : Function.Injective z
    · exact OMA.four163851 z hz 1 c0 c1 c2 c3 one_ne_zero
    · obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.1 hz
      have hzero := OMA.zero163851 z p q hne hpq
      have hval := congrFun hzb p
      rw [hzero] at hval
      fin_cases p <;> simp at hval
