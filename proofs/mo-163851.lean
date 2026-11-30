import OMAStatements.S_mo_163851

namespace OMA.X_mo_163851
open OMA.S_mo_163851

theorem b_ne {m : ℕ} (z : Fin m → ℂ) (hz : Function.Injective z) (k : Fin m) : b z k ≠ 0 := by
  unfold b
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have : j ≠ k := Finset.ne_of_mem_erase hj
  exact sub_ne_zero.mpr (fun h => this (hz h))

theorem sum_inv {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℂ) (hz : Function.Injective z) :
    ∑ k, (b z k)⁻¹ = 0 := by
  have key := Lagrange.coeff_eq_sum (s := Finset.univ) (v := z) (P := (1 : Polynomial ℂ))
    (hz.injOn) (by
      rw [Polynomial.degree_one, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (show 0 < m by omega))
  rw [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_one,
    if_neg (by omega)] at key
  simp only [Polynomial.eval_one, one_div] at key
  have hb : ∀ k, b z k = (-1) ^ (m - 1) * ∏ j ∈ Finset.univ.erase k, (z k - z j) := by
    intro k
    unfold b
    have hc : (Finset.univ.erase k).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hc, ← Finset.prod_neg]
    exact Finset.prod_congr rfl (fun j _ => by ring)
  simp only [hb, mul_inv]
  rw [← Finset.mul_sum, ← key, mul_zero]

theorem b_zero {m : ℕ} (z : Fin m → ℂ) (p q : Fin m) (hpq : p ≠ q) (h : z p = z q) :
    b z p = 0 := by
  unfold b
  apply Finset.prod_eq_zero (i := q) (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ _⟩)
  rw [h, sub_self]

theorem b3 (z : Fin 3 → ℂ) : b z 0 = (z 1 - z 0) * (z 2 - z 0) ∧
    b z 1 = (z 0 - z 1) * (z 2 - z 1) ∧ b z 2 = (z 0 - z 2) * (z 1 - z 2) := by
  have e0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  unfold b
  rw [e0, e1, e2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]
  exact ⟨rfl, rfl, rfl⟩

theorem b4 (z : Fin 4 → ℂ) : b z 0 = (z 1 - z 0) * ((z 2 - z 0) * (z 3 - z 0)) ∧
    b z 1 = (z 0 - z 1) * ((z 2 - z 1) * (z 3 - z 1)) ∧
    b z 2 = (z 0 - z 2) * ((z 1 - z 2) * (z 3 - z 2)) ∧
    b z 3 = (z 0 - z 3) * ((z 1 - z 3) * (z 2 - z 3)) := by
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  unfold b
  rw [e0, e1, e2, e3]
  simp [Finset.prod_insert, Finset.prod_pair]

theorem part4 : ¬ ∃ (z : Fin 4 → ℂ) (c : ℂ), Function.Injective z ∧
      ∀ k, (![1, -1, 1, -1] : Fin 4 → ℂ) k = c * (b z k)⁻¹ := by
  rintro ⟨z, c, hz, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons] at h0 h1 h2 h3
  have hc : c ≠ 0 := by rintro rfl; simp at h0
  have e02 : b z 0 = b z 2 := by
    have : c * (b z 0)⁻¹ = c * (b z 2)⁻¹ := h0.symm.trans h2
    exact inv_injective (mul_left_cancel₀ hc this)
  have e13 : b z 1 = b z 3 := by
    have : c * (b z 1)⁻¹ = c * (b z 3)⁻¹ := h1.symm.trans h3
    exact inv_injective (mul_left_cancel₀ hc this)
  obtain ⟨q0, q1, q2, q3⟩ := b4 z
  rw [q0, q2] at e02
  rw [q1, q3] at e13
  have n02 : z 2 - z 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hz h) (by decide))
  have n13 : z 3 - z 1 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hz h) (by decide))
  have A : (z 1 - z 0) * (z 3 - z 0) + (z 1 - z 2) * (z 3 - z 2) = 0 := by
    have : (z 2 - z 0) * ((z 1 - z 0) * (z 3 - z 0) + (z 1 - z 2) * (z 3 - z 2)) = 0 := by
      linear_combination e02
    exact (mul_eq_zero.mp this).resolve_left n02
  have B : (z 0 - z 1) * (z 2 - z 1) + (z 0 - z 3) * (z 2 - z 3) = 0 := by
    have : (z 3 - z 1) * ((z 0 - z 1) * (z 2 - z 1) + (z 0 - z 3) * (z 2 - z 3)) = 0 := by
      linear_combination e13
    exact (mul_eq_zero.mp this).resolve_left n13
  have hST : (z 0 + z 2 - z 1 - z 3) ^ 2 = 0 := by linear_combination A + B
  have hS : z 0 + z 2 - z 1 - z 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hST
  have hD : (z 0 - z 2 - (z 1 - z 3)) * (z 0 - z 2 + (z 1 - z 3)) = 0 := by
    linear_combination A - B
  rcases mul_eq_zero.mp hD with h | h
  · have : z 0 = z 1 := by linear_combination (h + hS) / 2
    exact absurd (hz this) (by decide)
  · have : z 0 = z 3 := by linear_combination (h + hS) / 2
    exact absurd (hz this) (by decide)

end OMA.X_mo_163851

open OMA.X_mo_163851 OMA.S_mo_163851 in
theorem OMA.solution : type_of% @OMA.S_mo_163851.main := by
  have P1 : ∀ m, 2 ≤ m → ∀ z : Fin m → ℂ, Function.Injective z →
      (∀ k, b z k ≠ 0) ∧ ∑ k, (b z k)⁻¹ = 0 :=
    fun m hm z hz => ⟨b_ne z hz, sum_inv hm z hz⟩
  have P2 : ∀ m, 2 ≤ m → Set.range (b (m := m)) ⊆ Allowed m := by
    rintro m hm _ ⟨z, rfl⟩
    by_cases hz : Function.Injective z
    · exact Or.inl (P1 m hm z hz)
    · right
      simp only [Function.Injective, not_forall] at hz
      obtain ⟨p, q, hpq, hne⟩ := hz
      exact ⟨p, q, hne, b_zero z p q hne hpq, b_zero z q p (Ne.symm hne) hpq.symm⟩
  refine ⟨P1, P2, ?_, part4, ?_⟩
  · apply Set.Subset.antisymm (P2 3 (by norm_num))
    rintro β (⟨hnz, hs⟩ | ⟨p, q, hpq, hp, hq⟩)
    · rw [Fin.sum_univ_three] at hs
      have h0 := hnz 0
      have h1 := hnz 1
      have h2 := hnz 2
      have hrel : β 2 * (β 0 + β 1) = - (β 0 * β 1) := by
        field_simp at hs
        linear_combination hs
      have hS : β 0 + β 1 ≠ 0 := by
        intro h; rw [h, mul_zero] at hrel
        exact mul_ne_zero h0 h1 (neg_eq_zero.mp hrel.symm)
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (β 0 + β 1) (n := 2) (by norm_num)
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hS hu.symm
      refine ⟨![0, u, β 0 / u], ?_⟩
      obtain ⟨q0, q1, q2⟩ := b3 ![0, u, β 0 / u]
      have e0 : b ![0, u, β 0 / u] 0 = β 0 := by
        rw [q0]; simp; field_simp
      have e1 : b ![0, u, β 0 / u] 1 = β 1 := by
        rw [q1]; simp; field_simp; linear_combination hu
      have e2 : b ![0, u, β 0 / u] 2 = β 2 := by
        rw [q2]; simp
        field_simp
        linear_combination (-(β 0 + β 2)) * hu - hrel
      funext k
      fin_cases k
      exacts [e0, e1, e2]
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β 0 + β 1 + β 2) (n := 2) (by norm_num)
      refine ⟨fun i => if β i = 0 then 0 else w, ?_⟩
      obtain ⟨q0, q1, q2⟩ := b3 (fun i => if β i = 0 then 0 else w)
      fin_cases p <;> fin_cases q <;> simp at hpq hp hq <;>
        funext k <;> fin_cases k <;> simp [q0, q1, q2, hp, hq] <;>
        split_ifs <;> simp_all <;> linear_combination hw
  · rintro ⟨z, hz⟩
    by_cases hi : Function.Injective z
    · apply part4
      refine ⟨z, 1, hi, fun k => ?_⟩
      rw [hz]
      fin_cases k <;> simp
    · simp only [Function.Injective, not_forall] at hi
      obtain ⟨p, q, hpq, hne⟩ := hi
      have := b_zero z p q hne hpq
      rw [hz] at this
      fin_cases p <;> simp at this
