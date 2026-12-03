import OMAStatements.S_mo_355416

namespace OMA.P_mo_355416

open Finset OMA.S_mo_355416

private def pt (m : ℕ) (x : Fin (m + 1) × Fin (m + 1)) : Fin (m + 1) ⊕ Fin (m + 1) → ℝ
  | Sum.inl a => if a = x.1 then 1 else 0
  | Sum.inr b => if b = x.2 then 1 else 0

private lemma pt_injective (m : ℕ) : Function.Injective (pt m) := by
  intro x y hxy
  have h1 := congrFun hxy (Sum.inl x.1)
  have h2 := congrFun hxy (Sum.inr x.2)
  simp only [pt, ↓reduceIte] at h1 h2
  have hx1 : x.1 = y.1 := by
    by_contra hne
    rw [if_neg hne] at h1
    norm_num at h1
  have hx2 : x.2 = y.2 := by
    by_contra hne
    rw [if_neg hne] at h2
    norm_num at h2
  exact Prod.ext hx1 hx2

private lemma normOne_pt (m : ℕ) (x : Fin (m + 1) × Fin (m + 1)) :
    normOne (pt m x) = 2 := by
  unfold normOne
  rw [Fintype.sum_sum_type]
  have h1 : (∑ a : Fin (m + 1), |pt m x (Sum.inl a)|) = 1 := by
    simp only [pt, apply_ite abs, abs_one, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ b : Fin (m + 1), |pt m x (Sum.inr b)|) = 1 := by
    simp only [pt, apply_ite abs, abs_one, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2]
  norm_num

private lemma normOne_pt_sub (m : ℕ) (x y : Fin (m + 1) × Fin (m + 1)) :
    normOne (pt m x - pt m y) =
      (if x.1 = y.1 then 0 else 2) + (if x.2 = y.2 then 0 else 2) := by
  unfold normOne
  rw [Fintype.sum_sum_type]
  have hside : ∀ (u v : Fin (m + 1)),
      (∑ a : Fin (m + 1), |(if a = u then (1 : ℝ) else 0) - (if a = v then 1 else 0)|) =
        if u = v then 0 else 2 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · rw [if_neg huv]
      have hsplit : (∑ a : Fin (m + 1), |(if a = u then (1 : ℝ) else 0) - (if a = v then 1 else 0)|) =
          ∑ a ∈ ({u, v} : Finset (Fin (m + 1))),
            |(if a = u then (1 : ℝ) else 0) - (if a = v then 1 else 0)| := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        simp [ha.1, ha.2]
      rw [hsplit, Finset.sum_pair huv]
      simp [huv, Ne.symm huv]
      norm_num
  have h1 : (∑ a : Fin (m + 1), |(pt m x - pt m y) (Sum.inl a)|) =
      if x.1 = y.1 then 0 else 2 := by
    simpa [Pi.sub_apply, pt] using hside x.1 y.1
  have h2 : (∑ b : Fin (m + 1), |(pt m x - pt m y) (Sum.inr b)|) =
      if x.2 = y.2 then 0 else 2 := by
    simpa [Pi.sub_apply, pt] using hside x.2 y.2
  rw [h1, h2]

private lemma gram_pt (m : ℕ) (x y : Fin (m + 1) × Fin (m + 1)) :
    gram (pt m) x y =
      -4 + (if x.1 = y.1 then 6 else 0) + (if x.2 = y.2 then 6 else 0) -
        (if x.1 = y.1 ∧ x.2 = y.2 then 4 else 0) := by
  unfold gram
  rw [normOne_pt, normOne_pt, normOne_pt_sub]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2] <;> norm_num

private def eigVec (m : ℕ) (j : Fin m × Fin m) (x : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  ((if x.1 = j.1.succ then (1 : ℝ) else 0) - (if x.1 = 0 then 1 else 0)) *
  ((if x.2 = j.2.succ then (1 : ℝ) else 0) - (if x.2 = 0 then 1 else 0))

private lemma eigVec_linIndep (m : ℕ) : LinearIndependent ℝ (eigVec m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval := congrFun hc (j.1.succ, j.2.succ)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hsingle : ∀ k : Fin m × Fin m,
      c k * eigVec m k (j.1.succ, j.2.succ) = if k = j then c j else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp [eigVec, Fin.succ_ne_zero]
    · rw [if_neg hkj]
      have hne : k.1 ≠ j.1 ∨ k.2 ≠ j.2 := by
        by_contra hall
        push_neg at hall
        exact hkj (Prod.ext hall.1 hall.2)
      rcases hne with h1 | h2
      · have hs : j.1.succ ≠ k.1.succ := fun h => h1 (Fin.succ_injective _ h).symm
        simp [eigVec, hs, Fin.succ_ne_zero]
      · have hs : j.2.succ ≠ k.2.succ := fun h => h2 (Fin.succ_injective _ h).symm
        simp [eigVec, hs, Fin.succ_ne_zero]
  simp_rw [hsingle] at hval
  simpa using hval

private lemma eigVec_row_sum (m : ℕ) (j : Fin m × Fin m) (a : Fin (m + 1)) :
    (∑ b : Fin (m + 1), eigVec m j (a, b)) = 0 := by
  change (∑ b : Fin (m + 1),
      ((if a = j.1.succ then (1 : ℝ) else 0) - if a = 0 then 1 else 0) *
        ((if b = j.2.succ then (1 : ℝ) else 0) - if b = 0 then 1 else 0)) = 0
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sub_self, mul_zero]

private lemma eigVec_col_sum (m : ℕ) (j : Fin m × Fin m) (b : Fin (m + 1)) :
    (∑ a : Fin (m + 1), eigVec m j (a, b)) = 0 := by
  change (∑ a : Fin (m + 1),
      ((if a = j.1.succ then (1 : ℝ) else 0) - if a = 0 then 1 else 0) *
        ((if b = j.2.succ then (1 : ℝ) else 0) - if b = 0 then 1 else 0)) = 0
  rw [← Finset.sum_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sub_self, zero_mul]

private lemma eigVec_eigenvalue (m : ℕ) (j : Fin m × Fin m) (x : Fin (m + 1) × Fin (m + 1)) :
    (∑ y : Fin (m + 1) × Fin (m + 1), gram (pt m) x y * eigVec m j y) =
      (-4 : ℝ) * eigVec m j x := by
  simp_rw [gram_pt]
  have h1 : (∑ y : Fin (m + 1) × Fin (m + 1), (-4 : ℝ) * eigVec m j y) = 0 := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp [eigVec_row_sum]
  have h2 : (∑ y : Fin (m + 1) × Fin (m + 1),
      (if x.1 = y.1 then (6 : ℝ) else 0) * eigVec m j y) = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun a _ => by
      dsimp only
      by_cases h : x.1 = a
      · simp only [h, ↓reduceIte, ← Finset.mul_sum, eigVec_row_sum, mul_zero]
      · simp [h]
  have h3 : (∑ y : Fin (m + 1) × Fin (m + 1),
      (if x.2 = y.2 then (6 : ℝ) else 0) * eigVec m j y) = 0 := by
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_eq_zero fun b _ => by
      dsimp only
      by_cases h : x.2 = b
      · simp only [h, ↓reduceIte, ← Finset.mul_sum, eigVec_col_sum, mul_zero]
      · simp [h]
  have h4 : (∑ y : Fin (m + 1) × Fin (m + 1),
      (if x.1 = y.1 ∧ x.2 = y.2 then (4 : ℝ) else 0) * eigVec m j y) = 4 * eigVec m j x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : ¬ (x.1 = y.1 ∧ x.2 = y.2) := fun h => hyx (Prod.ext h.1.symm h.2.symm)
      simp [hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  calc ∑ y : Fin (m + 1) × Fin (m + 1),
        (-4 + (if x.1 = y.1 then 6 else 0) + (if x.2 = y.2 then 6 else 0) -
          (if x.1 = y.1 ∧ x.2 = y.2 then 4 else 0)) * eigVec m j y
      = (∑ y, (-4 : ℝ) * eigVec m j y) +
        (∑ y, (if x.1 = y.1 then (6 : ℝ) else 0) * eigVec m j y) +
        (∑ y, (if x.2 = y.2 then (6 : ℝ) else 0) * eigVec m j y) -
        (∑ y, (if x.1 = y.1 ∧ x.2 = y.2 then (4 : ℝ) else 0) * eigVec m j y) := by
          simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 0 + 0 + 0 - 4 * eigVec m j x := by rw [h1, h2, h3, h4]
    _ = -4 * eigVec m j x := by ring

theorem solution : type_of% @OMA.S_mo_355416.main := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  refine ⟨Fin (m + 1) × Fin (m + 1), Fin m × Fin m, Fin (m + 1) ⊕ Fin (m + 1),
    inferInstance, inferInstance, inferInstance, ?_⟩
  refine ⟨pt m, pt_injective m, by simp, eigVec m, eigVec_linIndep m,
    fun j => ⟨-4, by norm_num, eigVec_eigenvalue m j⟩, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm_pos : (0 : ℝ) < m := lt_trans (div_pos (by norm_num) hε) hm
  have h2 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  nlinarith

end OMA.P_mo_355416

theorem OMA.solution : type_of% @OMA.S_mo_355416.main :=
  OMA.P_mo_355416.solution
