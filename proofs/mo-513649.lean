import OMAStatements.S_mo_513649
import Mathlib

namespace OMA.P513649

open OMA.S_mo_513649 Polynomial

theorem sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem weight_eq_sum {n : ℕ} (w : Fin n → ZMod 2) :
    weight w = ∑ j, (if w j ≠ 0 then 1 else 0) := by
  unfold weight
  rw [Finset.card_filter]

theorem weight_cons {n : ℕ} (a : ZMod 2) (v : Fin n → ZMod 2) :
    weight (Fin.cons a v : Fin (n + 1) → ZMod 2) = (if a ≠ 0 then 1 else 0) + weight v := by
  rw [weight_eq_sum, weight_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem sum_cons {n : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (n + 1) → ZMod 2) → M) :
    ∑ c, F c = ∑ a, ∑ v : Fin n → ZMod 2, F (Fin.cons a v) := by
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem coordL (k : ℕ) (c : Fin (k + 2) → ZMod 2) (i : Fin (k + 2)) :
    Matrix.vecMul c (G (k + 2)) (Fin.castAdd (k + 2) i) =
      if i.val < 3 then c 1 + ∑ t : Fin k, c t.succ.succ
      else c 0 + ∑ t : Fin k, c t.succ.succ := by
  have hG0 : G (k + 2) 0 (Fin.castAdd (k + 2) i) = if i.val < 3 then 0 else 1 := by
    simp [G]
  have hG1 : G (k + 2) 1 (Fin.castAdd (k + 2) i) = if i.val < 3 then 1 else 0 := by
    simp [G]
  have hGs : ∀ t : Fin k, G (k + 2) t.succ.succ (Fin.castAdd (k + 2) i) = 1 := by
    intro t
    simp [G]
  simp only [Matrix.vecMul, dotProduct]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hG0, hG1]
  simp only [hGs, mul_one]
  split_ifs <;> ring

theorem coordR (k : ℕ) (c : Fin (k + 2) → ZMod 2) (i : Fin (k + 2)) :
    Matrix.vecMul c (G (k + 2)) (Fin.natAdd (k + 2) i) = c i := by
  have hGR : ∀ r, G (k + 2) r (Fin.natAdd (k + 2) i) = if r = i then 1 else 0 := by
    intro r
    unfold G
    have h1 : ¬ ((Fin.natAdd (k + 2) i).val < k + 2) := by simp
    rw [if_neg h1]
    by_cases h : r = i
    · subst h
      simp <;> omega
    · rw [if_neg h, if_neg]
      intro h2
      apply h
      ext
      simp at h2
      omega
  simp only [Matrix.vecMul, dotProduct, hGR]
  simp

theorem count3 (k : ℕ) (hk : 1 ≤ k) (a b : ℕ) :
    ∑ i : Fin (k + 2), (if i.val < 3 then a else b) = 3 * a + (k - 1) * b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 3 then a else b) (k + 2)]
  rw [← Finset.sum_range_add_sum_Ico _ (show 3 ≤ k + 2 by omega)]
  have h1 : ∑ i ∈ Finset.range 3, (if i < 3 then a else b) = 3 * a := by
    simp [Finset.sum_range_succ]
    ring
  have h2 : ∑ i ∈ Finset.Ico 3 (k + 2), (if i < 3 then a else b) = (k - 1) * b := by
    rw [Finset.sum_congr rfl (g := fun _ => b)]
    · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      congr 1
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [if_neg (by omega)]
  rw [h1, h2]

theorem wt_code (k : ℕ) (hk : 1 ≤ k) (c : Fin (k + 2) → ZMod 2) :
    weight (Matrix.vecMul c (G (k + 2))) =
      3 * (if c 1 + ∑ t : Fin k, c t.succ.succ ≠ 0 then 1 else 0) +
        (k - 1) * (if c 0 + ∑ t : Fin k, c t.succ.succ ≠ 0 then 1 else 0) + weight c := by
  rw [weight_eq_sum, Fin.sum_univ_add]
  simp only [coordL, coordR]
  rw [← weight_eq_sum c, ← count3 k hk]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < 3 <;> simp [h]

theorem parity {k : ℕ} (v : Fin k → ZMod 2) : ∑ i, v i = (weight v : ZMod 2) := by
  rw [weight_eq_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  generalize v i = a
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 a with rfl | rfl <;> simp

theorem gen1 (k : ℕ) : ∑ v : Fin k → ZMod 2, (X : ℚ[X]) ^ weight v = (1 + X) ^ k := by
  have h : ∀ v : Fin k → ZMod 2, (X : ℚ[X]) ^ weight v =
      ∏ i, (if v i = 0 then (1 : ℚ[X]) else X) := by
    intro v
    rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
    rfl
  simp only [h]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : ZMod 2) => if a = 0 then (1 : ℚ[X]) else X)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_zmod2]
  simp

theorem gen2 (k : ℕ) :
    ∑ v : Fin k → ZMod 2, (-1 : ℚ[X]) ^ weight v * X ^ weight v = (1 - X) ^ k := by
  have h : ∀ v : Fin k → ZMod 2, (-1 : ℚ[X]) ^ weight v * X ^ weight v =
      ∏ i, (if v i = 0 then (1 : ℚ[X]) else -X) := by
    intro v
    rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul, ← mul_pow,
      neg_one_mul]
    rfl
  simp only [h]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : ZMod 2) => if a = 0 then (1 : ℚ[X]) else -X)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_zmod2]
  simp [sub_eq_add_neg]

theorem half_two (p : ℚ[X]) : C (1 / 2 : ℚ) * (p + p) = p := by
  have h : C (1 / 2 : ℚ) * 2 = 1 := by
    rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  linear_combination p * h

theorem split_par (k : ℕ) (h : ZMod 2 → ℕ) :
    ∑ v : Fin k → ZMod 2, (X : ℚ[X]) ^ (h (∑ i, v i) + weight v) =
      X ^ (h 0) * (C (1 / 2 : ℚ) * ((1 + X) ^ k + (1 - X) ^ k)) +
        X ^ (h 1) * (C (1 / 2 : ℚ) * ((1 + X) ^ k - (1 - X) ^ k)) := by
  have hpt : ∀ v : Fin k → ZMod 2, (X : ℚ[X]) ^ (h (∑ i, v i) + weight v) =
      X ^ (h 0) * (C (1 / 2 : ℚ) * (X ^ weight v + (-1) ^ weight v * X ^ weight v)) +
        X ^ (h 1) * (C (1 / 2 : ℚ) * (X ^ weight v - (-1) ^ weight v * X ^ weight v)) := by
    intro v
    rw [parity v]
    rcases Nat.even_or_odd (weight v) with he | ho
    · rw [(ZMod.natCast_eq_zero_iff_even).mpr he, he.neg_one_pow, one_mul, sub_self,
        mul_zero, mul_zero, add_zero, half_two, pow_add]
    · rw [(ZMod.natCast_eq_one_iff_odd).mpr ho, ho.neg_one_pow, neg_one_mul, sub_neg_eq_add,
        add_neg_cancel, mul_zero, mul_zero, zero_add, half_two, pow_add]
  simp only [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, gen1, gen2]

theorem solution_aux (k : ℕ) (hk : 1 ≤ k) :
    weightEnum (k + 2) = C (1 / 2 : ℚ) *
      (((1 + X) ^ k + (1 - X) ^ k) * (1 + X ^ 4 + X ^ k + X ^ (k + 4)) +
        ((1 + X) ^ k - (1 - X) ^ k) * (X ^ 2 + X ^ 4 + X ^ k + X ^ (k + 2))) := by
  have hinj : ∀ c ∈ (Finset.univ : Finset (Fin (k + 2) → ZMod 2)),
      ∀ c' ∈ (Finset.univ : Finset (Fin (k + 2) → ZMod 2)),
      Matrix.vecMul c (G (k + 2)) = Matrix.vecMul c' (G (k + 2)) → c = c' := by
    intro c _ c' _ hcc
    funext i
    have := congrFun hcc (Fin.natAdd (k + 2) i)
    rwa [coordR, coordR] at this
  unfold weightEnum code
  rw [Finset.sum_image hinj]
  simp only [wt_code k hk]
  rw [sum_cons]
  simp only [sum_cons, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, weight_cons]
  have hre : ∀ a b : ZMod 2, ∀ v : Fin k → ZMod 2,
      (X : ℚ[X]) ^ (3 * (if b + ∑ t, v t ≠ 0 then 1 else 0) +
        (k - 1) * (if a + ∑ t, v t ≠ 0 then 1 else 0) +
        ((if a ≠ 0 then 1 else 0) + ((if b ≠ 0 then 1 else 0) + weight v))) =
      X ^ ((fun s : ZMod 2 => 3 * (if b + s ≠ 0 then 1 else 0) +
        (k - 1) * (if a + s ≠ 0 then 1 else 0) +
        ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0))) (∑ t, v t) + weight v) := by
    intro a b v
    congr 1
    simp only
    omega
  have inner : ∀ a b : ZMod 2,
      ∑ v : Fin k → ZMod 2, (X : ℚ[X]) ^ (3 * (if b + ∑ t, v t ≠ 0 then 1 else 0) +
        (k - 1) * (if a + ∑ t, v t ≠ 0 then 1 else 0) +
        ((if a ≠ 0 then 1 else 0) + ((if b ≠ 0 then 1 else 0) + weight v))) =
      X ^ (3 * (if b + 0 ≠ 0 then 1 else 0) + (k - 1) * (if a + 0 ≠ 0 then 1 else 0) +
          ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0))) *
          (C (1 / 2 : ℚ) * ((1 + X) ^ k + (1 - X) ^ k)) +
        X ^ (3 * (if b + 1 ≠ 0 then 1 else 0) + (k - 1) * (if a + 1 ≠ 0 then 1 else 0) +
          ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0))) *
          (C (1 / 2 : ℚ) * ((1 + X) ^ k - (1 - X) ^ k)) := by
    intro a b
    rw [Finset.sum_congr rfl (fun v _ => hre a b v)]
    exact split_par k (fun s : ZMod 2 => 3 * (if b + s ≠ 0 then 1 else 0) +
        (k - 1) * (if a + s ≠ 0 then 1 else 0) +
        ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0)))
  simp only [inner]
  rw [sum_zmod2, sum_zmod2, sum_zmod2]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [h10, h11, zero_add, add_zero, ne_eq, not_true_eq_false, not_false_eq_true,
    if_true, if_false, Nat.add_sub_cancel]
  ring

end OMA.P513649

theorem OMA.solution : type_of% @OMA.S_mo_513649.main := by
  intro m hm h4
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [OMA.P513649.solution_aux k hk]
  simp only [Nat.add_sub_cancel]
