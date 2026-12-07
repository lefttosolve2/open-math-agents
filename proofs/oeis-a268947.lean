import OMAStatements.S_oeis_a268947

namespace OMA.S_oeis_a268947
open PowerSeries Finset

private def R {n : ℕ} (p c : Fin (n + 1)) : Prop := c = p + 1
private instance {n : ℕ} : DecidableRel (@R n) := fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

private lemma reps_cons {m N : ℕ} (v : Fin N) (t : Fin (m + 1) → Fin N) :
    reps (Fin.cons v t : Fin (m + 2) → Fin N) = (if v = t 0 then [v] else []) ++ reps t := by
  unfold reps
  rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
  have hf : ((fun i : Fin (m + 1) ↦ if (Fin.cons v t : Fin (m + 2) → Fin N) i.castSucc =
      (Fin.cons v t : Fin (m + 2) → Fin N) i.succ then some ((Fin.cons v t : Fin (m + 2) → Fin N) i.castSucc)
      else none) ∘ Fin.succ) =
      fun i : Fin m ↦ if t i.castSucc = t i.succ then some (t i.castSucc) else none :=
    funext fun i ↦ by simp only [Function.comp_apply, ← Fin.succ_castSucc, Fin.cons_succ]
  rw [hf]; simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
  by_cases h : v = t 0 <;> simp [h]

private def Vd {m n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (t : Fin m → Fin (n + 1)) : Prop :=
  (r.toList ++ reps (Fin.cons v t : Fin (m + 1) → Fin (n + 1))).IsChain R

private instance {m n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) :
    DecidablePred (@Vd m n r v) := fun t ↦ by unfold Vd; infer_instance

private lemma Vd_cons {m n : ℕ} (r : Option (Fin (n + 1))) (v a : Fin (n + 1)) (s : Fin m → Fin (n + 1)) :
    Vd r v (Fin.cons a s : Fin (m + 1) → Fin (n + 1)) ↔
      if v = a then (∀ p ∈ r, R p v) ∧ Vd (some v) a s else Vd r a s := by
  unfold Vd; rw [reps_cons, Fin.cons_zero]
  split_ifs with h
  · subst h; rcases r with _ | p <;> simp [List.isChain_cons_cons]
  · rw [List.nil_append]

private def G {n : ℕ} (m : ℕ) (v : Fin (n + 1)) (r : Option (Fin (n + 1))) : ℕ :=
  ((univ : Finset (Fin m → Fin (n + 1))).filter (Vd r v)).card

private lemma G_zero {n : ℕ} (v : Fin (n + 1)) (r : Option (Fin (n + 1))) : G 0 v r = 1 := by
  unfold G; rw [card_eq_one]; refine ⟨Fin.elim0, Finset.ext fun t ↦ ?_⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ ↦ by rcases r with _ | p <;> simp [Vd, reps]⟩

private lemma G_succ {n : ℕ} (m : ℕ) (v : Fin (n + 1)) (r : Option (Fin (n + 1))) :
    G (m + 1) v r = (if ∀ p ∈ r, R p v then G m v (some v) else 0) +
      ∑ a : Fin (n + 1), if a = v then 0 else G m a r := by
  have hsp : ∑ a : Fin (n + 1), (if a = v then (if ∀ p ∈ r, R p v then G m v (some v) else 0) else G m a r) =
      (if ∀ p ∈ r, R p v then G m v (some v) else 0) + ∑ a : Fin (n + 1), if a = v then 0 else G m a r := by
    rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ (fun a ↦ if a = v then 0 else G m a r) (mem_univ v)]
    simp only [if_true, zero_add]
    exact congrArg _ (sum_congr rfl fun b hb ↦ by rw [if_neg (ne_of_mem_erase hb), if_neg (ne_of_mem_erase hb)])
  rw [← hsp]; unfold G
  rw [card_eq_sum_card_fiberwise (f := fun t ↦ t 0) (t := univ) (by simp)]
  refine sum_congr rfl fun a _ ↦ ?_; rw [filter_filter]
  have hcons (t : Fin (m + 1) → Fin (n + 1)) (h0 : t 0 = a) : t = Fin.cons a (Fin.tail t) := h0 ▸ (Fin.cons_self_tail t).symm
  by_cases ha : a = v
  · subst ha; rw [if_pos rfl]
    split_ifs with hr
    · refine card_bij' (fun t _ ↦ Fin.tail t) (fun s _ ↦ Fin.cons a s)
        (fun t ht ↦ by simp only [mem_filter, mem_univ, true_and] at ht ⊢; rw [hcons t ht.2, Vd_cons, if_pos rfl] at ht; exact ht.1.2)
        (fun s hs ↦ by simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨by rw [Vd_cons, if_pos rfl]; exact ⟨hr, hs⟩, rfl⟩)
        (fun t ht ↦ (hcons t (mem_filter.mp ht).2.2).symm) (fun _ _ ↦ by simp)
    · rw [card_eq_zero, filter_eq_empty_iff]; rintro t - ⟨hV, h0⟩
      rw [hcons t h0, Vd_cons, if_pos rfl] at hV; exact hr hV.1
  · rw [if_neg ha]
    refine card_bij' (fun t _ ↦ Fin.tail t) (fun s _ ↦ Fin.cons a s)
      (fun t ht ↦ by simp only [mem_filter, mem_univ, true_and] at ht ⊢; rw [hcons t ht.2, Vd_cons, if_neg (Ne.symm ha)] at ht; exact ht.1)
      (fun s hs ↦ by simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨by rw [Vd_cons, if_neg (Ne.symm ha)]; exact hs, rfl⟩)
      (fun t ht ↦ (hcons t (mem_filter.mp ht).2.2).symm) (fun _ _ ↦ by simp)

private def g (n : ℕ) : ℕ → Bool → ℤ
  | 0, _ => 1
  | m + 1, false => g n m true + ((n : ℤ) - 1) * g n m false
  | m + 1, true => ((n : ℤ) + 1) * g n m false

private def h (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => g n m false + (n : ℤ) * h n m

private lemma compress {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (∀ v r : Fin (n + 1), (G m v (some r) : ℤ) = g n m (decide (v = r + 1))) ∧
      ∀ v : Fin (n + 1), (G m v none : ℤ) = h n m := by
  have hne : ∀ v : Fin (n + 1), v ≠ v + 1 := fun v hv ↦ by
    have h1 : (0 : Fin (n + 1)) = 1 := by
      have := congrArg (· - v) hv; simpa using this
    have := congrArg Fin.val h1
    rw [Fin.val_zero, Fin.val_one', Nat.one_mod_eq_one.mpr (by omega)] at this; omega
  induction m with
  | zero => exact ⟨fun _ _ ↦ by simp [G_zero, g], fun _ ↦ by simp [G_zero, h]⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsum (r : Option (Fin (n + 1))) (v : Fin (n + 1)) :
        (∑ a : Fin (n + 1), if a = v then (0 : ℤ) else (G m a r : ℤ)) =
          (∑ a : Fin (n + 1), (G m a r : ℤ)) - G m v r := by
      rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ (fun a ↦ (G m a r : ℤ)) (mem_univ v),
        if_pos rfl, zero_add, add_sub_cancel_left]
      exact sum_congr rfl fun b hb ↦ if_neg (ne_of_mem_erase hb)
    refine ⟨fun v r ↦ ?_, fun v ↦ ?_⟩
    · rw [G_succ]; push_cast; rw [hsum]
      simp only [Option.mem_def, Option.some.injEq, forall_eq', R]
      have htot : (∑ a : Fin (n + 1), (G m a (some r) : ℤ)) = g n m true + (n : ℤ) * g n m false := by
        rw [sum_congr rfl fun a _ ↦ ih1 a r, ← add_sum_erase univ _ (mem_univ (r + 1)), decide_eq_true rfl]
        rw [sum_congr rfl fun a ha ↦ by rw [decide_eq_false (ne_of_mem_erase ha)], sum_const,
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [htot, ih1 v r, ih1 v v, decide_eq_false (hne v)]
      by_cases hv : v = r + 1 <;> simp [hv, g] <;> ring
    · rw [G_succ]; push_cast; rw [hsum]
      simp only [Option.mem_def, reduceCtorEq, false_imp_iff, imp_true_iff, if_true]
      rw [sum_congr rfl fun a _ ↦ ih2 a, ih2 v, ih1 v v, decide_eq_false (hne v),
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h]
      push_cast; ring

private lemma a_poly (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = 2 - n + 3 * n ^ 2 + 6 * n ^ 3 + 5 * n ^ 4 + 6 * n ^ 5 + n ^ 6 := by
  have ha : a n = ∑ v : Fin (n + 1), G 5 v none := by
    unfold a G
    rw [card_eq_sum_card_fiberwise (f := fun t ↦ t 0) (t := univ) (by simp)]
    refine sum_congr rfl fun v _ ↦ ?_; rw [filter_filter]
    refine card_bij' (fun t _ ↦ Fin.tail t) (fun s _ ↦ Fin.cons v s)
      (fun t ht ↦ by simp only [mem_filter, mem_univ, true_and] at ht ⊢; unfold Vd; rw [← ht.2, Fin.cons_self_tail]; exact ht.1)
      (fun s hs ↦ by simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨hs, rfl⟩)
      (fun t ht ↦ by rw [← (mem_filter.mp ht).2.2]; exact Fin.cons_self_tail t) (fun _ _ ↦ by simp)
  have h1 : (a n : ℤ) = (n + 1) * h n 5 := by
    rw [ha]; push_cast
    rw [sum_congr rfl fun v _ ↦ (compress hn 5).2 v, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h2 : (a n : ℤ) = 2 - n + 3 * n ^ 2 + 6 * n ^ 3 + 5 * n ^ 4 + 6 * n ^ 5 + n ^ 6 := by
    rw [h1]; simp only [h, g]; ring
  exact_mod_cast h2

private theorem conjecture : type_of% @OMA.S_oeis_a268947.main := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · set A := PowerSeries.mk (fun n ↦ if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
    have e1 : A * (1 - X) ^ 7 = A - C (7 : ℚ) * (A * X ^ 1) + C (21 : ℚ) * (A * X ^ 2) - C (35 : ℚ) * (A * X ^ 3) +
        C (35 : ℚ) * (A * X ^ 4) - C (21 : ℚ) * (A * X ^ 5) + C (7 : ℚ) * (A * X ^ 6) - A * X ^ 7 := by
      simp only [map_ofNat]; ring
    have e2 : (2 * X * (11 + 121 * X + 235 * X ^ 2 + 18 * X ^ 3 - 19 * X ^ 4 - 7 * X ^ 5 + X ^ 6) : ℚ⟦X⟧) =
        X ^ 1 * C (22 : ℚ) + X ^ 2 * C (242 : ℚ) + X ^ 3 * C (470 : ℚ) + X ^ 4 * C (36 : ℚ) -
        X ^ 5 * C (38 : ℚ) - X ^ 6 * C (14 : ℚ) + X ^ 7 * C (2 : ℚ) := by simp only [map_ofNat]; ring
    rw [e1, e2]; ext n
    simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk, coeff_C_mul]
    by_cases hn : 8 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have hif (k : ℕ) (hk : k ≤ 7) :
          (if k ≤ m + 8 then if m + 8 - k = 0 then (0 : ℚ) else (a (m + 8 - k) : ℚ) else 0) =
            2 - ((m + 8 - k : ℕ) : ℚ) + 3 * ((m + 8 - k : ℕ) : ℚ) ^ 2 + 6 * ((m + 8 - k : ℕ) : ℚ) ^ 3 +
            5 * ((m + 8 - k : ℕ) : ℚ) ^ 4 + 6 * ((m + 8 - k : ℕ) : ℚ) ^ 5 + ((m + 8 - k : ℕ) : ℚ) ^ 6 := by
        rw [if_pos (by omega), if_neg (by omega), a_poly _ (by omega)]
      have hne (k : ℕ) (hk : k ≤ 7) : ¬ m + 8 = k := by omega
      rw [if_neg (by omega), a_poly (m + 8) (by omega), hif 1 (by omega), hif 2 (by omega), hif 3 (by omega),
        hif 4 (by omega), hif 5 (by omega), hif 6 (by omega), hif 7 (by omega),
        if_neg (hne 1 (by omega)), if_neg (hne 2 (by omega)), if_neg (hne 3 (by omega)),
        if_neg (hne 4 (by omega)), if_neg (hne 5 (by omega)), if_neg (hne 6 (by omega)), if_neg (hne 7 (by omega))]
      simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
        show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
        show m + 8 - 7 = m + 1 by omega]
      push_cast; ring
    · have h1 := a_poly 1 (by decide); have h2 := a_poly 2 (by decide); have h3 := a_poly 3 (by decide)
      have h4 := a_poly 4 (by decide); have h5 := a_poly 5 (by decide); have h6 := a_poly 6 (by decide)
      have h7 := a_poly 7 (by decide)
      interval_cases n <;> simp only [Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, if_true, if_false, h1, h2, h3, h4, h5, h6, h7] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h : (a (m + 8) : ℚ) = 7 * a (m + 8 - 1) - 21 * a (m + 8 - 2) + 35 * a (m + 8 - 3) -
        35 * a (m + 8 - 4) + 21 * a (m + 8 - 5) - 7 * a (m + 8 - 6) + a (m + 8 - 7) := by
      simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
        show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
        show m + 8 - 7 = m + 1 by omega, a_poly (m + 8) (by omega), a_poly (m + 7) (by omega),
        a_poly (m + 6) (by omega), a_poly (m + 5) (by omega), a_poly (m + 4) (by omega),
        a_poly (m + 3) (by omega), a_poly (m + 2) (by omega), a_poly (m + 1) (by omega)]
      push_cast; ring
    exact_mod_cast h

end OMA.S_oeis_a268947

theorem OMA.solution : type_of% @OMA.S_oeis_a268947.main := OMA.S_oeis_a268947.conjecture
