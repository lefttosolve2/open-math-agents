import FormalConjectures.ErdosProblems.«1130»

section
open Erdos1129 Finset Polynomial

private lemma sp (v : ℕ → ℝ) (hv : StrictMono v) (i m : ℕ) (hm : i + 1 ≤ m) :
    0 < (-1 : ℝ) ^ (m - 1 - i) * ∏ j ∈ (range m).erase i, (v i - v j) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show i + 1 - 1 - i = 0 by omega, pow_zero, one_mul, range_add_one, erase_insert (by simp)]
    exact prod_pos fun j hj => sub_pos.2 (hv (mem_range.1 hj))
  | succ m hm ih =>
    rw [range_add_one, erase_insert_of_ne (by omega : m ≠ i), prod_insert (by simp),
      show m + 1 - 1 - i = (m - 1 - i) + 1 by omega, pow_succ]
    nlinarith [mul_pos ih (neg_pos.2 (sub_neg.2 (hv (by omega) : v i < v m)))]

private noncomputable def S {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∑ k, Lagrange.basis univ x k ^ 2

theorem OMA.solution : type_of% @Erdos1130.erdos_1130.variants.erdos_sqrt := fun n hn x hx => by
  have hi := hx.1.injective
  have eb k j : (Lagrange.basis univ x k).eval (x j) = if k = j then 1 else 0 := by
    split_ifs with h
    · subst h; exact Lagrange.eval_basis_self hi.injOn (mem_univ _)
    · exact Lagrange.eval_basis_of_ne h (mem_univ _)
  have hnb k : (Lagrange.basis univ x k).natDegree = n - 1 := by rw [Lagrange.natDegree_basis hi.injOn (mem_univ _), card_univ, Fintype.card_fin]
  have gg : ∃ i, ∃ h : i + 1 < n, ∀ t, x ⟨i, by omega⟩ < t → t < x ⟨i + 1, h⟩ → (S x).eval t < 1 := by
    by_contra hcon; simp only [not_exists, not_forall, not_lt] at hcon
    set X : ℕ → ℝ := fun k => if h : k < n then x ⟨k, h⟩ else x ⟨n - 1, by omega⟩ + 1 + k with hX
    have hXX k : X k < X (k + 1) := by
      simp only [hX]; by_cases h1 : k + 1 < n
      · rw [dif_pos (by omega), dif_pos h1]; exact hx.1 (Fin.mk_lt_mk.2 (by omega))
      · rw [dif_neg h1]; by_cases h2 : k < n
        · rw [dif_pos h2]; obtain rfl : k = n - 1 := by omega
          linarith [show (0 : ℝ) ≤ ((n - 1 + 1 : ℕ) : ℝ) by positivity]
        · rw [dif_neg h2]; push_cast; linarith
    have hy k : ∃ t, X k < t ∧ t < X (k + 1) ∧ (k + 1 < n → 1 ≤ (S x).eval t) := by
      by_cases h : k + 1 < n
      · obtain ⟨t, h1, h2, h3⟩ := hcon k h
        exact ⟨t, by simp only [hX, dif_pos (show k < n by omega)]; exact h1, by simp only [hX, dif_pos h]; exact h2, fun _ => h3⟩
      · exact ⟨(X k + X (k + 1)) / 2, by linarith [hXX k], by linarith [hXX k], fun h' => absurd h' h⟩
    choose Y hY1 hY2 hY3 using hy
    set v : ℕ → ℝ := fun j => if j % 2 = 0 then X (j / 2) else Y (j / 2) with hv
    have hvm : StrictMono v := strictMono_nat_of_lt_succ fun j => by
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · simpa [hv, Nat.mul_add_div] using hY1 k
      · simpa [hv, Nat.add_assoc, Nat.mul_add_div] using hY2 k
    have hnd : (S x - 1).natDegree ≤ 2 * n - 2 := (natDegree_sub_le _ _).trans (max_le
      (natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_pow_le.trans (by rw [hnb]; omega)) (by simp))
    have hdeg : (S x - 1).degree < #(range (2 * n - 1)) := by
      rw [card_range]; exact (degree_le_of_natDegree_le hnd).trans_lt (by exact_mod_cast (show 2 * n - 2 < 2 * n - 1 by omega))
    have key := Lagrange.coeff_eq_sum hvm.injective.injOn hdeg
    rw [card_range, show 2 * n - 1 - 1 = 2 * n - 2 by omega] at key
    have hpos : 0 < (S x - 1).coeff (2 * n - 2) := by
      rw [coeff_sub, coeff_one, if_neg (by omega), sub_zero, S, finsetSum_coeff]
      refine sum_pos (fun k _ => ?_) ⟨⟨0, by omega⟩, mem_univ _⟩
      have hd : (Lagrange.basis univ x k ^ 2).natDegree = 2 * n - 2 := by rw [natDegree_pow, hnb]; omega
      rw [← hd, coeff_natDegree, leadingCoeff_pow]
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (leadingCoeff_ne_zero.2 (Lagrange.basis_ne_zero hi.injOn (mem_univ _)))))
    have hle : ∑ j ∈ range (2 * n - 1), (S x - 1).eval (v j) / ∏ l ∈ (range (2 * n - 1)).erase j, (v j - v l) ≤ 0 :=
      sum_nonpos fun j hj => by
        have hj' := mem_range.1 hj
        rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
        · have hk : k < n := by omega
          have : v (2 * k) = x ⟨k, hk⟩ := by simp only [hv, hX, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, if_true, dif_pos hk]
          rw [this, eval_sub, show (S x).eval (x ⟨k, hk⟩) = 1 by simp [S, eval_finsetSum, eb], eval_one, sub_self, zero_div]
        · have hk : k + 1 < n := by omega
          have hval : 0 ≤ (S x - 1).eval (v (2 * k + 1)) := by
            simp only [hv, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, eval_sub, eval_one, one_ne_zero, if_false]
            linarith [hY3 k hk]
          have hs := sp v hvm (2 * k + 1) (2 * n - 1) (by omega)
          rw [show 2 * n - 1 - 1 - (2 * k + 1) = 2 * (n - k - 2) + 1 by omega, pow_succ, pow_mul] at hs
          norm_num at hs; exact div_nonpos_of_nonneg_of_nonpos hval (by linarith)
    linarith
  obtain ⟨i, hi', hS⟩ := gg
  refine (ciInf_le (Set.finite_range _).bddBelow (⟨i + 1, by omega⟩ : Fin (n + 1))).trans_lt ?_
  have e1 : extendedNodes x (i + 1) = x ⟨i, by omega⟩ := by rw [extendedNodes, dif_pos ⟨by omega, by omega⟩]; exact congrArg x (Fin.ext (by simp))
  have e2 : extendedNodes x (i + 1 + 1) = x ⟨i + 1, hi'⟩ := by rw [extendedNodes, dif_pos ⟨by omega, by omega⟩]; exact congrArg x (Fin.ext (by simp))
  have hab : x ⟨i, by omega⟩ < x ⟨i + 1, hi'⟩ := hx.1 (Fin.mk_lt_mk.2 (by omega))
  have hcont : Continuous (lebesgueFunction x) := continuous_finsetSum _ fun k _ => (Polynomial.continuous _).abs
  have h1n : (1 : ℝ) < Real.sqrt n := by
    rw [Real.lt_sqrt zero_le_one]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hln j : lebesgueFunction x (x j) = 1 := by simp [lebesgueFunction, eb, apply_ite]
  rw [gapMax, e1, e2, isCompact_Icc.sSup_lt_iff_of_continuous (Set.nonempty_Icc.2 hab.le) hcont.continuousOn]
  rintro t ⟨ht1, ht2⟩
  rcases ht1.eq_or_lt with rfl | h
  · rw [hln]; exact h1n
  rcases ht2.eq_or_lt with rfl | h'
  · rw [hln]; exact h1n
  have hL0 : 0 ≤ lebesgueFunction x t := sum_nonneg fun k _ => abs_nonneg _
  rw [Real.lt_sqrt hL0]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun k => |(Lagrange.basis univ x k).eval t|)
  simp only [sq_abs, card_univ, Fintype.card_fin] at hcs
  have hSe : (S x).eval t = ∑ k, (Lagrange.basis univ x k).eval t ^ 2 := by simp [S, eval_finsetSum]
  exact (hSe ▸ hcs).trans_lt ((mul_lt_mul_of_pos_left (hS t h h') (by positivity)).trans_eq (mul_one _))

end
