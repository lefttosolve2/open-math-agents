import OMAStatements.S_arxiv_2611_31854
import Mathlib

/-!
arxiv-2611.31854: Poincare-Wirtinger inequalities on the star graph, p = 1 and p = 2
(arXiv 2611.31854, star graph theorem, items (ii) and (iv)).

Write `g j = f (j+1) - f 0` and `μ = (∑ g) / N = m_f - f 0`. Then `Var_p^p = ∑ |g j|^p`.
For `p = 1`, `N |g j - μ| ≤ (N-2) |g j| + ∑ |g k|` and `N |μ| ≤ ∑ |g k|`; summing gives the
constant `2 - 2/N`, attained by the indicator of a leaf. For `p = 2`,
`∑ (f i - m)^2 = ∑ (g j)^2 - N μ^2`.

AI-assisted (Claude). Credit @timlantin.
-/
namespace OMA.P31854

open OMA.S_arxiv_2611_31854

theorem var_eq (n : ℕ) (p : ℝ) (f : Fin (n + 1) → ℝ) :
    pVarPow n p f = ∑ j : Fin n, |f j.succ - f 0| ^ p := by
  classical
  unfold pVarPow
  have h1 : ∀ j : Fin n, IsEdge n 0 j.succ := fun j => Or.inl ⟨rfl, Fin.succ_ne_zero j⟩
  have h2 : ∀ j : Fin n, IsEdge n j.succ 0 := fun j => Or.inr ⟨rfl, Fin.succ_ne_zero j⟩
  have h3 : ¬ IsEdge n 0 0 := by simp [IsEdge]
  have h4 : ∀ i j : Fin n, ¬ IsEdge n i.succ j.succ := by
    intro i j; simp [IsEdge, Fin.succ_ne_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, h1, h2, h3, h4, if_true, if_false, Finset.sum_const_zero,
    zero_add, add_zero]
  have : ∀ j : Fin n, |f 0 - f j.succ| ^ p = |f j.succ - f 0| ^ p := fun j => by
    rw [abs_sub_comm]
  simp only [this]
  ring

theorem mean_eq (n : ℕ) (f : Fin (n + 1) → ℝ) :
    meanVal n f = f 0 + (∑ j : Fin n, (f j.succ - f 0)) / ((n : ℝ) + 1) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold meanVal
  rw [Fin.sum_univ_succ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem l1 (n : ℕ) (g : Fin n → ℝ) :
    |(∑ j, g j) / ((n : ℝ) + 1)| + ∑ j, |g j - (∑ j, g j) / ((n : ℝ) + 1)|
      ≤ (2 - 2 / ((n : ℝ) + 1)) * ∑ j, |g j| := by
  classical
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set G := ∑ j, g j with hG
  set S := ∑ j, |g j| with hS
  have h1 : ∀ j, |g j - G / ((n : ℝ) + 1)| ≤ (((n : ℝ) - 1) * |g j| + S) / ((n : ℝ) + 1) := by
    intro j
    have e : g j - G / ((n : ℝ) + 1) = ((n : ℝ) * g j - (G - g j)) / ((n : ℝ) + 1) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    have a1 : |(n : ℝ) * g j - (G - g j)| ≤ |(n : ℝ) * g j| + |G - g j| := abs_sub _ _
    have a2 : |(n : ℝ) * g j| = (n : ℝ) * |g j| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have a3 : G - g j = ∑ k ∈ Finset.univ.erase j, g k := by
      rw [hG, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
    have a4 : S - |g j| = ∑ k ∈ Finset.univ.erase j, |g k| := by
      rw [hS, ← Finset.add_sum_erase _ (fun k => |g k|) (Finset.mem_univ j)]; ring
    have a5 : |G - g j| ≤ S - |g j| := by
      rw [a3, a4]; exact Finset.abs_sum_le_sum_abs _ _
    linarith
  have h2 : ∑ j, |g j - G / ((n : ℝ) + 1)|
      ≤ (((n : ℝ) - 1) * S + (n : ℝ) * S) / ((n : ℝ) + 1) := by
    calc ∑ j, |g j - G / ((n : ℝ) + 1)|
        ≤ ∑ j : Fin n, (((n : ℝ) - 1) * |g j| + S) / ((n : ℝ) + 1) :=
          Finset.sum_le_sum (fun j _ => h1 j)
      _ = (((n : ℝ) - 1) * S + (n : ℝ) * S) / ((n : ℝ) + 1) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : |G / ((n : ℝ) + 1)| ≤ S / ((n : ℝ) + 1) := by
    rw [abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le
  have h4 : S / ((n : ℝ) + 1) + (((n : ℝ) - 1) * S + (n : ℝ) * S) / ((n : ℝ) + 1)
      = (2 - 2 / ((n : ℝ) + 1)) * S := by
    field_simp; ring
  linarith

theorem lhs1 (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ i, |f i - meanVal n f| ^ (1 : ℝ)
      = |(∑ j : Fin n, (f j.succ - f 0)) / ((n : ℝ) + 1)|
        + ∑ j : Fin n, |(f j.succ - f 0) - (∑ j : Fin n, (f j.succ - f 0)) / ((n : ℝ) + 1)| := by
  simp only [Real.rpow_one]
  rw [Fin.sum_univ_succ, mean_eq]
  congr 1
  · rw [← abs_neg]; congr 1; ring
  · apply Finset.sum_congr rfl; intro j _; congr 1; ring

theorem lhs2 (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ i, |f i - meanVal n f| ^ (2 : ℝ)
      = pVarPow n 2 f - ((n : ℝ) + 1) * (meanVal n f - f 0) ^ 2 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr : ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [Real.rpow_two, sq_abs]
  rw [var_eq]
  simp only [hr]
  set μ := meanVal n f - f 0 with hμ
  have hsum : ∑ j : Fin n, (f j.succ - f 0) = ((n : ℝ) + 1) * μ := by
    rw [hμ, mean_eq]; field_simp; ring
  rw [Fin.sum_univ_succ]
  have e : ∀ j : Fin n, (f j.succ - meanVal n f) ^ 2
      = (f j.succ - f 0) ^ 2 - 2 * μ * (f j.succ - f 0) + μ ^ 2 := fun j => by
    rw [hμ]; ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : f 0 - meanVal n f = -μ := by rw [hμ]; ring
  rw [this]
  ring

theorem witness (k : ℕ) :
    ∃ g : Fin (k + 1 + 1) → ℝ, pVarPow (k + 1) 1 g ≠ 0 ∧
      ∑ i, |g i - meanVal (k + 1) g| ^ (1 : ℝ)
        = (2 - 2 / (((k + 1 : ℕ) : ℝ) + 1)) * pVarPow (k + 1) 1 g := by
  refine ⟨fun i => if i = Fin.last (k + 1) then 1 else 0, ?_⟩
  have h0 : (0 : Fin (k + 1 + 1)) ≠ Fin.last (k + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hs : ∀ j : Fin (k + 1), (j.succ = Fin.last (k + 1)) ↔ j = Fin.last k := by
    intro j; rw [← Fin.succ_last, Fin.succ_inj]
  have hc : ∀ j : Fin k, j.castSucc ≠ Fin.last k := fun j => (Fin.castSucc_lt_last j).ne
  have hk : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
  have hv : pVarPow (k + 1) 1 (fun i => if i = Fin.last (k + 1) then (1 : ℝ) else 0) = 1 := by
    rw [var_eq]
    simp only [h0, hs, if_false, sub_zero, Real.rpow_one]
    have ha : ∀ j : Fin (k + 1), |if j = Fin.last k then (1 : ℝ) else 0|
        = if j = Fin.last k then 1 else 0 := by
      intro j; split_ifs <;> simp
    simp [ha]
  refine ⟨by rw [hv]; norm_num, ?_⟩
  rw [hv, lhs1]
  simp only [h0, hs, if_false, sub_zero]
  have hG : ∑ j : Fin (k + 1), (if j = Fin.last k then (1 : ℝ) else 0) = 1 := by simp
  rw [hG, Fin.sum_univ_castSucc]
  simp only [hc, if_false, if_true, zero_sub, abs_neg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have p1 : (0 : ℝ) < 1 / ((k : ℝ) + 1 + 1) := by positivity
  have p2 : 1 / ((k : ℝ) + 1 + 1) ≤ 1 := by
    rw [div_le_one hk]; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [abs_of_pos p1, abs_of_nonneg (by linarith)]
  field_simp
  ring

theorem main' : ∀ (n : ℕ), 2 ≤ n → ∀ f : Fin (n + 1) → ℝ,
    (∑ i, |f i - meanVal n f| ^ (1 : ℝ) ≤ (2 - 2 / ((n : ℝ) + 1)) * pVarPow n 1 f) ∧
    (∃ g : Fin (n + 1) → ℝ, pVarPow n 1 g ≠ 0 ∧
      ∑ i, |g i - meanVal n g| ^ (1 : ℝ) = (2 - 2 / ((n : ℝ) + 1)) * pVarPow n 1 g) ∧
    (∑ i, |f i - meanVal n f| ^ (2 : ℝ) ≤ pVarPow n 2 f) ∧
    (∑ i, |f i - meanVal n f| ^ (2 : ℝ) = pVarPow n 2 f ↔ f 0 = meanVal n f) := by
  intro n hn f
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lhs1, var_eq]
    simp only [Real.rpow_one]
    exact l1 n _
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact witness k
  · rw [lhs2]
    nlinarith [mul_nonneg hN.le (sq_nonneg (meanVal n f - f 0))]
  · rw [lhs2]
    constructor
    · intro h
      have h1 : ((n : ℝ) + 1) * (meanVal n f - f 0) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
        linarith
    · intro h
      rw [← h]; ring

end OMA.P31854

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31854.main := OMA.P31854.main'
