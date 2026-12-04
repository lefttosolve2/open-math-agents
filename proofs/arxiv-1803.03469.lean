import OMAStatements.S_arxiv_1803_03469
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1803.03469`: Few large gaps in a sorted sequence in `[0, 1]`

For `N = 0` the filtered interval `Finset.Icc 1 (N - 1)` is empty. For `N > 0`, monotonicity on
`{1, …, N}` ensures every gap `q (k + 1) - q k` is nonnegative and equals `|q (k + 1) - q k|`.

Summing the lower bound `1 / √N < q (k + 1) - q k` over the filtered set `S`, comparing with the
telescoping sum `∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) = q N - q 1 ≤ 1`, and multiplying
by `√N > 0` gives `(S.card : ℝ) ≤ √N`, hence `S.card ≤ ⌊√N⌋₊`.
-/

namespace OMA.S_arxiv_1803_03469.ProofAux

private lemma sum_Icc_sub (q : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (q (k + 1) - q k) = q (n + 1) - q 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    ring

private lemma main_proof : ∀ (N : ℕ) (q : ℕ → ℝ),
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ N → q i ≤ q j) →
    (∀ k, 1 ≤ k → k ≤ N → 0 ≤ q k ∧ q k ≤ 1) →
    ((Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|)).card ≤ ⌊Real.sqrt N⌋₊ := by
  intro N q hmono hbd
  set S := (Finset.Icc 1 (N - 1)).filter (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    have hdiff_nonneg : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hle : q k ≤ q (k + 1) := hmono k (k + 1) hk.1 (Nat.le_succ k) (by omega)
      linarith
    have hS_le : (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) ≤ ∑ k ∈ S, (q (k + 1) - q k) := by
      calc (S.card : ℝ) * (1 / Real.sqrt (N : ℝ))
          = ∑ _k ∈ S, (1 / Real.sqrt (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S, (q (k + 1) - q k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' := Finset.mem_filter.1 hk
            have hnn := hdiff_nonneg k hk'.1
            have habs : |q (k + 1) - q k| = q (k + 1) - q k := abs_of_nonneg hnn
            linarith [hk'.2]
    have hsum_le : ∑ k ∈ S, (q (k + 1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ =>
        hdiff_nonneg k hk
    have htele : ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) = q N - q 1 := by
      rw [sum_Icc_sub, Nat.sub_add_cancel hN]
    have hbd1 : 0 ≤ q 1 := (hbd 1 (le_refl 1) hN).1
    have hbdN : q N ≤ 1 := (hbd N hN (le_refl N)).2
    have hcard_mul : (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) ≤ 1 := by linarith
    have hcard_le : (S.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) ≤
          1 * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_mul hsqrt_pos.le
      have h2 : (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = (S.card : ℝ) := by
        rw [mul_assoc, one_div_mul_cancel hsqrt_pos.ne', mul_one]
      linarith
    exact Nat.le_floor hcard_le

end OMA.S_arxiv_1803_03469.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main :=
  OMA.S_arxiv_1803_03469.ProofAux.main_proof
