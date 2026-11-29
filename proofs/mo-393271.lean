import OMAStatements.S_mo_393271
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-!
# Positive lower bound from determinant and trace for eigenvalues of positive definite matrices

We prove that for any positive definite `(n + 1) × (n + 1)` real matrix `G` and every index
`i : Fin (n + 1)`, its eigenvalue `λ_i` satisfies
`0 < det G / (trace G / n) ^ n ≤ λ_i ≤ trace G`.

The upper bound follows from expressing the trace as the sum of the strictly positive eigenvalues.
For `n = 0`, the lower bound reduces to `0 < det G ≤ λ_i`, which holds with equality.
For `n ≥ 1`, we express `det G` as `λ_i` times the product of the remaining `n` eigenvalues and
apply the weighted AM-GM inequality to those `n` eigenvalues.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_393271.main := by
  intro n G h i
  let lam : Fin (n + 1) → ℝ := h.isHermitian.eigenvalues
  have hpos : ∀ j, 0 < lam j := h.eigenvalues_pos
  have hdet : G.det = ∏ j, lam j := by
    simpa [lam] using h.isHermitian.det_eq_prod_eigenvalues
  have htr : G.trace = ∑ j, lam j := by
    simpa [lam] using h.isHermitian.trace_eq_sum_eigenvalues
  have hle_tr : lam i ≤ G.trace := by
    rw [htr]
    exact Finset.single_le_sum (fun j _ => le_of_lt (hpos j)) (Finset.mem_univ i)
  rcases eq_or_ne n 0 with rfl | hn
  · have hdet_eq : G.det = lam i := by
      rw [hdet, Finset.prod_eq_single i]
      · intro j _ hji
        exact absurd (Fin.ext (by omega)) hji
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [pow_zero, div_one, hdet_eq]
    exact ⟨hpos i, le_rfl, hle_tr⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have htr_pos : 0 < G.trace := lt_of_lt_of_le (hpos i) hle_tr
    have hdenom_pos : 0 < (G.trace / (n : ℝ)) ^ n := pow_pos (div_pos htr_pos hn_pos) n
    have hdet_pos : 0 < G.det := by
      rw [hdet]
      exact Finset.prod_pos (fun j _ => hpos j)
    refine ⟨div_pos hdet_pos hdenom_pos, ?_, hle_tr⟩
    rw [div_le_iff₀ hdenom_pos]
    let s : Finset (Fin (n + 1)) := Finset.univ.erase i
    have hcard : s.card = n := by
      simp [s]
    have hdet_split : G.det = lam i * ∏ j ∈ s, lam j := by
      rw [hdet, ← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i)]
    rw [hdet_split]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (hpos i))
    have hprod_rpow : (∏ j ∈ s, lam j ^ ((1 : ℝ) / (n : ℝ))) ≤
        ∑ j ∈ s, ((1 : ℝ) / (n : ℝ)) * lam j := by
      apply Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 : ℝ) / (n : ℝ)) lam
      · intro j _
        positivity
      · simp [hcard, mul_inv_cancel₀ (ne_of_gt hn_pos)]
      · intro j _
        exact le_of_lt (hpos j)
    have hprod_eq : ∏ j ∈ s, lam j ^ ((1 : ℝ) / (n : ℝ)) =
        (∏ j ∈ s, lam j) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [Real.finsetProd_rpow s lam (fun j _ => le_of_lt (hpos j))]
    rw [hprod_eq] at hprod_rpow
    have hsum_eq : ∑ j ∈ s, ((1 : ℝ) / (n : ℝ)) * lam j = (∑ j ∈ s, lam j) / (n : ℝ) := by
      rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
    rw [hsum_eq] at hprod_rpow
    have hsum_le_tr : ∑ j ∈ s, lam j ≤ G.trace := by
      rw [htr]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        (fun j _ _ => le_of_lt (hpos j))
    have hle_base : (∏ j ∈ s, lam j) ^ ((1 : ℝ) / (n : ℝ)) ≤ G.trace / (n : ℝ) :=
      le_trans hprod_rpow (div_le_div_of_nonneg_right hsum_le_tr (le_of_lt hn_pos))
    have hprod_nonneg : 0 ≤ ∏ j ∈ s, lam j :=
      Finset.prod_nonneg (fun j _ => le_of_lt (hpos j))
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hle_base n
    rwa [← Real.rpow_natCast ((∏ j ∈ s, lam j) ^ ((1 : ℝ) / (n : ℝ))) n,
      ← Real.rpow_mul hprod_nonneg, one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one] at hpow
