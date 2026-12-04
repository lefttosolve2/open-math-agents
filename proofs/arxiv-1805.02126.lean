import OMAStatements.S_arxiv_1805_02126
import Mathlib

-- Credit: @Oceanswave

namespace OMA.Sub6B56_Arxiv180502126

open OMA.S_arxiv_1805_02126 Matrix

private lemma strict_col_diag_dom (N : ℕ) (hNeven : Even N) (hN6 : 6 ≤ N)
    (j : Fin (N / 2 - 2)) :
    ∑ i ∈ Finset.univ.erase j, |M N i j| < |M N j j| := by
  rcases hNeven with ⟨t, ht⟩
  let r : ℕ := j.val + 1
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  let T : Finset ℕ := Finset.range (2 * r + 1)
  have hsum_T : ∑ k ∈ T, (2 * r).choose k = 2 ^ (2 * r) := Nat.sum_range_choose (2 * r)
  have h0T : 0 ∈ T := Finset.mem_range.mpr (by omega)
  have h2rT : 2 * r ∈ T.erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hsum_T0 : ∑ k ∈ T.erase 0, (2 * r).choose k + 1 = 2 ^ (2 * r) := by
    have h1 := Finset.add_sum_erase T (fun k => (2 * r).choose k) h0T
    rw [Nat.choose_zero_right, hsum_T] at h1
    omega
  have hsum_T02r : ∑ k ∈ (T.erase 0).erase (2 * r), (2 * r).choose k + 2 = 2 ^ (2 * r) := by
    have h1 := Finset.add_sum_erase (T.erase 0) (fun k => (2 * r).choose k) h2rT
    rw [Nat.choose_self] at h1
    omega
  have hsum1_nat :
      ∑ i ∈ Finset.univ.erase j, (2 * r).choose (2 * (i.val + 1)) + 2 ≤ 2 ^ (2 * r) := by
    let S₁ := (Finset.univ.erase j).filter
      (fun i : Fin (N / 2 - 2) => 2 * (i.val + 1) ≤ 2 * r)
    have hEq1 : ∑ i ∈ Finset.univ.erase j, (2 * r).choose (2 * (i.val + 1)) =
        ∑ i ∈ S₁, (2 * r).choose (2 * (i.val + 1)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_).symm
      have hnot : ¬ (2 * (i.val + 1) ≤ 2 * r) := fun hle => hni (Finset.mem_filter.mpr ⟨hi, hle⟩)
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hinj1 : Set.InjOn (fun i : Fin (N / 2 - 2) => 2 * (i.val + 1)) (S₁ : Set _) := by
      intro i₁ _ i₂ _ h
      dsimp only at h
      exact Fin.ext (by omega)
    have hsub1 : S₁.image (fun i : Fin (N / 2 - 2) => 2 * (i.val + 1)) ⊆
        (T.erase 0).erase (2 * r) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiej, hle⟩
      have hij : i.val ≠ j.val := fun hv => (Finset.mem_erase.mp hiej).1 (Fin.ext hv)
      exact Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    have hle1 : ∑ i ∈ S₁, (2 * r).choose (2 * (i.val + 1)) ≤
        ∑ k ∈ (T.erase 0).erase (2 * r), (2 * r).choose k := by
      rw [← Finset.sum_image hinj1]
      exact Finset.sum_le_sum_of_subset hsub1
    omega
  have hsum2_nat :
      ∑ i ∈ Finset.univ.erase j, (2 * r).choose (N - 2 - 2 * (i.val + 1)) + 1 ≤ 2 ^ (2 * r) := by
    let S₂ := (Finset.univ.erase j).filter
      (fun i : Fin (N / 2 - 2) => N - 2 - 2 * (i.val + 1) ≤ 2 * r)
    have hEq2 : ∑ i ∈ Finset.univ.erase j, (2 * r).choose (N - 2 - 2 * (i.val + 1)) =
        ∑ i ∈ S₂, (2 * r).choose (N - 2 - 2 * (i.val + 1)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_).symm
      have hnot : ¬ (N - 2 - 2 * (i.val + 1) ≤ 2 * r) :=
        fun hle => hni (Finset.mem_filter.mpr ⟨hi, hle⟩)
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hinj2 : Set.InjOn (fun i : Fin (N / 2 - 2) => N - 2 - 2 * (i.val + 1)) (S₂ : Set _) := by
      intro i₁ _ i₂ _ h
      dsimp only at h
      have h1 := i₁.isLt
      have h2 := i₂.isLt
      exact Fin.ext (by omega)
    have hsub2 : S₂.image (fun i : Fin (N / 2 - 2) => N - 2 - 2 * (i.val + 1)) ⊆ T.erase 0 := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨_, hle⟩
      have hi_lt := i.isLt
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hle2 : ∑ i ∈ S₂, (2 * r).choose (N - 2 - 2 * (i.val + 1)) ≤
        ∑ k ∈ T.erase 0, (2 * r).choose k := by
      rw [← Finset.sum_image hinj2]
      exact Finset.sum_le_sum_of_subset hsub2
    omega
  have hsum1_real :
      ∑ i ∈ Finset.univ.erase j, ((2 * r).choose (2 * (i.val + 1)) : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * r) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum1_nat
    push_cast at h
    exact h
  have hsum2_real :
      ∑ i ∈ Finset.univ.erase j, ((2 * r).choose (N - 2 - 2 * (i.val + 1)) : ℝ) + 1 ≤
        (2 : ℝ) ^ (2 * r) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum2_nat
    push_cast at h
    exact h
  have hoff : ∑ i ∈ Finset.univ.erase j, |M N i j| ≤
      ∑ i ∈ Finset.univ.erase j, ((2 * r).choose (2 * (i.val + 1)) : ℝ) +
      ∑ i ∈ Finset.univ.erase j, ((2 * r).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hne : 2 * (i.val + 1) ≠ 2 * (j.val + 1) := fun h => hij (Fin.ext (by omega))
    have hMij : M N i j = ((2 * r).choose (2 * (i.val + 1)) : ℝ) -
        ((2 * r).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
      rw [M, Matrix.of_apply, if_neg hne, add_zero]
    rw [hMij]
    have ha : (0 : ℝ) ≤ ((2 * r).choose (2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ ((2 * r).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
    calc |((2 * r).choose (2 * (i.val + 1)) : ℝ) - ((2 * r).choose (N - 2 - 2 * (i.val + 1)) : ℝ)|
        ≤ |((2 * r).choose (2 * (i.val + 1)) : ℝ)| +
          |((2 * r).choose (N - 2 - 2 * (i.val + 1)) : ℝ)| := abs_sub _ _
      _ = ((2 * r).choose (2 * (i.val + 1)) : ℝ) +
          ((2 * r).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hdiag : (2 : ℝ) ^ (2 * r + 1) - 2 ≤ |M N j j| := by
    have hMjj : M N j j = 2 - (2 : ℝ) ^ (2 * r + 1) -
        ((2 * r).choose (N - 2 - 2 * r) : ℝ) := by
      rw [M, Matrix.of_apply, if_pos rfl, Nat.choose_self, Nat.cast_one]
      dsimp only [r]
      ring
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * r + 1) := by
      have hnat : 8 ≤ 2 ^ (2 * r + 1) :=
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (2 * r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at hcast
      exact hcast
    have hch : (0 : ℝ) ≤ ((2 * r).choose (N - 2 - 2 * r) : ℝ) := Nat.cast_nonneg _
    have hneg : M N j j ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith
  have hpow2 : (2 : ℝ) ^ (2 * r + 1) = 2 * (2 : ℝ) ^ (2 * r) := by
    rw [pow_succ, mul_comm]
  linarith

private lemma det_ne_zero_of_strictColDiagDom {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hdom : ∀ j : Fin m, ∑ i ∈ Finset.univ.erase j, |A i j| < |A j j|) :
    A.det ≠ 0 := by
  intro hdet
  rcases Matrix.exists_vecMul_eq_zero_iff.mpr hdet with ⟨v, hv0, hvA⟩
  rcases Function.ne_iff.mp hv0 with ⟨i₀, hi₀⟩
  rcases Finset.exists_max_image Finset.univ (fun i => |v i|) ⟨i₀, Finset.mem_univ i₀⟩ with
    ⟨j₀, _, hj₀_max⟩
  have hvj_pos : 0 < |v j₀| := lt_of_lt_of_le (abs_pos.mpr hi₀) (hj₀_max i₀ (Finset.mem_univ i₀))
  have hrow : ∑ i : Fin m, v i * A i j₀ = 0 := congrFun hvA j₀
  have hsplit : v j₀ * A j₀ j₀ + ∑ i ∈ Finset.univ.erase j₀, v i * A i j₀ = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i => v i * A i j₀) (Finset.mem_univ j₀)]
    exact hrow
  have heq : v j₀ * A j₀ j₀ = -(∑ i ∈ Finset.univ.erase j₀, v i * A i j₀) := by linarith
  have hlt : |v j₀| * |A j₀ j₀| < |v j₀| * |A j₀ j₀| := by
    calc |v j₀| * |A j₀ j₀|
        = |v j₀ * A j₀ j₀| := (abs_mul (v j₀) (A j₀ j₀)).symm
      _ = |∑ i ∈ Finset.univ.erase j₀, v i * A i j₀| := by rw [heq, abs_neg]
      _ ≤ ∑ i ∈ Finset.univ.erase j₀, |v i * A i j₀| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.univ.erase j₀, |v i| * |A i j₀| :=
          Finset.sum_congr rfl fun i _ => abs_mul (v i) (A i j₀)
      _ ≤ ∑ i ∈ Finset.univ.erase j₀, |v j₀| * |A i j₀| :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hj₀_max i (Finset.mem_univ i)) (abs_nonneg (A i j₀))
      _ = |v j₀| * ∑ i ∈ Finset.univ.erase j₀, |A i j₀| := (Finset.mul_sum _ _ _).symm
      _ < |v j₀| * |A j₀ j₀| := mul_lt_mul_of_pos_left (hdom j₀) hvj_pos
  exact lt_irrefl _ hlt

private theorem main_proof : type_of% @OMA.S_arxiv_1805_02126.main := by
  intro N hNeven hN6
  have hdom : ∀ j : Fin (N / 2 - 2), ∑ i ∈ Finset.univ.erase j, |M N i j| < |M N j j| :=
    strict_col_diag_dom N hNeven hN6
  exact ⟨hdom, det_ne_zero_of_strictColDiagDom (M N) hdom⟩

end OMA.Sub6B56_Arxiv180502126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main :=
  OMA.Sub6B56_Arxiv180502126.main_proof
