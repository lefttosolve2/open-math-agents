import OMAStatements.S_arxiv_1805_02126

namespace OMA.X_arxiv_1805_02126

open Finset
open OMA.S_arxiv_1805_02126

lemma choose_sum_le {ι : Type*} [Fintype ι] (n : ℕ) (f : ι → ℕ)
    (h : Function.Injective f) (hpos : ∀ i, 0 < f i) :
    (∑ i, (n.choose (f i) : ℝ)) ≤ (2 : ℝ) ^ n - 1 := by
  classical
  let s := (Finset.univ : Finset ι).filter fun i => f i ≤ n
  have hs : s.image f ⊆ (range (n + 1)).erase 0 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨(hpos i).ne', mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)⟩
  have htotal : (∑ j ∈ range (n + 1), (n.choose j : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    (∑ i, (n.choose (f i) : ℝ)) = ∑ i ∈ s, (n.choose (f i) : ℝ) := by
      symm
      apply sum_subset (filter_subset ..)
      intro i _ hi
      have hlt : n < f i := lt_of_not_ge (by simpa [s] using hi)
      simp [Nat.choose_eq_zero_of_lt hlt]
    _ = ∑ j ∈ s.image f, (n.choose j : ℝ) := by
      symm
      exact sum_image (fun _ _ _ _ he => h he)
    _ ≤ ∑ j ∈ (range (n + 1)).erase 0, (n.choose j : ℝ) := by
      exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = (2 : ℝ) ^ n - 1 := by
      rw [sum_erase_eq_sub (mem_range.mpr (Nat.zero_lt_succ n)), htotal]
      simp

lemma columnDominant (N : ℕ) (hN : 6 ≤ N) (heven : Even N) (j : Fin (N / 2 - 2)) :
    (∑ i ∈ Finset.univ.erase j, |M N i j|) < |M N j j| := by
  classical
  let n := 2 * (j.val + 1)
  let f (i : Fin (N / 2 - 2)) := 2 * (i.val + 1)
  let g (i : Fin (N / 2 - 2)) := N - 2 - 2 * (i.val + 1)
  let B i : ℝ := (n.choose (f i) : ℝ) - (n.choose (g i) : ℝ)
  let D : ℝ := 1 - (2 : ℝ) ^ (n + 1)
  have he : 2 * (N / 2) = N := by obtain ⟨k, hk⟩ := heven; omega
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    dsimp [f] at h
    omega
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    dsimp [g] at h
    omega
  have hfp (i : Fin (N / 2 - 2)) : 0 < f i := by dsimp [f]; omega
  have hgp (i : Fin (N / 2 - 2)) : 0 < g i := by
    have hi := i.isLt
    dsimp [g]
    omega
  have hsum : (∑ i, |B i|) ≤ (2 : ℝ) ^ (n + 1) - 2 := by
    have hp (i) : |B i| ≤ (n.choose (f i) : ℝ) + (n.choose (g i) : ℝ) := by
      dsimp [B]
      rw [abs_le]
      constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) (n.choose (f i)),
          Nat.cast_nonneg (α := ℝ) (n.choose (g i))]
    calc
      (∑ i, |B i|) ≤ ∑ i, ((n.choose (f i) : ℝ) + (n.choose (g i) : ℝ)) :=
        sum_le_sum fun i _ => hp i
      _ = (∑ i, (n.choose (f i) : ℝ)) + ∑ i, (n.choose (g i) : ℝ) := sum_add_distrib
      _ ≤ (2 : ℝ) ^ (n + 1) - 2 := by
        rw [pow_succ]
        linarith [choose_sum_le n f hf hfp, choose_sum_le n g hg hgp]
  have hdiag : M N j j = B j + D := by
    change B j + (if f j = n then D else 0) = B j + D
    simp [f, n]
  have hoff (i) (hi : i ∈ (univ : Finset (Fin (N / 2 - 2))).erase j) : M N i j = B i := by
    have hne : f i ≠ n := fun h => (mem_erase.mp hi).1 (hf h)
    change B i + (if f i = n then D else 0) = B i
    rw [if_neg hne, add_zero]
  have habs : |D| = (2 : ℝ) ^ (n + 1) - 1 := by
    rw [show D = -((2 : ℝ) ^ (n + 1) - 1) by dsimp [D]; ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))]
  have htri : |D| ≤ |M N j j| + |B j| := by
    calc
      |D| = |M N j j + (-B j)| := by rw [hdiag]; congr 1; ring
      _ ≤ |M N j j| + |-B j| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have hoffsum : (∑ i ∈ univ.erase j, |M N i j|) + |B j| = ∑ i, |B i| := by
    rw [sum_congr rfl (fun i hi => congrArg abs (hoff i hi))]
    exact sum_erase_add _ _ (mem_univ j)
  linarith

end OMA.X_arxiv_1805_02126

open OMA.X_arxiv_1805_02126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main := by
  intro N he hN
  have h := columnDominant N hN he
  exact ⟨h, det_ne_zero_of_sum_col_lt_diag (by simpa only [Real.norm_eq_abs] using h)⟩
