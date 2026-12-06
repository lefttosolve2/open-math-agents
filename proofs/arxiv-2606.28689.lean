import OMAStatements.S_arxiv_2606_28689

/-!
# Proof of arxiv-2606.28689

Proves Lemma 3.2 (Polarization lemma) of arXiv:2606.28689: evaluating `T` on the
future null vectors `e₀ ± eₖ` shows `T(e₀, eₖ) = 0` and `T(eₖ, eₖ) = -T(e₀, e₀)`,
and evaluating `T` on the rational future null vector `5 e₀ + 3 eⱼ + 4 eₖ` shows
`T(eⱼ, eₖ) = 0` for `j ≠ k`. Expanding in the standard basis yields `T = (-T e₀ e₀) • mink`.
-/

namespace OMA.P_arxiv_2606_28689

open OMA.S_arxiv_2606_28689

private def e (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Pi.single i 1

private lemma eq_sum_e (n : ℕ) (x : Fin (n + 1) → ℝ) :
    x = ∑ i : Fin (n + 1), x i • e n i := by
  ext j
  simp [e, Pi.single_apply, Finset.sum_apply]

private lemma mink_add_left (n : ℕ) (x₁ x₂ y : Fin (n + 1) → ℝ) :
    mink n (x₁ + x₂) y = mink n x₁ y + mink n x₂ y := by
  simp only [mink, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma mink_add_right (n : ℕ) (x y₁ y₂ : Fin (n + 1) → ℝ) :
    mink n x (y₁ + y₂) = mink n x y₁ + mink n x y₂ := by
  simp only [mink, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma mink_sub_left (n : ℕ) (x₁ x₂ y : Fin (n + 1) → ℝ) :
    mink n (x₁ - x₂) y = mink n x₁ y - mink n x₂ y := by
  simp only [mink, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma mink_sub_right (n : ℕ) (x y₁ y₂ : Fin (n + 1) → ℝ) :
    mink n x (y₁ - y₂) = mink n x y₁ - mink n x y₂ := by
  simp only [mink, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mink_smul_left (n : ℕ) (a : ℝ) (x y : Fin (n + 1) → ℝ) :
    mink n (a • x) y = a * mink n x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

private lemma mink_smul_right (n : ℕ) (a : ℝ) (x y : Fin (n + 1) → ℝ) :
    mink n x (a • y) = a * mink n x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ a, ← Finset.mul_sum]
  ring

private lemma mink_e_zero_zero (n : ℕ) : mink n (e n 0) (e n 0) = -1 := by
  simp [mink, e, Fin.succ_ne_zero]

private lemma mink_e_zero_succ (n : ℕ) (k : Fin n) :
    mink n (e n 0) (e n k.succ) = 0 := by
  simp [mink, e, Fin.succ_ne_zero, (Fin.succ_ne_zero k).symm]

private lemma mink_e_succ_zero (n : ℕ) (k : Fin n) :
    mink n (e n k.succ) (e n 0) = 0 := by
  simp [mink, e, Fin.succ_ne_zero, (Fin.succ_ne_zero k).symm]

private lemma mink_e_succ_succ (n : ℕ) (j k : Fin n) :
    mink n (e n j.succ) (e n k.succ) = if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    have hsum : (∑ i : Fin n, e n j.succ i.succ * e n j.succ i.succ) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [e, Pi.single_eq_same]
      · intro i _ hij
        simp [e, Fin.succ_inj, hij]
      · intro hj_not; exact False.elim (hj_not (Finset.mem_univ j))
    rw [mink, hsum]
    simp [e, (Fin.succ_ne_zero j).symm]
  · have hsum : (∑ i : Fin n, e n j.succ i.succ * e n k.succ i.succ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp [e]
      by_cases hij : i = j
      · subst hij
        simp [Fin.succ_inj, Ne.symm hjk]
      · simp [Fin.succ_inj, Ne.symm hij]
    rw [mink, hsum]
    simp [e, hjk, (Fin.succ_ne_zero j).symm, (Fin.succ_ne_zero k).symm]

end OMA.P_arxiv_2606_28689

open OMA.S_arxiv_2606_28689 OMA.P_arxiv_2606_28689 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n _ T hsymm hnull
  let c : ℝ := -T (e n 0) (e n 0)
  have hc : c = -T (e n 0) (e n 0) := rfl
  have h0s : ∀ k : Fin n, T (e n 0) (e n k.succ) = 0 ∧ T (e n k.succ) (e n k.succ) = c := by
    intro k
    let v1 := e n 0 + e n k.succ
    let v2 := e n 0 - e n k.succ
    have hv1_pos : 0 < v1 0 := by simp [v1, e, (Fin.succ_ne_zero k).symm]
    have hv2_pos : 0 < v2 0 := by simp [v2, e, (Fin.succ_ne_zero k).symm]
    have hv1_mink : mink n v1 v1 = 0 := by
      dsimp [v1]
      rw [mink_add_left, mink_add_right, mink_add_right,
        mink_e_zero_zero, mink_e_zero_succ, mink_e_succ_zero, mink_e_succ_succ, if_pos rfl]
      ring
    have hv2_mink : mink n v2 v2 = 0 := by
      dsimp [v2]
      rw [mink_sub_left, mink_sub_right, mink_sub_right,
        mink_e_zero_zero, mink_e_zero_succ, mink_e_succ_zero, mink_e_succ_succ, if_pos rfl]
      ring
    have h1 := hnull v1 hv1_pos hv1_mink
    have h2 := hnull v2 hv2_pos hv2_mink
    have hk := hsymm (e n k.succ) (e n 0)
    simp only [v1, map_add, LinearMap.add_apply] at h1
    simp only [v2, map_sub, LinearMap.sub_apply] at h2
    constructor <;> linarith
  have hss : ∀ j k : Fin n, j ≠ k → T (e n j.succ) (e n k.succ) = 0 := by
    intro j k hjk
    let v := (5 : ℝ) • e n 0 + (3 : ℝ) • e n j.succ + (4 : ℝ) • e n k.succ
    have hv_pos : 0 < v 0 := by
      simp [v, e, (Fin.succ_ne_zero j).symm, (Fin.succ_ne_zero k).symm]
    have hv_mink : mink n v v = 0 := by
      dsimp [v]
      simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right,
        mink_e_zero_zero, mink_e_zero_succ, mink_e_succ_zero, mink_e_succ_succ,
        if_neg hjk, if_neg hjk.symm]
      simp only [↓reduceIte]
      norm_num
    have hv_null := hnull v hv_pos hv_mink
    have hT0j := (h0s j).1
    have hT0k := (h0s k).1
    have hTjj := (h0s j).2
    have hTkk := (h0s k).2
    have hj0 := hsymm (e n j.succ) (e n 0)
    have hk0 := hsymm (e n k.succ) (e n 0)
    have hkj := hsymm (e n k.succ) (e n j.succ)
    simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hv_null
    linarith
  have hbasis : ∀ i j : Fin (n + 1), T (e n i) (e n j) = c * mink n (e n i) (e n j) := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rw [mink_e_zero_zero]; linarith
      | succ k => rw [mink_e_zero_succ, (h0s k).1, mul_zero]
    | succ j' =>
      induction j using Fin.cases with
      | zero => rw [mink_e_succ_zero, hsymm, (h0s j').1, mul_zero]
      | succ k' =>
        rw [mink_e_succ_succ]
        by_cases hjk : j' = k'
        · subst hjk; simp [(h0s j').2]
        · simp [hjk, hss j' k' hjk]
  refine ⟨c, fun x y => ?_⟩
  have hT_exp : T x y = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * y j * T (e n i) (e n j) := by
    conv_lhs => rw [eq_sum_e n x, eq_sum_e n y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hT_exp]
  simp_rw [hbasis]
  rw [Fin.sum_univ_succ]
  have hzero_row : ∑ j : Fin (n + 1), x 0 * y j * (c * mink n (e n 0) (e n j)) =
      -(c * (x 0 * y 0)) := by
    rw [Fin.sum_univ_succ, mink_e_zero_zero]
    have hrest : ∑ k : Fin n, x 0 * y k.succ * (c * mink n (e n 0) (e n k.succ)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [mink_e_zero_succ]; ring
    rw [hrest]; ring
  have hsucc_rows : ∑ i : Fin n, ∑ j : Fin (n + 1),
      x i.succ * y j * (c * mink n (e n i.succ) (e n j)) =
      c * ∑ i : Fin n, x i.succ * y i.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ, mink_e_succ_zero]
    simp_rw [mink_e_succ_succ]
    have hdiag : ∑ k : Fin n, x i.succ * y k.succ * (c * if i = k then (1 : ℝ) else 0) =
        c * (x i.succ * y i.succ) := by
      have hterm : ∀ k : Fin n, x i.succ * y k.succ * (c * if i = k then (1 : ℝ) else 0) =
          if i = k then c * (x i.succ * y k.succ) else 0 := by
        intro k
        by_cases hik : i = k <;> simp [hik]; ring
      simp_rw [hterm]
      simp
    rw [hdiag]; ring
  rw [hzero_row, hsucc_rows]
  simp [mink]
  ring
