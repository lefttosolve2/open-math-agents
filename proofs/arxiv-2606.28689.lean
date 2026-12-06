import OMAStatements.S_arxiv_2606_28689

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n _ T hsym hnull
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun a => Pi.single a 1
  have hsum_sq : ∀ i : Fin n,
      ∑ k : Fin n, e i.succ k.succ * e i.succ k.succ = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro k _ hk
      simp [e, Fin.succ_inj, hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨-T (e 0) (e 0), ?_⟩
  have h0i : ∀ i : Fin n, T (e 0) (e i.succ) = 0 := by
    intro i
    have hp : T (e 0 + e i.succ) (e 0 + e i.succ) = 0 := by
      apply hnull
      · simp [e]
      · simp [OMA.S_arxiv_2606_28689.mink, e, hsum_sq i]
    have hm : T (e 0 - e i.succ) (e 0 - e i.succ) = 0 := by
      apply hnull
      · simp [e]
      · simp [OMA.S_arxiv_2606_28689.mink, e, hsum_sq i]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hp hm
    rw [hsym (e i.succ) (e 0)] at hp hm
    linarith
  have hii : ∀ i : Fin n, T (e i.succ) (e i.succ) = -T (e 0) (e 0) := by
    intro i
    have hp : T (e 0 + e i.succ) (e 0 + e i.succ) = 0 := by
      apply hnull
      · simp [e]
      · simp [OMA.S_arxiv_2606_28689.mink, e, hsum_sq i]
    simp only [map_add, LinearMap.add_apply] at hp
    rw [hsym (e i.succ) (e 0), h0i i] at hp
    linarith
  have hij : ∀ i j : Fin n, i ≠ j → T (e i.succ) (e j.succ) = 0 := by
    intro i j hne
    let r : ℝ := Real.sqrt 2
    have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
    let ℓ : Fin (n + 1) → ℝ := r • e 0 + e i.succ + e j.succ
    have hℓ0 : ℓ 0 = r := by simp [ℓ, e]
    have hℓk : ∀ k : Fin n, ℓ k.succ = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      intro k
      simp [ℓ, e, Pi.single_apply, Fin.succ_inj]
    have h0 : T ℓ ℓ = 0 := by
      apply hnull
      · rw [hℓ0]; exact hpos
      · simp only [OMA.S_arxiv_2606_28689.mink, hℓ0]
        simp_rw [hℓk]
        have hterm : ∀ k : Fin n,
            ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) *
              ((if k = i then 1 else 0) + (if k = j then 1 else 0)) =
              (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
          intro k
          by_cases hki : k = i <;> by_cases hkj : k = j
          · exact absurd (hki.symm.trans hkj) hne
          · simp [hki, hne]
          · simp [hkj, hne.symm]
          · simp [hki, hkj]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        nlinarith [hr2]
    dsimp only [ℓ] at h0
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    rw [hsym (e i.succ) (e 0), hsym (e j.succ) (e 0), hsym (e j.succ) (e i.succ),
      h0i i, h0i j, hii i, hii j] at h0
    have h0' : r * r * T (e 0) (e 0) + (-T (e 0) (e 0)) + (-T (e 0) (e 0)) +
        2 * T (e i.succ) (e j.succ) = 0 := by linarith
    have hr2' : r * r = 2 := by nlinarith [hr2]
    rw [hr2'] at h0'
    linarith
  intro x y
  have hx : x = ∑ a : Fin (n + 1), x a • e a := by
    ext k
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ b : Fin (n + 1), y b • e b := by
    ext k
    simp [e, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ]
  have h1 : ∀ i : Fin n, T (e 0) (e i.succ) = 0 := h0i
  have h2 : ∀ i : Fin n, T (e i.succ) (e 0) = 0 := fun i => (hsym (e 0) (e i.succ)).symm.trans (h0i i)
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hdiag : ∑ j : Fin n, y j.succ * ∑ i : Fin n, x i.succ * T (e i.succ) (e j.succ) =
      (-T (e 0) (e 0)) * ∑ i : Fin n, x i.succ * y i.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [hii j]; ring
    · intro i _ hi; rw [hij i j hi, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hdiag]
  simp only [OMA.S_arxiv_2606_28689.mink]
  ring
