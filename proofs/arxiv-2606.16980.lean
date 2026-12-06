import OMAStatements.S_arxiv_2606_16980

open OMA.S_arxiv_2606_16980

private def basisVec {n : ℕ} (k : Fin n) : UnitSphere n :=
  ⟨Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ), by
    have hsq : ∀ i : Fin n,
        (Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ) i) ^ 2 =
          if i = k then (1 : ℝ) else (0 : ℝ) := by
      intro i
      by_cases hik : i = k <;> simp [hik]
    simp [hsq]⟩

private def negVec {n : ℕ} (y : UnitSphere n) : UnitSphere n :=
  ⟨-y.1, by simpa [neg_sq] using y.2⟩

private lemma sum_basis {n : ℕ} (a : Fin n → ℝ) (k : Fin n) :
    ∑ i : Fin n, a i * (basisVec k).1 i = a k := by
  have hterm : ∀ i : Fin n, a i * (basisVec k).1 i = if i = k then a k else 0 := by
    intro i
    by_cases hik : i = k <;> simp [basisVec, hik]
  simp [hterm]

private lemma dsum_basis {n : ℕ} (d : Fin n → Fin n → ℝ) (k l : Fin n) :
    ∑ i : Fin n, ∑ j : Fin n, d i j * (basisVec k).1 i * (basisVec l).1 j = d k l := by
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, d i j * (basisVec k).1 i * (basisVec l).1 j) =
        if i = k then d k l else 0 := by
    intro i
    by_cases hik : i = k
    · subst hik
      have hj : ∀ j : Fin n,
          d i j * (basisVec i).1 i * (basisVec l).1 j = if j = l then d i l else 0 := by
        intro j
        by_cases hjl : j = l <;> simp [basisVec, hjl]
      simp [hj]
    · simp [basisVec, hik]
  simp [hinner]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16980.main := by
  intro n hn r θ α s hr0 hθ0 hα0 hθs hrs hαs a b c d h
  let k0 : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
  have hY : ∀ t (y : UnitSphere n),
      normalY (r t) (θ t) (α t) * (∑ i, a i * y.1 i) = 0 := by
    intro t y
    have h1 := h t y (basisVec k0)
    have h2 := h t y (negVec (basisVec k0))
    have h3 := h t (negVec y) (basisVec k0)
    have h4 := h t (negVec y) (negVec (basisVec k0))
    simp only [negVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_mul] at h2 h3 h4
    linarith
  have hZ : ∀ t (z : UnitSphere n),
      normalZ (r t) (θ t) (α t) * (∑ j, b j * z.1 j) = 0 := by
    intro t z
    have h1 := h t (basisVec k0) z
    have h2 := h t (basisVec k0) (negVec z)
    have h3 := h t (negVec (basisVec k0)) z
    have h4 := h t (negVec (basisVec k0)) (negVec z)
    simp only [negVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_mul] at h2 h3 h4
    linarith
  have hT : ∀ t, c * normalT (r t) (α t) = 0 := by
    intro t
    have h1 := h t (basisVec k0) (basisVec k0)
    have h2 := h t (basisVec k0) (negVec (basisVec k0))
    have h3 := h t (negVec (basisVec k0)) (basisVec k0)
    have h4 := h t (negVec (basisVec k0)) (negVec (basisVec k0))
    simp only [negVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_mul] at h2 h3 h4
    linarith
  have hD : ∀ t (y z : UnitSphere n),
      mixedWeight n (r t) (θ t) * (∑ i, ∑ j, d i j * y.1 i * z.1 j) = 0 := by
    intro t y z
    have h1 := h t y z
    have h2 := h t y (negVec z)
    have h3 := h t (negVec y) z
    have h4 := h t (negVec y) (negVec z)
    simp only [negVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_mul] at h2 h3 h4
    linarith
  have hYs_ne : normalY (r s) (θ s) (α s) ≠ 0 := by
    rw [normalY, hrs, hαs, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
    have hsin : 0 < Real.sin (θ s) :=
      Real.sin_pos_of_pos_of_lt_pi hθs.1 (lt_trans hθs.2 (by linarith [Real.pi_pos]))
    linarith
  have hZs_ne : normalZ (r s) (θ s) (α s) ≠ 0 := by
    rw [normalZ, hrs, hαs, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
    have hcos : 0 < Real.cos (θ s) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθs.1, Real.pi_pos], lt_trans hθs.2 (by linarith [Real.pi_pos])⟩
    linarith
  have hT0_ne : normalT (r 0) (α 0) ≠ 0 := by
    rw [normalT, hα0, Real.sin_neg, Real.sin_pi_div_two]
    have hsin : 0 < Real.sin (r 0) := Real.sin_pos_of_pos_of_lt_pi hr0.1 hr0.2
    linarith
  have hM0_ne : mixedWeight n (r 0) (θ 0) ≠ 0 := by
    rw [mixedWeight, hθ0]
    have hsr : Real.sin (r 0) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hr0.1 hr0.2)
    have hct : Real.cos (Real.pi / 4) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    have hst : Real.sin (Real.pi / 4) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
      (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos]))
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hsr))
      (inv_ne_zero hct)) (inv_ne_zero hst))
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k
    have hYk := hY s (basisVec k)
    rw [sum_basis] at hYk
    exact (mul_eq_zero.mp hYk).resolve_left hYs_ne
  · ext k
    have hZk := hZ s (basisVec k)
    rw [sum_basis] at hZk
    exact (mul_eq_zero.mp hZk).resolve_left hZs_ne
  · exact (mul_eq_zero.mp (hT 0)).resolve_right hT0_ne
  · ext k l
    have hDkl := hD 0 (basisVec k) (basisVec l)
    rw [dsum_basis] at hDkl
    exact (mul_eq_zero.mp hDkl).resolve_left hM0_ne
