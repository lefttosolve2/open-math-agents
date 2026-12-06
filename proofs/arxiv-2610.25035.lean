import OMAStatements.S_arxiv_2610_25035

open Matrix
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  intro n A hA
  let b := hA.eigenvectorBasis
  have hb_ortho : ∀ i j : Fin n, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := by
    intro i j
    have h := b.orthonormal
    rw [orthonormal_iff_ite] at h
    have hij := h i j
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hij
  have hb_mulVec : ∀ i : Fin n, A *ᵥ (b i).ofLp = hA.eigenvalues i • (b i).ofLp := by
    intro i
    exact hA.mulVec_eigenvectorBasis i
  constructor
  · intro h_sad
    constructor
    · by_contra! h_gt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h_gt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h_le := h_sad (b i).ofLp (b j).ofLp
        (by simpa using hb_ortho i i) (by simpa using hb_ortho j j)
        (by simpa [hij] using hb_ortho i j)
      rw [hb_mulVec i, hb_mulVec j, dotProduct_smul, dotProduct_smul, dotProduct_smul] at h_le
      simp only [hb_ortho i i, hb_ortho j j, hb_ortho i j, ite_true, if_neg hij,
        smul_eq_mul, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero] at h_le
      nlinarith
    · by_contra! h_gt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h_gt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h_le := h_sad (b i).ofLp (b j).ofLp
        (by simpa using hb_ortho i i) (by simpa using hb_ortho j j)
        (by simpa [hij] using hb_ortho i j)
      rw [hb_mulVec i, hb_mulVec j, dotProduct_smul, dotProduct_smul, dotProduct_smul] at h_le
      simp only [hb_ortho i i, hb_ortho j j, hb_ortho i j, ite_true, if_neg hij,
        smul_eq_mul, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero] at h_le
      nlinarith
  · rintro ⟨h_pos, h_neg⟩ u v _ _ _
    let x : Fin n → ℝ := fun i => ⟪b i, WithLp.toLp 2 u⟫_ℝ
    let y : Fin n → ℝ := fun i => ⟪b i, WithLp.toLp 2 v⟫_ℝ
    have hu_eq : u = ∑ i : Fin n, x i • (b i).ofLp := by
      have h := (b.sum_repr' (WithLp.toLp 2 u)).symm
      have h' := congrArg WithLp.ofLp h
      simpa [x, WithLp.ofLp_sum, WithLp.ofLp_smul] using h'
    have hv_eq : v = ∑ i : Fin n, y i • (b i).ofLp := by
      have h := (b.sum_repr' (WithLp.toLp 2 v)).symm
      have h' := congrArg WithLp.ofLp h
      simpa [y, WithLp.ofLp_sum, WithLp.ofLp_smul] using h'
    have h_quad : ∀ a c : Fin n → ℝ,
        (∑ i, a i • (b i).ofLp) ⬝ᵥ (A *ᵥ ∑ j, c j • (b j).ofLp) =
          ∑ i : Fin n, hA.eigenvalues i * a i * c i := by
      intro a c
      rw [mulVec_sum]
      simp_rw [mulVec_smul, hb_mulVec, smul_smul, sum_dotProduct, dotProduct_sum,
        smul_dotProduct, dotProduct_smul, hb_ortho]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_eq_mul, mul_left_comm, mul_comm]
    have huAu : u ⬝ᵥ (A *ᵥ u) = ∑ i : Fin n, hA.eigenvalues i * x i ^ 2 := by
      conv_lhs => rw [hu_eq]
      rw [h_quad x x]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hvAv : v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin n, hA.eigenvalues i * y i ^ 2 := by
      conv_lhs => rw [hv_eq]
      rw [h_quad y y]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have huAv : u ⬝ᵥ (A *ᵥ v) = ∑ i : Fin n, hA.eigenvalues i * x i * y i := by
      conv_lhs => rw [hu_eq, hv_eq]
      exact h_quad x y
    rw [huAu, hvAv, huAv]
    have h_lagrange : 2 * ((∑ i : Fin n, hA.eigenvalues i * x i ^ 2) *
        (∑ j : Fin n, hA.eigenvalues j * y j ^ 2) -
        (∑ i : Fin n, hA.eigenvalues i * x i * y i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          hA.eigenvalues i * hA.eigenvalues j * (x i * y j - x j * y i) ^ 2 := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n,
          hA.eigenvalues i * hA.eigenvalues j * (x i * y j - x j * y i) ^ 2 =
          (∑ i : Fin n, ∑ j : Fin n, (hA.eigenvalues i * x i ^ 2) * (hA.eigenvalues j * y j ^ 2)) +
          (∑ i : Fin n, ∑ j : Fin n, (hA.eigenvalues j * x j ^ 2) * (hA.eigenvalues i * y i ^ 2)) -
          2 * ∑ i : Fin n, ∑ j : Fin n,
            (hA.eigenvalues i * x i * y i) * (hA.eigenvalues j * x j * y j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1]
      simp_rw [← Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j => (hA.eigenvalues j * x j ^ 2) * (hA.eigenvalues i * y i ^ 2)),
        ← Finset.sum_mul_sum, ← sq]
      ring
    have h_sum_nonpos : ∑ i : Fin n, ∑ j : Fin n,
        hA.eigenvalues i * hA.eigenvalues j * (x i * y j - x j * y i) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have h_prod_nonpos : hA.eigenvalues i * hA.eigenvalues j ≤ 0 := by
          by_contra! h_prod_pos
          rcases mul_pos_iff.mp h_prod_pos with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have h2 : 2 ≤ (Finset.univ.filter fun k => 0 < hA.eigenvalues k).card := by
              rw [← Finset.card_pair hij]
              refine Finset.card_le_card fun k hk => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [hi, hj]
            omega
          · have h2 : 2 ≤ (Finset.univ.filter fun k => hA.eigenvalues k < 0).card := by
              rw [← Finset.card_pair hij]
              refine Finset.card_le_card fun k hk => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [hi, hj]
            omega
        exact mul_nonpos_of_nonpos_of_nonneg h_prod_nonpos (sq_nonneg _)
    linarith
