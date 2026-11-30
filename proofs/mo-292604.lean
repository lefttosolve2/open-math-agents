-- Adapted from lefttosolve2/open-math-agents#76612 (Apache-2.0); modified.
import OMAStatements.S_mo_292604
import Mathlib

namespace OMA.P_mo_292604

open OMA.S_mo_292604 Matrix

private lemma real_isHermitian_of_isSymm {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (h : M.IsSymm) : M.IsHermitian := by
  change Mᴴ = M
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact congrFun (congrFun h j) k

private lemma fromBlocks_isSymm {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hC : C.IsSymm) :
    (Matrix.fromBlocks A B Bᵀ C).IsSymm := by
  change (Matrix.fromBlocks A B Bᵀ C)ᵀ = Matrix.fromBlocks A B Bᵀ C
  rw [Matrix.fromBlocks_transpose, hA.eq, hC.eq, Matrix.transpose_transpose]

/-- Rayleigh quotient bounds for a real symmetric matrix given its least and greatest
eigenvalues. -/
private lemma rayleigh_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSymm) {μ_min μ_max : ℝ}
    (hmin : IsLeast (eigenvalueSet M) μ_min)
    (hmax : IsGreatest (eigenvalueSet M) μ_max)
    (x : α → ℝ) :
    μ_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M.mulVec x) ∧
    x ⬝ᵥ (M.mulVec x) ≤ μ_max * (x ⬝ᵥ x) := by
  have hH : M.IsHermitian := real_isHermitian_of_isSymm hM
  let b := hH.eigenvectorBasis
  let xL : EuclideanSpace ℝ α := WithLp.toLp 2 x
  let c : α → ℝ := fun k => inner ℝ (b k) xL
  -- Every eigenvalue of hH belongs to eigenvalueSet M
  have heig_mem : ∀ k : α, hH.eigenvalues k ∈ eigenvalueSet M := by
    intro k
    refine ⟨⇑(b k), ?_, hH.mulVec_eigenvectorBasis k⟩
    intro hzero
    have h1 : ‖b k‖ = 1 := b.orthonormal.1 k
    have h0 : b k = 0 := by
      ext j
      exact congrFun hzero j
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hle_eig : ∀ k : α, μ_min ≤ hH.eigenvalues k := fun k => hmin.2 (heig_mem k)
  have heig_le : ∀ k : α, hH.eigenvalues k ≤ μ_max := fun k => hmax.2 (heig_mem k)
  -- Express x = ∑ k, c k • b k
  have hx_sum : x = ∑ k : α, c k • ⇑(b k) := by
    have hxL : xL = ∑ k : α, c k • b k := (b.sum_repr' xL).symm
    ext j
    have h := congrFun (congrArg WithLp.ofLp hxL) j
    simpa [xL, Finset.sum_apply, Pi.smul_apply] using h
  -- Orthonormality in dotProduct form
  have horth : ∀ j k : α, (⇑(b j)) ⬝ᵥ (⇑(b k)) = if j = k then 1 else 0 := by
    intro j k
    have h1 : inner ℝ (b j) (b k) = if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      · rw [if_neg hjk]
        exact b.orthonormal.2 hjk
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct, mul_comm] using h1
  -- x ⬝ᵥ x = ∑ k, (c k)^2
  have hnorm_eq : x ⬝ᵥ x = ∑ k : α, (c k) ^ 2 := by
    conv_lhs => rw [hx_sum]
    rw [sum_dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [dotProduct_sum]
    simp_rw [smul_dotProduct, dotProduct_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [sq]
  -- M *ᵥ x = ∑ k, (c k * hH.eigenvalues k) • b k
  have hMx : M.mulVec x = ∑ k : α, (c k * hH.eigenvalues k) • ⇑(b k) := by
    conv_lhs => rw [hx_sum]
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis k, smul_smul]
  -- x ⬝ᵥ (M *ᵥ x) = ∑ k, hH.eigenvalues k * (c k)^2
  have hquad_eq : x ⬝ᵥ (M.mulVec x) = ∑ k : α, hH.eigenvalues k * (c k) ^ 2 := by
    rw [hMx]
    conv_lhs => rw [hx_sum]
    rw [sum_dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [dotProduct_sum]
    simp_rw [smul_dotProduct, dotProduct_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hnorm_eq, hquad_eq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro k _
    have hsq : 0 ≤ (c k) ^ 2 := sq_nonneg (c k)
    exact mul_le_mul_of_nonneg_right (hle_eig k) hsq
  · apply Finset.sum_le_sum
    intro k _
    have hsq : 0 ≤ (c k) ^ 2 := sq_nonneg (c k)
    exact mul_le_mul_of_nonneg_right (heig_le k) hsq

private lemma dotProduct_sum_elim {m n : ℕ} (u u' : Fin m → ℝ) (v v' : Fin n → ℝ) :
    Sum.elim u v ⬝ᵥ Sum.elim u' v' = u ⬝ᵥ u' + v ⬝ᵥ v' := by
  simp [dotProduct]

/-- Quadratic form expansion of `Matrix.fromBlocks A B Bᵀ C` on `Sum.elim u v`. -/
private lemma fromBlocks_quadForm {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Sum.elim u v ⬝ᵥ ((Matrix.fromBlocks A B Bᵀ C).mulVec (Sum.elim u v)) =
      u ⬝ᵥ (A.mulVec u) + 2 * (u ⬝ᵥ (B.mulVec v)) + v ⬝ᵥ (C.mulVec v) := by
  rw [Matrix.fromBlocks_mulVec, dotProduct_sum_elim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add]
  have hcross : v ⬝ᵥ (Bᵀ.mulVec u) = u ⬝ᵥ (B.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact dotProduct_comm _ _
  rw [hcross]
  ring

/-- Discriminant inequality: if `a t^2 + 2 b t + c ≥ 0` for all `t : ℝ` with `a ≥ 0, c ≥ 0`,
then `b^2 ≤ a * c`. -/
private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := h (-(c + 1) / (2 * b))
      have h2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp
        ring
      linarith
    rw [hb0]; simp
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have ht := h (-b / a)
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp
      ring
    rw [hsimp, div_nonneg_iff] at ht
    rcases ht with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Helper: `|u ⬝ᵥ (B *ᵥ v)| ≤ σ * √(u ⬝ᵥ u) * √(v ⬝ᵥ v)` for all vectors `u, v`. -/
private lemma abs_bilinear_le_sigma {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {B : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ}
    (hσ : IsGreatest (singularValueRange B) σ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    |u ⬝ᵥ (B.mulVec v)| ≤ σ * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have hσ_nn : 0 ≤ σ := by
    let e1 : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
    let e2 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have he1 : e1 ⬝ᵥ e1 = 1 := by simp [e1, dotProduct, Pi.single_apply]
    have he2 : e2 ⬝ᵥ e2 = 1 := by simp [e2, dotProduct, Pi.single_apply]
    have hmem : |e1 ⬝ᵥ (B.mulVec e2)| ∈ singularValueRange B := ⟨e1, e2, he1, he2, rfl⟩
    exact le_trans (abs_nonneg _) (hσ.2 hmem)
  by_cases hu0 : u ⬝ᵥ u = 0
  · have hu_zero : u = 0 := by
      ext i
      have hsq : u i * u i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (u k))).mp hu0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hsq
    simp [hu_zero]
  · by_cases hv0 : v ⬝ᵥ v = 0
    · have hv_zero : v = 0 := by
        ext j
        have hsq : v j * v j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).mp hv0 j (Finset.mem_univ j)
        exact mul_self_eq_zero.mp hsq
      simp [hv_zero]
    · have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have hv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      have hru_pos : 0 < Real.sqrt (u ⬝ᵥ u) := Real.sqrt_pos.mpr hu_pos
      have hrv_pos : 0 < Real.sqrt (v ⬝ᵥ v) := Real.sqrt_pos.mpr hv_pos
      let u' : Fin m → ℝ := (Real.sqrt (u ⬝ᵥ u))⁻¹ • u
      let v' : Fin n → ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
      have hu' : u' ⬝ᵥ u' = 1 := by
        simp only [u', smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hsq : Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) = u ⬝ᵥ u := Real.mul_self_sqrt hu_nn
        have hne : Real.sqrt (u ⬝ᵥ u) ≠ 0 := ne_of_gt hru_pos
        calc (Real.sqrt (u ⬝ᵥ u))⁻¹ * ((Real.sqrt (u ⬝ᵥ u))⁻¹ * (u ⬝ᵥ u))
            = (Real.sqrt (u ⬝ᵥ u))⁻¹ * ((Real.sqrt (u ⬝ᵥ u))⁻¹ *
                (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u))) := by rw [hsq]
          _ = 1 := by field_simp
      have hv' : v' ⬝ᵥ v' = 1 := by
        simp only [v', smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v := Real.mul_self_sqrt hv_nn
        have hne : Real.sqrt (v ⬝ᵥ v) ≠ 0 := ne_of_gt hrv_pos
        calc (Real.sqrt (v ⬝ᵥ v))⁻¹ * ((Real.sqrt (v ⬝ᵥ v))⁻¹ * (v ⬝ᵥ v))
            = (Real.sqrt (v ⬝ᵥ v))⁻¹ * ((Real.sqrt (v ⬝ᵥ v))⁻¹ *
                (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v))) := by rw [hsq]
          _ = 1 := by field_simp
      have hle : |u' ⬝ᵥ (B.mulVec v')| ≤ σ := hσ.2 ⟨u', v', hu', hv', rfl⟩
      have hscale : |u' ⬝ᵥ (B.mulVec v')| =
          |u ⬝ᵥ (B.mulVec v)| / (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) := by
        simp only [u', v', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          abs_mul, abs_inv, abs_of_pos hru_pos, abs_of_pos hrv_pos]
        ring
      rw [hscale, div_le_iff₀ (mul_pos hru_pos hrv_pos)] at hle
      linarith

theorem main_proof {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hC : C.IsSymm)
    (_hX_pos : ∀ z : Fin m ⊕ Fin n → ℝ, z ≠ 0 →
      0 < z ⬝ᵥ ((Matrix.fromBlocks A B Bᵀ C).mulVec z))
    {a_min a_max c_min c_max x_min x_max σ : ℝ}
    (ha_min : IsLeast (eigenvalueSet A) a_min)
    (ha_max : IsGreatest (eigenvalueSet A) a_max)
    (hc_min : IsLeast (eigenvalueSet C) c_min)
    (hc_max : IsGreatest (eigenvalueSet C) c_max)
    (hx_min : IsLeast (eigenvalueSet (Matrix.fromBlocks A B Bᵀ C)) x_min)
    (hx_max : IsGreatest (eigenvalueSet (Matrix.fromBlocks A B Bᵀ C)) x_max)
    (hσ : IsGreatest (singularValueRange B) σ) :
    max (Real.sqrt ((a_min - x_min) * (c_min - x_min)))
        (Real.sqrt ((x_max - a_max) * (x_max - c_max))) ≤ σ ∧
    σ ≤ min (Real.sqrt ((a_max - x_min) * (c_max - x_min)))
            (Real.sqrt ((x_max - a_min) * (x_max - c_min))) := by
  let X := Matrix.fromBlocks A B Bᵀ C
  have hX : X.IsSymm := fromBlocks_isSymm hA hC
  have hR_A := fun u => rayleigh_bounds hA ha_min ha_max u
  have hR_C := fun v => rayleigh_bounds hC hc_min hc_max v
  have hR_X := fun z => rayleigh_bounds hX hx_min hx_max z
  -- Basic interlacing inequalities: x_min ≤ a_min ≤ a_max ≤ x_max and x_min ≤ c_min ≤ c_max ≤ x_max
  have hσ_nn : 0 ≤ σ := by
    let e1 : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
    let e2 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have he1 : e1 ⬝ᵥ e1 = 1 := by simp [e1, dotProduct, Pi.single_apply]
    have he2 : e2 ⬝ᵥ e2 = 1 := by simp [e2, dotProduct, Pi.single_apply]
    exact le_trans (abs_nonneg _) (hσ.2 ⟨e1, e2, he1, he2, rfl⟩)
  have hxa_min : x_min ≤ a_min := by
    rcases ha_min.1 with ⟨u, hu_ne, hu_eq⟩
    have huu : 0 < u ⬝ᵥ u := by
      have hex : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu_ne (funext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg (u k)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have h1 := (hR_X (Sum.elim u 0)).1
    rw [fromBlocks_quadForm, dotProduct_sum_elim] at h1
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, hu_eq,
      dotProduct_smul, smul_eq_mul] at h1
    nlinarith
  have hax_max : a_max ≤ x_max := by
    rcases ha_max.1 with ⟨u, hu_ne, hu_eq⟩
    have huu : 0 < u ⬝ᵥ u := by
      have hex : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu_ne (funext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg (u k)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have h1 := (hR_X (Sum.elim u 0)).2
    rw [fromBlocks_quadForm, dotProduct_sum_elim] at h1
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, hu_eq,
      dotProduct_smul, smul_eq_mul] at h1
    nlinarith
  have hxc_min : x_min ≤ c_min := by
    rcases hc_min.1 with ⟨v, hv_ne, hv_eq⟩
    have hvv : 0 < v ⬝ᵥ v := by
      have hex : ∃ j, v j ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (funext h)
      obtain ⟨j, hj⟩ := hex
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg (v k)) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    have h1 := (hR_X (Sum.elim 0 v)).1
    rw [fromBlocks_quadForm, dotProduct_sum_elim] at h1
    simp only [Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, mul_zero, zero_add, hv_eq,
      dotProduct_smul, smul_eq_mul] at h1
    nlinarith
  have hcx_max : c_max ≤ x_max := by
    rcases hc_max.1 with ⟨v, hv_ne, hv_eq⟩
    have hvv : 0 < v ⬝ᵥ v := by
      have hex : ∃ j, v j ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (funext h)
      obtain ⟨j, hj⟩ := hex
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg (v k)) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    have h1 := (hR_X (Sum.elim 0 v)).2
    rw [fromBlocks_quadForm, dotProduct_sum_elim] at h1
    simp only [Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, mul_zero, zero_add, hv_eq,
      dotProduct_smul, smul_eq_mul] at h1
    nlinarith
  have ha_le : a_min ≤ a_max := ha_min.2 ha_max.1
  have hc_le : c_min ≤ c_max := hc_min.2 hc_max.1
  constructor
  -- LOWER BOUNDS
  · rw [max_le_iff]
    constructor
    · -- √((a_min - x_min) * (c_min - x_min)) ≤ σ
      rw [Real.sqrt_le_left hσ_nn]
      rcases hx_min.1 with ⟨z, hz_ne, hz_eq⟩
      let u : Fin m → ℝ := fun i => z (Sum.inl i)
      let v : Fin n → ℝ := fun j => z (Sum.inr j)
      have hz_elim : z = Sum.elim u v := by
        ext k; cases k <;> rfl
      have hquad : z ⬝ᵥ (X.mulVec z) = x_min * (z ⬝ᵥ z) := by
        rw [hz_eq, dotProduct_smul, smul_eq_mul]
      rw [hz_elim, fromBlocks_quadForm, dotProduct_sum_elim] at hquad
      have hAu : a_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A.mulVec u) := (hR_A u).1
      have hCv : c_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C.mulVec v) := (hR_C v).1
      have hBuv : |u ⬝ᵥ (B.mulVec v)| ≤ σ * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) :=
        abs_bilinear_le_sigma hm hn hσ u v
      have hBneg : -(σ * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) ≤ u ⬝ᵥ (B.mulVec v) :=
        neg_le_of_abs_le hBuv
      have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
      have hineq : (a_min - x_min) * (u ⬝ᵥ u) + (c_min - x_min) * (v ⬝ᵥ v) ≤
          2 * σ * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) := by
        linarith
      -- AM-GM: 2 * √((a_min - x_min)*(c_min - x_min)) * √(u⬝u) * √(v⬝v) ≤ LHS
      have hzz : 0 < u ⬝ᵥ u + v ⬝ᵥ v := by
        have hne : Sum.elim u v ≠ 0 := by rwa [← hz_elim]
        have hex : ∃ k, Sum.elim u v k ≠ 0 := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨k, hk⟩ := hex
        have hsum : 0 < Sum.elim u v ⬝ᵥ Sum.elim u v :=
          Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
        rwa [dotProduct_sum_elim] at hsum
      by_cases hu0 : u ⬝ᵥ u = 0
      · have hv_pos : 0 < v ⬝ᵥ v := by linarith
        have hc0 : c_min - x_min ≤ 0 := by
          rw [hu0, Real.sqrt_zero, zero_mul, mul_zero, zero_add] at hineq
          nlinarith
        have hceq : c_min - x_min = 0 := le_antisymm hc0 (by linarith)
        rw [hceq, mul_zero]; positivity
      · by_cases hv0 : v ⬝ᵥ v = 0
        · have hu_pos : 0 < u ⬝ᵥ u := by linarith
          have ha0 : a_min - x_min ≤ 0 := by
            rw [hv0, Real.sqrt_zero, mul_zero, mul_zero, add_zero] at hineq
            nlinarith
          have haeq : a_min - x_min = 0 := le_antisymm ha0 (by linarith)
          rw [haeq, zero_mul]; positivity
        · have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
          have hv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
          have hru : 0 < Real.sqrt (u ⬝ᵥ u) := Real.sqrt_pos.mpr hu_pos
          have hrv : 0 < Real.sqrt (v ⬝ᵥ v) := Real.sqrt_pos.mpr hv_pos
          have ham : 2 * Real.sqrt ((a_min - x_min) * (c_min - x_min)) *
              (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) ≤
              (a_min - x_min) * (u ⬝ᵥ u) + (c_min - x_min) * (v ⬝ᵥ v) := by
            have hsq : 0 ≤ (Real.sqrt (a_min - x_min) * Real.sqrt (u ⬝ᵥ u) -
                Real.sqrt (c_min - x_min) * Real.sqrt (v ⬝ᵥ v)) ^ 2 := sq_nonneg _
            have h1 : (Real.sqrt (a_min - x_min)) ^ 2 = a_min - x_min := Real.sq_sqrt (by linarith)
            have h2 : (Real.sqrt (c_min - x_min)) ^ 2 = c_min - x_min := Real.sq_sqrt (by linarith)
            have h3 : (Real.sqrt (u ⬝ᵥ u)) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu_nn
            have h4 : (Real.sqrt (v ⬝ᵥ v)) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv_nn
            have h5 : Real.sqrt ((a_min - x_min) * (c_min - x_min)) =
                Real.sqrt (a_min - x_min) * Real.sqrt (c_min - x_min) :=
              Real.sqrt_mul (by linarith) _
            rw [h5]
            nlinarith
          have hle_sqrt : Real.sqrt ((a_min - x_min) * (c_min - x_min)) ≤ σ := by
            have hprod : 0 < Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := mul_pos hru hrv
            nlinarith
          have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle_sqrt
          rw [Real.mul_self_sqrt (mul_nonneg (by linarith) (by linarith)), ← sq] at hsq
          exact hsq
    · -- √((x_max - a_max) * (x_max - c_max)) ≤ σ
      rw [Real.sqrt_le_left hσ_nn]
      rcases hx_max.1 with ⟨z, hz_ne, hz_eq⟩
      let u : Fin m → ℝ := fun i => z (Sum.inl i)
      let v : Fin n → ℝ := fun j => z (Sum.inr j)
      have hz_elim : z = Sum.elim u v := by
        ext k; cases k <;> rfl
      have hquad : z ⬝ᵥ (X.mulVec z) = x_max * (z ⬝ᵥ z) := by
        rw [hz_eq, dotProduct_smul, smul_eq_mul]
      rw [hz_elim, fromBlocks_quadForm, dotProduct_sum_elim] at hquad
      have hAu : u ⬝ᵥ (A.mulVec u) ≤ a_max * (u ⬝ᵥ u) := (hR_A u).2
      have hCv : v ⬝ᵥ (C.mulVec v) ≤ c_max * (v ⬝ᵥ v) := (hR_C v).2
      have hBuv : |u ⬝ᵥ (B.mulVec v)| ≤ σ * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) :=
        abs_bilinear_le_sigma hm hn hσ u v
      have hBpos : u ⬝ᵥ (B.mulVec v) ≤ σ * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) :=
        le_of_abs_le hBuv
      have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
      have hineq : (x_max - a_max) * (u ⬝ᵥ u) + (x_max - c_max) * (v ⬝ᵥ v) ≤
          2 * σ * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) := by
        linarith
      have hzz : 0 < u ⬝ᵥ u + v ⬝ᵥ v := by
        have hne : Sum.elim u v ≠ 0 := by rwa [← hz_elim]
        have hex : ∃ k, Sum.elim u v k ≠ 0 := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨k, hk⟩ := hex
        have hsum : 0 < Sum.elim u v ⬝ᵥ Sum.elim u v :=
          Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
        rwa [dotProduct_sum_elim] at hsum
      by_cases hu0 : u ⬝ᵥ u = 0
      · have hv_pos : 0 < v ⬝ᵥ v := by linarith
        have hc0 : x_max - c_max ≤ 0 := by
          rw [hu0, Real.sqrt_zero, zero_mul, mul_zero, zero_add] at hineq
          nlinarith
        have hceq : x_max - c_max = 0 := le_antisymm hc0 (by linarith)
        rw [hceq, mul_zero]; positivity
      · by_cases hv0 : v ⬝ᵥ v = 0
        · have hu_pos : 0 < u ⬝ᵥ u := by linarith
          have ha0 : x_max - a_max ≤ 0 := by
            rw [hv0, Real.sqrt_zero, mul_zero, mul_zero, add_zero] at hineq
            nlinarith
          have haeq : x_max - a_max = 0 := le_antisymm ha0 (by linarith)
          rw [haeq, zero_mul]; positivity
        · have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
          have hv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
          have hru : 0 < Real.sqrt (u ⬝ᵥ u) := Real.sqrt_pos.mpr hu_pos
          have hrv : 0 < Real.sqrt (v ⬝ᵥ v) := Real.sqrt_pos.mpr hv_pos
          have ham : 2 * Real.sqrt ((x_max - a_max) * (x_max - c_max)) *
              (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) ≤
              (x_max - a_max) * (u ⬝ᵥ u) + (x_max - c_max) * (v ⬝ᵥ v) := by
            have hsq : 0 ≤ (Real.sqrt (x_max - a_max) * Real.sqrt (u ⬝ᵥ u) -
                Real.sqrt (x_max - c_max) * Real.sqrt (v ⬝ᵥ v)) ^ 2 := sq_nonneg _
            have h1 : (Real.sqrt (x_max - a_max)) ^ 2 = x_max - a_max := Real.sq_sqrt (by linarith)
            have h2 : (Real.sqrt (x_max - c_max)) ^ 2 = x_max - c_max := Real.sq_sqrt (by linarith)
            have h3 : (Real.sqrt (u ⬝ᵥ u)) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu_nn
            have h4 : (Real.sqrt (v ⬝ᵥ v)) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv_nn
            have h5 : Real.sqrt ((x_max - a_max) * (x_max - c_max)) =
                Real.sqrt (x_max - a_max) * Real.sqrt (x_max - c_max) :=
              Real.sqrt_mul (by linarith) _
            rw [h5]
            nlinarith
          have hle_sqrt : Real.sqrt ((x_max - a_max) * (x_max - c_max)) ≤ σ := by
            have hprod : 0 < Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := mul_pos hru hrv
            nlinarith
          have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle_sqrt
          rw [Real.mul_self_sqrt (mul_nonneg (by linarith) (by linarith)), ← sq] at hsq
          exact hsq
  -- UPPER BOUNDS
  · rcases hσ.1 with ⟨u, v, hu, hv, hσ_eq⟩
    rw [le_min_iff]
    constructor
    · -- σ ≤ √((a_max - x_min) * (c_max - x_min))
      rw [Real.le_sqrt hσ_nn (mul_nonneg (by linarith) (by linarith)), hσ_eq, sq_abs]
      apply sq_le_mul_of_quad_nonneg (by linarith) (by linarith)
      intro t
      have h1 := (hR_X (Sum.elim (t • u) v)).1
      rw [fromBlocks_quadForm, dotProduct_sum_elim] at h1
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu, hv,
        mul_one] at h1
      have hAu : u ⬝ᵥ (A.mulVec u) ≤ a_max := by simpa [hu] using (hR_A u).2
      have hCv : v ⬝ᵥ (C.mulVec v) ≤ c_max := by simpa [hv] using (hR_C v).2
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    · -- σ ≤ √((x_max - a_min) * (x_max - c_min))
      rw [Real.le_sqrt hσ_nn (mul_nonneg (by linarith) (by linarith)), hσ_eq, sq_abs]
      apply sq_le_mul_of_quad_nonneg (by linarith) (by linarith)
      intro t
      have h1 := (hR_X (Sum.elim (t • u) (-v))).2
      rw [fromBlocks_quadForm, dotProduct_sum_elim] at h1
      simp only [Matrix.mulVec_smul, Matrix.mulVec_neg, smul_dotProduct, dotProduct_smul,
        neg_dotProduct, dotProduct_neg, neg_neg, smul_eq_mul, hu, hv, mul_one] at h1
      have hAu : a_min ≤ u ⬝ᵥ (A.mulVec u) := by simpa [hu] using (hR_A u).1
      have hCv : c_min ≤ v ⬝ᵥ (C.mulVec v) := by simpa [hv] using (hR_C v).1
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith

end OMA.P_mo_292604

theorem OMA.solution : type_of% @OMA.S_mo_292604.main :=
  @OMA.P_mo_292604.main_proof
