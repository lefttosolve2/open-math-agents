import OMAStatements.S_mo_510784

open scoped Matrix BigOperators
open Matrix OMA.S_mo_510784

namespace OMA

noncomputable abbrev mpNorm {n : ℕ} (v : Fin n → ℝ) :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖

lemma mpNormSq {n : ℕ} (v : Fin n → ℝ) : mpNorm v ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, ← sq, sq_abs]

lemma mpDotSq {n : ℕ} (v w : Fin n → ℝ) :
    (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simpa only [dotProduct, pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

lemma mpNormPos {n : ℕ} {z : Fin n → ℝ} (hz : z ≠ 0) : 0 < mpNorm z := by
  apply norm_pos_iff.mpr
  intro h
  exact hz (congrArg WithLp.ofLp h)

lemma mpGramDet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ z, Mᵀ *ᵥ z = 0 → z = 0) : IsUnit (M * Mᵀ).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  intro z hz
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← mpNormSq]
  exact sq_pos_of_pos (mpNormPos (fun h0 => hz (h z h0)))

lemma mpRight {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hB : IsUnit (B * Bᵀ).det) (b : Fin m → ℝ) :
    (B * diagonal d) *ᵥ (((diagonal d)⁻¹ * fullRowPseudoinverse B) *ᵥ b) = b := by
  have hD : IsUnit (diagonal d : Matrix (Fin n) (Fin n) ℝ).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hd i).ne'
  simp only [fullRowPseudoinverse, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal d), Matrix.mul_nonsing_inv _ hD, Matrix.one_mul,
    ← Matrix.mul_assoc B, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]

lemma mpMatrixBound {m n : ℕ} (K : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hK : ∀ i j, |K i j| ≤ C) :
    mpNorm (K *ᵥ v) ≤ C * Real.sqrt ((n : ℝ) * (m : ℝ)) * mpNorm v := by
  have hm : 0 ≤ (n : ℝ) * (m : ℝ) := by positivity
  have hR : 0 ≤ C * Real.sqrt ((n : ℝ) * (m : ℝ)) * mpNorm v := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hR).mp
  have hrow (i : Fin n) : (K *ᵥ v) i ^ 2 ≤ ((m : ℝ) * C ^ 2) * mpNorm v ^ 2 := by
    change (K i ⬝ᵥ v) ^ 2 ≤ _
    rw [mpNormSq v]
    apply (mpDotSq (K i) v).trans
    apply mul_le_mul_of_nonneg_right _ (by rw [← mpNormSq]; positivity)
    calc
      K i ⬝ᵥ K i = ∑ j, (K i j) ^ 2 := by simp only [dotProduct, pow_two]
      _ ≤ ∑ _j : Fin m, C ^ 2 := Finset.sum_le_sum (fun j _ =>
        sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using hK i j))
      _ = _ := by simp
  calc
    mpNorm (K *ᵥ v) ^ 2 = ∑ i, (K *ᵥ v) i ^ 2 := by rw [mpNormSq]; simp only [dotProduct, pow_two]
    _ ≤ ∑ _i : Fin n, ((m : ℝ) * C ^ 2) * mpNorm v ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = (C * Real.sqrt ((n : ℝ) * (m : ℝ)) * mpNorm v) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt hm]
      ring

lemma mpFirst {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    (b : Fin m → ℝ) {r C : ℝ} (hd : ∀ i, 0 < d i) (hr : 0 < r)
    (hP : (B * Bᵀ - r • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef)
    (hC : 0 < C) (hK : ∀ i j, |((diagonal d)⁻¹ * Bᵀ) i j| ≤ C) :
    let A := B * diagonal d
    let e := fullRowPseudoinverse A *ᵥ b - ((diagonal d)⁻¹ * fullRowPseudoinverse B) *ᵥ b
    let bound := C * Real.sqrt ((n : ℝ) * (m : ℝ)) * mpNorm b / r
    mpNorm e ≤ bound ∧ ∀ i, |e i| ≤ bound := by
  intro A e bound
  have hco (z : Fin m → ℝ) : r * mpNorm z ^ 2 ≤ z ⬝ᵥ ((B * Bᵀ) *ᵥ z) := by
    have hz := hP.dotProduct_mulVec_nonneg z
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← mpNormSq] at hz
    linarith
  have hBk : ∀ z, Bᵀ *ᵥ z = 0 → z = 0 := by
    intro z hz
    by_contra hh
    have hp := mpNormPos hh
    have h := hco z
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, dotProduct_zero] at h
    exact (not_lt_of_ge h) (by positivity)
  have hBd := mpGramDet B hBk
  have hAd : IsUnit (A * Aᵀ).det := by
    apply mpGramDet
    intro z hz
    change (B * diagonal d)ᵀ *ᵥ z = 0 at hz
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec] at hz
    apply hBk
    funext i
    have hi := congrFun hz i
    rw [Matrix.mulVec_diagonal] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hd i).ne'
  let z := (B * Bᵀ)⁻¹ *ᵥ b
  have hzb : (B * Bᵀ) *ᵥ z = b := by
    simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBd, Matrix.one_mulVec]
  have hzbound : mpNorm z ≤ mpNorm b / r := by
    apply (le_div_iff₀ hr).mpr
    have h := hco z
    rw [hzb] at h
    have hcs := mpDotSq z b
    rw [← mpNormSq z, ← mpNormSq b] at hcs
    have hcs' : z ⬝ᵥ b ≤ mpNorm z * mpNorm b := by
      apply (le_abs_self _).trans
      have hh := sq_le_sq.mp (show (z ⬝ᵥ b) ^ 2 ≤ (mpNorm z * mpNorm b) ^ 2 by
        rw [mul_pow]; exact hcs)
      rwa [abs_of_nonneg (show 0 ≤ mpNorm z * mpNorm b by positivity)] at hh
    by_cases h0 : mpNorm z = 0
    · rw [h0, zero_mul]; exact norm_nonneg _
    have hp := lt_of_le_of_ne (norm_nonneg (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m))) (Ne.symm h0)
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      mpNorm z * (mpNorm z * r) = r * mpNorm z ^ 2 := by ring
      _ ≤ z ⬝ᵥ b := h
      _ ≤ mpNorm z * mpNorm b := hcs'
  let x := fullRowPseudoinverse A *ᵥ b
  let y := ((diagonal d)⁻¹ * fullRowPseudoinverse B) *ᵥ b
  have hx : A *ᵥ x = b := by
    simp only [x, fullRowPseudoinverse, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hAd, Matrix.one_mulVec]
  have hy : A *ᵥ y = b := mpRight B d hd hBd b
  have he0 : A *ᵥ e = 0 := by
    change A *ᵥ (x - y) = 0
    rw [Matrix.mulVec_sub, hx, hy, sub_self]
  have horth : e ⬝ᵥ x = 0 := by
    change e ⬝ᵥ ((Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b) = 0
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, he0, dotProduct_zero]
  have hEy : mpNorm e ≤ mpNorm y := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [mpNormSq, mpNormSq]
    have hxy : y = x - e := by change y = x - (x - y); abel
    have hs : y ⬝ᵥ y = (x ⬝ᵥ x) + (e ⬝ᵥ e) := by
      nth_rw 1 2 [hxy]
      simp only [sub_dotProduct, dotProduct_sub, horth, dotProduct_comm x e, sub_zero]
      ring
    rw [hs, ← mpNormSq x]
    linarith only [sq_nonneg (mpNorm x)]
  have hyK : y = ((diagonal d)⁻¹ * Bᵀ) *ᵥ z := by
    simp only [y, z, fullRowPseudoinverse, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hfinal : mpNorm e ≤ bound := by
    apply hEy.trans
    rw [hyK]
    apply (mpMatrixBound _ z hC.le hK).trans
    dsimp only [bound]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hzbound (by positivity)
  refine ⟨hfinal, fun i => le_trans ?_ hfinal⟩
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, mpNormSq, dotProduct]
  simpa only [pow_two] using (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => e j * e j) (fun j _ => mul_self_nonneg (e j)) (Finset.mem_univ i))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_510784.main := by
  constructor
  · intro m n hm hmn A B d b r C D hd hA hb hr hP hC hK
    have ha : A = B * diagonal d := hA
    subst A
    exact OMA.mpFirst B d b hd hr hP hC hK
  · intro n hn i₀ s d D B A b x y
    have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hs : 0 < s := Real.sqrt_pos.2 hn0
    have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hsq : s⁻¹ * s⁻¹ = (n : ℝ)⁻¹ := by
      rw [← hs2]
      field_simp
    have hd : ∀ i, 0 < d i := by
      intro i
      dsimp [d]
      split <;> positivity
    have hBB : B * Bᵀ = 1 := by
      ext i j
      have hij : i = j := Subsingleton.elim _ _
      simp [Matrix.mul_apply, Matrix.one_apply, B, hij, hsq, hn0.ne']
    have hBd : IsUnit (B * Bᵀ).det := by simp [hBB]
    have hDi : D⁻¹ = diagonal (fun i => (d i)⁻¹) := by
      apply Matrix.inv_eq_left_inv
      change diagonal (fun i => (d i)⁻¹) * diagonal d = 1
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst j
        simp [(hd i).ne']
      · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    refine ⟨hd, hBB, ?_, OMA.mpRight B d hd hBd b, ?_, ?_⟩
    · intro i j
      rw [hDi, Matrix.diagonal_mul, Matrix.transpose_apply]
      change |(d i)⁻¹ * s⁻¹| ≤ 1
      by_cases hi : i = i₀
      · simp only [d, hi, if_true, inv_one, one_mul, abs_of_pos (inv_pos.mpr hs)]
        have hs1 : 1 ≤ s := by nlinarith only [hs2, hs, hnR]
        exact (inv_le_one₀ hs).mpr hs1
      · simp [d, hi, hs.ne']
    · change ((D⁻¹ * (Bᵀ * (B * Bᵀ)⁻¹)) *ᵥ b) i₀ = s⁻¹
      simp [hDi, hBB, Matrix.mulVec, dotProduct, B, b, d]
    · have hAij (i : Fin 1) (j : Fin n) : A i j = s⁻¹ * d j := by
        simp [A, D, B]
      let t := (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2
      have hAA (i j : Fin 1) : (A * Aᵀ) i j = t := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hAij]
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i₀)]
        have he : (∑ k ∈ Finset.univ.erase i₀, (s⁻¹ * d k) * (s⁻¹ * d k)) =
            ∑ _k ∈ Finset.univ.erase i₀, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [d, (Finset.mem_erase.mp hk).1, hsq]
        rw [he, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        simp [d, hsq, t, Nat.cast_sub (show 1 ≤ n by omega)]
        field_simp
        <;> ring
      change ((Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b) i₀ = _
      simp only [Matrix.inv_subsingleton, hAA, Matrix.mul_diagonal, Ring.inverse_eq_inv,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, hAij, b, mul_one, Fin.sum_univ_one,
        d, if_true]
      dsimp only [t]
      rw [inv_div, ← mul_div_assoc]
      congr 1
      rw [← hs2]
      field_simp [hs.ne'] <;> ring
