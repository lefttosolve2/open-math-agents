import OMAStatements.S_mo_292843

open Matrix OMA.S_mo_292843

private lemma minimizes {ι : Type} [Fintype ι] {K H : Matrix ι ι ℝ}
    (hH : H.PosSemidef) {t : ℝ} (ht : 0 ≤ t) {a y : ι → ℝ}
    (h : Kᵀ *ᵥ (K *ᵥ a - y) + t • (H *ᵥ a) = 0) (x : ι → ℝ) :
    cost K H t y a ≤ cost K H t y x := by
  let d := x - a
  let w := K *ᵥ a - y
  have he : Hᵀ = H := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have hs : a ⬝ᵥ H *ᵥ d = d ⬝ᵥ H *ᵥ a := by
    simpa only [he] using dotProduct_transpose_mulVec H a d
  have hz := congrArg (fun v => d ⬝ᵥ v) h
  change d ⬝ᵥ (Kᵀ *ᵥ w + t • (H *ᵥ a)) = d ⬝ᵥ (0 : ι → ℝ) at hz
  rw [dotProduct_add, dotProduct_transpose_mulVec, dotProduct_smul, dotProduct_zero,
    smul_eq_mul] at hz
  have hx : x = a + d := by dsimp [d]; abel
  have hw : K *ᵥ (a + d) - y = w + K *ᵥ d := by
    rw [mulVec_add]
    dsimp [w]
    abel
  have hn : 0 ≤ (K *ᵥ d) ⬝ᵥ (K *ᵥ d) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hp : 0 ≤ d ⬝ᵥ H *ᵥ d := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg d
  have hcost :
      cost K H t y (a + d) = cost K H t y a +
        ((K *ᵥ d) ⬝ᵥ (K *ᵥ d)) + t * (d ⬝ᵥ H *ᵥ d) := by
    change (K *ᵥ (a + d) - y) ⬝ᵥ (K *ᵥ (a + d) - y) +
      t * ((a + d) ⬝ᵥ H *ᵥ (a + d)) =
      (w ⬝ᵥ w + t * (a ⬝ᵥ H *ᵥ a)) + ((K *ᵥ d) ⬝ᵥ (K *ᵥ d)) +
        t * (d ⬝ᵥ H *ᵥ d)
    rw [hw, mulVec_add]
    simp only [add_dotProduct, dotProduct_add, hs, dotProduct_comm (K *ᵥ d) w]
    linear_combination 2 * hz
  rw [hx, hcost]
  linarith [mul_nonneg ht hp]

private lemma solve {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsUnit M.det) (x : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, one_mulVec]

private lemma uniqueSolve {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsUnit M.det) {x y : ι → ℝ} (h : M *ᵥ x = y) : M⁻¹ *ᵥ y = x := by
  rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, one_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_292843.main := by
  intro ι _ _ K hK t ht
  dsimp only
  let A := K + t • (1 : Matrix ι ι ℝ)
  let B := Kᵀ * K + t • (1 : Matrix ι ι ℝ)
  have hs : Kᵀ = K := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  have hpos : (t • (1 : Matrix ι ι ℝ)).PosDef := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    exact Matrix.PosDef.diagonal (fun _ => by simpa)
  have hgram : (Kᵀ * K).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self K
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.PosDef.posSemidef_add hK hpos).isUnit
  have hB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp (Matrix.PosDef.posSemidef_add hgram hpos).isUnit
  constructor
  · intro y x
    let a := A⁻¹ *ᵥ y
    let b := B⁻¹ *ᵥ (Kᵀ *ᵥ y)
    have ha : K *ᵥ a + t • a = y := by
      simpa only [A, add_mulVec, smul_mulVec, one_mulVec] using solve hA y
    have hb : Kᵀ *ᵥ (K *ᵥ b) + t • b = Kᵀ *ᵥ y := by
      simpa only [B, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] using
        solve hB (Kᵀ *ᵥ y)
    refine ⟨minimizes hK ht.le ?_ x, minimizes Matrix.PosSemidef.one ht.le ?_ x⟩
    · change Kᵀ *ᵥ (K *ᵥ a - y) + t • (K *ᵥ a) = 0
      have hae : K *ᵥ a - y = -(t • a) := by rw [← ha]; abel
      rw [hae,
        mulVec_neg, mulVec_smul, hs, neg_add_cancel]
    · change Kᵀ *ᵥ (K *ᵥ b - y) + t • (1 *ᵥ b) = 0
      rw [mulVec_sub, one_mulVec, sub_add_eq_add_sub, hb, sub_self]
  · intro v e he hv
    have hsum : e + t ≠ 0 := (add_pos_of_nonneg_of_pos he ht).ne'
    have hsq : e ^ 2 + t ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg e) ht).ne'
    have hAv : A *ᵥ v = (e + t) • v := by
      simp [A, add_mulVec, smul_mulVec, hv, add_smul]
    have hBv : B *ᵥ v = (e ^ 2 + t) • v := by
      simp [B, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_smul, hs, hv,
        add_smul, smul_smul, pow_two]
    have hα : A⁻¹ *ᵥ v = (e + t)⁻¹ • v := by
      apply uniqueSolve hA
      rw [mulVec_smul, hAv, smul_smul, inv_mul_cancel₀ hsum, one_smul]
    have hβ : B⁻¹ *ᵥ (Kᵀ *ᵥ v) = (e / (e ^ 2 + t)) • v := by
      apply uniqueSolve hB
      rw [mulVec_smul, hBv, smul_smul, div_mul_cancel₀ _ hsq, hs, hv]
    change K *ᵥ (A⁻¹ *ᵥ v) = _ ∧ K *ᵥ (B⁻¹ *ᵥ (Kᵀ *ᵥ v)) = _
    rw [hα, hβ, mulVec_smul, mulVec_smul, hv, smul_smul, smul_smul]
    constructor <;> congr 1 <;> ring
