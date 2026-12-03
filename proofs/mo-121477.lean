import OMAStatements.S_mo_121477

open OMA.S_mo_121477 Matrix MeasureTheory
open scoped Matrix

namespace OMA.X_mo_121477

theorem quad_sub (H A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) = x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

theorem part1 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.mulVec '' ellipse 1 ⊆ ellipse H) ↔ (1 - Aᵀ * H * A).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have hherm : (1 - Aᵀ * H * A).IsHermitian := by
    apply isHermitian_one.sub
    have := isHermitian_conjTranspose_mul_mul A hH.1
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  simp only [hherm, true_and, star_trivial, quad_sub, sub_nonneg]
  constructor
  · intro hc x
    by_cases hx : x ⬝ᵥ x = 0
    · rw [dotProduct_self_eq_zero] at hx
      subst hx
      simp
    · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))) (Ne.symm hx)
      set s := Real.sqrt (x ⬝ᵥ x) with hs
      have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
      have hss : s * s = x ⬝ᵥ x := Real.mul_self_sqrt hpos.le
      have hy : (s⁻¹ • x) ∈ ellipse 1 := by
        simp only [ellipse, Set.mem_ofPred_eq, one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← hss]; field_simp; rfl
      have := hc ⟨_, hy, rfl⟩
      simp only [ellipse, Set.mem_ofPred_eq, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at this
      rw [← hss]
      have h2 : s⁻¹ * (s⁻¹ * ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)))) * (s * s) =
          (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by field_simp
      rw [← h2]
      have : s⁻¹ * (s⁻¹ * ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)))) * (s * s) ≤ 1 * (s * s) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      linarith
  · rintro hq _ ⟨x, hx, rfl⟩
    simp only [ellipse, Set.mem_ofPred_eq, one_mulVec] at hx ⊢
    linarith [hq x]

theorem part2 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    volume (ellipse H) = ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (ellipse 1) := by
  have ha : 0 < H 0 0 := hH.diag_pos
  have hd : 0 < H.det := hH.det_pos
  have hsym : H 1 0 = H 0 1 := by
    have := hH.1.apply 0 1
    simpa using this
  set a := H 0 0 with ha_def
  set b := H 0 1 with hb_def
  set c := H 1 1 with hc_def
  set d := H.det with hd_def
  have hdet : d = a * c - b * b := by
    rw [hd_def, det_fin_two, hsym]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsa2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hsd2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt a, b / Real.sqrt a; 0, Real.sqrt d / Real.sqrt a]
  have hB : H = Bᵀ * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, ← ha_def, ← hb_def, ← hc_def, hsym]
    · rw [hsa2]
    · field_simp
    · field_simp
    · field_simp
      rw [Real.sq_sqrt ha.le, Real.sq_sqrt hd.le, hdet]; ring
  have hdetB : B.det = Real.sqrt d := by
    simp [B, det_fin_two]; field_simp
  have hpre : ellipse H = (Matrix.toLin' B) ⁻¹' ellipse 1 := by
    ext x
    simp only [ellipse, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply, one_mulVec]
    rw [hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hdetL : LinearMap.det (Matrix.toLin' B) = Real.sqrt d := by
    rw [LinearMap.det_toLin', hdetB]
  rw [hpre, MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [hdetL]; exact hsd.ne'),
    hdetL, abs_inv, abs_of_pos hsd]

end OMA.X_mo_121477

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  exact ⟨fun A => OMA.X_mo_121477.part1 H hH A, OMA.X_mo_121477.part2 H hH⟩
