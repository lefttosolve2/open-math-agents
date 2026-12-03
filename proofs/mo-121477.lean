import OMAStatements.S_mo_121477
import Mathlib

namespace Mo121477

open Matrix MeasureTheory OMA.S_mo_121477

theorem quad (A H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * H * A) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
    Matrix.vecMul_transpose]

theorem mem1 (x : Fin 2 → ℝ) : x ∈ ellipse 1 ↔ x ⬝ᵥ x ≤ 1 := by
  show x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ≤ 1 ↔ _
  rw [Matrix.one_mulVec]

theorem part1 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.mulVec '' ellipse 1 ⊆ ellipse H) ↔ (1 - Aᵀ * H * A).PosSemidef := by
  have hq : ∀ x : Fin 2 → ℝ, x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x)
      = x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
    intro x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, quad]
  constructor
  · intro hsub
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · have h1 : (Aᵀ * H * A).IsHermitian := by
        have h := Matrix.isHermitian_conjTranspose_mul_mul A hH.1
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
        exact h
      exact Matrix.isHermitian_one.sub h1
    · intro x
      rw [star_trivial, hq]
      by_cases hx0 : x ⬝ᵥ x = 0
      · have hx : x = 0 := dotProduct_self_eq_zero.mp hx0
        rw [hx]
        simp
      · have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
        have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hnn (Ne.symm hx0)
        obtain ⟨t, ht⟩ : ∃ t, t = x ⬝ᵥ x := ⟨_, rfl⟩
        rw [← ht] at hpos ⊢
        have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt hpos.le
        have hc2 : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by rw [← mul_inv, hs]
        have e : ((Real.sqrt t)⁻¹ • x) ⬝ᵥ ((Real.sqrt t)⁻¹ • x) = 1 := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← ht, ← mul_assoc, hc2,
            inv_mul_cancel₀ hpos.ne']
        have hy : ((Real.sqrt t)⁻¹ • x) ∈ ellipse 1 := (mem1 _).mpr (le_of_eq e)
        have h3 : (A *ᵥ ((Real.sqrt t)⁻¹ • x)) ⬝ᵥ (H *ᵥ (A *ᵥ ((Real.sqrt t)⁻¹ • x))) ≤ 1 :=
          hsub ⟨_, hy, rfl⟩
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, hc2, inv_mul_le_iff₀ hpos, mul_one] at h3
        linarith
  · intro hpsd
    rintro _ ⟨x, hx, rfl⟩
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    rw [star_trivial, hq] at h1
    rw [mem1] at hx
    show (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ 1
    linarith

theorem part2 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    volume (ellipse H) = ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (ellipse 1) := by
  have ha : 0 < H 0 0 := hH.diag_pos
  have hsym : H 1 0 = H 0 1 := by
    have h := congrFun (congrFun hH.1 0) 1
    rw [Matrix.conjTranspose_apply, star_trivial] at h
    exact h
  have hdet : 0 < H.det := hH.det_pos
  rw [Matrix.det_fin_two, hsym] at hdet ⊢
  obtain ⟨a, haa⟩ : ∃ a, a = H 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b, b = H 0 1 := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = H 1 1 := ⟨_, rfl⟩
  rw [← haa] at ha
  rw [← haa, ← hbb, ← hdd] at hdet ⊢
  have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  obtain ⟨q, hqdef⟩ : ∃ q, q = Real.sqrt ((a * d - b * b) / a) := ⟨_, rfl⟩
  have hq : q * q = (a * d - b * b) / a := by
    rw [hqdef]
    exact Real.mul_self_sqrt (div_pos hdet ha).le
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      L = !![Real.sqrt a, b / Real.sqrt a; 0, q] := ⟨_, rfl⟩
  have hLdet : L.det = Real.sqrt (a * d - b * b) := by
    rw [hL, Matrix.det_fin_two_of, mul_zero, sub_zero, hqdef, ← Real.sqrt_mul ha.le]
    congr 1
    field_simp
  have hpre : ellipse H = (Matrix.toLin' L) ⁻¹' (ellipse 1) := by
    ext x
    rw [Set.mem_preimage, mem1, Matrix.toLin'_apply]
    show x ⬝ᵥ (H *ᵥ x) ≤ 1 ↔ _
    have l0 : (L *ᵥ x) 0 = Real.sqrt a * x 0 + b / Real.sqrt a * x 1 := by
      rw [hL]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have l1 : (L *ᵥ x) 1 = q * x 1 := by
      rw [hL]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have r0 : (H *ᵥ x) 0 = a * x 0 + b * x 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [← haa, ← hbb]
    have r1 : (H *ᵥ x) 1 = b * x 0 + d * x 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hsym, ← hbb, ← hdd]
    have eL : (L *ᵥ x) ⬝ᵥ (L *ᵥ x)
        = (L *ᵥ x) 0 * (L *ᵥ x) 0 + (L *ᵥ x) 1 * (L *ᵥ x) 1 := by
      simp only [dotProduct, Fin.sum_univ_two]
    have eH : x ⬝ᵥ (H *ᵥ x) = x 0 * (H *ᵥ x) 0 + x 1 * (H *ᵥ x) 1 := by
      simp only [dotProduct, Fin.sum_univ_two]
    have h2 : Real.sqrt a * (b / Real.sqrt a) = b := by
      field_simp
    have h1 : b / Real.sqrt a * (b / Real.sqrt a) = b ^ 2 / a := by
      rw [div_mul_div_comm, hs]
      ring
    have e1 : (Real.sqrt a * x 0 + b / Real.sqrt a * x 1)
        * (Real.sqrt a * x 0 + b / Real.sqrt a * x 1)
        = a * x 0 ^ 2 + 2 * b * x 0 * x 1 + b ^ 2 / a * x 1 ^ 2 := by
      calc _ = (Real.sqrt a * Real.sqrt a) * x 0 ^ 2
            + 2 * (Real.sqrt a * (b / Real.sqrt a)) * x 0 * x 1
            + (b / Real.sqrt a * (b / Real.sqrt a)) * x 1 ^ 2 := by ring
        _ = _ := by rw [hs, h2, h1]
    have e2 : q * x 1 * (q * x 1) = (a * d - b * b) / a * x 1 ^ 2 := by
      calc _ = (q * q) * x 1 ^ 2 := by ring
        _ = _ := by rw [hq]
    have e : (L *ᵥ x) ⬝ᵥ (L *ᵥ x) = x ⬝ᵥ (H *ᵥ x) := by
      rw [eL, eH, l0, l1, r0, r1, e1, e2]
      field_simp
      ring
    rw [e]
  have hdetpos : 0 < Real.sqrt (a * d - b * b) := Real.sqrt_pos.mpr hdet
  have hdetne : LinearMap.det (Matrix.toLin' L) ≠ 0 := by
    rw [LinearMap.det_toLin', hLdet]
    exact hdetpos.ne'
  rw [hpre, Measure.addHaar_preimage_linearMap volume hdetne, LinearMap.det_toLin', hLdet,
    abs_of_pos (inv_pos.mpr hdetpos)]

theorem main' (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    (∀ (A : Matrix (Fin 2) (Fin 2) ℝ),
      (A.mulVec '' ellipse 1 ⊆ ellipse H) ↔ (1 - Aᵀ * H * A).PosSemidef) ∧
    volume (ellipse H) = ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (ellipse 1) :=
  ⟨part1 H hH, part2 H hH⟩

end Mo121477

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := fun H hH => Mo121477.main' H hH
