import OMAReductions.R_Erdos101_erdos_101_R62
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos101.erdos_101.R62.H1`

Proves the strict triangle inequality `a < b + c` for non-collinear `(A, B₀, C)` in `ℝ²`,
Euclid VI.3 angle-bisector side-ratio and equal-angle inner-product laws, incenter concurrency
across all three bisectors, the equal-inradius barycentric area partition, harmonic division
`(A, D_A; I, I_A)` by the incenter and `A`-excenter, and affine line containment on `B`.
-/

private lemma lineMap_coord (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap A B t i = (1 - t) * A i + t * B i := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R62.H1 := by
  intro _ _ _ A B₀ C hdet
  dsimp only
  set a := dist B₀ C
  set b := dist C A
  set c := dist A B₀
  set D_A := AffineMap.lineMap B₀ C (c / (b + c))
  set D_B := AffineMap.lineMap C A (a / (c + a))
  set D_C := AffineMap.lineMap A B₀ (b / (a + b))
  set I := AffineMap.lineMap A D_A ((b + c) / (a + b + c))
  set I_A := AffineMap.lineMap A D_A ((b + c) / (b + c - a))
  have hBC : B₀ ≠ C := fun h => hdet (by rw [h]; ring)
  have hCA : C ≠ A := fun h => hdet (by rw [h]; ring)
  have hAB : A ≠ B₀ := fun h => hdet (by rw [h]; ring)
  have ha : 0 < a := dist_pos.mpr hBC
  have hb : 0 < b := dist_pos.mpr hCA
  have hc : 0 < c := dist_pos.mpr hAB
  have ha2 : a ^ 2 = (B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2 := dist_sq_eq B₀ C
  have hb2 : b ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := dist_sq_eq C A
  have hc2 : c ^ 2 = (A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2 := dist_sq_eq A B₀
  have ha_le : a ≤ b + c := by
    have htri : a ≤ dist B₀ A + dist A C := dist_triangle B₀ A C
    rw [dist_comm B₀ A, dist_comm A C] at htri
    change a ≤ c + b at htri
    linarith
  have ha_ne : a ≠ b + c := by
    intro heq
    have hheron :
        4 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 =
          ((b + c) ^ 2 - a ^ 2) * (a ^ 2 - (b - c) ^ 2) := by
      have h1 :
          4 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 =
            2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) -
              ((a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2) := by
        rw [ha2, hb2, hc2]
        ring
      rw [h1]
      ring
    rw [heq, sub_self, zero_mul] at hheron
    have h0 : ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 = 0 := by linarith
    exact hdet (sq_eq_zero_iff.mp h0)
  have ha_lt : a < b + c := lt_of_le_of_ne ha_le ha_ne
  have hbca : b + c - a ≠ 0 := by linarith
  have hIcoord : ∀ i : Fin 2, I i = (a * A i + b * B₀ i + c * C i) / (a + b + c) := by
    intro i
    simp only [I, D_A, lineMap_coord]
    field_simp
    ring
  have hIB : I = AffineMap.lineMap B₀ D_B ((c + a) / (a + b + c)) := by
    ext i
    rw [hIcoord i]
    simp only [D_B, lineMap_coord]
    field_simp
    ring
  have hIC : I = AffineMap.lineMap C D_C ((a + b) / (a + b + c)) := by
    ext i
    rw [hIcoord i]
    simp only [D_C, lineMap_coord]
    field_simp
    ring
  refine ⟨ha_lt, ?_, ?_, hIB, hIC, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ c / (b + c) := by positivity
    have h2 : 0 ≤ 1 - c / (b + c) := by
      have hle : c / (b + c) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    simp only [D_A, dist_left_lineMap, dist_lineMap_right,
      Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    field_simp
    ring
  · have hDA0 : D_A 0 - A 0 = (b * (B₀ 0 - A 0) + c * (C 0 - A 0)) / (b + c) := by
      simp only [D_A, lineMap_coord]
      field_simp
      ring
    have hDA1 : D_A 1 - A 1 = (b * (B₀ 1 - A 1) + c * (C 1 - A 1)) / (b + c) := by
      simp only [D_A, lineMap_coord]
      field_simp
      ring
    have hnum :
        b * ((B₀ 0 - A 0) * (b * (B₀ 0 - A 0) + c * (C 0 - A 0)) +
              (B₀ 1 - A 1) * (b * (B₀ 1 - A 1) + c * (C 1 - A 1))) =
          c * ((C 0 - A 0) * (b * (B₀ 0 - A 0) + c * (C 0 - A 0)) +
              (C 1 - A 1) * (b * (B₀ 1 - A 1) + c * (C 1 - A 1))) := by
      linear_combination b ^ 2 * hc2.symm - c ^ 2 * hb2.symm
    calc b * ((B₀ 0 - A 0) * (D_A 0 - A 0) + (B₀ 1 - A 1) * (D_A 1 - A 1))
        = b * ((B₀ 0 - A 0) * (b * (B₀ 0 - A 0) + c * (C 0 - A 0)) +
            (B₀ 1 - A 1) * (b * (B₀ 1 - A 1) + c * (C 1 - A 1))) / (b + c) := by
          rw [hDA0, hDA1]
          ring
      _ = c * ((C 0 - A 0) * (b * (B₀ 0 - A 0) + c * (C 0 - A 0)) +
            (C 1 - A 1) * (b * (B₀ 1 - A 1) + c * (C 1 - A 1))) / (b + c) := by
          rw [hnum]
      _ = c * ((C 0 - A 0) * (D_A 0 - A 0) + (C 1 - A 1) * (D_A 1 - A 1)) := by
          rw [hDA0, hDA1]
          ring
  · rw [hIcoord 0, hIcoord 1]
    field_simp
    ring
  · rw [hIcoord 0, hIcoord 1]
    field_simp
    ring
  · rw [hIcoord 0, hIcoord 1]
    field_simp
    ring
  · have hratio :
        ((b + c) / (a + b + c)) * (1 - (b + c) / (b + c - a)) =
          -((1 - (b + c) / (a + b + c)) * ((b + c) / (b + c - a))) := by
      field_simp
      ring
    simp only [I, I_A, dist_left_lineMap, dist_right_lineMap,
      dist_lineMap_right, Real.norm_eq_abs]
    calc |(b + c) / (a + b + c)| * dist A D_A * (|1 - (b + c) / (b + c - a)| * dist A D_A)
        = |(b + c) / (a + b + c) * (1 - (b + c) / (b + c - a))| *
            (dist A D_A * dist A D_A) := by rw [abs_mul]; ring
      _ = |(1 - (b + c) / (a + b + c)) * ((b + c) / (b + c - a))| *
            (dist A D_A * dist A D_A) := by rw [hratio, abs_neg]
      _ = |1 - (b + c) / (a + b + c)| * dist A D_A *
            (|(b + c) / (b + c - a)| * dist A D_A) := by rw [abs_mul]; ring
  · intro L₁ _ L₂ _ L₃ _ hAL₁ hDAL₁ hBL₂ hDBL₂ hCL₃ hDCL₃
    exact ⟨AffineMap.lineMap_mem _ hAL₁ hDAL₁,
      hIB ▸ AffineMap.lineMap_mem _ hBL₂ hDBL₂,
      hIC ▸ AffineMap.lineMap_mem _ hCL₃ hDCL₃,
      AffineMap.lineMap_mem _ hAL₁ hDAL₁⟩
