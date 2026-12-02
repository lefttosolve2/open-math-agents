import OMAReductions.R_Erdos101_erdos_101_R63
import Mathlib

-- Step Erdos101.erdos_101.R63.H1: hypothesis H1 of reduction Erdos101.erdos_101.R63
-- Credit: @ryanchard

open EuclideanGeometry

lemma r63_coord (X Y : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap X Y t) i = X i + t * (Y i - X i) := by
  simp [AffineMap.lineMap_apply_module']
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R63.H1 := by
  intro S B _ A B₀ C hdet a b c M₁ M₂ M₃ T_A T_B T_C Na I G Sp
  have hBC : B₀ ≠ C := by
    intro h
    apply hdet
    rw [h]
    ring
  have hCA : C ≠ A := by
    intro h
    apply hdet
    rw [h]
    ring
  have hAB : A ≠ B₀ := by
    intro h
    apply hdet
    rw [h]
    ring
  have ha : 0 < a := dist_pos.mpr hBC
  have hb : 0 < b := dist_pos.mpr hCA
  have hc : 0 < c := dist_pos.mpr hAB
  have t1 : a ≤ b + c := by
    have := dist_triangle B₀ A C
    have e1 : dist B₀ A = c := dist_comm B₀ A
    have e2 : dist A C = b := dist_comm A C
    linarith
  have t2 : b ≤ c + a := by
    have := dist_triangle C B₀ A
    have e1 : dist C B₀ = a := dist_comm C B₀
    have e2 : dist B₀ A = c := dist_comm B₀ A
    linarith
  have t3 : c ≤ a + b := by
    have := dist_triangle A C B₀
    have e1 : dist A C = b := dist_comm A C
    have e2 : dist C B₀ = a := dist_comm C B₀
    linarith
  have hp : 0 < a + b + c := by linarith
  have dB : dist B₀ T_A = (a + b - c) / 2 := by
    have h0 : 0 ≤ (a + b - c) / (2 * a) := div_nonneg (by linarith) (by linarith)
    simp only [T_A]
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg h0]
    change (a + b - c) / (2 * a) * a = (a + b - c) / 2
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have dC : dist T_A C = (a - b + c) / 2 := by
    have h0 : 0 ≤ 1 - (a + b - c) / (2 * a) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    simp only [T_A]
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg h0]
    field_simp
    ring
  have hN2 : Na = AffineMap.lineMap B₀ T_B ((2 * b) / (a + b + c)) := by
    ext i
    simp only [Na, T_A, T_B, r63_coord]
    field_simp
    ring
  have hN3 : Na = AffineMap.lineMap C T_C ((2 * c) / (a + b + c)) := by
    ext i
    simp only [Na, T_A, T_C, r63_coord]
    field_simp
    ring
  have hG : AffineMap.lineMap I Na (1 / 3 : ℝ) = G := by
    ext i
    simp only [Na, T_A, I, G, M₁, r63_coord]
    field_simp
    ring
  refine ⟨?_, ?_, hN2, hN3, hG, ?_, ?_, ?_⟩
  · rw [dB, dC]
    ring
  · rw [dB]
    ring
  · rw [← hG, dist_left_lineMap, dist_lineMap_right]
    norm_num
    ring
  · ext i
    simp only [Sp, Na, T_A, I, M₁, M₂, M₃, r63_coord]
    field_simp
    ring
  · intro L₁ _ L₂ _ L₃ _ hA hTA hB hTB hC hTC
    refine ⟨AffineMap.lineMap_mem _ hA hTA, ?_, ?_⟩
    · rw [hN2]
      exact AffineMap.lineMap_mem _ hB hTB
    · rw [hN3]
      exact AffineMap.lineMap_mem _ hC hTC
