import OMAReductions.R_wp_sphere_packing_R1_H3_R1_H1_R1

open scoped BigOperators
open OMA.S_wp_sphere_packing

namespace E6Grid

theorem round_packing (M K : ℕ) (hM : 0 < M)
    (F : Finset (EuclideanSpace ℝ (Fin 6)))
    (hP : IsSpherePacking 6 (↑F : Set _))
    (hF : ∀ x ∈ F, ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) ((K : ℝ) / (M + 3))) :
    ∃ C : Finset (Fin 6 → Fin (K + 1)), C.card = F.card ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
        4 * (M : ℤ) ^ 2 ≤ ∑ i, (((u i).val : ℤ) - (v i).val) ^ 2 := by
  classical
  let s : ℝ := (M : ℝ) + 3
  have hs : 0 < s := by dsimp [s]; positivity
  have scaledBounds (x : ↥F) (i : Fin 6) : 0 ≤ s * x.val i ∧ s * x.val i ≤ K := by
    have h := hF x.val x.property i
    exact ⟨mul_nonneg hs.le h.1, by
      have hi : x.val i ≤ (K : ℝ) / s := h.2
      exact mul_comm (x.val i) s ▸ (le_div_iff₀ hs).mp hi⟩
  let rounded (x : ↥F) (i : Fin 6) : Fin (K + 1) :=
    ⟨⌊s * x.val i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (scaledBounds x i).2)⟩
  let grid (u : Fin 6 → Fin (K + 1)) : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2 (fun i => ((u i).val : ℝ))
  have roundingError (x : ↥F) : dist (s • x.val) (grid (rounded x)) < 3 := by
    have hsq : dist (s • x.val) (grid (rounded x)) ^ 2 ≤ 6 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      calc
        (∑ i : Fin 6, (((s • x.val) - grid (rounded x)) i) ^ 2) ≤ ∑ _ : Fin 6, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          change (s * x.val i - (⌊s * x.val i⌋₊ : ℝ)) ^ 2 ≤ 1
          have hlo := Nat.floor_le (scaledBounds x i).1
          have hhi := Nat.lt_floor_add_one (s * x.val i)
          have herr : s * x.val i - (⌊s * x.val i⌋₊ : ℝ) ≤ 1 := by linarith
          simpa only [one_pow] using
            (sq_le_sq₀ (sub_nonneg.mpr hlo) (by norm_num : (0 : ℝ) ≤ 1)).2 herr
        _ = 6 := by simp
    by_contra! h
    have hge := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3) dist_nonneg).2 h
    linarith
  have roundedDist (x y : ↥F) (hxy : x ≠ y) :
      2 * (M : ℝ) ≤ dist (grid (rounded x)) (grid (rounded y)) := by
    have hcenter := hP x.val x.property y.val y.property (fun h => hxy (Subtype.ext h))
    have hscaled : 2 * s ≤ dist (s • x.val) (s • y.val) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hs, mul_comm 2 s]
      exact mul_le_mul_of_nonneg_left hcenter hs.le
    have hleft := dist_triangle (s • x.val) (grid (rounded x)) (s • y.val)
    have hright := dist_triangle (grid (rounded x)) (grid (rounded y)) (s • y.val)
    rw [dist_comm (grid (rounded y)) (s • y.val)] at hright
    have hx := roundingError x
    have hy := roundingError y
    dsimp [s] at hscaled
    linarith
  refine ⟨F.attach.image rounded, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro x _ y _ hxy
    by_contra hne
    have hdist := roundedDist x y hne
    rw [hxy, dist_self] at hdist
    have hpos : (0 : ℝ) < M := by exact_mod_cast hM
    linarith
  · intro u hu v hv huv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
    have hdist := roundedDist x y (fun h => huv (congrArg rounded h))
    have hsq := (sq_le_sq₀ (by positivity) dist_nonneg).2 hdist
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq] at hsq
    have hreal : 4 * (M : ℝ) ^ 2 ≤ ∑ i, (((rounded x i).val : ℝ) - (rounded y i).val) ^ 2 := by
      calc
        4 * (M : ℝ) ^ 2 = (2 * (M : ℝ)) ^ 2 := by ring
        _ ≤ _ := hsq
    exact_mod_cast hreal

end E6Grid
theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H3_R1_H1_R1.H1 := E6Grid.round_packing
