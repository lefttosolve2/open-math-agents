import OMAStatements.S_mo_387043

open Filter Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace OMA.X_mo_387043

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma exp_spectral {n : ℕ} {A : Mat n} (hA : A.IsHermitian) (t : ℝ) :
    exp (t • A) =
      (hA.eigenvectorUnitary : Mat n) *
        diagonal (fun i => Real.exp (t * hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Mat n) := by
  let U := hA.eigenvectorUnitary
  let V : (Mat n)ˣ := Unitary.toUnits U
  have h : t • A = (V : Mat n) * diagonal (fun i => t * hA.eigenvalues i) * (↑V⁻¹ : Mat n) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    change t • ((U : Mat n) * diagonal hA.eigenvalues * star (U : Mat n)) =
      (U : Mat n) * diagonal (fun i => t * hA.eigenvalues i) * star (U : Mat n)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [h, Matrix.exp_units_conj, Matrix.exp_diagonal]
  rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  rfl

noncomputable def entry {n : ℕ} (i j : Fin n) : Mat n →L[ℝ] ℝ :=
  (LinearMap.proj j ∘ₗ LinearMap.proj i : Mat n →ₗ[ℝ] ℝ).toContinuousLinearMap

lemma norm_le_of_entries {n : ℕ} {M : Mat n} {c : Fin n → Fin n → ℝ}
    (h : ∀ i j, ‖M i j‖ ≤ c i j) :
    ‖M‖ ≤ ∑ i : Fin n, ∑ j : Fin n, c i j * ‖single i j (1 : ℝ)‖ := by
  conv_lhs => rw [matrix_eq_sum_single M]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← show M i j • single i j (1 : ℝ) = single i j (M i j) by simp [smul_single, smul_eq_mul],
    norm_smul]
  exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)

lemma no_growth {u α C : ℝ} (hu : u ≠ 0) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t → ‖u * Real.exp (t / 2 * α)‖ ≤ C) : α ≤ 0 := by
  by_contra! hα
  let q := ‖u‖
  have hq : 0 < q := norm_pos_iff.mpr hu
  let D := C / q + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [div_nonneg hC hq.le]
  let t := 2 * Real.log D / α
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hD)) hα.le
  have he : t / 2 * α = Real.log D := by dsimp [t]; field_simp
  have hle := h t ht
  rw [norm_mul, he, Real.exp_log (zero_lt_one.trans_le hD)] at hle
  have hnorm : ‖D‖ = D := Real.norm_of_nonneg (zero_le_one.trans hD)
  rw [hnorm] at hle
  have hmul : q * D = C + q := by
    dsimp [D]
    field_simp
  change q * D ≤ C at hle
  linarith

end OMA.X_mo_387043

open OMA.X_mo_387043

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := by
  intro n A B hA hB
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let P : Mat n := star (U : Mat n) * V
  let W (t : ℝ) := diagonal (fun i => Real.exp (t / 2 * hA.eigenvalues i)) *
    P * diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j))
  let X (t : ℝ) := exp ((t / 2) • A)
  let Y (t : ℝ) := exp ((t / 2) • B)
  have hXY (t : ℝ) : X t * Y t = (U : Mat n) * W t * star (V : Mat n) := by
    dsimp only [X, Y]
    rw [exp_spectral hA, exp_spectral hB]
    simp only [W, P, U, V, mul_assoc]
  have hW (t : ℝ) (i j : Fin n) : W t i j =
      P i j * Real.exp (t / 2 * (hA.eigenvalues i + hB.eigenvalues j)) := by
    dsimp only [W]
    rw [mul_diagonal, diagonal_mul, mul_add, Real.exp_add]
    ring
  have hnorm (t : ℝ) :
      ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ = ‖W t‖ ^ 2 := by
    have hX : (X t)ᴴ = X t := ((hA.smul (by simp [IsSelfAdjoint])).exp).eq
    have hY : (Y t)ᴴ = Y t := ((hB.smul (by simp [IsSelfAdjoint])).exp).eq
    have hXA : exp (t • A) = X t * X t := by
      conv_lhs => rw [show t • A = (t / 2) • A + (t / 2) • A by
        rw [← add_smul, add_halves]]
      exact Matrix.exp_add_of_commute _ _ (Commute.refl _)
    change ‖Y t * exp (t • A) * Y t‖ = _
    rw [hXA, show Y t * (X t * X t) * Y t = (X t * Y t)ᴴ * (X t * Y t) by
      rw [conjTranspose_mul, hX, hY]
      noncomm_ring, l2_opNorm_conjTranspose_mul_self, hXY]
    change ‖(U : Mat n) * W t * (star V : Matrix.unitaryGroup (Fin n) ℝ)‖ *
        ‖(U : Mat n) * W t * (star V : Matrix.unitaryGroup (Fin n) ℝ)‖ = ‖W t‖ ^ 2
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, pow_two]
  change (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ ≤ C) ↔
    ∀ i j, P i j ≠ 0 → hA.eigenvalues i + hB.eigenvalues j ≤ 0
  constructor
  · rintro ⟨C, hC⟩ i j hij
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
    apply no_growth hij (mul_nonneg (norm_nonneg (entry i j)) (Real.sqrt_nonneg C))
    intro t ht
    have hWt : ‖W t‖ ≤ Real.sqrt C := (Real.le_sqrt (norm_nonneg _) hC₀).mpr
      (hnorm t ▸ hC t ht)
    rw [← hW]
    exact ((entry i j).le_opNorm (W t)).trans
      (mul_le_mul_of_nonneg_left hWt (norm_nonneg _))
  · intro h
    let C := ∑ i : Fin n, ∑ j : Fin n, ‖P i j‖ * ‖single i j (1 : ℝ)‖
    have hC₀ : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C ^ 2, fun t ht => ?_⟩
    rw [hnorm]
    apply pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_entries fun i j => ?_) 2
    rw [hW, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases h0 : P i j = 0
    · simp [h0]
    · exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (h i j h0)))
