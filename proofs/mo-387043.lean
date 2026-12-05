import OMAStatements.S_mo_387043
import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA387043

lemma exp_smul_herm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) (s : ℝ) :
    NormedSpace.exp (s • B) =
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun j => Real.exp (s * hB.eigenvalues j)) *
        star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  have h1 : B = (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (hB.eigenvalues) *
        star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    have h := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hinv : (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)⁻¹ =
      star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self _)
  have h3 : (Matrix.diagonal (fun j => s * hB.eigenvalues j) : Matrix (Fin n) (Fin n) ℝ)
      = s • Matrix.diagonal hB.eigenvalues := by
    rw [← Matrix.diagonal_smul]; rfl
  have h2 : s • B =
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun j => s * hB.eigenvalues j) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
    rw [hinv, h3]
    conv_lhs => rw [h1]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h2, Matrix.exp_conj _ _ Unitary.isUnit_coe, Matrix.exp_diagonal, hinv, Pi.exp_def]
  simp only [Real.exp_eq_exp_ℝ]

lemma entry_le {n : ℕ} (j k : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : Matrix (Fin n) (Fin n) ℝ, |M j k| ≤ K * ‖M‖ := by
  let f : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ j k)
  refine ⟨‖f‖, ContinuousLinearMap.opNorm_nonneg f, fun M => ?_⟩
  have := f.le_opNorm M
  simpa [f] using this

lemma norm_le_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ ∑ j, ∑ k, |M j k| * ‖(Matrix.single j k (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ)‖ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have : (Matrix.single j k (M j k) : Matrix (Fin n) (Fin n) ℝ) = M j k • Matrix.single j k (1 : ℝ) := by
    rw [Matrix.smul_single]; simp
  rw [this, norm_smul, Real.norm_eq_abs]

/-- The conjugated symmetric product. -/
noncomputable def Mt {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j => Real.exp (t / 2 * β j)) * star W *
    Matrix.diagonal (fun i => Real.exp (t * α i)) * W *
    Matrix.diagonal (fun j => Real.exp (t / 2 * β j))

lemma Mt_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (t : ℝ) (j k : Fin n) :
    Mt W α β t j k = ∑ i, W i j * W i k * Real.exp (t * (α i + (β j + β k) / 2)) := by
  unfold Mt
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply, star_trivial]
  have : t * (α i + (β j + β k) / 2) = t / 2 * β j + t * α i + t / 2 * β k := by ring
  rw [this, Real.exp_add, Real.exp_add]
  ring

lemma core_forward {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (C : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ‖Mt W α β t‖ ≤ C) (i j : Fin n) (hW : W i j ≠ 0) :
    α i + β j ≤ 0 := by
  by_contra hc
  have hc' : 0 < α i + β j := not_le.mp hc
  obtain ⟨K, hK0, hK⟩ := entry_le (n := n) j j
  have hw : 0 < W i j * W i j := mul_self_pos.mpr hW
  have key : ∀ t : ℝ, 0 ≤ t → W i j * W i j * Real.exp (t * (α i + β j)) ≤ K * C := by
    intro t ht
    have h1 : |Mt W α β t j j| ≤ K * C :=
      (hK _).trans (mul_le_mul_of_nonneg_left (h t ht) hK0)
    have h2 : W i j * W i j * Real.exp (t * (α i + β j)) ≤ Mt W α β t j j := by
      rw [Mt_apply]
      have h3 := Finset.single_le_sum
        (f := fun i' => W i' j * W i' j * Real.exp (t * (α i' + (β j + β j) / 2)))
        (fun i' _ => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ i)
      have e : α i + (β j + β j) / 2 = α i + β j := by ring
      rw [← e]
      exact h3
    exact h2.trans ((le_abs_self _).trans h1)
  have ht0 : 0 ≤ (|K * C| + 1) / (W i j * W i j * (α i + β j)) := by positivity
  have h3 := key _ ht0
  have h5 : (|K * C| + 1) / (W i j * W i j * (α i + β j)) * (α i + β j)
      = (|K * C| + 1) / (W i j * W i j) := by
    field_simp
  rw [h5] at h3
  have h4 : (|K * C| + 1) / (W i j * W i j) + 1 ≤ Real.exp ((|K * C| + 1) / (W i j * W i j)) :=
    Real.add_one_le_exp _
  have h6 : W i j * W i j * ((|K * C| + 1) / (W i j * W i j) + 1) ≤ K * C :=
    (mul_le_mul_of_nonneg_left h4 hw.le).trans h3
  have h7 : W i j * W i j * ((|K * C| + 1) / (W i j * W i j) + 1)
      = |K * C| + 1 + W i j * W i j := by
    field_simp
  rw [h7] at h6
  have := le_abs_self (K * C)
  linarith

lemma core_backward {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (h : ∀ i j, W i j ≠ 0 → α i + β j ≤ 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖Mt W α β t‖ ≤ ∑ j, ∑ k, (∑ i, |W i j| * |W i k|) *
      ‖(Matrix.single j k (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ)‖ := by
  refine (norm_le_entries _).trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Mt_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, Real.abs_exp]
  by_cases hj : W i j = 0
  · simp [hj]
  by_cases hk : W i k = 0
  · simp [hk]
  have h1 := h i j hj
  have h2 := h i k hk
  have h3 : Real.exp (t * (α i + (β j + β k) / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : α i + (β j + β k) / 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos ht this
  calc |W i j| * |W i k| * Real.exp (t * (α i + (β j + β k) / 2))
      ≤ |W i j| * |W i k| * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = |W i j| * |W i k| := mul_one _

end OMA387043

open OMA387043

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := by
  intro n A B hA hB
  have hS : ∀ t : ℝ, NormedSpace.exp ((t / 2) • B) * NormedSpace.exp (t • A) *
        NormedSpace.exp ((t / 2) • B)
      = (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Mt (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) hA.eigenvalues hB.eigenvalues t *
        star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    intro t
    rw [exp_smul_herm B hB, exp_smul_herm A hA]
    unfold Mt
    rw [star_mul, star_star]
    simp only [Matrix.mul_assoc]
  have hM : ∀ t : ℝ, Mt (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) hA.eigenvalues hB.eigenvalues t
      = star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (NormedSpace.exp ((t / 2) • B) * NormedSpace.exp (t • A) *
          NormedSpace.exp ((t / 2) • B)) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    intro t
    rw [hS t]
    simp only [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  constructor
  · rintro ⟨C, hC⟩
    refine core_forward _ _ _
      (‖star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)‖ * C *
        ‖(hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)‖) (fun t ht => ?_)
    rw [hM t]
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
  · intro h
    refine ⟨‖(hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)‖ *
      (∑ j, ∑ k, (∑ i, |(star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j| *
          |(star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i k|) *
        ‖(Matrix.single j k (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ)‖) *
      ‖star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)‖, fun t ht => ?_⟩
    rw [hS t]
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (core_backward _ _ _ h t ht) (norm_nonneg _)
