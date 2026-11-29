import OMAStatements.S_mo_302024
import Mathlib

namespace OMA.P_mo_302024

open OMA.S_mo_302024 Matrix

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i, j} A_{ij} B_{ij}`. -/
private def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

private lemma frobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobInner_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A A = frobSq A := by
  simp only [frobInner, frobSq, sq]

private lemma frobSq_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A - B) = frobSq A - 2 * frobInner A B + frobSq B := by
  simp only [frobSq, frobInner, Matrix.sub_apply, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have hmid : (∑ i : Fin m, ∑ j : Fin n, 2 * A i j * B i j) =
      ∑ i : Fin m, ∑ j : Fin n, 2 * (A i j * B i j) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hmid]

private lemma frobInner_smul_right {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    frobInner A (t • B) = t * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private lemma frobSq_smul {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    frobSq (t • B) = t ^ 2 * frobSq B := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma frobInner_mul_left {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin n) ℝ) :
    frobInner A (W * H) = frobInner (Wᵀ * A) H := by
  simp only [frobInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

private lemma frobSq_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _)).mp h i
        (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frobSq]

theorem main_proof {m n k : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℝ)
    (Vbar : Matrix (Fin k) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin k) ℝ)
    (hW : IsUnit (W.transpose * W)) :
    ((∀ V : Matrix (Fin k) (Fin n) ℝ, frobSq (Z - W * Vbar) ≤ frobSq (Z - W * V)) ↔
     ∃ U : Matrix (Fin m) (Fin k) ℝ,
       IsUnit (U.transpose * U) ∧ U.transpose * Z = Vbar ∧ W = U * (U.transpose * U)⁻¹) := by
  constructor
  · -- (→) First-order optimality gives Wᵀ (Z - W Vbar) = 0, then set U = W (Wᵀ W)⁻¹
    intro hmin
    let R : Matrix (Fin m) (Fin n) ℝ := Z - W * Vbar
    let H : Matrix (Fin k) (Fin n) ℝ := Wᵀ * R
    have hH0 : H = 0 := by
      rw [← frobSq_eq_zero_iff]
      by_contra hne
      have hHpos : 0 < frobSq H := lt_of_le_of_ne (frobSq_nonneg H) (Ne.symm hne)
      have hWHnn : 0 ≤ frobSq (W * H) := frobSq_nonneg (W * H)
      let t : ℝ := frobSq H / (frobSq (W * H) + 1)
      have ht_pos : 0 < t := div_pos hHpos (by linarith)
      have hle := hmin (Vbar + t • H)
      have hdiff : Z - W * (Vbar + t • H) = R - t • (W * H) := by
        simp only [R, Matrix.mul_add, Matrix.mul_smul, sub_add_eq_sub_sub]
      rw [hdiff, frobSq_sub R (t • (W * H)), frobInner_smul_right, frobSq_smul, frobInner_mul_left] at hle
      change frobSq R ≤ frobSq R - 2 * (t * frobInner H H) + t ^ 2 * frobSq (W * H) at hle
      rw [frobInner_self] at hle
      have hquad : 2 * frobSq H ≤ t * frobSq (W * H) := by nlinarith
      have ht_bound : t * frobSq (W * H) < frobSq H := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < frobSq (W * H) + 1)]
        nlinarith
      linarith
    -- From Wᵀ * (Z - W * Vbar) = 0, we have (Wᵀ * W) * Vbar = Wᵀ * Z
    have hnorm : (Wᵀ * W) * Vbar = Wᵀ * Z := by
      have h1 : Wᵀ * Z - (Wᵀ * W) * Vbar = 0 := by
        simpa [H, R, Matrix.mul_sub, Matrix.mul_assoc] using hH0
      exact (sub_eq_zero.mp h1).symm
    have hdetW : IsUnit (Wᵀ * W).det := hW.map Matrix.detMonoidHom
    have hWTW_symm : (Wᵀ * W)ᵀ = Wᵀ * W := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hWTW_inv_symm : ((Wᵀ * W)⁻¹)ᵀ = (Wᵀ * W)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hWTW_symm]
    let U : Matrix (Fin m) (Fin k) ℝ := W * (Wᵀ * W)⁻¹
    have hUT : Uᵀ = (Wᵀ * W)⁻¹ * Wᵀ := by
      simp only [U, Matrix.transpose_mul, hWTW_inv_symm]
    have hUTU : Uᵀ * U = (Wᵀ * W)⁻¹ := by
      rw [hUT]
      calc ((Wᵀ * W)⁻¹ * Wᵀ) * (W * (Wᵀ * W)⁻¹)
          = (Wᵀ * W)⁻¹ * ((Wᵀ * W) * (Wᵀ * W)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (Wᵀ * W)⁻¹ * 1 := by rw [Matrix.mul_nonsing_inv _ hdetW]
        _ = (Wᵀ * W)⁻¹ := Matrix.mul_one _
    have hUTU_unit : IsUnit (Uᵀ * U) :=
      isUnit_iff_exists_inv.mpr ⟨Wᵀ * W, by rw [hUTU, Matrix.nonsing_inv_mul _ hdetW]⟩
    have hUTU_inv : (Uᵀ * U)⁻¹ = Wᵀ * W := by
      rw [hUTU]
      exact Matrix.nonsing_inv_nonsing_inv _ hdetW
    refine ⟨U, hUTU_unit, ?_, ?_⟩
    · rw [hUT, Matrix.mul_assoc, ← hnorm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetW,
        Matrix.one_mul]
    · rw [hUTU_inv]
      simp only [U, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetW, Matrix.mul_one]
  · -- (←) Given U with Uᵀ U invertible, Uᵀ Z = Vbar, and W = U (Uᵀ U)⁻¹, show Vbar minimizes frobSq
    rintro ⟨U, hU, hUZ, rfl⟩ V
    have hdetU : IsUnit (Uᵀ * U).det := hU.map Matrix.detMonoidHom
    have hUTU_symm : (Uᵀ * U)ᵀ = Uᵀ * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hUTU_inv_symm : ((Uᵀ * U)⁻¹)ᵀ = (Uᵀ * U)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hUTU_symm]
    let W := U * (Uᵀ * U)⁻¹
    have hWT : Wᵀ = (Uᵀ * U)⁻¹ * Uᵀ := by
      simp only [W, Matrix.transpose_mul, hUTU_inv_symm]
    have hWTW : Wᵀ * W = (Uᵀ * U)⁻¹ := by
      rw [hWT]
      calc ((Uᵀ * U)⁻¹ * Uᵀ) * (U * (Uᵀ * U)⁻¹)
          = (Uᵀ * U)⁻¹ * ((Uᵀ * U) * (Uᵀ * U)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (Uᵀ * U)⁻¹ * 1 := by rw [Matrix.mul_nonsing_inv _ hdetU]
        _ = (Uᵀ * U)⁻¹ := Matrix.mul_one _
    have horth : Wᵀ * (Z - W * Vbar) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hWTW, hWT, Matrix.mul_assoc, hUZ, sub_self]
    let H : Matrix (Fin k) (Fin n) ℝ := V - Vbar
    have hdiff : Z - W * V = (Z - W * Vbar) - W * H := by
      simp only [H, Matrix.mul_sub]
      abel
    change frobSq (Z - W * Vbar) ≤ frobSq (Z - W * V)
    rw [hdiff, frobSq_sub (Z - W * Vbar) (W * H), frobInner_mul_left, horth]
    have hzero : frobInner (0 : Matrix (Fin k) (Fin n) ℝ) H = 0 := by simp [frobInner]
    rw [hzero, mul_zero, sub_zero]
    linarith [frobSq_nonneg (W * H)]

end OMA.P_mo_302024

theorem OMA.solution : type_of% @OMA.S_mo_302024.main :=
  @OMA.P_mo_302024.main_proof
