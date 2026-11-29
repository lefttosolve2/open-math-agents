import OMAStatements.S_mo_180406
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Frobenius norm bounds for a rectangular matrix product (`mo-180406`)

We prove that for any full-row-rank `n × k` real matrix `S` with `0 < n < k`,
its canonical right inverse `R = Sᵀ (S Sᵀ)⁻¹` satisfies `0 < ‖R‖⁻¹` and
`‖R‖⁻¹ * ‖A‖ ≤ ‖A * S‖ ≤ ‖S‖ * ‖A‖` for every `m × n` real matrix `A`
(under the Frobenius norm).

Proof outline:
1. Establish submultiplicativity `‖X * Y‖ ≤ ‖X‖ * ‖Y‖` of the Frobenius norm
   via Cauchy-Schwarz on each entry of `X * Y`.
2. Show that `S * Sᵀ` has trivial kernel (hence is invertible) using surjectivity
   of `S.mulVecLin` from `S.rank = n`.
3. Deduce `S * R = 1`, hence `R ≠ 0` (since `0 < n`) and `0 < ‖R‖⁻¹`.
4. Conclude `‖A * S‖ ≤ ‖S‖ * ‖A‖` directly and `‖R‖⁻¹ * ‖A‖ ≤ ‖A * S‖` from
   `A = (A * S) * R`.
-/

namespace OMA.P_mo_180406

open Matrix
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin a, ∑ j : Fin b, ‖X i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private lemma frobenius_norm_mul_le {a b c : ℕ}
    (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ) :
    ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have hsq : ‖X * Y‖ ^ 2 ≤ (‖X‖ * ‖Y‖) ^ 2 := by
    rw [mul_pow, frobenius_norm_sq, frobenius_norm_sq, frobenius_norm_sq]
    have hcs : ∀ (i : Fin a) (j : Fin c),
        ((X * Y) i j) ^ 2 ≤
          (∑ l : Fin b, (X i l) ^ 2) * (∑ l : Fin b, (Y l j) ^ 2) := fun i j => by
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => X i l) (fun l => Y l j)
    calc
      ∑ i : Fin a, ∑ j : Fin c, ((X * Y) i j) ^ 2
        ≤ ∑ i : Fin a, ∑ j : Fin c,
            (∑ l : Fin b, (X i l) ^ 2) * (∑ l : Fin b, (Y l j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j
      _ = ∑ i : Fin a,
            (∑ l : Fin b, (X i l) ^ 2) * (∑ j : Fin c, ∑ l : Fin b, (Y l j) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
      _ = (∑ i : Fin a, ∑ l : Fin b, (X i l) ^ 2) *
            (∑ j : Fin c, ∑ l : Fin b, (Y l j) ^ 2) := by
          rw [← Finset.sum_mul]
      _ = (∑ i : Fin a, ∑ l : Fin b, (X i l) ^ 2) *
            (∑ l : Fin b, ∑ j : Fin c, (Y l j) ^ 2) := by
          congr 1
          exact Finset.sum_comm
  nlinarith [norm_nonneg (X * Y), mul_nonneg (norm_nonneg X) (norm_nonneg Y)]

private lemma dotProduct_mulVec_eq {a b : ℕ}
    (S : Matrix (Fin a) (Fin b) ℝ) (v : Fin a → ℝ) (u : Fin b → ℝ) :
    v ⬝ᵥ (S *ᵥ u) = (S.transpose *ᵥ v) ⬝ᵥ u := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma eq_zero_of_dotProduct_self_eq_zero {a : ℕ} {v : Fin a → ℝ}
    (hv : v ⬝ᵥ v = 0) : v = 0 := by
  have hsum : ∑ i : Fin a, (v i) ^ 2 = 0 := by
    simpa [dotProduct, sq] using hv
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hsum
  ext i
  exact sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))

private lemma mul_transpose_mul_inv {n k : ℕ}
    (S : Matrix (Fin n) (Fin k) ℝ) (hrank : S.rank = n) :
    (S * S.transpose) * (S * S.transpose)⁻¹ = 1 := by
  have hrange : LinearMap.range S.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank, Module.finrank_pi] using hrank
  have hsurjS : Function.Surjective S.mulVecLin :=
    LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective (S * S.transpose).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : (S * S.transpose) *ᵥ v = 0 := hv
    have hdot1 : (S.transpose *ᵥ v) ⬝ᵥ (S.transpose *ᵥ v) = 0 := by
      calc
        (S.transpose *ᵥ v) ⬝ᵥ (S.transpose *ᵥ v)
          = v ⬝ᵥ (S *ᵥ (S.transpose *ᵥ v)) := (dotProduct_mulVec_eq S v (S.transpose *ᵥ v)).symm
        _ = v ⬝ᵥ ((S * S.transpose) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv', dotProduct_zero]
    have hStv : S.transpose *ᵥ v = 0 := eq_zero_of_dotProduct_self_eq_zero hdot1
    obtain ⟨u, hu⟩ := hsurjS v
    have hdot2 : v ⬝ᵥ v = 0 := by
      calc
        v ⬝ᵥ v = v ⬝ᵥ (S *ᵥ u) := by rw [← hu]; rfl
        _ = (S.transpose *ᵥ v) ⬝ᵥ u := dotProduct_mulVec_eq S v u
        _ = 0 := by rw [hStv, zero_dotProduct]
    exact eq_zero_of_dotProduct_self_eq_zero hdot2
  have hsurjM : Function.Surjective (S * S.transpose).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  choose col hcol using fun j : Fin n => hsurjM (Pi.single j 1)
  let N : Matrix (Fin n) (Fin n) ℝ := fun i j => col j i
  have hMN : (S * S.transpose) * N = 1 := by
    ext i j
    have h : ((S * S.transpose) *ᵥ col j) i = (Pi.single j (1 : ℝ) : Fin n → ℝ) i :=
      congr_fun (hcol j) i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Matrix.mulVec, dotProduct, N, Pi.single_apply, eq_comm] using h
  have hdet : IsUnit (S * S.transpose).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congr_arg Matrix.det hMN
    simp [Matrix.det_mul, h0] at h1
  exact Matrix.mul_nonsing_inv (S * S.transpose) hdet

end OMA.P_mo_180406

open Matrix
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_180406.main := by
  intro n k S hn _ hrank _
  dsimp only
  set Rmat := S.transpose * (S * S.transpose)⁻¹
  have hSR : S * Rmat = 1 := by
    calc
      S * Rmat = (S * S.transpose) * (S * S.transpose)⁻¹ := by
        simp [Rmat, Matrix.mul_assoc]
      _ = 1 := OMA.P_mo_180406.mul_transpose_mul_inv S hrank
  have hRne : Rmat ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      rw [← hSR, h0, Matrix.mul_zero]
    have h2 := congr_fun (congr_fun h1 ⟨0, hn⟩) ⟨0, hn⟩
    simp at h2
  have hRpos : 0 < ‖Rmat‖ := norm_pos_iff.mpr hRne
  have hRinv_pos : 0 < ‖Rmat‖⁻¹ := inv_pos.mpr hRpos
  refine ⟨hRinv_pos, fun m A _ _ => ⟨?_, ?_⟩⟩
  · have hA : ‖A‖ ≤ ‖A * S‖ * ‖Rmat‖ := by
      calc
        ‖A‖ = ‖A * (1 : Matrix (Fin n) (Fin n) ℝ)‖ := by rw [Matrix.mul_one]
        _ = ‖A * (S * Rmat)‖ := by rw [hSR]
        _ = ‖(A * S) * Rmat‖ := by rw [Matrix.mul_assoc]
        _ ≤ ‖A * S‖ * ‖Rmat‖ := OMA.P_mo_180406.frobenius_norm_mul_le (A * S) Rmat
    calc
      ‖Rmat‖⁻¹ * ‖A‖ ≤ ‖Rmat‖⁻¹ * (‖A * S‖ * ‖Rmat‖) :=
        mul_le_mul_of_nonneg_left hA hRinv_pos.le
      _ = ‖A * S‖ * (‖Rmat‖⁻¹ * ‖Rmat‖) := by ring
      _ = ‖A * S‖ := by rw [inv_mul_cancel₀ hRpos.ne', mul_one]
  · calc
      ‖A * S‖ ≤ ‖A‖ * ‖S‖ := OMA.P_mo_180406.frobenius_norm_mul_le A S
      _ = ‖S‖ * ‖A‖ := mul_comm _ _
