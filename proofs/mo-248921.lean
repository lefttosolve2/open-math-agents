import OMAStatements.S_mo_248921
import Mathlib

namespace OMA.X_mo_248921
open OMA.S_mo_248921

theorem l2_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l2 v := Real.sqrt_nonneg _

theorem cs {n : ℕ} (v : Fin n → ℝ) : l1 v ≤ Real.sqrt n * l2 v := by
  unfold l1 l2
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
  simpa [sq_abs] using this

theorem tri {n : ℕ} (u v : Fin n → ℝ) : l1 (u + v) ≤ l1 u + l1 v := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)

end OMA.X_mo_248921

open OMA.X_mo_248921 OMA.S_mo_248921 in
theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ ha ht hopt
  simp only []
  obtain ⟨huv, hmin⟩ := hopt
  have hy := l2_nonneg v
  have h0 := hmin 0
  have hl10 : l1 (a - 0) = l1 a := by simp
  have hl20 : l2 (0 : Fin n → ℝ) = 0 := by simp [l2]
  rw [hl10, hl20, mul_zero, add_zero] at h0
  have hup : l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt n - t) * l2 v := by
    have h1 := tri u v
    rw [huv] at h1
    have h2 := cs v
    nlinarith
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  refine ⟨⟨by linarith, hup⟩, fun δ hδ hδa => ?_, fun hlt => ?_⟩
  · have hw := hmin (fun _ => δ)
    have e1 : l1 (a - fun _ => δ) = l1 a - n * δ := by
      unfold l1
      simp only [Pi.sub_apply]
      rw [Finset.sum_congr rfl (fun i _ => abs_of_nonneg (sub_nonneg.mpr (hδa i)))]
      rw [Finset.sum_congr rfl (fun i _ => (abs_of_pos (ha i)))]
      simp [Finset.sum_sub_distrib]
    have e2 : l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
      unfold l2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    rw [e1, e2] at hw
    nlinarith
  · have hneg : Real.sqrt n - t < 0 := by linarith
    have hy0 : l2 v = 0 := by nlinarith
    refine ⟨?_, hy0⟩
    rw [hy0, mul_zero] at hup
    rw [hy0, mul_zero, add_zero] at h0
    linarith
