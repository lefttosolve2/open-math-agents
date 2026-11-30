import OMAStatements.S_arxiv_2111_11903
import Mathlib

open OMA.S_arxiv_2111_11903
open PowerSeries

namespace OMA.P_arxiv_2111_11903

theorem crec (k m : ℕ) : coeff (m+1) (catalanSeries ^ (k+1)) =
    coeff (m+1) (catalanSeries ^ k) + coeff m (catalanSeries ^ (k+2)) := by
  have h : catalanSeries ^ (k+1) = catalanSeries ^ k + X * catalanSeries ^ (k+2) := by
    have h0 : catalanSeries ^ (k+1) = catalanSeries ^ k * (catalanSeries ^ 2 * X + 1) := by
      rw [catalanSeries_sq_mul_X_add_one, pow_succ]
    rw [h0]; ring
  rw [h, map_add, coeff_succ_X_mul]

theorem c0 (k : ℕ) : coeff 0 (catalanSeries ^ k) = 1 := by
  simp [coeff_zero_eq_constantCoeff, map_pow]

theorem key (m : ℕ) : ∀ k, coeff (m+1) (catalanSeries ^ k) + (2*m+k+1).choose m
    = (2*m+k+1).choose (m+1) := by
  induction m with
  | zero =>
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [crec, c0]
      simp at ih ⊢
      omega
  | succ m ihm =>
    intro k
    induction k with
    | zero => 
      simp
      have := Nat.choose_symm_half (m+1)
      have e : 2 * (m+1) + 0 + 1 = 2*(m+1)+1 := by ring
      rw [e]; exact this.symm
    | succ k ih =>
      rw [crec]
      have h2 := ihm (k+2)
      have e1 : 2 * (m + 1) + (k + 1) + 1 = (2*(m+1)+k+1) + 1 := by ring
      have e2 : 2 * m + (k + 2) + 1 = 2*(m+1)+k+1 := by ring
      rw [e2] at h2
      rw [e1, Nat.choose_succ_succ' _ (m+1), Nat.choose_succ_succ' _ m]
      omega

end OMA.P_arxiv_2111_11903

open OMA.P_arxiv_2111_11903 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903.main := by
  intro n l h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left]
  cases m with
  | zero => simp [c0]
  | succ m =>
    have h := key m (2*l)
    have e : 2 * (l + (m+1)) = (2*m + 2*l+1) + 1 := by ring
    rw [e]
    set N := 2*m+2*l+1
    have a1 := Nat.add_one_mul_choose_eq N m
    have a2 := Nat.choose_mul_succ_eq N (m+1)
    have e3 : N + 1 - (m+1) = m + 2*l + 1 := by omega
    rw [e3] at a2
    have h' : (N+1) * coeff (m+1) (catalanSeries ^ (2*l)) + (N+1) * N.choose m
        = N.choose (m+1) * (N+1) := by rw [← mul_add, h, mul_comm]
    have e5 : (N+1).choose (m+1) * (m + 2*l + 1) = (N+1).choose (m+1) * (m+1)
        + 2 * l * (N+1).choose (m+1) := by ring
    omega
