import OMAStatements.S_mo_221918

namespace OMA.S_mo_221918
open Matrix

private def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1

private theorem gram_entry (n : ℕ) (i j : Fin n) :
    (J n * (J n).transpose) i j = (n : ℝ) := by
  simp [Matrix.mul_apply, J, Matrix.transpose_apply]

private theorem pow_entry (n m : ℕ) (i j : Fin n) :
    ((J n * (J n).transpose)^(m+1)) i j = (n : ℝ)^(2*m+1) := by
  induction m generalizing i j with
  | zero => simp [gram_entry]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, gram_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show 2 * (m+1)+1 = (2*m+1)+1+1 by omega, pow_succ, pow_succ]
    ring

private theorem bounds (k : ℕ) (hk : 1 ≤ k) (C : ℝ) (hC : Valid k C)
    (n : ℕ) (hn : 1 ≤ n) : ((n : ℝ)-1)^(2*k) ≤ 2^n*C := by
  classical
  let P : (Fin n → Bool) → ℝ := fun s => |quad (J n) s - (J n).trace| ^ (2*k)
  let lo : Fin n → Bool := fun _ => false
  let hi : Fin n → Bool := fun _ => true
  have ne : lo ≠ hi := by
    intro hh
    have ee := congrFun hh (⟨0, by omega⟩ : Fin n)
    cases ee
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have nonneg : 0 ≤ (n : ℝ) * (n-1) := mul_nonneg pos.le (by linarith)
  have tr : (J n).trace = (n : ℝ) := by simp [Matrix.trace, Matrix.diag, J]
  have ql : quad (J n) lo = (n : ℝ) * n := by simp [quad, J, lo, sign]
  have qh : quad (J n) hi = (n : ℝ) * n := by simp [quad, J, hi, sign]
  have low : 2*((n : ℝ)*(n-1))^(2*k) ≤ ∑ s, P s := by
    calc
      _ = ∑ s ∈ ({lo,hi} : Finset (Fin n → Bool)), P s := by
        simp [P, ql, qh, tr, ne, show (n : ℝ)*n-n = n*(n-1) by ring, abs_of_nonneg nonneg, two_mul]
      _ ≤ ∑ s, P s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by dsimp [P]; positivity)
  have tg : (J n * (J n).transpose).trace = (n:ℝ)^2 := by
    simp [Matrix.trace, Matrix.diag, gram_entry, pow_two]
  have tp : ((J n * (J n).transpose)^k).trace = (n:ℝ)^(2*k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Matrix.trace, Matrix.diag, pow_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show 2*(m+1) = (2*m+1)+1 by omega, pow_succ]; ring
  have hiBound := hC n (J n)
  rw [tg, tp, ← pow_mul] at hiBound
  change (∑ s, P s) ≤ _ at hiBound
  have E := low.trans hiBound
  rw [mul_pow] at E
  have pn : 0 < (n : ℝ)^(2*k) := pow_pos pos _
  apply (le_of_mul_le_mul_left _ pn)
  nlinarith only [E]

end OMA.S_mo_221918

open OMA.S_mo_221918 hiding main

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := by
  intro k C hk hC
  exact OMA.S_mo_221918.bounds k hk C hC (2*k) (by omega)
