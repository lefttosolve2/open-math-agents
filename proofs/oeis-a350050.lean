import OMAStatements.S_oeis_a350050
import Mathlib

-- Original proof by @schulzee. Factor each matrix through Fin 2, then compute
-- the variance of the distance from the midpoint by splitting the range there.
namespace OMA.A350050
open OMA.S_oeis_a350050 Polynomial Finset

variable {n : ℕ}
def Mv (v : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => v i + v j

lemma coeff_Mv (hn : 2 ≤ n) (v : Fin n → ℚ) :
    (Mv v).charpoly.coeff (n - 2) = (∑ i, v i) ^ 2 - n * ∑ i, v i ^ 2 ∧
    ∀ k : ℕ, 2 < k → k ≤ n → (Mv v).charpoly.coeff (n - k) = 0 := by
  let P : Matrix (Fin n) (Fin 2) ℚ := Matrix.of fun i k => if k = 0 then v i else 1
  let Q : Matrix (Fin 2) (Fin n) ℚ := Matrix.of fun k j => if k = 0 then 1 else v j
  have pq : P * Q = Mv v := by
    ext i j
    simp [P, Q, Mv, Matrix.mul_apply, Fin.sum_univ_two]
  have qp : Q * P = !![∑ i, v i, (n : ℚ); ∑ i, v i ^ 2, ∑ i, v i] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, pow_two]
  have h := Matrix.charpoly_mul_comm_of_le P Q (by simpa using hn)
  rw [pq, qp, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of] at h
  simp only [Fintype.card_fin] at h
  rw [h]
  constructor
  · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_add, coeff_sub, coeff_C_zero,
      coeff_X_pow, coeff_C_mul, coeff_X_zero]
    norm_num; ring
  · intro k hk hkn
    rw [coeff_X_pow_mul', if_neg (by omega)]

lemma sum_lin (c : ℚ) (m : ℕ) : ∑ i ∈ range m, (c - (i : ℚ)) = m * c - (m : ℚ) * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_sq (c : ℚ) (m : ℕ) : ∑ i ∈ range m, (c - (i : ℚ)) ^ 2
    = m * c ^ 2 - c * m * (m - 1) + (m - 1) * m * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_abs (c : ℚ) (h m : ℕ) (lo : h - 1 ≤ c) (hi : c ≤ h) :
    ∑ i ∈ range (h + m), |c - (i : ℚ)| =
    h * c - h * (h - 1) / 2 - (m * (c - h) - m * (m - 1) / 2) := by
  rw [sum_range_add]
  have left : ∀ i ∈ range h, |c - (i : ℚ)| = c - i := by
    intro i hi
    have : (i : ℚ) + 1 ≤ h := by exact_mod_cast mem_range.mp hi
    exact abs_of_nonneg (by linarith)
  have right : ∀ j ∈ range m, |c - ((h + j : ℕ) : ℚ)| = -(c - h - j) := by
    intro j _
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℚ) j])]
    ring
  rw [sum_congr rfl left, sum_congr rfl right, sum_neg_distrib, sum_lin, sum_lin]
  ring

def u (n i : ℕ) : ℚ := |((n : ℚ) - 1) / 2 - i|

lemma variance (n : ℕ) :
    (n : ℚ) * ∑ i : Fin n, u n i ^ 2 - (∑ i : Fin n, u n i) ^ 2 = a n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => u n i ^ 2), Fin.sum_univ_eq_sum_range (u n)]
  simp only [u, sq_abs]
  rw [sum_sq]
  unfold a
  rcases Nat.even_or_odd' n with ⟨h, rfl | rfl⟩
  · rw [(even_two_mul h).neg_one_pow, show 2 * h = h + h by omega, sum_abs _ h h]
    all_goals (push_cast; linarith)
  · rw [(odd_two_mul_add_one h).neg_one_pow, show 2 * h + 1 = h + (h + 1) by omega,
        sum_abs _ h (h + 1)]
    all_goals (push_cast; linarith)

lemma shift (c e : ℚ) (he : e ^ 2 = 1) (v : Fin n → ℚ) :
    (∑ i, (c + e * v i)) ^ 2 - n * ∑ i, (c + e * v i) ^ 2
    = -((n : ℚ) * ∑ i, v i ^ 2 - (∑ i, v i) ^ 2) := by
  simp only [add_sq, mul_pow, ← mul_assoc, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination ((∑ i, v i) ^ 2 - (n : ℚ) * ∑ i, v i ^ 2) * he

end OMA.A350050

open OMA.A350050 OMA.S_oeis_a350050 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a350050.main := by
  intro n hn
  have pos : 0 ≤ a n := by
    rw [← variance]
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n => u n i) (fun _ => (1 : ℚ))
    simp at h
    linarith
  have hA : A n = Mv (fun i => (n : ℚ) / 2 + (-1) * u n i) := by
    ext i j
    simp [A, Mv, u]
    ring_nf
  have hB : B n = Mv (fun i => ((n % 2 : ℕ) : ℚ) / 2 + 1 * u n i) := by
    ext i j
    simp [B, Mv, u]
    ring_nf
  rw [hA, hB]
  constructor <;> refine ⟨?_, (coeff_Mv hn _).2⟩ <;>
    rw [(coeff_Mv hn _).1, shift, variance, abs_neg, abs_of_nonneg pos] <;> norm_num
