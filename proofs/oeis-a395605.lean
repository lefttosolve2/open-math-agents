import OMAStatements.S_oeis_a395605

/-! Matrix argument by rgoldman73-dev (Codex), developed independently before PR #138442.
The Mobius prime-power sum and the p-adic Cauchy bridge below are adapted from
Laren-Hagen's PR #138442, commit ff8efc85746406cf18108e6916a7cf0cd9088146. -/

open OMA.S_oeis_a395605

namespace LucasPadic

def M : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]
def L (n : ℕ) : ℤ := Matrix.trace (M ^ n)
def x (k : ℕ) : ℤ := L (3 ^ k)

lemma trace_cube (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.trace (A ^ 3) = Matrix.trace A ^ 3 - 3 * Matrix.det A * Matrix.trace A := by
  simp only [pow_succ, pow_zero, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  norm_num
  ring

lemma x_rec (k : ℕ) : x (k+1) = x k ^ 3 + 3 * x k := by
  have hd : Matrix.det (M ^ (3^k)) = -1 := by
    rw [Matrix.det_pow]
    have hm : Matrix.det M = -1 := by norm_num [M, Matrix.det_fin_two]
    rw [hm]
    exact (show Odd (3^k) from (by decide : Odd (3:ℕ)).pow).neg_one_pow
  simp only [x, L, pow_succ 3 k, pow_mul]
  rw [trace_cube, hd]
  ring

lemma x_zero : x 0 = 1 := by norm_num [x,L,M,Matrix.trace_fin_two]
lemma x_one : x 1 = 4 := by rw [show 1 = 0+1 from rfl, x_rec, x_zero]; norm_num

lemma x_mod (k : ℕ) : x (k+1) % 9 = 4 := by
  induction k with
  | zero => rw [x_one]; norm_num
  | succ k ih =>
    rw [x_rec]
    norm_num [Int.add_emod, Int.mul_emod, pow_succ, pow_zero, ih]


def d (k : ℕ) : ℤ := x (k+1)^2 + x (k+1)*x k + x k^2 + 3
def q (k : ℕ) : ℤ := d k / 3

def v : ℕ → ℤ
  | 0 => 1
  | k+1 => v k * q k

lemma d_mod (k : ℕ) : d k % 9 = 6 := by
  cases k with
  | zero => norm_num [d, x_zero, x_one]
  | succ k =>
    unfold d
    norm_num [Int.add_emod, Int.mul_emod, pow_succ, pow_zero, x_mod]

lemma d_eq (k : ℕ) : d k = 3 * q k := by
  have h := d_mod k
  unfold q
  omega

lemma q_mod (k : ℕ) : q k % 3 = 2 := by
  have h := d_mod k
  unfold q
  omega

lemma delta (k : ℕ) : x (k+1) - x k = (3:ℤ)^(k+1) * v k := by
  induction k with
  | zero => norm_num [x_zero, x_one, v]
  | succ k ih =>
    have hr : x (k+1+1) - x (k+1) = (x (k+1) - x k) * d k := by
      rw [x_rec (k+1)]
      unfold d
      have hx := x_rec k
      linear_combination -hx
    rw [hr, ih, d_eq]
    simp only [v, pow_succ]
    ring

lemma matrix_sq : M^2 = M + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma lucas_recurrence (n : ℕ) : L (n+2) = L (n+1) + L n := by
  unfold L
  rw [pow_add M n 2, matrix_sq, mul_add, mul_one, Matrix.trace_add, pow_succ]

lemma lucas_eq (n : ℕ) : (lucas n : ℤ) = L n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas, L, Matrix.trace_fin_two]
  | one => norm_num [lucas, L, M, Matrix.trace_fin_two]
  | more n ih ih' => rw [lucas, Nat.cast_add, ih, ih', lucas_recurrence]

lemma v_nonzero (k : ℕ) : v k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [v, Int.mul_emod, q_mod]; omega

lemma bpow (k : ℕ) : B (3^(k+1)) = x (k+1)-x k := by
  rw [B, Nat.sum_divisors_prime_pow Nat.prime_three, Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : (∑ j ∈ Finset.range k, ArithmeticFunction.moebius (3^(j+1+1)) *
      (lucas (3^(k+1) / 3^(j+1+1)) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    simp [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_three]
  rw [hz]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_three, lucas_eq, x,
    pow_succ, sub_eq_add_neg, add_comm]

end LucasPadic

open LucasPadic

theorem OMA.solution : type_of% @OMA.S_oeis_a395605.main := by
  intro h
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz, _⟩ := h 2 3 (by decide) Nat.nth_prime_one_eq_three.symm (by decide) (by decide)
  have term (k : ℕ) : (B (3^(k+1)) : ℚ_[3]) / (3:ℚ_[3])^(k+1) = (v k : ℚ_[3]) := by
    rw [bpow, delta, Int.cast_mul, Int.cast_pow]
    push_cast
    field_simp
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq 1 zero_lt_one
  have he := hN (N+1) (by omega) (N+2) (by omega)
  change dist ((B (3^(N+1)) : ℚ_[3]) / (3:ℚ_[3])^(N+1))
    ((B (3^(N+1+1)) : ℚ_[3]) / (3:ℚ_[3])^(N+1+1)) < 1 at he
  rw [term N, term (N+1), dist_eq_norm, ← Int.cast_sub, Padic.norm_intCast_lt_one_iff] at he
  have hm := Int.modEq_iff_dvd.mpr he
  have hn := v_nonzero N
  change v (N+1) % 3 = v N % 3 at hm
  rw [v, Int.mul_emod, q_mod] at hm
  omega
