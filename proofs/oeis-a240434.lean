import OMAStatements.S_oeis_a240434

-- Problem: A240434 (statement of PR #7604). By Pascal's rule a(n+1) = 2 a(n) + 4 sum_k C(n,k) (k+1)^2, and
-- sum_k C(n,k) (k+1)^2 = 2^n (n+1)(n+4)/4, so by induction a(n) = 2^n n (n+1)(n+5)/6, the closed form.
-- The generating function: the coefficients of mk a * (1 - 2X)^4 are a fourth finite difference of
-- 2^n times a cubic, hence 0 from n = 4 on; n = 0..3 give 0, 4, -4, 0, i.e. 4X(1 - X).

-- Adapted from Stefano299, upstream PR #26034. The shared transform recurrence is new in this revision.
namespace OMA.A240434Q

open Finset

lemma pascal (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (n + 2), ((n + 1).choose k : ℚ) * f k
      = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * f k
        + ∑ k ∈ range (n + 1), (n.choose k : ℚ) * f (k + 1) := by
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right]
  rw [sum_range_succ (fun k => (n.choose (k + 1) : ℚ) * f (k + 1)), Nat.choose_succ_self,
    Nat.cast_zero, zero_mul, add_zero, sum_range_succ' (fun k => (n.choose k : ℚ) * f k),
    Nat.choose_zero_right]
  ring

def B (f : ℕ → ℚ) (n : ℕ) := ∑ k ∈ range (n + 1), (n.choose k : ℚ) * f k

lemma advance (f g : ℕ → ℚ) (c : ℚ) (h : ∀ k, f (k+1) = f k + c * g k) (n : ℕ) :
    B f (n+1) = 2 * B f n + c * B g n := by
  unfold B
  rw [pascal f, show (2 : ℚ) = 1 + 1 by norm_num, add_mul, one_mul, add_assoc]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [h]; ring

def d (k : ℕ) : ℚ := 2 * k + 3
def q (k : ℕ) : ℚ := (k + 1 : ℚ)^2

lemma d_eq (n : ℕ) : B d n = (2 : ℚ)^n * (n + 3) := by
  induction n with
  | zero => norm_num [B, d]
  | succ n ih =>
    rw [advance d (fun _ => 1) 2 (by intro k; simp [d]; ring) n, ih]
    have h : B (fun _ => 1) n = 2^n := by
      simpa [B] using (show (∑ k ∈ range (n+1), (n.choose k : ℚ)) = 2^n by
        exact_mod_cast Nat.sum_range_choose n)
    rw [h, pow_succ]; push_cast; ring

lemma q_eq (n : ℕ) : B q n = (2 : ℚ)^n * (n+1) * (n+4) / 4 := by
  induction n with
  | zero => norm_num [B, q]
  | succ n ih =>
    rw [advance q d 1 (by intro k; simp [q,d]; ring) n, ih, d_eq, pow_succ]
    push_cast; ring

open OMA.S_oeis_a240434 in
lemma a_eq (n : ℕ) : a n = (2 : ℚ)^n * n * (n+1) * (n+5) / 6 := by
  change B evenSquareSum n = _
  induction n with
  | zero => simp [B, evenSquareSum]
  | succ n ih =>
    rw [advance evenSquareSum q 4 (by intro k; simp only [evenSquareSum, q, sum_range_succ]; ring) n,
      ih, q_eq, pow_succ]
    push_cast; ring


end OMA.A240434Q

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a240434.main := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [OMA.A240434Q.a_eq]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  · have hpoly : ((1 : PowerSeries ℚ) - PowerSeries.C 2 * PowerSeries.X) ^ 4
        = 1 - C 8 * X ^ 1 + C 24 * X ^ 2 - C 32 * X ^ 3 + C 16 * X ^ 4 := by
      simp only [map_ofNat]; ring
    have hrhs : (4 : PowerSeries ℚ) * X * (1 - X) = C 4 * X ^ 1 - C 4 * X ^ 2 := by
      simp only [map_ofNat]; ring
    have hco : ∀ (f : PowerSeries ℚ) (c : ℚ) (k n : ℕ),
        coeff n (f * (C c * X ^ k)) = if k ≤ n then c * coeff (n - k) f else 0 := by
      intro f c k n
      rw [show f * (C c * X ^ k) = f * X ^ k * C c by ring, coeff_mul_C, coeff_mul_X_pow']
      split_ifs <;> simp [mul_comm]
    have hco1 : ∀ (f : PowerSeries ℚ) (c : ℚ) (n : ℕ),
        coeff n (f * (C c * X)) = if 1 ≤ n then c * coeff (n - 1) f else 0 := by
      intro f c n; rw [← hco, pow_one]
    rw [hpoly, hrhs]
    ext n
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mk, coeff_C_mul_X_pow]
    simp only [hco, hco1, coeff_mk]
    rcases n with _ | _ | _ | _ | m
    · simp [OMA.A240434Q.a_eq]
    · simp [OMA.A240434Q.a_eq]; norm_num
    · simp [OMA.A240434Q.a_eq]; norm_num
    · simp [OMA.A240434Q.a_eq]; norm_num
    · simp only [show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega, show 3 ≤ m + 4 by omega,
        show 4 ≤ m + 4 by omega, if_true, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega, if_false,
        show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, OMA.A240434Q.a_eq]
      push_cast; ring
