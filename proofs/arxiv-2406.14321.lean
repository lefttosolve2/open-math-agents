import OMAStatements.S_arxiv_2406_14321
import Mathlib

/-!
Proposition 4.4: with `a = γ`, `b = g − γ`, the sum `F(a, b, α)` satisfies the q-Pascal recursion
`F(a, b+1, α+1) = F(a, b, α+1) + X^(a+b+2) F(a, b+1, α)` (expand `[Gr(b+1, b+k+2)]`), and the
case `b = 0` is the q-hockey stick, both by induction. Lemma 4.6: in power series over `ℤ[X]`,
`P_d = Σ X^C(m,2) [Gr(m,d)] t^m` and `Q_d = Σ (-1)^j [Gr(j, j+d-1)] t^j` satisfy
`P_{d+1} = (1+t) P_d(Xt)` and `Q_{d+1} (1+t) = Q_d(Xt)` (q-Pascal), so `Q_d P_d = 1`; the
coefficient of `t^k` is the identity times `X^C(k,2)`. The corollaries are the values at `X = 1`.
-/

open Polynomial OMA.S_arxiv_2406_14321

private lemma gr_zero_left (n : ℕ) : gr 0 n = 1 := by
  cases n <;> rfl

private lemma gr_succ_zero (i : ℕ) : gr (i + 1) 0 = 0 := rfl

private lemma gr_succ (i n : ℕ) : gr (i + 1) (n + 1) = gr i n + X ^ (i + 1) * gr (i + 1) n := rfl

private lemma gr_eq_zero : ∀ i n : ℕ, n < i → gr i n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, 0, _ => rfl
  | i + 1, n + 1, h => by
    rw [gr_succ, gr_eq_zero i n (by omega), gr_eq_zero (i + 1) n (by omega)]
    simp

private lemma gr_self : ∀ n : ℕ, gr n n = 1
  | 0 => rfl
  | n + 1 => by rw [gr_succ, gr_self n, gr_eq_zero (n + 1) n (by omega)]; simp

private lemma gr_eval_one : ∀ i n : ℕ, (gr i n).eval 1 = (n.choose i : ℤ)
  | 0, n => by rw [gr_zero_left]; simp
  | i + 1, 0 => by rw [gr_succ_zero]; simp
  | i + 1, n + 1 => by
    rw [gr_succ, eval_add, eval_mul, gr_eval_one i n, gr_eval_one (i + 1) n, Nat.choose_succ_succ]
    simp

private lemma hockey (a b : ℕ) : ∀ α : ℕ,
    ∑ k ∈ Finset.range (α + 1), gr a (a + α - k) * gr b (b + k) * X ^ (k * (a + 1)) =
      gr (a + b + 1) (a + b + 1 + α) := by
  induction b with
  | zero =>
    intro α
    induction α with
    | zero => simp [gr_self, gr_zero_left]
    | succ α ih =>
      rw [Finset.sum_range_succ']
      have h1 : ∑ k ∈ Finset.range (α + 1),
          gr a (a + (α + 1) - (k + 1)) * gr 0 (0 + (k + 1)) * X ^ ((k + 1) * (a + 1)) =
          X ^ (a + 1) * ∑ k ∈ Finset.range (α + 1),
            gr a (a + α - k) * gr 0 (0 + k) * X ^ (k * (a + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show a + (α + 1) - (k + 1) = a + α - k by omega, gr_zero_left, gr_zero_left]
        ring
      rw [h1, ih, show a + 0 + 1 + (α + 1) = (a + 1 + α) + 1 by ring, gr_succ]
      simp only [gr_zero_left, Nat.sub_zero, zero_mul, pow_zero, mul_one, add_zero]
      rw [show a + 0 + 1 + α = a + 1 + α by ring, show a + (α + 1) = a + 1 + α by ring]
      ring
  | succ b ihb =>
    intro α
    induction α with
    | zero => simp [gr_self]
    | succ α ih =>
      rw [Finset.sum_range_succ']
      have h1 : ∑ k ∈ Finset.range (α + 1),
          gr a (a + (α + 1) - (k + 1)) * gr (b + 1) (b + 1 + (k + 1)) *
            X ^ ((k + 1) * (a + 1)) =
          ∑ k ∈ Finset.range (α + 1),
            gr a (a + (α + 1) - (k + 1)) * gr b (b + (k + 1)) * X ^ ((k + 1) * (a + 1)) +
          X ^ (a + b + 2) * ∑ k ∈ Finset.range (α + 1),
            gr a (a + α - k) * gr (b + 1) (b + 1 + k) * X ^ (k * (a + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show b + 1 + (k + 1) = (b + 1 + k) + 1 by ring, gr_succ,
          show a + (α + 1) - (k + 1) = a + α - k by omega, show b + 1 + k = b + (k + 1) by ring]
        ring
      have h2 := ihb (α + 1)
      rw [Finset.sum_range_succ'] at h2
      rw [h1, ih, add_assoc, add_comm _ (gr a (a + (α + 1) - 0) * _ * _), ← add_assoc]
      simp only [Nat.sub_zero, add_zero, zero_mul, pow_zero, mul_one, gr_self] at h2 ⊢
      rw [h2]
      rw [show a + (b + 1) + 1 + (α + 1) = (a + b + 1 + (α + 1)) + 1 by ring,
        show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, gr_succ]
      rw [show a + b + 1 + (α + 1) = a + b + 1 + 1 + α by ring,
        show a + b + 2 = a + b + 1 + 1 by ring]

private noncomputable def Pd (d : ℕ) : PowerSeries ℤ[X] :=
  PowerSeries.mk fun m => X ^ (m.choose 2) * gr m d

private noncomputable def Qd (d : ℕ) : PowerSeries ℤ[X] :=
  PowerSeries.mk fun j => (-1) ^ j * gr j (j + d - 1)

private lemma coeff_succ_one_add_X_mul (f : PowerSeries ℤ[X]) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 + PowerSeries.X) * f) =
      PowerSeries.coeff (n + 1) f + PowerSeries.coeff n f := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]

private lemma coeff_zero_one_add_X_mul (f : PowerSeries ℤ[X]) :
    PowerSeries.coeff 0 ((1 + PowerSeries.X) * f) = PowerSeries.coeff 0 f := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero]

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma hP (d : ℕ) :
    Pd (d + 1) = (1 + PowerSeries.X) * PowerSeries.rescale (X : ℤ[X]) (Pd d) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_one_add_X_mul, PowerSeries.coeff_rescale]
    simp [Pd, gr_zero_left]
  | succ n =>
    rw [coeff_succ_one_add_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp only [Pd, PowerSeries.coeff_mk]
    rw [gr_succ, choose_two_succ]
    ring

private lemma hQ (d : ℕ) :
    Qd (d + 1) * (1 + PowerSeries.X) = PowerSeries.rescale (X : ℤ[X]) (Qd d) := by
  rw [mul_comm]
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_one_add_X_mul, PowerSeries.coeff_rescale]
    simp [Qd, gr_zero_left]
  | succ n =>
    rw [coeff_succ_one_add_X_mul, PowerSeries.coeff_rescale]
    simp only [Qd, PowerSeries.coeff_mk]
    rw [show n + 1 + (d + 1) - 1 = (n + d) + 1 by omega, gr_succ,
      show n + (d + 1) - 1 = n + d by omega, show n + 1 + d - 1 = n + d by omega]
    ring

private lemma hP0 : Pd 0 = 1 := by
  ext n
  rw [PowerSeries.coeff_one]
  cases n with
  | zero => simp [Pd, gr_zero_left]
  | succ n => simp [Pd, gr_succ_zero]

private lemma hQ0 : Qd 0 = 1 := by
  ext n
  rw [PowerSeries.coeff_one]
  cases n with
  | zero => simp [Qd, gr_zero_left]
  | succ n =>
    simp only [Qd, PowerSeries.coeff_mk]
    rw [show n + 1 + 0 - 1 = n by omega, gr_eq_zero (n + 1) n (by omega)]
    simp

private lemma hQP : ∀ d, Qd d * Pd d = 1
  | 0 => by rw [hP0, hQ0, one_mul]
  | d + 1 => by
    rw [hP, ← mul_assoc, hQ, ← map_mul, hQP d, map_one]

private lemma Ueq (d k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
      (-1) ^ j * gr j (j + d - 1) * (X ^ ((k - j).choose 2) * gr (k - j) d) = 0 := by
  have h := congrArg (PowerSeries.coeff k) (hQP d)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [Qd, Pd] using h

private lemma choose_two_add (j m : ℕ) :
    ((j + m).choose 2 : ℤ) = (j.choose 2 : ℤ) + (m.choose 2 : ℤ) + j * m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + m = (j + m) + 1 by ring, choose_two_succ, choose_two_succ]
    push_cast
    rw [ih]
    ring

private lemma two_choose_two (j : ℕ) : 2 * (j.choose 2 : ℤ) + j = j * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [choose_two_succ]
    push_cast
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14321.main := by
  refine ⟨fun α γ g hγ => ?_, fun α γ g hγ => ?_, fun d k hd hk => ?_, fun d k hk hkd => ?_⟩
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hγ
    rw [Nat.add_sub_cancel_left]
    exact (hockey γ b α).symm
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hγ
    rw [Nat.add_sub_cancel_left]
    have h := congrArg (fun p => eval 1 p) (hockey γ b α)
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_X, one_pow, mul_one, gr_eval_one] at h
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · have h := Ueq d k hk
    have key : ∀ j ∈ Finset.range (k + 1),
        (-1 : LaurentPolynomial ℤ) ^ j * Polynomial.toLaurent (gr j (j + d - 1)) *
          Polynomial.toLaurent (gr (k - j) d) *
          LaurentPolynomial.T (((j.choose 2 : ℕ) : ℤ) - (j : ℤ) * ((k : ℤ) - 1)) =
        LaurentPolynomial.T (-((k.choose 2 : ℕ) : ℤ)) * Polynomial.toLaurent
          ((-1) ^ j * gr j (j + d - 1) * (X ^ ((k - j).choose 2) * gr (k - j) d)) := by
      intro j hj
      have hjk : j ≤ k := by
        rw [Finset.mem_range] at hj
        omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
      rw [Nat.add_sub_cancel_left]
      have he : ((j.choose 2 : ℕ) : ℤ) - (j : ℤ) * (((j + m : ℕ) : ℤ) - 1) =
          ((m.choose 2 : ℕ) : ℤ) + -(((j + m).choose 2 : ℕ) : ℤ) := by
        rw [choose_two_add]
        have := two_choose_two j
        push_cast
        linarith
      rw [he, LaurentPolynomial.T_add]
      simp only [map_mul]
      rw [Polynomial.toLaurent_X_pow]
      simp only [map_pow, map_neg, map_one]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum, h, map_zero, mul_zero]
  · have h := congrArg (fun p => eval 1 p) (Ueq d k hk)
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_X, one_pow, one_mul, gr_eval_one,
      eval_neg, eval_one, eval_zero] at h
    rw [← h]
