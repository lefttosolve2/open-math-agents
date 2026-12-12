import OMAReductions.R_PartitionParity_ahlgren_even_R3
import Mathlib

-- Credit: @romius
-- Reused from the merged A355870 proof by @timlantin.
namespace OMA.P355870
open PowerSeries

section qbinom
variable {K : Type*} [CommRing K]

/-- Gaussian binomial coefficients, by the q-Pascal recurrence. -/
def gb (q : K) : ℕ → ℕ → K
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => gb q N j + q ^ (j + 1) * gb q N (j + 1)

lemma gb_zero (q : K) (N : ℕ) : gb q N 0 = 1 := by cases N <;> rfl

lemma gb_succ (q : K) (N j : ℕ) :
    gb q (N + 1) (j + 1) = gb q N j + q ^ (j + 1) * gb q N (j + 1) := rfl

lemma gb_eq_zero (q : K) : ∀ N j : ℕ, N < j → gb q N j = 0
  | 0, j + 1, _ => rfl
  | N + 1, j + 1, h => by
    rw [gb_succ, gb_eq_zero q N j (by omega), gb_eq_zero q N (j + 1) (by omega)]; simp

lemma gb_map {L : Type*} [CommRing L] (f : K →+* L) (q : K) :
    ∀ N j : ℕ, gb (f q) N j = f (gb q N j)
  | N, 0 => by simp [gb_zero]
  | 0, j + 1 => by simp [gb]
  | N + 1, j + 1 => by
    rw [gb_succ, gb_succ, gb_map f q N j, gb_map f q N (j + 1)]; simp

lemma tri_succ (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

lemma tri_two (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

/-- The q-binomial theorem. -/
lemma qbinom (q : K) : ∀ (N : ℕ) (a t : K),
    ∏ k ∈ Finset.range N, (a - t * q ^ (k + 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * t ^ p.2 := by
  intro N
  induction N with
  | zero => intro a t; simp [gb_zero]
  | succ N ih =>
    intro a t
    have h1 := Finset.Nat.sum_antidiagonal_succ (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    rw [h1] at h2
    simp only [gb_eq_zero q N (N + 1) (Nat.lt_succ_self N), gb_zero, mul_zero, zero_mul,
      zero_add] at h2
    have hk : ∀ k : ℕ, a - t * q ^ (k + 1 + 1) = a - (t * q) * q ^ (k + 1) := fun k => by ring
    rw [Finset.prod_range_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [hk, ih a (t * q), Finset.sum_mul, gb_zero]
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2 *
            (a - t * q ^ (0 + 1)) -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q (N + 1) (p.2 + 1) *
            a ^ p.1 * t ^ (p.2 + 1) =
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ (p.1 + 1) * (t * q) ^ p.2 -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q N (p.2 + 1) *
            a ^ p.1 * (t * q) ^ (p.2 + 1) := by
      intro p _
      rw [gb_succ, tri_succ]
      ring
    have key2 := Finset.sum_congr rfl key
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key2
    simp only [pow_zero, mul_one, one_mul, Nat.zero_mul, Nat.zero_div] at h2 key2 ⊢
    linear_combination key2 + h2

/-- The finite product `(q;q)_k`. -/
def P (q : K) (k : ℕ) : K := ∏ j ∈ Finset.range k, (1 - q ^ (j + 1))

lemma P_succ (q : K) (k : ℕ) : P q (k + 1) = P q k * (1 - q ^ (k + 1)) :=
  Finset.prod_range_succ _ _

lemma gb_prod (q : K) : ∀ N j r : ℕ, j + r = N → gb q N j * P q j * P q r = P q N
  | 0, j, r, h => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 0 := by omega
    simp [gb_zero, P]
  | N + 1, 0, r, h => by
    obtain rfl : r = N + 1 := by omega
    simp [gb_zero, P]
  | N + 1, j + 1, 0, h => by
    obtain rfl : j = N := by omega
    have h1 := gb_prod q j j 0 (by omega)
    rw [gb_succ, gb_eq_zero q j (j + 1) (by omega), P_succ q j]
    linear_combination (1 - q ^ (j + 1)) * h1
  | N + 1, j + 1, r + 1, h => by
    obtain rfl : N = j + r + 1 := by omega
    have h1 := gb_prod q (j + r + 1) j (r + 1) (by omega)
    have h2 := gb_prod q (j + r + 1) (j + 1) r (by omega)
    rw [P_succ q r] at h1
    rw [P_succ q j] at h2
    rw [gb_succ, P_succ q j, P_succ q r, P_succ q (j + r + 1)]
    linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * (1 - q ^ (r + 1)) * h2

lemma prod_neg_pow (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (-q ^ (k + 1)) = (-1) ^ m * q ^ (m * (m + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, tri_succ]; ring

lemma prodU (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1)) =
      (-1) ^ m * q ^ (m * (m + 1) / 2) * P q m := by
  have hr := Finset.prod_range_reflect (fun j => 1 - q ^ (j + 1)) m
  rw [← prod_neg_pow, P, ← hr, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have : q ^ (m + 1) = q ^ (k + 1) * q ^ (m - 1 - k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

lemma prodV (q : K) (m : ℕ) :
    ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1)) =
      (q ^ (m + 1)) ^ m * P q m := by
  rw [Finset.prod_Ico_eq_prod_range, show 2 * m + 1 - (m + 1) = m by omega, P,
    show (q ^ (m + 1)) ^ m = ∏ _k ∈ Finset.range m, q ^ (m + 1) by simp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [show m + 1 + k + 1 = (m + 1) + (k + 1) by ring, pow_add]; ring

lemma deriv_id (q : K) (m : ℕ) :
    (∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1))) * (-q ^ (m + 1) *
        ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1),
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 * (q ^ (m + 1)) ^ p.1 *
          (p.2 : K) := by
  have h := qbinom (Polynomial.C q) (2 * m + 1) (Polynomial.C (q ^ (m + 1))) Polynomial.X
  rw [← Finset.prod_range_mul_prod_Ico _ (by omega : m ≤ 2 * m + 1),
    Finset.prod_eq_prod_Ico_succ_bot (by omega : m < 2 * m + 1)] at h
  have hterm : ∀ p : ℕ × ℕ,
      (-1 : Polynomial K) ^ p.2 * Polynomial.C q ^ (p.2 * (p.2 + 1) / 2) *
          gb (Polynomial.C q) (2 * m + 1) p.2 * Polynomial.C (q ^ (m + 1)) ^ p.1 *
          Polynomial.X ^ p.2 =
        Polynomial.C ((-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 *
          (q ^ (m + 1)) ^ p.1) * Polynomial.X ^ p.2 := by
    intro p
    rw [gb_map Polynomial.C]; simp
  simp only [hterm] at h
  have h' := congrArg (fun F => Polynomial.eval 1 (Polynomial.derivative F)) h
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.derivative_sub,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
    zero_sub, one_mul, mul_zero, zero_mul,
    sub_self, add_zero, zero_add, Polynomial.eval_neg] at h'
  rw [← h']

lemma anti_fold {α : Type*} [AddCommMonoid α] (F : ℕ × ℕ → α) (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1), F p =
      ∑ i ∈ Finset.range (m + 1), (F (m - i, m + 1 + i) + F (m + 1 + i, m - i)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_add_sum_Ico (fun k => F (k, 2 * m + 1 - k))
      (show m + 1 ≤ (2 * m + 1).succ by omega), Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show m + 1 - 1 - i = m - i by omega, show 2 * m + 1 - (m - i) = m + 1 + i by omega]
  · rw [Finset.sum_Ico_eq_sum_range, show (2 * m + 1).succ - (m + 1) = m + 1 by omega]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show 2 * m + 1 - (m + 1 + i) = m - i by omega]

lemma ex1 (i d : ℕ) : (i + d + 1 + i) * (i + d + 1 + i + 1) / 2 + (i + d + 1) * d =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two (i + d + 1 + i)
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

lemma ex2 (i d : ℕ) : d * (d + 1) / 2 + (i + d + 1) * (i + d + 1 + i) =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two d
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

/-- Finite form of Jacobi's identity for `(q;q)^3`. -/
lemma star [IsDomain K] (q : K) (hq : q ≠ 0) (m : ℕ) :
    P q m ^ 2 = ∑ i ∈ Finset.range (m + 1), (-1) ^ i * q ^ (i * (i + 1) / 2) *
      (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
        ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i)) := by
  have h := deriv_id q m
  rw [prodU, prodV, anti_fold] at h
  dsimp only at h
  have hs : ∀ i ∈ Finset.range (m + 1),
      ((-1) ^ (m + 1 + i) * q ^ ((m + 1 + i) * (m + 1 + i + 1) / 2) *
          gb q (2 * m + 1) (m + 1 + i) * (q ^ (m + 1)) ^ (m - i) * ((m + 1 + i : ℕ) : K) +
        (-1) ^ (m - i) * q ^ ((m - i) * (m - i + 1) / 2) * gb q (2 * m + 1) (m - i) *
          (q ^ (m + 1)) ^ (m + 1 + i) * ((m - i : ℕ) : K)) =
      ((-1) ^ (m + 1) * q ^ (m * (m + 1) / 2 + (m + 1) * (m + 1))) *
        ((-1) ^ i * q ^ (i * (i + 1) / 2) *
          (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
            ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i))) := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simp only [Nat.add_sub_cancel_left]
    have hp1 : q ^ ((i + d + 1 + i) * (i + d + 1 + i + 1) / 2) * (q ^ (i + d + 1)) ^ d =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex1]
    have hp2 : q ^ (d * (d + 1) / 2) * (q ^ (i + d + 1)) ^ (i + d + 1 + i) =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex2]
    have hsq : (-1 : K) ^ i * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hsgn : (-1 : K) ^ (i + d + 1 + i) = -(-1) ^ d := by
      rw [show i + d + 1 + i = 2 * i + d + 1 by ring, pow_succ, pow_add, pow_mul]; simp
    rw [hsgn]
    linear_combination
      (-(-1) ^ d * gb q (2 * (i + d) + 1) (i + d + 1 + i) *
        ((i + d + 1 + i : ℕ) : K)) * hp1 +
      ((-1) ^ d * gb q (2 * (i + d) + 1) d * ((d : ℕ) : K)) * hp2 +
      ((-1) ^ d * q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) *
        q ^ (i * (i + 1) / 2) * (((i + d + 1 + i : ℕ) : K) * gb q (2 * (i + d) + 1) (i + d + 1 + i)
          - ((d : ℕ) : K) * gb q (2 * (i + d) + 1) d)) * hsq
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum] at h
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (m + 1) (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero (m * (m + 1) / 2 + (m + 1) * (m + 1)) hq)) ?_
  rw [← h]; ring

end qbinom


section jacobi

/-- Reduction of integer power series modulo `x^(n+1)`. -/
noncomputable def pr (n : ℕ) :
    PowerSeries ℤ →+* (PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) :=
  Ideal.Quotient.mk _

lemma pr_X_pow (n k : ℕ) (h : n < k) : pr n (X ^ k) = 0 := by
  rw [pr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow X h

lemma pr_eq (n : ℕ) (f g : PowerSeries ℤ) (h : pr n f = pr n g) : coeff n f = coeff n g := by
  rw [pr, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have h' := h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h'

lemma pr_P (n : ℕ) : ∀ k : ℕ, n ≤ k → pr n (P X k) = pr n (P X n) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [P_succ, map_mul, ih, map_sub, map_one, pr_X_pow n (k + 1) (by omega), sub_zero, mul_one]

lemma constantCoeff_P (n : ℕ) : constantCoeff (P (X : PowerSeries ℤ) n) = 1 := by
  simp [P, map_prod]

lemma isUnit_pr_P (n : ℕ) : IsUnit (pr n (P X n)) := by
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_P]
  exact isUnit_one

lemma pr_gb (n j r : ℕ) (hj : n ≤ j) (hr : n ≤ r) :
    pr n (gb X (j + r) j) * pr n (P X n) = 1 := by
  have h := congrArg (pr n) (gb_prod (X : PowerSeries ℤ) (j + r) j r rfl)
  rw [map_mul, map_mul, pr_P n j hj, pr_P n r hr, pr_P n (j + r) (by omega)] at h
  exact (isUnit_pr_P n).mul_right_cancel (h.trans (one_mul _).symm)

/-- Partial sums of Jacobi's series `∑ (-1)^i (2i+1) x^(i(i+1)/2)`. -/
noncomputable def J (M : ℕ) : PowerSeries ℤ :=
  ∑ i ∈ Finset.range M, (-1) ^ i * ((2 * i + 1 : ℕ) : PowerSeries ℤ) * X ^ (i * (i + 1) / 2)

lemma le_tri (i : ℕ) : i ≤ i * (i + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases i with _ | i
  · simp
  · nlinarith

lemma pr_J (n : ℕ) : ∀ M : ℕ, n + 1 ≤ M → pr n (J M) = pr n (J (n + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have := le_tri M
    rw [J, Finset.sum_range_succ, map_add, map_mul, pr_X_pow n _ (by omega), mul_zero, add_zero]
    exact ih

/-- Jacobi's identity `(x;x)^3 = ∑ (-1)^i (2i+1) x^(i(i+1)/2)`, modulo `x^(n+1)`. -/
lemma jac (n : ℕ) : pr n (P X n) ^ 3 = pr n (J (n + 1)) := by
  rw [← pr_J n (2 * n + 1) (by omega)]
  have h := congrArg (pr n) (star (X : PowerSeries ℤ) X_ne_zero (2 * n))
  rw [map_pow, pr_P n (2 * n) (by omega), map_sum] at h
  rw [show pr n (P X n) ^ 3 = pr n (P X n) ^ 2 * pr n (P X n) from pow_succ _ 2, h,
    Finset.sum_mul, J, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases hin : i ≤ n
  · have g1 := pr_gb n (2 * n + 1 + i) (2 * n - i) (by omega) (by omega)
    have g2 := pr_gb n (2 * n - i) (2 * n + 1 + i) (by omega) (by omega)
    rw [show 2 * n + 1 + i + (2 * n - i) = 2 * (2 * n) + 1 by omega] at g1
    rw [show 2 * n - i + (2 * n + 1 + i) = 2 * (2 * n) + 1 by omega] at g2
    have hc : ((2 * n + 1 + i : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) -
        ((2 * n - i : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) =
        ((2 * i + 1 : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) := by
      rw [← Nat.cast_sub (by omega)]; congr 1; omega
    simp only [map_mul, map_pow, map_neg, map_one, map_sub, map_natCast, mul_assoc, sub_mul,
      g1, g2, mul_one, hc]
    ring
  · have := le_tri i
    simp only [map_mul, pr_X_pow n (i * (i + 1) / 2) (by omega), mul_zero, zero_mul]

end jacobi
end OMA.P355870

-- Reused from the merged Kolberg proof by @LordMike.
open PowerSeries PowerSeries.WithPiTopology Finset
namespace OMA
theorem pe :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) * pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := fun i => by
    simpa [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i+1) : (ZMod 2)⟦X⟧)) (by simp)
  simp_rw [h2]
  exact tprod_one

end OMA

open PowerSeries Finset Filter
namespace OMA.AhlgrenFour
open OMA.P355870

private lemma eulerTrunc (n : ℕ) : pr n (pentagonalSeries ℤ) = pr n (P X n) := by
  rw [pr, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero]
  have ev := Filter.tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  obtain ⟨k,he,hk⟩ := (ev.and (eventually_ge_atTop n)).exists
  change coeff m (P X k) = coeff m (pentagonalSeries ℤ) at he
  rw [← he]
  exact (pr_eq m _ _ (pr_P m k (by omega))).trans (pr_eq m _ _ (pr_P m n (by omega))).symm

private lemma jacobiOutside (n : ℕ) (hn : ∀ i : ℕ, n ≠ i*(i+1)/2) :
    coeff n (pentagonalSeries ℤ ^ 3) = 0 := by
  have he := pr_eq n ((pentagonalSeries ℤ)^3) (J (n+1))
    (by rw [map_pow, eulerTrunc]; exact jac n)
  rw [he, J, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have ce : (-1 : PowerSeries ℤ)^i * ((2*i+1 : ℕ) : PowerSeries ℤ) =
      C ((-1 : ℤ)^i * ((2*i+1 : ℕ) : ℤ)) := by simp
  rw [ce, coeff_C_mul, coeff_X_pow]
  simp [hn i]

private lemma eulerCast : PowerSeries.map (Int.castRingHom (ZMod 2)) (pentagonalSeries ℤ) =
    pentagonalSeries (ZMod 2) := by
  ext n
  rw [coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i,rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]
    simp
  · rw [coeff_pentagonalSeries_eq_zero ℤ h,coeff_pentagonalSeries_eq_zero (ZMod 2) h,map_zero]

private lemma expandTwo (f : PowerSeries (ZMod 2)) : expand 2 (by decide) f = f^2 := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f)
  simpa [ZMod.frobenius_zmod,PowerSeries.expand] using h

theorem fourProduct :
    (expand 4 (by decide) (pentagonalSeries (ZMod 2))) *
      (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) = pentagonalSeries (ZMod 2)^3 := by
  rw [expand_mul 2 (by decide) 2 (by decide),expandTwo,expandTwo]
  have he := OMA.pe
  linear_combination (norm := ring) (pentagonalSeries (ZMod 2))^3 * he

theorem vanishesOutsideTriangles (n : ℕ) (hn : ∀ i : ℕ, n ≠ i*(i+1)/2) :
    coeff n (expand 4 (by decide) (pentagonalSeries (ZMod 2)) *
      (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0 := by
  rw [fourProduct, ← eulerCast, ← map_pow, coeff_map, jacobiOutside n hn, map_zero]

private lemma cubeZero (a : ℕ) (h : ∀ i : ℕ, a ≠ i*(i+1)/2) :
    coeff a (pentagonalSeries (ZMod 2)^3) = 0 := by
  rw [← fourProduct]
  exact vanishesOutsideTriangles a h

private lemma expandFour (f : PowerSeries (ZMod 2)) : expand 4 (by decide) f = f^4 := by
  rw [expand_mul 2 (by decide) 2 (by decide),expandTwo,expandTwo]
  ring

theorem sixteenProduct :
    (expand 16 (by decide) (pentagonalSeries (ZMod 2))) *
      (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
       pentagonalSeries (ZMod 2)^3 * expand 4 (by decide) (pentagonalSeries (ZMod 2)^3) := by
  rw [expand_mul 4 (by decide) 4 (by decide),expandFour,expandFour,expandFour]
  linear_combination (norm := ring) (pentagonalSeries (ZMod 2))^15 * OMA.pe

private lemma triangularSum (i j n : ℕ) (h : n = i*(i+1)/2 + 4*(j*(j+1)/2)) : n%9 ≠ 2 := by
  have hi := tri_two i
  have hj := tri_two j
  have he : (2*i+1)^2 + 4*(2*j+1)^2 = 8*n+5 := by nlinarith
  have impossible : ∀ a b : ZMod 9, a^2+4*b^2 ≠ 3 := by decide
  intro hn
  have hn' : (n : ZMod 9) = 2 := (ZMod.natCast_eq_natCast_iff n 2 9).mpr hn
  have hh := congrArg (fun x : ℕ => (x : ZMod 9)) he
  push_cast at hh
  rw [hn'] at hh
  exact impossible _ _ (hh.trans (by decide))

theorem vanishesTwoModNine (n : ℕ) (hn : n%9 = 2) :
    coeff n (expand 16 (by decide) (pentagonalSeries (ZMod 2)) *
      (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0 := by
  classical
  rw [sixteenProduct,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_eq_zero
  intro a ha
  simp only [coeff_expand]
  split_ifs with hd
  · by_cases h : ∃ i : ℕ, a = i*(i+1)/2
    · obtain ⟨i,hi⟩ := h
      rw [cubeZero ((n-a)/4) (by
        intro j hj
        have hm := Nat.mul_div_cancel' hd
        have hal := Finset.mem_range.mp ha
        exact triangularSum i j n (by omega) hn),mul_zero]
    · push Not at h
      rw [cubeZero a h,zero_mul]
  · exact mul_zero _
end OMA.AhlgrenFour

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R3.H1 :=
  OMA.AhlgrenFour.vanishesTwoModNine
