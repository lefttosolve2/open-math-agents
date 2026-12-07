import OMAStatements.S_oeis_a207386

namespace QDual

open Finset

section
variable {R : Type*} [CommRing R] (b c A a : R) (N : ℕ)

def poc (n : ℕ) : R := ∏ i ∈ range n, (1 - A * b ^ i)

lemma poc_succ (n : ℕ) : poc b A (n + 1) = poc b A n * (1 - A * b ^ n) :=
  prod_range_succ _ _

lemma dual (hbc : b * c = 1) (hA : A * a = 1)
    (hN : ∀ n, N ≤ n → poc b A n = 0) :
    ∑ n ∈ range N, poc b A n = ∑ k ∈ range N, a * c ^ k * poc c a k * poc c c k := by
  let P := poc b A
  let t (i : ℕ) := a * c ^ i
  let F (i m : ℕ) := ∑ k ∈ range m, P (i + k) * (c ^ i) ^ k
  have diff i : t i * (P i - P (i + 1)) = P i := by
    have unit : t i * (A * b ^ i) = 1 := calc
      _ = (A * a) * (b * c) ^ i := by simp [t, mul_pow]; ring
      _ = _ := by simp [hA, hbc]
    dsimp [P]
    rw [poc_succ]
    linear_combination poc b A i * unit
  -- Shift the sum by one index. The term at i + m records the upper endpoint.
  have shift i m : F i m + t i * P (i + m) * (c ^ (i + 1)) ^ m =
      t i * P i - t i * (1 - c ^ (i + 1)) * F (i + 1) m := by
    induction m with
    | zero => simp [F]
    | succ m ih =>
      have h := diff (i + m)
      simp only [t, pow_add] at h
      simp only [F, sum_range_succ, Nat.add_succ, Nat.succ_add, pow_succ (c ^ (i + 1))] at ih ⊢
      simp only [t, pow_succ c i, mul_pow] at ih ⊢
      linear_combination ih - (c ^ i) ^ m * h
  have recurrence i : F i N = t i * P i - t i * (1 - c ^ (i + 1)) * F (i + 1) N := by
    simpa [show P (i + N) = 0 from hN _ (by omega)] using shift i N
  -- These weights make the two successive shifted sums cancel.
  let w : ℕ → R := Nat.rec 1 (fun i v => -v * t i * (1 - c ^ (i + 1)))
  have weight i : w i * P i = poc c a i * poc c c i := by
    induction i with
    | zero => simp [w, P, poc]
    | succ i ih =>
      change (-w i * t i * (1 - c ^ (i + 1))) * P (i + 1) = _
      rw [poc_succ, poc_succ c c, pow_succ c]
      have h := diff i
      dsimp [t] at h ⊢
      linear_combination (1 - c ^ i * c) * (w i * h + (1 - a * c ^ i) * ih)
  have telescope m : F 0 N = (∑ k ∈ range m, t k * poc c a k * poc c c k) + w m * F m N := by
    induction m with
    | zero => simp [w]
    | succ m ih =>
      rw [ih, recurrence m, sum_range_succ]
      change _ = _ + (-w m * t m * (1 - c ^ (m + 1))) * _
      linear_combination t m * weight m
  have last : F N N = 0 := sum_eq_zero fun k _ => by simp [P, hN (N + k) (by omega)]
  simpa [F, t] using (telescope N).trans (by rw [last, mul_zero, add_zero])

open Finset

def factors (x : R) (d m : ℕ) := ∏ k ∈ range m, (1 - x ^ (d * k + 1))

lemma factors_succ (x : R) (d m : ℕ) : factors x d (m + 1) = factors x d m * (1 - x ^ (d * m + 1)) :=
  prod_range_succ _ _

lemma main_ring (p q : R) (hpq : p * q = 1)
    (hp : ∀ d m, N ≤ m → factors p d m = 0) (hq : ∀ d m, N ≤ m → factors q d m = 0) :
    ∑ k ∈ range N, factors p 2 k = ∑ k ∈ range N, (-1) ^ k * factors q 1 k := by
  have odd (x : R) (k : ℕ) : poc (x ^ 2) x k = factors x 2 k := by
    simp [poc, factors, pow_add, pow_mul, mul_comm x]
  rw [← funext (odd p), dual (p ^ 2) (q ^ 2) p q N (by simp [← mul_pow, hpq]) hpq
    (fun k h => by rw [odd, hp _ _ h])]
  -- The odd and even factors together give all factors up to index 2k.
  have pair (k : ℕ) : poc (q ^ 2) q k * poc (q ^ 2) (q ^ 2) k = factors q 1 (2 * k) := by
    induction k with
    | zero => simp [poc, factors]
    | succ k ih =>
      rw [Nat.mul_succ, factors_succ, factors_succ, ← ih]
      simp only [poc, prod_range_succ, one_mul]
      ring
  simp_rw [mul_assoc (q * _), pair]
  -- Pair consecutive terms in the alternating sum.
  have pairs (m : ℕ) : ∑ k ∈ range m, q * (q ^ 2) ^ k * factors q 1 (2 * k) =
      ∑ k ∈ range (2 * m), (-1) ^ k * factors q 1 k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.mul_succ, sum_range_succ, sum_range_succ, factors_succ]
      simp [pow_succ, pow_mul, one_mul]
      ring
  rw [pairs]
  symm
  exact sum_subset (range_mono (by omega)) fun k _ h => by rw [hq _ _ (by simpa using h), mul_zero]
end

end QDual

open QDual Finset PowerSeries OMA.S_oeis_a207386

theorem OMA.solution : type_of% @OMA.S_oeis_a207386.main := by
  intro n
  unfold a
  have hq : constantCoeff q = 1 := by simp [q]
  set p := q⁻¹
  have hp : constantCoeff p = 1 := by simp [p, hq]
  have hpq : p * q = 1 := PowerSeries.inv_mul_cancel _ (by simp [hq])
  have odd (m : ℕ) : p ^ (m ^ 2) * ∏ k ∈ Icc 1 m, (q ^ (2 * k - 1) - 1) = factors p 2 m := by
    induction m with
    | zero => simp [factors]
    | succ m ih =>
      rw [prod_Icc_succ_top (by omega), factors_succ, ← ih, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) by ring, pow_add]
      have h : p ^ (2 * m + 1) * q ^ (2 * m + 1) = 1 := by rw [← mul_pow, hpq, one_pow]
      linear_combination (p ^ (m ^ 2) * ∏ k ∈ Icc 1 m, (q ^ (2 * k - 1) - 1)) * h
  have sign (m : ℕ) : ∏ k ∈ Icc 1 m, (q ^ k - 1) = (-1) ^ m * factors q 1 m := by
    induction m with
    | zero => simp [factors]
    | succ m ih =>
      rw [prod_Icc_succ_top (by omega), ih, factors_succ, pow_succ (-1 : ℚ⟦X⟧), one_mul]
      ring
  simp only [odd, sign]
  -- Modulo this power of X, the products vanish once they have more than n factors.
  let π := Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)})
  have vanish (x : ℚ⟦X⟧) (hx : constantCoeff x = 1) (d m : ℕ) (hm : n + 1 ≤ m) :
      factors (π x) d m = 0 := by
    suffices π (factors x d m) = 0 by simpa [factors] using this
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    refine (pow_dvd_pow X hm).trans ?_
    simpa [factors] using prod_dvd_prod_of_dvd (s := range m) (fun _ => (X : ℚ⟦X⟧))
      (fun i => 1 - x ^ (d * i + 1)) (fun i _ => by rw [X_dvd_iff]; simp [hx])
  have eqn := main_ring (n + 1) (π p) (π q) (by simp [← map_mul, hpq]) (vanish p hp) (vanish q hq)
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine (X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (show π _ = π _ from ?_)))) n (Nat.lt_succ_self n)
  simpa [factors] using eqn
