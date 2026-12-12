import OMAReductions.R_oeis_a002383_R1

-- Credit: @para1lel
namespace OMA.R_oeis_a002383_R1_H2_R2

/-!
For a collision between lengths 2d+1 and 2h+1, with d > h ≥ 2, we prove
b < 2^(128h) without any primality assumption. This leaves finitely many
curves for each h. The longer exponent has been eliminated. The two open
families allow x to be any multiple of b with the same prime factors.

The dyadic approximations in notes #2396184 (@rdrd111) and #684721
(@aryamthecodebreaker) motivate comparing square roots. When d < 3h the two
truncations have different 2-adic valuations. For d ≥ 3h we use an integral
Padé form of denominator degree floor((2d+h)/(3h)). Its error is smaller
than the first omitted short-side term, which has size comparable to 1/c
up to factors depending only on h. This extends the length-five construction
in PR #266489 to arbitrary shorter lengths, with either sign of the error.
-/

open Finset

/-- Exponent residue one, giving a twist by the base itself. -/
def H1 : Prop := ∀ h b c p x : ℕ, 2 ≤ h → (2*h+1).Prime → 2 ≤ b → b < 2^(128*h) →
  ¬ IsSquare b → b < c → p.Prime → p*(c+1) = c^(2*h+1)+1 →
  b ∣ x → x.primeFactors = b.primeFactors →
  (b-1)*p+1 = b*x^(2*h) → ∃ k : ℕ, p = k^2+k+1

/-- All other invertible exponent residues modulo twice the half-length. -/
def H2 : Prop := ∀ h b c p x i : ℕ, 2 ≤ h → (2*h+1).Prime → 2 ≤ b → b < 2^(128*h) →
  ¬ IsSquare b → b < c → p.Prime → p*(c+1) = c^(2*h+1)+1 →
  b ∣ x → x.primeFactors = b.primeFactors → 3 ≤ i → i < 2*h → i.Coprime (2*h) →
  (b-1)*p+1 = b^i*x^(2*h) → ∃ k : ℕ, p = k^2+k+1

-- Adapted from @thomasharvey94, proofs/mo-40465.lean, SignedPath.convolution
-- and SignedPath.sum_term. Absolute convergence also handles negative inputs.
open PowerSeries in
lemma bin_series (r : ℝ) (hr : 4 * |r| < 1) :
    Summable (fun n : ℕ => (n.centralBinom:ℝ)*r^n) ∧
    (∑' n : ℕ, (n.centralBinom:ℝ)*r^n)^2 = (1-4*r)⁻¹ := by
  let central : PowerSeries ℚ := PowerSeries.mk fun n => (n.centralBinom : ℚ)
  
  have differential : derivative ℚ central =
      C 4 * (derivative ℚ central * X) + C 2 * central := by
    ext n
    rw [map_add,coeff_C_mul,coeff_C_mul,coeff_derivative]
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, mul_zero]
      norm_num [central, coeff_mk, Nat.centralBinom]
    | succ n =>
      have h : ((n+1:ℕ)+1 : ℚ) * (((n+1)+1).centralBinom : ℚ) =
          2 * (2*(n+1:ℕ)+1 : ℚ) * ((n+1).centralBinom : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ (n+1)
      rw [show coeff (n+1) (derivative ℚ central * X) = coeff n (derivative ℚ central) by simp, coeff_derivative]
      simp only [central,coeff_mk,Nat.cast_add,Nat.cast_one] at *
      linarith
  
  have central_algebraic : (1-C 4*X)*central^2 = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz,derivative_pow,map_sub,derivative_one,Derivation.leibniz,
        derivative_C,derivative_X]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul, mul_zero,
        add_zero, mul_one, zero_sub]
      have h := differential
      have hc : (C (4:ℚ) : PowerSeries ℚ) = 4 := map_natCast _ 4
      have hb : (C (2:ℚ) : PowerSeries ℚ) = 2 := map_natCast _ 2
      rw [hc,hb] at h
      rw [hc]
      linear_combination (2*central) * h
    · simp [central,constantCoeff_mk, Nat.centralBinom]
  have coeff_square (n : ℕ) : coeff n (central^2) = (4:ℚ)^n := by
    induction n with
    | zero => norm_num [central,coeff_zero_eq_constantCoeff_apply,constantCoeff_mk,Nat.centralBinom]
    | succ n ih =>
      have h := congrArg (coeff (R:=ℚ) (n+1)) central_algebraic
      rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul] at h
      have shift : coeff (n+1) (X*central^2) = coeff n (central^2) := by simp
      rw [shift,ih, coeff_one] at h
      simp only [Nat.add_one_ne_zero,if_false] at h
      rw [pow_succ (4:ℚ) n]
      linarith
  
  have convolution (n : ℕ) :
      ∑ z ∈ antidiagonal n, (z.1.centralBinom : ℝ)*z.2.centralBinom = 4^n := by
    have h := coeff_square n
    rw [pow_two,coeff_mul] at h
    simp only [central,coeff_mk] at h
    exact_mod_cast h
  have hs : Summable (fun n : ℕ => (n.centralBinom:ℝ)*r^n) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_pow]
    gcongr
    exact_mod_cast Nat.centralBinom_le_four_pow n
  refine ⟨hs,?_⟩
  rw [pow_two,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs.norm hs.norm]
  calc
    _ = ∑' n, (4*r)^n := by
      apply tsum_congr
      intro n
      rw [mul_pow,← convolution n,Finset.sum_mul]
      apply sum_congr rfl
      intro z hz
      have he : z.1+z.2=n := mem_antidiagonal.mp hz
      rw [← he,pow_add]
      ring
    _ = _ := tsum_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; exact hr)
lemma split_pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2*m), f j = (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2*i)), sum_range_succ (fun i => f (2*i+1))]
    ring

lemma clear_powers (b N M : ℕ) (y : ℝ) (hy : (b:ℝ)*y^2 = b-1)
    (w : ℕ → ℝ) (hw : ∀ i ≤ M, ∃ z : ℤ, w i = (z : ℝ))
    (hz : ∀ i ≤ M, N < i → w i = 0) :
    ∃ z : ℤ, (b:ℝ)^N * (∑ i ∈ range (M+1), w i * (y^2)^i) = z := by
  rw [mul_sum]
  have he (i : ℕ) (hi : i ∈ range (M+1)) :
      ∃ z : ℤ, (b:ℝ)^N * (w i * (y^2)^i) = z := by
    have hle : i ≤ M := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases h : i ≤ N
    · obtain ⟨z, hz'⟩ := hw i hle
      refine ⟨(b:ℤ)^(N-i) * z * ((b:ℤ)-1)^i, ?_⟩
      push_cast
      have hpow : (b:ℝ)^N = (b:ℝ)^(N-i)*(b:ℝ)^i := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [hz', ← hy, mul_pow, hpow]
      ring
    · exact ⟨0, by rw [hz i hle (by omega)]; simp⟩
  choose! f hf using he
  exact ⟨∑ i ∈ range (M+1), f i, by rw [Int.cast_sum]; exact sum_congr rfl hf⟩

set_option maxHeartbeats 2400000 in
/-- With M=d+n, take the alternating binomial coefficients of order 2M+1
weighted by 4^d times the generalized binomial coefficient (M-j/2 choose d).
The even part stops at index 2n. At y=1 the first 2M+1-d moments vanish. -/
lemma approx (D N B : ℕ) (hN : 3*N ≤ D+1) (T W : ℤ)
    (Y : ℝ) (hY : 0 ≤ Y) (hY1 : Y ≤ 1) (hY2 : (B:ℝ)*Y^2 = B-1) :
    ∃ (z : ℤ) (Q g : ℝ), 1 ≤ Q ∧ Q ≤ 2^(6*D+2) ∧
      |g| ≤ 2^(9*D+4) * (1-Y)^(2*(D+N)+1-D) ∧
      (z:ℝ)*Y = (B:ℝ)^N * (Q * ((T:ℝ)*Y - W*(B:ℝ)^D) + W*(B:ℝ)^D * g) := by
  let ker (d : ℕ) (x : ℝ) : ℝ :=
    (2:ℝ)^d / (d.factorial : ℝ) * ∏ i ∈ range d, (x - 2*(i:ℝ))

  let wt (d M j : ℕ) : ℝ :=
    ((2*M+1).choose j : ℝ) * ker d (2*(M:ℝ) - j)

  let gap (d M : ℕ) (y : ℝ) : ℝ :=
    ∑ j ∈ range (2*M+2), wt d M j * (-y)^j
  have ker_zero_order (x : ℝ) : ker 0 x = 1 := by
    change (2:ℝ)^0 / (Nat.factorial 0 : ℝ) * ∏ i ∈ range 0, (x - 2*(i:ℝ)) = 1
    simp

  have ker_succ_mul (d : ℕ) (x : ℝ) :
      ((d:ℝ)+1) * ker (d+1) x = 2 * (x - 2*d) * ker d x := by
    change ((d:ℝ)+1) * ((2:ℝ)^(d+1) / ((d+1).factorial : ℝ) *
      ∏ i ∈ range (d+1), (x - 2*(i:ℝ))) =
      2 * (x - 2*d) * ((2:ℝ)^d / (d.factorial : ℝ) * ∏ i ∈ range d, (x - 2*(i:ℝ)))
    rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp

  have ker_pascal (d : ℕ) (x : ℝ) :
      ker (d+1) (x+2) = ker (d+1) x + 4 * ker d x := by
    apply mul_left_cancel₀ (show (d:ℝ)+1 ≠ 0 by positivity)
    rw [mul_add, ker_succ_mul d x]
    change ((d:ℝ)+1) * ((2:ℝ)^(d+1) / ((d+1).factorial : ℝ) *
      ∏ i ∈ range (d+1), (x + 2 - 2*(i:ℝ))) = _
    have hs : (∏ i ∈ range d, (x + 2 - 2*((i+1:ℕ):ℝ))) =
        ∏ i ∈ range d, (x - 2*(i:ℝ)) := by
      apply prod_congr rfl
      intro i _
      push_cast
      ring
    rw [prod_range_succ', hs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, mul_zero, sub_zero, pow_succ]
    change _ = 2 * (x - 2*d) * ((2:ℝ)^d / (d.factorial : ℝ) * ∏ i ∈ range d, (x - 2*(i:ℝ))) +
      ((d:ℝ)+1) * (4 * ((2:ℝ)^d / (d.factorial : ℝ) * ∏ i ∈ range d, (x - 2*(i:ℝ))))
    field_simp
    ring

  have ker_neg_one (d : ℕ) : ker d (-1) = (-1:ℝ)^d * d.centralBinom := by
    induction d with
    | zero => simp [ker_zero_order, Nat.centralBinom_zero]
    | succ d ih =>
      have hc : ((d:ℝ)+1) * (d+1).centralBinom = 2 * (2*(d:ℝ)+1) * d.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ d
      apply mul_left_cancel₀ (show (d:ℝ)+1 ≠ 0 by positivity)
      rw [ker_succ_mul, ih, mul_left_comm ((d:ℝ)+1), hc, pow_succ]
      ring

  have ker_even (d n : ℕ) : ker d (2*(n:ℝ)) = 4^d * (n.choose d : ℝ) := by
    induction n generalizing d with
    | zero =>
      cases d with
      | zero => simp [ker_zero_order]
      | succ d =>
        change (2:ℝ)^(d+1) / ((d+1).factorial : ℝ) *
          (∏ i ∈ range (d+1), (2*((0:ℕ):ℝ) - 2*(i:ℝ))) = _
        rw [prod_range_succ']
        simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos d)]
    | succ n ih =>
      cases d with
      | zero => simp [ker_zero_order]
      | succ d =>
        rw [Nat.cast_succ, mul_add, mul_one, ker_pascal, ih, ih, Nat.choose_succ_succ,
          Nat.cast_add, pow_succ]
        ring

  have wt_even (d M i : ℕ) (hi : i ≤ M) :
      wt d M (2*i) = ((2*M+1).choose (2*i) : ℝ) * 4^d * ((M-i).choose d : ℝ) := by
    change ((2*M+1).choose (2*i) : ℝ) * ker d (2*(M:ℝ) - ((2*i:ℕ):ℝ)) = _
    rw [show 2*(M:ℝ) - ((2*i:ℕ):ℝ) = 2*((M-i:ℕ):ℝ) by rw [Nat.cast_sub hi]; push_cast; ring,
      ker_even, mul_assoc]

  have ker_int_bound (d M j : ℕ) (hj : j ≤ 2*M+1) :
      ∃ z : ℤ, ker d (2*(M:ℝ) - j) = (z : ℝ) ∧
        |ker d (2*(M:ℝ) - j)| ≤ (4:ℝ)^d * 2^M := by
    induction M using Nat.strong_induction_on generalizing d j with
    | h M ih =>
      by_cases hzero : j = 2*M
      · have hx : 2*(M:ℝ) - j = 2*((0:ℕ):ℝ) := by rw [hzero]; push_cast; ring
        rw [hx, ker_even]
        refine ⟨(4:ℤ)^d * (Nat.choose 0 d : ℤ), by push_cast; rfl, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (Nat.choose_le_two_pow 0 d).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le M))
      by_cases hneg : j = 2*M+1
      · have hx : 2*(M:ℝ) - j = -1 := by rw [hneg]; push_cast; ring
        rw [hx, ker_neg_one]
        refine ⟨(-1:ℤ)^d * d.centralBinom, by push_cast; rfl, ?_⟩
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
        calc
          _ ≤ (4:ℝ)^d := by exact_mod_cast Nat.centralBinom_le_four_pow d
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      cases M with
      | zero => omega
      | succ M =>
        cases d with
        | zero =>
          rw [ker_zero_order]
          exact ⟨1, by simp, by simpa using one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := M+1)⟩
        | succ d =>
          have hj' : j ≤ 2*M+1 := by omega
          obtain ⟨u, hu, bu⟩ := ih M (Nat.lt_succ_self _) (d+1) j hj'
          obtain ⟨v, hv, bv⟩ := ih M (Nat.lt_succ_self _) d j hj'
          rw [show 2*((M.succ:ℕ):ℝ) - j = 2*(M:ℝ) - j + 2 by push_cast; ring, ker_pascal]
          refine ⟨u + 4*v, by rw [hu, hv]; push_cast; rfl, ?_⟩
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (4:ℝ) _, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
          exact (add_le_add bu (mul_le_mul_of_nonneg_left bv (by norm_num : (0:ℝ) ≤ 4))).trans
            (by rw [pow_succ, pow_succ (2:ℝ)]; ring_nf; exact le_rfl)

  have wt_int (d M j : ℕ) (hj : j ≤ 2*M+1) : ∃ z : ℤ, wt d M j = (z : ℝ) := by
    obtain ⟨z, hz, _⟩ := ker_int_bound d M j hj
    refine ⟨((2*M+1).choose j : ℤ) * z, ?_⟩
    change ((2*M+1).choose j : ℝ) * ker d (2*(M:ℝ) - j) = _
    rw [hz, Int.cast_mul, Int.cast_natCast]

  have wt_mass (d M : ℕ) (hm : 3*M ≤ 4*d+1) :
      ∑ j ∈ range (2*M+2), |wt d M j| ≤ (2:ℝ)^(6*d+2) := by
    calc
      _ ≤ ∑ j ∈ range (2*M+2), ((2*M+1).choose j : ℝ) * ((4:ℝ)^d * 2^M) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨_, _, hb⟩ := ker_int_bound d M j (Nat.le_of_lt_succ (mem_range.mp hj))
        change |((2*M+1).choose j : ℝ) * ker d (2*(M:ℝ) - j)| ≤ _
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2*M+1).choose j : ℝ))]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2:ℝ)^(2*M+1) * (4^d * 2^M) := by
        rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

  have gap_moment_zero (d M k : ℕ) (hk : k+d < 2*M+1) :
      ∑ j ∈ range (2*M+2), wt d M j * (-1:ℝ)^j * (j.choose k : ℝ) = 0 := by
    let L := 2*M+1
    let Q (i : ℕ) : Polynomial ℝ :=
      Polynomial.C (2*(M:ℝ)) - Polynomial.X - Polynomial.C (2*(i:ℝ))
    let P : Polynomial ℝ := Polynomial.C ((2:ℝ)^d / (d.factorial : ℝ)) *
      (∏ i ∈ range d, Q i) * descPochhammer ℝ k
    have hQ : (∏ i ∈ range d, Q i).natDegree ≤ d := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range d, 1 := by
          refine sum_le_sum fun i _ => ?_
          unfold Q
          apply (Polynomial.natDegree_sub_le _ _).trans
          refine max_le ((Polynomial.natDegree_sub_le _ _).trans ?_) ?_ <;>
            simp only [Polynomial.natDegree_C, Polynomial.natDegree_X] <;> decide
        _ = d := by simp
    have hdeg : P.natDegree < L := by
      unfold P
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      refine lt_of_le_of_lt (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
      rw [Polynomial.natDegree_C, descPochhammer_natDegree]
      omega
    have heval (j : ℕ) : Polynomial.eval (j:ℝ) P =
        ker d (2*(M:ℝ) - j) * ((k.factorial:ℝ) * (j.choose k:ℝ)) := by
      simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      rfl
    have hzero := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
    rw [fwdDiff_iter_eq_sum_shift] at hzero
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add, Pi.zero_apply] at hzero
    apply mul_left_cancel₀ (show (-1:ℝ)^L * (k.factorial:ℝ) ≠ 0 by
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero k))
    rw [mul_zero, mul_sum]
    refine Eq.trans (sum_congr rfl ?_) hzero
    intro j hj
    have hjL : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj)
    have hs : (-1:ℝ)^L * (-1:ℝ)^j = (-1:ℝ)^(L-j) := by
      calc
        _ = ((-1:ℝ)^(L-j) * (-1:ℝ)^j) * (-1:ℝ)^j := by
          rw [← pow_add _ (L-j) j, Nat.sub_add_cancel hjL]
        _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
    rw [heval, ← hs, show wt d M j = (L.choose j : ℝ) * ker d (2*(M:ℝ) - j) from rfl]
    ring

  have gap_expand (d M : ℕ) (y : ℝ) :
      gap d M y = ∑ k ∈ range (2*M+2),
        (∑ j ∈ range (2*M+2), wt d M j * (-1:ℝ)^j * (j.choose k:ℝ)) * (y-1)^k := by
    simp only [sum_mul]
    rw [sum_comm]
    change (∑ j ∈ range (2*M+2), wt d M j * (-y)^j) = _
    refine sum_congr rfl ?_
    intro j hj
    have hexp : y^j = ∑ k ∈ range (2*M+2), (y-1)^k * (j.choose k:ℝ) := by
      calc
        y^j = (y-1+1)^j := by rw [sub_add_cancel]
        _ = ∑ k ∈ range (j+1), (y-1)^k * (j.choose k:ℝ) := by
          simp only [add_pow, one_pow, mul_one]
        _ = _ := by
          refine sum_subset (range_mono (mem_range.mp hj)) ?_
          intro k _ hk
          have hjk : j < k := by simp only [mem_range] at hk; omega
          rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, mul_zero]
    rw [neg_pow, hexp, ← mul_assoc, mul_sum]
    exact sum_congr rfl fun k _ => by ring

  have gap_bound (d M : ℕ) (_hlo : d ≤ M) (hm : 3*M ≤ 4*d+1) (y : ℝ)
      (hy : 0 ≤ y) (hy1 : y ≤ 1)
      (hw : ∑ j ∈ range (2*M+2), |wt d M j| ≤ (2:ℝ)^(6*d+2)) :
      |gap d M y| ≤ (2:ℝ)^(9*d+4) * (1-y)^(2*M+1-d) := by
    let L := 2*M+1
    have hpos : 0 ≤ 1-y := sub_nonneg.mpr hy1
    have hs (j : ℕ) (hj : j ≤ L) : ∑ k ∈ range (L+1), (j.choose k:ℝ) ≤ (2:ℝ)^L := by
      rw [← Nat.cast_sum]
      have he : ∑ k ∈ range (L+1), j.choose k = 2^j := by
        rw [← Nat.sum_range_choose, eq_comm]
        refine sum_subset (range_mono (by omega)) ?_
        intro k _ hk
        simp only [mem_range] at hk
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [he, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hj
    rw [gap_expand]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k ∈ range (L+1), (∑ j ∈ range (L+1), |wt d M j| * (j.choose k : ℝ)) * (1-y)^(L-d) := by
        apply sum_le_sum
        intro k _
        by_cases hk : k < L-d
        · have hdeg : k+d < L := by unfold L at *; omega
          rw [gap_moment_zero d M k hdeg, zero_mul, abs_zero]
          positivity
        rw [abs_mul, abs_pow, abs_sub_comm y, abs_of_nonneg hpos]
        refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans ?_)
          (pow_le_pow_of_le_one hpos (sub_le_self _ hy) (le_of_not_gt hk)) (by positivity) (by positivity)
        exact sum_le_sum fun j _ => by rw [abs_mul, abs_mul, abs_neg_one_pow, mul_one,
          abs_of_nonneg (show 0 ≤ (j.choose k:ℝ) by positivity)]
      _ ≤ _ := by
        rw [← sum_mul, sum_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ ∑ j ∈ range (L+1), |wt d M j| * (2:ℝ)^L := by
            refine sum_le_sum fun j hj => ?_
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hs j (Nat.le_of_lt_succ (mem_range.mp hj))) (abs_nonneg _)
          _ ≤ (2:ℝ)^(6*d+2) * 2^L := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hw (by positivity)
          _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold L; omega)
  have lattice (d n b : ℕ) (t W : ℤ)
      (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hy2 : (b:ℝ)*y^2 = b-1)
      (hint : ∀ j ≤ 2*(d+n)+1, ∃ z : ℤ, wt d (d+n) j = (z : ℝ))
      (heven : ∀ i ≤ d+n, wt d (d+n) (2*i) =
        ((2*(d+n)+1).choose (2*i) : ℝ) * 4^d * ((d+n-i).choose d : ℝ))
      (hw : ∑ j ∈ range (2*(d+n)+2), |wt d (d+n) j| ≤ (2:ℝ)^(6*d+2)) :
      ∃ (z : ℤ) (Q : ℝ), 1 ≤ Q ∧ Q ≤ 2^(6*d+2) ∧
        (z:ℝ)*y = (b:ℝ)^n * (Q * ((t:ℝ)*y - W*(b:ℝ)^d) + W*(b:ℝ)^d * gap d (d+n) y) := by
    let M := d+n
    let Q := ∑ i ∈ range (M+1), wt d M (2*i) * (y^2)^i
    let P := ∑ i ∈ range (M+1), wt d M (2*i+1) * (y^2)^i
    have hg : gap d M y = Q - y*P := by
      unfold gap Q P
      rw [show 2*M+2 = 2*(M+1) by omega, split_pairs, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · apply sum_congr rfl
        intro i _
        rw [pow_mul, neg_sq]
      · apply sum_congr rfl
        intro i _
        rw [pow_succ, pow_mul, neg_sq]
        ring
    obtain ⟨q, hq⟩ : ∃ z : ℤ, (b:ℝ)^n * Q = z := by
      apply clear_powers b n M y hy2 (fun i => wt d M (2*i)) (fun i hi => hint _ (by omega))
      intro i hi hni
      rw [heven i hi, Nat.choose_eq_zero_of_lt (show d+n-i < d by omega)]
      simp
    obtain ⟨p, hp⟩ : ∃ z : ℤ, (b:ℝ)^M * P = z :=
      clear_powers b M M y hy2 (fun i => wt d M (2*i+1)) (fun i hi => hint _ (by omega))
        (fun i hi him => by omega)
    refine ⟨t*q-W*p, Q, ?_, ?_, ?_⟩
    · have h0 : 1 ≤ wt d M (2*0) * (y^2)^0 := by
        rw [heven 0 (by omega), pow_zero, mul_one, Nat.sub_zero]
        have h : 1 ≤ (↑((d+n).choose d) : ℝ) := by exact_mod_cast Nat.choose_pos (show d ≤ d+n by omega)
        simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=d)) h
      refine h0.trans (single_le_sum (f := fun i => wt d M (2*i) * (y^2)^i) ?_
        (mem_range.mpr (Nat.zero_lt_succ M)))
      intro i hi
      rw [heven i (Nat.le_of_lt_succ (mem_range.mp hi))]
      positivity
    · refine le_trans ?_ hw
      rw [show 2*(d+n)+2 = 2*(M+1) by omega, split_pairs]
      apply le_add_of_le_of_nonneg _ (sum_nonneg fun i _ => abs_nonneg _)
      apply sum_le_sum
      intro i _
      simpa only [mul_one] using mul_le_mul (le_abs_self (wt d M (2*i)))
        (pow_le_one₀ (sq_nonneg y) (pow_le_one₀ hy hy1) (n:=i)) (by positivity) (abs_nonneg _)
    · push_cast
      change _ = _ * (_ + _ * gap d M y)
      rw [← hq, ← hp, hg, show M = d+n from rfl, pow_add]
      ring
  have hM : 3*(D+N) ≤ 4*D+1 := by omega
  have hw := wt_mass D (D+N) hM
  obtain ⟨z, Q, hQ, hQ', hz⟩ := lattice D N B T W Y hY hY1 hY2
    (wt_int D (D+N)) (wt_even D (D+N)) hw
  exact ⟨z, Q, gap D (D+N) Y, hQ, hQ', gap_bound D (D+N) (by omega) hM Y hY hY1 hw, hz⟩
lemma comparison38 (h : ℕ) (hh : 2 ≤ h) (b c P B t y : ℝ)
    (hb : 2^(128*h) ≤ b) (hc : 0 < c) (hcB : c ≤ 2*B) (hB : 0 < B)
    (hP : 0 ≤ P) (hy : 1/2 ≤ y) (hy' : y ≤ 1)
    (he : b*(B^2 - (P*y)^2) = 1)
    (ht : 1 ≤ c*|t-4^h*P|) (ht' : c*|t-4^h*P| ≤ 4^(h+2)) :
    1 ≤ c*|4*t*y-4^(h+1)*B| ∧ c*|4*t*y-4^(h+1)*B| ≤ 2^(2*h+7) := by
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hy0 : 0 ≤ y := by linarith
  have hδ : 0 ≤ B-P*y := by
    have h : 0 ≤ B^2 - (P*y)^2 := nonneg_of_mul_nonneg_right (by linarith only [he]) hb0
    exact sub_nonneg.mpr (le_of_sq_le_sq (by linarith) hB.le)
  have hsmall : c*|4^h*(P*y-B)| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^h), abs_sub_comm, abs_of_nonneg hδ]
    have hb' : 8 * (4:ℝ)^h ≤ b := by
      rw [show (8:ℝ)=2^3 by norm_num, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
      exact (pow_le_pow_right₀ (by norm_num) (by omega : 3+2*h ≤ 128*h)).trans hb
    have hu : c*(4*(4:ℝ)^h) ≤ b*(B+P*y) := by
      calc
        _ ≤ 2*B*(4*4^h) := by gcongr
        _ = 8*4^h * B := by ring
        _ ≤ b*(B+P*y) := mul_le_mul hb' (le_add_of_nonneg_right (by positivity)) hB.le hb0.le
    linarith only [mul_le_mul_of_nonneg_right hu hδ, he]
  have hl : 1/2 ≤ c*|(t-4^h*P)*y| := by
    rw [abs_mul, abs_of_nonneg hy0, ← mul_assoc]
    simpa using mul_le_mul ht hy (by linarith) (by positivity)
  have hu : c*|(t-4^h*P)*y| ≤ 4^(h+2) := by
    rw [abs_mul, abs_of_nonneg hy0, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hy').trans ht'
  rw [show 4*t*y - 4^(h+1)*B = 4*((t-4^h*P)*y + 4^h*(P*y-B)) by rw [pow_succ]; ring,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  constructor
  · have h := abs_sub_abs_le_abs_sub ((t-4^h*P)*y) (-(4^h*(P*y-B)))
    rw [abs_neg, sub_neg_eq_add] at h
    linarith only [mul_le_mul_of_nonneg_left h hc.le, hl, hsmall]
  · have htri := abs_add_le ((t-4^h*P)*y) (4^h*(P*y-B))
    rw [show 2*h+7=2*(h+2)+3 by omega, pow_add (2:ℝ) (2*(h+2)) 3,
      pow_mul (2:ℝ) 2 (h+2), show (2:ℝ)^2 = 4 by norm_num]
    linarith only [mul_le_mul_of_nonneg_left htri hc.le, hu, hsmall,
      one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=h+2)]
lemma margins38 (d h n : ℕ) (hh : 2 ≤ h) (hd : 3*h ≤ d) (hn : n = (2*d+h)/(3*h))
    (b c : ℝ) (hb : 2^(128*h) ≤ b) (hc : 0 < c) (hlo : b^d ≤ c^h) (hhi : c^h ≤ 2*b^d) :
    3*n ≤ d+1 ∧ 2^(12*d+10)*c < b^(2*n+1) ∧ 2^(12*d+10)*b^n < c := by
  have hh' : 0 < h := by omega
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hfloor : 3*(n*h) ≤ 2*d+h := by
    rw [show 3*(n*h) = n*(3*h) by ring, hn]
    exact Nat.div_mul_le_self _ _
  have hceil : 2*d+h < 3*(n*h)+3*h := by
    rw [show 3*(n*h)+3*h = (n+1)*(3*h) by ring]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*h)).mp
    omega
  have gap (a k l : ℕ) (ha : a ≤ (12*d+11)*h) (hkl : 12*d+11 + 128*k < 128*l) :
      (2:ℝ)^a * b^k < b^l := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ l by omega)
    rw [pow_add, mul_comm (b^k)]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hb m)
    rw [← pow_mul, mul_right_comm 128 h m]
    exact pow_lt_pow_right₀ (by norm_num) (ha.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hh'))
  have root (x y : ℝ) (hy : 0 ≤ y) (p : x^h < y^h) : x < y :=
    lt_of_not_ge fun he => p.not_ge (pow_le_pow_left₀ hy he h)
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hh'
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    have hdh : 2*d ≤ d*h := by rw [mul_comm 2]; exact Nat.mul_le_mul_left d hh
    omega
  · apply root _ _ (by positivity)
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc
      _ ≤ (2:ℝ)^((12*d+10)*h) * (2*b^d) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (2:ℝ)^((12*d+10)*h+1) * b^d := by rw [pow_succ, mul_assoc]
      _ < b^((2*n+1)*h) := by
        apply gap
        · simp only [Nat.add_mul]; omega
        · rw [show (2*n+1)*h = 2*(n*h)+h by ring]
          omega
  · apply root _ _ hc.le
    rw [mul_pow, ← pow_mul, ← pow_mul]
    refine lt_of_lt_of_le (gap _ _ _ ?_ ?_) hlo
    · simp only [Nat.add_mul]; omega
    · omega
lemma small_rem (d h n : ℕ) (hd : 3*h ≤ d) (b c y g : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hy : y ≤ 1) (hby : b * (1-y) ≤ 1) (hm : 2^(12*d+10)*c < b^(2*n+1))
    (hg : |g| ≤ 2^(9*d+4) * (1-y)^(2*(d+n)+1-d)) : |c * (4^(h+1)*b^d*g)| < 1 := by
  have hw : |g| * b^(d+(2*n+1)) ≤ 2^(9*d+4) := by
    rw [show 2*(d+n)+1-d = d+(2*n+1) by omega] at hg
    refine (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ b^(d+(2*n+1)))).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (1-y)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (mul_nonneg hb.le (by linarith)) hby)
  rw [abs_mul, abs_of_pos hc, abs_mul, abs_of_pos (by positivity : 0 < 4^(h+1)*b^d)]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ b^(2*n+1))
  rw [one_mul]
  calc
    _ = (4^(h+1)*(|g| * b^(d+(2*n+1))))*c := by rw [pow_add b d]; ring
    _ ≤ 4^(h+1)*2^(9*d+4)*c := by gcongr
    _ ≤ 2^(12*d+10)*c := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hc.le
    _ < _ := hm

lemma no_small_form (d h n : ℕ) (hh : 2 ≤ h) (hd : 3*h ≤ d) (b c y u v Q : ℝ) (z : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hy : 1/2 ≤ y) (hm : 2^(12*d+10)*b^n < c)
    (hu : 1 ≤ c*|u|) (hu' : c*|u| ≤ 2^(2*h+7)) (hv : |c*v| < 1)
    (hQ : 1 ≤ Q) (hQ' : Q ≤ 2^(6*d+2)) (hz : (z:ℝ)*y = b^n * (Q*u+v)) : False := by
  have hcQ : |c*(Q*u)| = Q * (c*|u|) := by
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (show 0 ≤ Q by linarith)]; ring
  have hQ1 : 1 ≤ |c*(Q*u)| := by rw [hcQ]; exact one_le_mul_of_one_le_of_one_le hQ hu
  have hne : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul] at hz
    have hzero := (mul_eq_zero.mp hz.symm).resolve_left (by positivity)
    rw [show Q*u = -v by linarith only [hzero], mul_neg, abs_neg] at hQ1
    linarith
  have hz1 : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have he : |(z:ℝ)| * y*c = b^n * |c*(Q*u)+c*v| := by
    have h := congrArg (fun x : ℝ => |x*c|) hz
    rw [abs_mul _ c, abs_mul, abs_of_pos hc, abs_of_nonneg (show 0 ≤ y by linarith),
      mul_assoc (b^n), abs_mul (b^n), abs_of_pos (pow_pos hb n), mul_comm (Q*u+v) c, mul_add c] at h
    exact h
  have hq : |c*(Q*u)| ≤ 2^(12*d+8) := by
    rw [hcQ]
    apply (mul_le_mul hQ' hu' (by positivity) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hv' : |c*(Q*u)+c*v| ≤ 2^(12*d+9) := by
    apply (abs_add_le _ _).trans
    rw [pow_succ (2:ℝ) (12*d+8)]
    linarith only [hq, hQ1, hv]
  have hl : 1/2 ≤ |(z:ℝ)| * y := by simpa using mul_le_mul hz1 hy (by norm_num) (by positivity)
  rw [pow_succ (2:ℝ) (12*d+9)] at hm
  linarith only [he, mul_le_mul_of_nonneg_left hv' (pow_pos hb n).le,
    mul_le_mul_of_nonneg_right hl hc.le, hm]
lemma growth38 (d h b c p : ℕ) (hh : 2 ≤ h) (hd : h < d) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hs : (∑ i ∈ range (2*d+1), b^i) = p) (he : p*(c+1) = c^(2*h+1)+1) :
    b < c ∧ (b:ℝ)^d ≤ (c:ℝ)^h ∧ (c:ℝ)^h ≤ 2*(b:ℝ)^d ∧
    ((b:ℝ)-1)*p+1 = (b:ℝ)^(2*d+1) := by
  have hp : (b-1)*p+1 = b^(2*d+1) := by
    rw [mul_comm, ← hs, geom_sum_mul_of_one_le (by omega : 1 ≤ b),
      Nat.sub_add_cancel (one_le_pow₀ (by omega : 1 ≤ b))]
  have hl : b^(2*d) ≤ p := by
    rw [← hs]
    exact single_le_sum (f := fun i => b^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hu : p ≤ c^(2*h) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < c+1)
    rw [he, pow_succ, mul_add, mul_one]
    exact Nat.add_le_add_left (one_le_pow₀ (by omega : 1 ≤ c)) _
  have hbc : b < c := by
    by_contra! hle
    exact (Nat.pow_lt_pow_right (by omega : 1 < b) (show 2*h < 2*d by omega)).not_ge
      (hl.trans (hu.trans (Nat.pow_le_pow_left hle _)))
  have hlo : b^d ≤ c^h := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, mul_comm d, mul_comm h]
    exact hl.trans hu
  have hu' : p ≤ 2*b^(2*d) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b-1)
    rw [pow_succ, mul_comm _ b] at hp
    rw [← mul_assoc]
    exact (show (b-1)*p ≤ b*b^(2*d) by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have hl' : c^(2*h) ≤ 2*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < c)
    rw [pow_succ] at he
    calc
      _ ≤ p*(c+1) := by omega
      _ ≤ p*(2*c) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hhi : c^h ≤ 2*b^d := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d, mul_comm h]
    omega
  refine ⟨hbc, by exact_mod_cast hlo, by exact_mod_cast hhi, ?_⟩
  have hx := congrArg (fun x : ℕ => (x:ℝ)) hp
  push_cast [Nat.cast_sub (by omega : 1 ≤ b)] at hx
  exact hx

lemma near38 (d h b c : ℕ) (hd : h < d) (hle : d < 3*h) (hb : 2^(128*h) ≤ b)
    (hbc : b < c) (P : ℝ) (s t : ℤ) (hne : s ≠ 4^(d-h)*t)
    (hu : (b:ℝ)*|(s:ℝ)-4^d*P| ≤ 4^(d+2)) (ht : (c:ℝ)*|(t:ℝ)-4^h*P| ≤ 4^(h+2)) : False := by
  have hh : 0 < h := by omega
  have hb' : (2:ℝ)^(128*h) ≤ b := by exact_mod_cast hb
  have hbc' : (b:ℝ) ≤ c := by exact_mod_cast hbc.le
  have hb0 : 0 ≤ (b:ℝ) := by positivity
  have hsep : (1:ℝ) ≤ |(s:ℝ)-4^(d-h)*(t:ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have hh' := (mul_le_mul_of_nonneg_right hbc' (abs_nonneg _)).trans ht
  have he : (s:ℝ)-4^(d-h)*t = ((s:ℝ)-4^d*P) - 4^(d-h)*((t:ℝ)-4^h*P) := by
    rw [mul_sub, ← mul_assoc _ _ P, ← pow_add, Nat.sub_add_cancel hd.le]; ring
  rw [he] at hsep
  have h1 := mul_le_mul_of_nonneg_left (hsep.trans (abs_sub _ _)) hb0
  rw [abs_mul ((4:ℝ)^(d-h)) _, abs_of_pos (by positivity : 0 < (4:ℝ)^(d-h))] at h1
  have h2 := mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (4:ℝ)^(d-h))
  rw [← pow_add, show d-h+(h+2) = d+2 by omega] at h2
  have htiny : 4^(d+2)*2 < (b:ℝ) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_succ]
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num) (by omega)) hb'
  linarith only [h1,h2,hu,htiny]

set_option maxHeartbeats 5600000 in
/-- Uniform base bound, independent of the longer length. Neither primality
nor any restriction on the parity of the two bases is required. -/
theorem base_bound (d h b c p : ℕ) (hh : 2 ≤ h) (hd : h < d) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hs : (∑ i ∈ range (2*d+1), b^i) = p) (he : p*(c+1) = c^(2*h+1)+1) :
    b < 2^(128*h) := by
  let trunc (h : ℕ) (x : ℤ) : ℤ :=
    ∑ j ∈ range (h+1), (j.centralBinom : ℤ) * (4*x)^(h-j)

  have alt_cb_step (n : ℕ) :
      2 * (n.centralBinom : ℝ) ≤ (n+1).centralBinom ∧
      ((n+1).centralBinom : ℝ) ≤ 4 * n.centralBinom := by
    have e : ((n : ℝ) + 1) * (n+1).centralBinom =
        2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    constructor
    · apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ) + 1)
      rw [e]
      nlinarith [show 0 ≤ (n : ℝ) * n.centralBinom by positivity]
    · apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ) + 1)
      rw [e]
      nlinarith [show (0 : ℝ) ≤ n.centralBinom by positivity]

  have alt_cb_bounds (n : ℕ) :
      (2 : ℝ)^n ≤ n.centralBinom ∧ (n.centralBinom : ℝ) ≤ 4^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by norm_num)).trans (alt_cb_step n).1,
        (alt_cb_step n).2.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

  have alt_tail (f : ℕ → ℝ) (hs : Summable f)
      (hf : ∀ j, |f (j+1)| ≤ |f j| * (1/64)) (n : ℕ) :
      |∑' k : ℕ, f (k+(n+1))| ≤ |f n|/63 := by
    have h : ∀ k : ℕ, |f (k + n)| ≤ |f n| * (1/64)^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_add, pow_succ, ← mul_assoc]
        exact (hf _).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)
    have hu := hg.mul_left (|f n| * (1/64))
    have hs' := (summable_nat_add_iff (n+1)).2 hs
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hs'.norm).trans ?_
    calc
      _ ≤ ∑' k : ℕ, |f n| * (1/64) * (1/64)^k := by
        apply hs'.norm.tsum_le_tsum _ hu.summable
        intro k
        rw [Real.norm_eq_abs, show k+(n+1) = k+1+n by omega, mul_assoc, ← pow_succ']
        exact h (k+1)
      _ = _ := by rw [hu.tsum_eq]; ring

  have alt_series (f : ℕ → ℝ) (hs : Summable f) (h0 : f 0 = 1)
      (hf : ∀ j, |f (j+1)| ≤ |f j| * (1/64)) (n : ℕ) :
      1/2 ≤ ∑' k, f k ∧
      3/4 * |f n| ≤ |(∑ k ∈ range n, f k) - ∑' k, f k| ∧
      |(∑ k ∈ range n, f k) - ∑' k, f k| ≤ 2 * |f n| := by
    constructor
    · rw [← hs.sum_add_tsum_nat_add 1, sum_range_one, h0]
      have ht := alt_tail f hs hf 0
      rw [h0, abs_one, zero_add] at ht
      linarith [(abs_le.mp ht).1]
    · rw [abs_sub_comm, ← hs.sum_add_tsum_nat_add (n+1), sum_range_succ,
          add_assoc, add_sub_cancel_left]
      have ht := alt_tail f hs hf n
      set t := ∑' k : ℕ, f (k+(n+1))
      have hil := abs_add_le (f n + t) (-t)
      rw [add_neg_cancel_right, abs_neg] at hil
      constructor
      · linarith [abs_nonneg (f n)]
      · linarith [abs_add_le (f n) t, abs_nonneg (f n)]

  have alt_cast (h c : ℕ) (hc : (0:ℝ) < c) :
      (((-1:ℤ)^h * trunc h (-(c:ℤ)) : ℤ):ℝ) =
        4^h * (c:ℝ)^h * ∑ j ∈ range (h+1), (j.centralBinom:ℝ) * ((4 * -(c:ℝ))⁻¹)^j := by
    unfold trunc
    push_cast
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have e : (4 * -(c:ℝ))^(h-j) = (4 * -(c:ℝ))^h * ((4 * -(c:ℝ))⁻¹)^j := by
      rw [inv_pow, pow_sub₀ (4 * -(c:ℝ)) (by simp [hc.ne']) hj']
    rw [e]
    calc
      _ = ((-1:ℝ)^h * (4 * -(c:ℝ))^h) * (↑j.centralBinom * ((4 * -(c:ℝ))⁻¹)^j) := by ring
      _ = _ := by rw [← mul_pow, show (-1:ℝ) * (4 * -(c:ℝ)) = 4 * ↑c by ring, mul_pow]

  have alt_root (x P S : ℝ) (h : ℕ) (hx : 64 ≤ x) (hh : 2 ≤ h) (hp : 0 ≤ P)
      (he : P^2 * (x+1) = x^(2*h+1)+1) (hs : 1/2 ≤ S) (hs2 : S^2 * (x+1) = x) :
      x * |4^h * (x^h*S) - 4^h * P| ≤ 1/4 := by
    have hx0 : 0 < x := by linarith
    have hs0 : 0 < S := by linarith
    have hv : (x^h*S)^2 * (x+1) = x^(2*h+1) := by
      rw [mul_pow, mul_assoc, hs2, pow_succ x (2*h), ← pow_mul, mul_comm h 2]
    have heq : (x+1) * |x^h*S-P| * (P+x^h*S) = 1 := by
      calc
        _ = |(x+1)*(x^h*S-P)*(P+x^h*S)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < x+1),
            abs_of_pos (by positivity : 0 < P+x^h*S)]
        _ = |(x^h*S)^2 * (x+1) - P^2 * (x+1)| := by congr 1; ring
        _ = 1 := by rw [he, hv, sub_add_cancel_left, abs_neg, abs_one]
    have hpow : 8*(4:ℝ)^h ≤ x^h := by
      calc
        8*(4:ℝ)^h ≤ 8^h*4^h :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
        _ = (8*4)^h := (mul_pow ..).symm
        _ ≤ x^h := pow_le_pow_left₀ (by norm_num) (by linarith) h
    have hle : x * |x^h*S-P| * (4*4^h) ≤ (x+1) * |x^h*S-P| * (P+x^h*S) := by
      gcongr
      · linarith
      · linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ x^h by positivity)]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (4:ℝ)^h)]
    nlinarith only [heq, hle]

  have alt_combine (h : ℕ) (hh : 2 ≤ h) (x A B C t : ℝ) (hx : 0 < x)
      (hl : 3/4 * |t| ≤ |A-B|) (hu : |A-B| ≤ 2 * |t|)
      (ht : x * |t| = ((h+1).centralBinom:ℝ)/4)
      (hr : x * |B-C| ≤ 1/4) : 1 ≤ x * |A-C| ∧ x * |A-C| ≤ 4^(h+2) := by
    have hab : abs (x * |A-C| - x * |A-B|) ≤ 1/4 := by
      rw [← mul_sub, abs_mul, abs_of_pos hx]
      refine (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hx.le).trans ?_
      rw [sub_sub_sub_cancel_left]
      exact hr
    obtain ⟨hlc, huc⟩ := alt_cb_bounds (h+1)
    constructor
    · have h8 : (8:ℝ) ≤ 2^(h+1) := by
        rw [show (8:ℝ) = 2^3 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [h8, hlc, ht, mul_le_mul_of_nonneg_left hl hx.le, (abs_le.mp hab).1]
    · rw [pow_succ] at huc
      rw [pow_add]
      linarith only [huc, ht, mul_le_mul_of_nonneg_left hu hx.le, (abs_le.mp hab).2,
        show (1:ℝ) ≤ 4^h from one_le_pow₀ (by norm_num)]

  have short_gap (h c p : ℕ) (hh : 2 ≤ h) (hc : 64 ≤ c) (he : p*(c+1) = c^(2*h+1)+1)
      (P : ℝ) (hp : 0 ≤ P) (hp2 : P^2 = p)
      (bs : ∀ r : ℝ, 4 * |r| < 1 → Summable (fun n : ℕ => (n.centralBinom:ℝ)*r^n) ∧
        (∑' n : ℕ, (n.centralBinom:ℝ)*r^n)^2 = (1-4*r)⁻¹) :
      1 ≤ (c:ℝ) * |(((-1:ℤ)^h * trunc h (-(c:ℤ)) : ℤ):ℝ) - 4^h * P| ∧
      (c:ℝ) * |(((-1:ℤ)^h * trunc h (-(c:ℤ)) : ℤ):ℝ) - 4^h * P| ≤ 4^(h+2) := by
    let x := (c:ℝ)
    have hx : 64 ≤ x := by unfold x; exact_mod_cast hc
    have hx0 : 0 < x := by linarith
    let r := (4 * -x)⁻¹
    let t := fun n : ℕ => (n.centralBinom:ℝ) * r^n
    have hr : 4 * |r| ≤ 1/64 := by
      have e : 4 * |r| = 1/x := by
        rw [show r = (4 * -x)⁻¹ from rfl, abs_inv, abs_mul, abs_neg,
          abs_of_pos hx0, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        field_simp
      rw [e]
      exact one_div_le_one_div_of_le (by norm_num) hx
    obtain ⟨hs, hs2⟩ := bs r (by linarith)
    have ht : ∀ j, |t (j+1)| ≤ |t j| * (1/64) := by
      intro j
      simp only [t, abs_mul, abs_pow, Nat.abs_cast, pow_succ]
      calc
        _ ≤ 4 * (j.centralBinom:ℝ) * (|r|^j * |r|) :=
          mul_le_mul_of_nonneg_right (alt_cb_step j).2 (by positivity)
        _ = (j.centralBinom:ℝ) * |r|^j * (4*|r|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
    let S := ∑' k, t k
    obtain ⟨hs1, hl, hu⟩ := alt_series t hs (by simp [t]) ht (h+1)
    have hs2' : S^2 * (x+1) = x := by
      change S^2 = _ at hs2
      have e : 1-4*r = (x+1)/x := by unfold r; field_simp; ring
      rw [hs2, e, inv_div, div_mul_cancel₀ _ (by positivity)]
    have he' : P^2 * (x+1) = x^(2*h+1)+1 := by rw [hp2]; unfold x; exact_mod_cast he
    have hroot := alt_root x P S h hx hh hp he' hs1 hs2'
    let d := 4^h * x^h
    have hd : 0 < d := by unfold d; positivity
    have hscale : x * |d * t (h+1)| = ((h+1).centralBinom:ℝ)/4 := by
      rw [abs_mul, abs_of_pos hd]
      simp only [d, t, r, abs_mul, Nat.abs_cast, abs_pow, abs_inv, abs_neg, abs_of_pos hx0,
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      rw [inv_pow, mul_pow, pow_succ (4:ℝ) h, pow_succ x h]
      field_simp
    rw [alt_cast h c hx0]
    rw [← mul_assoc (4^h) (x^h) S] at hroot
    refine alt_combine h hh x (d * ∑ j ∈ range (h+1), t j) (d*S) _ _ hx0 ?_ ?_ hscale hroot
    · rw [← mul_sub, abs_mul d _, abs_mul d _, abs_of_pos hd, mul_left_comm (3/4:ℝ)]
      exact mul_le_mul_of_nonneg_left hl hd.le
    · rw [← mul_sub, abs_mul d _, abs_mul d _, abs_of_pos hd, mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hu hd.le
  have trunc_parity_ratio (d h : ℕ) (hh : h ≤ d) (x : ℤ) :
      ∃ a b : ℤ, Odd a ∧ (h = d → Odd b) ∧ (h < d → Even b) ∧
        a * 4^(d-h) * trunc h x = b * d.centralBinom := by
    induction d generalizing h with
    | zero =>
      obtain rfl : h = 0 := by omega
      exact ⟨1, 1, odd_one, fun _ => odd_one, by omega, by simp [trunc]⟩
    | succ d ih =>
      have hc : ((d : ℤ) + 1) * (d+1).centralBinom =
          2 * (2 * (d : ℤ) + 1) * d.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ d
      rcases eq_or_lt_of_le hh with rfl | hlt
      · obtain ⟨a, b, ha, _, _, hab⟩ := ih d le_rfl
        simp only [Nat.sub_self, pow_zero, mul_one] at hab
        have ht : trunc (d+1) x = trunc d x * (4*x) + (d+1).centralBinom := by
          unfold trunc
          rw [sum_range_succ, sum_mul, Nat.sub_self, pow_zero, mul_one]
          congr 1
          apply sum_congr rfl
          intro i hi
          rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi)), pow_succ, mul_assoc]
        let c := a * (2 * (d : ℤ) + 1)
        have hcodd : Odd c := ha.mul (odd_two_mul_add_one _)
        refine ⟨c, 2 * (((d : ℤ)+1)*b*x) + c, hcodd,
          fun _ => (even_two_mul _).add_odd hcodd, by omega, ?_⟩
        rw [ht, Nat.sub_self, pow_zero, mul_one]
        unfold c
        linear_combination (4 * (2 * (d : ℤ) + 1) * x) * hab - 2*b*x * hc
      · obtain ⟨a, b, ha, _, _, hab⟩ := ih h (by omega)
        refine ⟨a * (2 * (d : ℤ) + 1), 2 * (((d : ℤ)+1)*b),
          ha.mul (odd_two_mul_add_one _), by omega, fun _ => even_two_mul _, ?_⟩
        rw [Nat.succ_sub (by omega : h ≤ d), pow_succ]
        linear_combination (4 * (2 * (d : ℤ) + 1)) * hab - 2*b * hc

  have dyadic_sep (h d : ℕ) (hd : h < d) (x y : ℤ) (s : ℤ) :
      trunc d x ≠ (4:ℤ)^(d-h)*s*trunc h y := by
    obtain ⟨a, b, ha, hb, _, hab⟩ := trunc_parity_ratio d d le_rfl x
    obtain ⟨c, e, hc, _, he, hce⟩ := trunc_parity_ratio d h hd.le y
    simp only [Nat.sub_self, pow_zero, mul_one] at hab
    intro hx
    have heq : c * b = a * s * e := by
      apply mul_right_cancel₀ (show (d.centralBinom : ℤ) ≠ 0 by exact_mod_cast (Nat.centralBinom_pos d).ne')
      rw [mul_assoc, ← hab, mul_assoc (a * s), ← hce, hx]
      ring
    apply Int.not_even_iff_odd.mpr (hc.mul (hb rfl))
    rw [heq]
    exact (he hd).mul_left _

  have unsigned_bound (d b p : ℕ) (hd : 2 ≤ d) (hb : 64 ≤ b)
      (hs : (∑ i ∈ range (2*d+1), b^i) = p) (P : ℝ) (hp : 0 ≤ P) (hp2 : P^2 = p)
      (bs : ∀ r : ℝ, 4 * |r| < 1 → Summable (fun n : ℕ => (n.centralBinom:ℝ)*r^n) ∧
         (∑' n : ℕ, (n.centralBinom:ℝ)*r^n)^2 = (1-4*r)⁻¹) :
      (b:ℝ) * |(trunc d (b:ℤ):ℝ) - 4^d * P| ≤ 4^(d+2) := by
    let B : ℝ := b
    have hb64 : 64 ≤ B := by unfold B; exact_mod_cast hb
    have hb0 : 0 < B := by linarith
    have hb1 : 0 < B-1 := by linarith
    have hq : B⁻¹ < 1 := (inv_lt_one₀ hb0).mpr (by linarith)
    have hq0 : 0 ≤ B⁻¹ := by positivity
    have hqeq : (1-B⁻¹)⁻¹ * (B-1) = B := by
      calc
        _ = (1-B⁻¹)⁻¹ * ((1-B⁻¹)*B) := by rw [sub_mul, one_mul, inv_mul_cancel₀ hb0.ne']
        _ = _ := inv_mul_cancel_left₀ (sub_pos.mpr hq).ne' B
    have hq2 : (1-B⁻¹)⁻¹ ≤ 2 := by
      apply le_of_mul_le_mul_right _ hb1
      rw [hqeq]
      linarith
    let r := (4*B)⁻¹
    have hr0 : 0 ≤ r := by unfold r; positivity
    have hr : 4*r = B⁻¹ := by unfold r; field_simp
    let f := fun n : ℕ => (n.centralBinom : ℝ) * r^n
    obtain ⟨hf, hf2⟩ := bs r (by rw [abs_of_nonneg hr0, hr]; exact hq)
    change Summable f at hf
    change (∑' n, f n)^2 = _ at hf2
    rw [hr] at hf2
    have hf0 : ∀ n, 0 ≤ f n := by intro n; unfold f; positivity
    let A := B^d * ∑' n, f n
    have ha0 : 0 ≤ A := mul_nonneg (by positivity) (tsum_nonneg hf0)
    have ha2 : (B-1) * A^2 = B^(2*d+1) := by
      calc
        _ = B^(2*d) * ((1-B⁻¹)⁻¹ * (B-1)) := by
          unfold A
          rw [mul_pow, hf2, pow_mul']
          ring
        _ = _ := by rw [hqeq, pow_succ]
    have hp1 : 1 ≤ P := by
      have hp' : 1 ≤ p := by
        rw [← hs]
        simpa using single_le_sum (f := fun i => b^i) (fun _ _ => Nat.zero_le _)
          (show 0 ∈ range (2*d+1) by rw [mem_range]; omega)
      have hpr : (1:ℝ) ≤ p := by exact_mod_cast hp'
      nlinarith
    have hpgeom : (B-1)*P^2 = B^(2*d+1)-1 := by
      rw [hp2, ← hs]
      push_cast
      exact mul_geom_sum B _
    have hgap : (A-P) * ((B-1)*(A+P)) = 1 := by linarith only [ha2, hpgeom]
    have hden : B ≤ 2 * ((B-1)*(A+P)) := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ A+P by linarith) hb1.le
      linarith
    have hgap0 : 0 ≤ A-P := nonneg_of_mul_nonneg_left (by rw [hgap]; norm_num) (by linarith : 0 < (B-1)*(A+P))
    have hgap2 : B * (A-P) ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hden hgap0, hgap]
    have htr : (trunc d (b:ℤ):ℝ) = (4*B)^d * ∑ n ∈ range (d+1), f n := by
      unfold trunc
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      have hn' : n ≤ d := Nat.le_of_lt_succ (mem_range.mp hn)
      change (n.centralBinom:ℝ) * (4*B)^(d-n) = (4*B)^d * ((n.centralBinom:ℝ) * ((4*B)⁻¹)^n)
      calc
        _ = (4*B)^(d-n+n) * ((n.centralBinom:ℝ) * ((4*B)⁻¹)^n) := by
          rw [pow_add, inv_pow]
          field_simp
        _ = _ := by rw [Nat.sub_add_cancel hn']
    have hle (n : ℕ) : f (n+(d+1)) ≤ (B⁻¹)^(d+1) * (B⁻¹)^n := by
      have hc : ((n+(d+1)).centralBinom:ℝ) ≤ 4^(n+(d+1)) := by
        exact_mod_cast Nat.centralBinom_le_four_pow (n+(d+1))
      unfold f
      refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 _)).trans_eq ?_
      rw [← mul_pow, hr, pow_add, mul_comm]
    let T := ∑' n, f (n+(d+1))
    have ht0 : 0 ≤ T := tsum_nonneg (fun _ => hf0 _)
    have ht : T ≤ (B⁻¹)^(d+1) * (1-B⁻¹)⁻¹ := by
      have ht' := ((summable_nat_add_iff (d+1)).mpr hf).tsum_le_tsum hle
        ((summable_geometric_of_lt_one hq0 hq).mul_left ((B⁻¹)^(d+1)))
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq] at ht'
      exact ht'
    have ht2 : B^(d+1)*T ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left ht (pow_nonneg hb0.le (d+1))).trans ?_
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow, one_mul]
      exact hq2
    have hdiff : B * (4^d*A - (trunc d (b:ℤ):ℝ)) = 4^d * (B^(d+1) * T) := by
      unfold A T
      rw [htr, mul_pow, ← hf.sum_add_tsum_nat_add (d+1), pow_succ]
      ring
    have hT0 := mul_nonneg (pow_nonneg hb0.le (d+1)) ht0
    have h4 : (0:ℝ) ≤ 4^d := by positivity
    change B * |_ - _| ≤ _
    rw [← abs_of_nonneg hb0.le, ← abs_mul, abs_le, pow_add]
    constructor
    · linarith only [hdiff, mul_le_mul_of_nonneg_left ht2 h4, mul_nonneg h4 (mul_nonneg hb0.le hgap0), h4]
    · linarith only [hdiff, mul_le_mul_of_nonneg_left hgap2 h4, mul_nonneg h4 hT0, h4]
  obtain ⟨hbc,hlo,hhi,hbp⟩ := growth38 d h b c p hh hd hb hc hs he
  by_contra! hbig
  have hb64 : 64 ≤ b := by
    rw [show 64 = 2^6 by decide]
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ 128*h by omega)) hbig
  let P := Real.sqrt p
  have hp : 0 ≤ P := Real.sqrt_nonneg _
  have hp2 : P^2 = p := Real.sq_sqrt (by positivity)
  let t := (-1:ℤ)^h * trunc h (-(c:ℤ))
  obtain ⟨ht,ht'⟩ := short_gap h c p hh (by omega) he P hp hp2 bin_series
  by_cases hle : d < 3*h
  · have hne : trunc d b ≠ 4^(d-h)*t := by
      unfold t
      rw [← mul_assoc]
      exact dyadic_sep h d hd b (-↑c) ((-1)^h)
    exact near38 d h b c hd hle hbig hbc P _ t hne
      (unsigned_bound d b p (by omega) hb64 hs P hp hp2 bin_series) ht'
  have hlong : 3*h ≤ d := by omega
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hb0 : 0 < (b:ℝ) := by linarith
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hc0 : 0 < (c:ℝ) := by linarith
  have hbc' : (c:ℝ) ≤ 2*(b:ℝ)^d := le_trans (le_self_pow₀ hc' (by omega)) hhi
  let y := Real.sqrt (((b:ℝ)-1)/b)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : (b:ℝ)*y^2 = b-1 := by
    unfold y
    rw [Real.sq_sqrt (div_nonneg (by linarith) hb0.le), mul_div_cancel₀ _ hb0.ne']
  have hy1 : y ≤ 1 := by
    by_contra! hh
    nlinarith only [hy2, mul_pos hb0 (show 0 < y^2-1 by nlinarith)]
  have hhalf : 1/2 ≤ y := by
    by_contra! hh
    nlinarith only [hy2,hb',mul_pos hb0 (show 0 < 1/4-y^2 by nlinarith)]
  have hby : (b:ℝ)*(1-y) ≤ 1 := by
    nlinarith only [hy2, mul_nonneg hb0.le (show 0 ≤ y-y^2 by nlinarith)]
  have heq : (b:ℝ)*(((b:ℝ)^d)^2 - (P*y)^2) = 1 := by
    rw [mul_pow, hp2, ← pow_mul, mul_comm d 2]
    rw [pow_succ] at hbp
    linear_combination -hbp - (p:ℝ)*hy2
  have hlarge : (2:ℝ)^(128*h) ≤ b := by exact_mod_cast hbig
  obtain ⟨hu,hu'⟩ := comparison38 h hh b c P ((b:ℝ)^d) t y hlarge hc0 hbc'
    (by positivity) hp hhalf hy1 heq ht ht'
  let n := (2*d+h)/(3*h)
  obtain ⟨hn,hm,hm'⟩ := margins38 d h n hh hlong rfl b c hlarge hc0 hlo hhi
  obtain ⟨z,Q,g,hQ,hQ',hg,hz⟩ := approx d n b hn (4*t) (4^(h+1)) y hy hy1 hy2
  push_cast at hz
  exact no_small_form d h n hh hlong b c y _ _ Q z hb0 hc0 hhalf hm' hu hu'
    (small_rem d h n hlong b c y g hb0 hc0 hy1 hby hm hg) hQ hQ' hz
lemma nonsquare (p b q : ℕ) (hp : p.Prime) (hb : 2 ≤ b) (hq : 7 ≤ q)
    (hs : (∑ i ∈ range q, b^i) = p) (he : (b-1)*p+1 = b^q) : ¬ IsSquare b := by
  rintro ⟨a, ha⟩
  have ha2 : 2 ≤ a := by nlinarith
  have haq : 2 ≤ a^q := ha2.trans (Nat.le_self_pow (by omega) a)
  have hl : b^(q-1) ≤ p := by
    rw [← hs]
    exact single_le_sum (f := fun i => b^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hlt : a^q+1 < p := by
    apply lt_of_lt_of_le _ hl
    rw [ha, ← sq, ← pow_mul]
    have := Nat.pow_lt_pow_right (by omega : 1 < a) (show q+1 < 2*(q-1) by omega)
    rw [pow_succ] at this
    nlinarith
  have heq : (a^q-1)*(a^q+1) = (b-1)*p := by
    rw [show b^q = a^q*a^q by rw [ha, mul_pow]] at he
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, ← he]
    omega
  have hdiv : p ∣ (a^q-1)*(a^q+1) := by rw [heq]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp hdiv with h | h <;> have := Nat.le_of_dvd (by omega) h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a002383_R1.H2 := by
  intro h1 h2 p b c q r hp hb hc hq hr _ hr5 hrq hs he
  obtain ⟨d, hd⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨h, hh⟩ := hr.odd_of_ne_two (by omega)
  have hh2 : 2 ≤ h := by omega
  have hdh : h < d := by omega
  have hpow : (b-1)*p+1 = b^q := by
    rw [mul_comm, ← hs, geom_sum_mul_of_one_le (by omega : 1 ≤ b),
      Nat.sub_add_cancel (one_le_pow₀ (by omega : 1 ≤ b))]
  have hn := nonsquare p b q hp hb (by omega) hs hpow
  rw [hh] at he hr
  rw [hd] at hs
  have hbound := base_bound d h b c p hh2 hdh hb hc hs he
  have hbc := (growth38 d h b c p hh2 hdh hb hc hs he).1
  let i := q % (2*h)
  let m := q / (2*h)
  have hm : 0 < m := Nat.div_pos (by omega) (by omega)
  have hi : i < 2*h := Nat.mod_lt _ (by omega)
  have hco : i.Coprime (2*h) := by
    have hpq : q.Coprime (2*h) := hq.coprime_iff_not_dvd.mpr (by
      intro ha
      have := Nat.le_of_dvd (by omega : 0 < 2*h) ha
      omega)
    change Nat.gcd (q % (2*h)) (2*h) = 1
    rw [← Nat.gcd_rec]
    exact hpq.symm
  have hx : b ∣ b^m := by simpa using Nat.pow_dvd_pow b (show 1 ≤ m by omega)
  have hf := Nat.primeFactors_pow b hm.ne'
  have hv : (b-1)*p+1 = b^i*(b^m)^(2*h) := by
    rw [hpow, ← pow_mul, mul_comm m, ← pow_add, Nat.mod_add_div]
  by_cases hi1 : i = 1
  · rw [hi1, pow_one] at hv
    exact h1 h b c p _ hh2 hr hb hbound hn hbc hp he hx hf hv
  obtain ⟨j, hj⟩ := Nat.coprime_two_right.mp (hco.of_dvd_right (dvd_mul_right 2 h))
  exact h2 h b c p _ i hh2 hr hb hbound hn hbc hp he hx hf (by omega) hi hco hv

end OMA.R_oeis_a002383_R1_H2_R2
