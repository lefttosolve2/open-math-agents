import OMAStatements.S_mo_474865

open Finset PowerSeries

namespace OMA.M7

open private signedStirling satisfiesRecurrence partialSumEGF exponent from OMAStatements.S_mo_474865

private def q0 {R : Type*} [CommSemiring R] (s : ℕ → ℕ → ℕ)
    (c : R) (f : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), (s n i : R) * c ^ (n - i) * f i

private theorem qk {R : Type*} [CommSemiring R] (s : ℕ → ℕ → ℕ)
    (c : R) (f : ℕ → R) (n : ℕ) (weight : ℕ → ℕ)
    (hzero : s (n + 1) 0 = 0) (hweight : weight 0 * s n 0 = 0)
    (hout : s n (n + 1) = 0)
    (hrec : ∀ i, s (n + 1) (i + 1) = weight (i + 1) * s n (i + 1) + s n i) :
    q0 s c f (n + 1) =
      q0 s c (fun i => f (i + 1) + c * (weight i : R) * f i) n := by
  let lower (i : ℕ) := ((weight i * s n i : ℕ) : R) * c ^ (n + 1 - i) * f i
  have hshift : ∑ i ∈ range (n + 1), lower (i + 1) = ∑ i ∈ range (n + 1), lower i := by
    calc
      _ = ∑ i ∈ range (n + 2), lower i := by
        rw [sum_range_succ' lower (n + 1),
          show lower 0 = 0 by simp only [lower, hweight, Nat.cast_zero, zero_mul], add_zero]
      _ = _ := by
        rw [sum_range_succ lower (n + 1), show lower (n + 1) = 0 by simp [lower, hout], add_zero]
  calc
    q0 s c f (n + 1) =
        ∑ i ∈ range (n + 1), (lower (i + 1) + (s n i : R) * c ^ (n - i) * f (i + 1)) := by
      unfold q0
      rw [sum_range_succ']
      simp only [hzero, Nat.cast_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro i _
      simp only [lower, hrec, Nat.cast_add, Nat.cast_mul, Nat.add_sub_add_right]
      ring
    _ = _ := by
      rw [sum_add_distrib, hshift, ← sum_add_distrib]
      unfold q0
      apply sum_congr rfl
      intro i hi
      have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [lower, Nat.cast_mul, Nat.sub_add_comm h, pow_succ]
      ring

private theorem qI {R : Type*} [CommSemiring R] (c : R)
    (f : ℕ → R) (n : ℕ) :
    q0 Nat.stirlingFirst c f (n + 1) =
      q0 Nat.stirlingFirst c (fun i => f (i + 1) + c * (n : R) * f i) n := by
  apply qk _ _ _ _ (fun _ => n)
  · exact Nat.stirlingFirst_succ_zero _
  · cases n <;> simp
  · exact Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self _)
  · exact Nat.stirlingFirst_succ_succ _

private theorem qq {R : Type*} [CommSemiring R] (c : R)
    (f : ℕ → R) (n : ℕ) :
    q0 Nat.stirlingSecond c f (n + 1) =
      q0 Nat.stirlingSecond c (fun i => f (i + 1) + c * (i : R) * f i) n := by
  apply qk _ _ _ _ id
  · exact Nat.stirlingSecond_succ_zero _
  · simp
  · exact Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _)
  · exact Nat.stirlingSecond_succ_succ _

private theorem qn {R : Type*} [CommSemiring R] (s : ℕ → ℕ → ℕ)
    (c : R) (f g : ℕ → R) (n : ℕ) :
    q0 s c (fun i => f i + g i) n =
      q0 s c f n + q0 s c g n := by
  simp only [q0, mul_add, sum_add_distrib]

private theorem qa {R : Type*} [CommSemiring R] (s : ℕ → ℕ → ℕ)
    (c a : R) (f : ℕ → R) (n : ℕ) :
    q0 s c (fun i => a * f i) n = a * q0 s c f n := by
  simp only [q0, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The value at one of the qs factorial with step q. -/
private def qs (q : ℤ) (j : ℕ) : ℤ :=
  ∏ i ∈ range j, (1 + q * (i : ℤ))

private theorem qM (q : ℤ) (j : ℕ) :
    qs q (j + 1) = (1 + q * (j : ℤ)) * qs q j := by
  simp [qs, prod_range_succ, mul_comm]

/-- In the qs factorial basis, appending a binary zero multiplies by the variable,
and appending a binary one acts by multiplication by the basis index. -/
private def q1 (q : ℤ) : ℕ → ℕ → ℤ :=
  Nat.binaryRec (motive := fun _ => ℕ → ℤ) (qs q) fun bit _ f j =>
    if bit then (j : ℤ) * f j else f (j + 1) - q * j * f j

private theorem qA (q : ℤ) (j : ℕ) : q1 q 0 j = qs q j := rfl

private theorem qF (q : ℤ) (bit : Bool) (x : ℕ) :
    q1 q (Nat.bit bit x) =
      fun (j : ℕ) => if bit then (j : ℤ) * q1 q x j
        else q1 q x (j + 1) - q * j * q1 q x j := by
  unfold q1
  apply Nat.binaryRec_eq bit x
  left
  funext j
  simp only [Bool.false_eq_true, if_false, qM]
  ring

private theorem qc (q : ℤ) (x j : ℕ) :
    q1 q (2 * x) j = q1 q x (j + 1) - q * j * q1 q x j := by
  simpa only [Nat.bit_false, Bool.false_eq_true, if_false] using
    congrFun (qF q false x) j

private theorem qE (q : ℤ) (x j : ℕ) :
    q1 q (2 * x + 1) j = (j : ℤ) * q1 q x j := by
  simpa only [Nat.bit_true, if_true] using congrFun (qF q true x) j

private theorem qx (q : ℤ) (n k j : ℕ) :
    q1 q (2 ^ n * (2 * k + 1) - 1) j = (j : ℤ) ^ n * q1 q (2 * k) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < 2 ^ n * (2 * k + 1) := by positivity
    rw [pow_succ' (2 : ℕ), mul_assoc,
      show 2 * (2 ^ n * (2 * k + 1)) - 1 = 2 * (2 ^ n * (2 * k + 1) - 1) + 1 by omega,
      qE, ih, pow_succ' (j : ℤ), mul_assoc]

private def q4 (q : ℤ) (x m : ℕ) : ℤ := q1 q (2 ^ m * x) 0

private def q5 (q : ℤ) (x : ℕ) : ℤ := q1 q x 1

private theorem qt (q : ℤ) (x m : ℕ) :
    q4 q x (m + 1) = q5 q (2 ^ m * x) := by
  simp [q4, q5, pow_succ' (2 : ℕ), mul_assoc, qc]

private theorem qg (q : ℤ) (x m : ℕ) :
    q4 q (2 * x) m = q4 q x (m + 1) := by
  simp [q4, pow_succ, mul_assoc]

private theorem qG (q : ℤ) (x m : ℕ) :
    q4 q x m =
      q0 Nat.stirlingSecond (-q) (q1 q x) m := by
  induction m generalizing x with
  | zero => simp [q4, q0]
  | succ m ih =>
    rw [← qg, ih, qq]
    unfold q0
    exact sum_congr rfl fun j _ => by rw [qc]; ring

private theorem qK (q : ℤ) (x j : ℕ) :
    q1 q x j =
      q0 Nat.stirlingFirst q (q4 q x) j := by
  induction j generalizing x with
  | zero => simp [q4, q0]
  | succ j ih =>
    calc
      q1 q x (j + 1) = q1 q (2 * x) j + q * j * q1 q x j := by
        rw [qc]
        ring
      _ = _ := by
        rw [ih (2 * x), ih x, qI, qn, qa]
        simp only [q0, qg]

private theorem q9 {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (n : ℕ) (h : f 0 = 0) :
    ∑ i ∈ range (n + 1), f i = ∑ i ∈ Icc 1 n, f i := by
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Icc, mem_range] at *
    omega
  · intro i hi hnot
    simp only [mem_Icc, mem_range] at *
    have : i = 0 := by omega
    rwa [this]

private theorem qh (q : ℕ) : satisfiesRecurrence q (q5 q) := by
  constructor
  · simp [q5, qA, qs]
  intro m n k
  let Q : ℤ := q
  let x := 2 ^ n * (2 * k + 1) - 1
  let B (i : ℕ) := q5 Q (2 ^ i * k)
  let term (j i : ℕ) := B i * (-Q) ^ (m + 1 - i) *
    ((j : ℤ) ^ n * signedStirling j i * (Nat.stirlingSecond (m + 1) j : ℤ))
  have hmom (j : ℕ) (hj : 1 ≤ j) :
      q1 Q (2 * k) j =
        ∑ i ∈ Icc 1 j, (Nat.stirlingFirst j i : ℤ) * Q ^ (j - i) * B i := by
    rw [qK, q0, q9]
    · refine sum_congr rfl fun i _ => ?_
      rw [qg, qt]
    · cases j with
      | zero => omega
      | succ j => simp
  change q5 Q (2 ^ m * x) = _
  calc
    q5 Q (2 ^ m * x) =
        ∑ j ∈ Icc 1 (m + 1),
          (Nat.stirlingSecond (m + 1) j : ℤ) * (-Q) ^ (m + 1 - j) *
            q1 Q x j := by
      rw [← qt, qG, q0,
        q9]
      simp
    _ = ∑ j ∈ Icc 1 (m + 1), ∑ i ∈ Icc 1 j, term j i := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
      rw [show q1 Q x j = (j : ℤ) ^ n * q1 Q (2 * k) j from
        qx Q n k j, hmom j hj₁, ← mul_assoc, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hij := (mem_Icc.mp hi).2
      have hexp : m + 1 - i = (m + 1 - j) + (j - i) := by omega
      have hsign : (-Q) ^ (m + 1 - i) * (-1 : ℤ) ^ (j - i) =
          (-Q) ^ (m + 1 - j) * Q ^ (j - i) := by
        calc
          _ = (-Q) ^ (m + 1 - j) * ((-Q) ^ (j - i) * (-1 : ℤ) ^ (j - i)) := by
            rw [← mul_assoc, ← pow_add, ← hexp]
          _ = _ := by rw [← mul_pow]; simp
      simp only [term, signedStirling]
      rw [show B i * (-Q) ^ (m + 1 - i) *
             ((j : ℤ) ^ n * ((-1 : ℤ) ^ (j - i) * ↑(Nat.stirlingFirst j i)) *
               ↑(Nat.stirlingSecond (m + 1) j)) =
          ((-Q) ^ (m + 1 - i) * (-1 : ℤ) ^ (j - i)) *
            (B i * (j : ℤ) ^ n * ↑(Nat.stirlingFirst j i) *
              ↑(Nat.stirlingSecond (m + 1) j)) by ring, hsign]
      ring
    _ = ∑ i ∈ Icc 1 (m + 1), ∑ j ∈ Icc i (m + 1), term j i := by
      apply sum_comm'
      intro i j
      simp only [mem_Icc]
      omega
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]

/-- Each positive argument can be written using its trailing zeroes and the
following block of ones, with a strictly smaller argument on the right. -/
private theorem qy (q : ℕ) {b c : ℕ → ℤ}
    (hb : satisfiesRecurrence q b) (hc : satisfiesRecurrence q c) : b = c := by
  funext x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp only [hx, hb.1, hc.1]
    obtain ⟨m, y, ⟨t, ht⟩, hxy⟩ := Nat.exists_eq_two_pow_mul_odd hx
    obtain ⟨n, z, ⟨k, hk⟩, hyz⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero y)
    have hn : n ≠ 0 := by
      intro h
      simp only [h, pow_zero, one_mul] at hyz
      omega
    have hy : y = 2 ^ n * (2 * k + 1) - 1 := by rw [hk] at hyz; omega
    have hpow : 2 ≤ 2 ^ n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ n by omega)
    have hsmall : 2 * k < y := by
      rw [hy]
      have := Nat.mul_le_mul_right (2 * k + 1) hpow
      omega
    rw [hxy, hy, hb.2 m n k, hc.2 m n k]
    refine sum_congr rfl fun i hi => ?_
    have hip : i ≤ m + 1 := (mem_Icc.mp hi).2
    have hix : 2 ^ i * k < x := by
      calc
        2 ^ i * k ≤ 2 ^ (m + 1) * k :=
          Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) hip)
        _ = 2 ^ m * (2 * k) := by rw [pow_succ, mul_assoc]
        _ < x := by rw [hxy]; exact Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
    rw [ih _ hix]

private theorem qN {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ x ∈ range (2 * n), f x = ∑ x ∈ range n, (f (2 * x) + f (2 * x + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ f (2 * n + 1),
      sum_range_succ f (2 * n), ih, sum_range_succ]
    exact add_assoc _ _ _

private def q6 (q : ℤ) (n j : ℕ) : ℤ :=
  ∑ x ∈ range (2 ^ n), q1 q x j

private theorem ql (q : ℤ) (j : ℕ) :
    q6 q 0 j = qs q j := by simp [q6, qA]

/-- Summing the two binary transitions over a full dyadic block gives a single
recurrence in the qs factorial index. -/
private theorem qz (q : ℤ) (n j : ℕ) :
    q6 q (n + 1) j = q6 q n (j + 1) - (q - 1) * j * q6 q n j := by
  unfold q6
  rw [pow_succ' (2 : ℕ), qN]
  calc
    _ = ∑ x ∈ range (2 ^ n),
        (q1 q x (j + 1) - (q - 1) * j * q1 q x j) := by
      refine sum_congr rfl fun x _ => ?_
      rw [qc, qE]
      ring
    _ = _ := by rw [sum_sub_distrib, mul_sum]

private def egf (f : ℕ → ℚ) : PowerSeries ℚ := mk fun n => f n / (n.factorial : ℚ)

private theorem qf (f : ℕ → ℚ) (n : ℕ) :
    coeff n (egf f) = f n / (n.factorial : ℚ) := coeff_mk _ _

private theorem qb (f : ℕ → ℚ) :
    constantCoeff (egf f) = f 0 := by simp [egf, constantCoeff_mk]

private theorem qv (f : ℕ → ℚ) :
    derivative ℚ (egf f) = egf (fun n => f (n + 1)) := by
  ext n
  rw [coeff_derivative, qf, qf, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private def q2 (q j : ℕ) : PowerSeries ℚ :=
  egf fun n => (q6 q n j : ℚ)

private theorem qi (q : ℕ) :
    partialSumEGF (q5 q) = q2 q 0 := by
  ext n
  cases n with
  | zero => simp [partialSumEGF, coeff_mk, q2, qf, ql, qs]
  | succ n =>
    simp only [partialSumEGF, coeff_mk, q2, qf]
    rw [qz]
    simp [q6, q5]

private theorem qw (q j : ℕ) :
    constantCoeff (q2 q (j + 1)) =
      (1 + (q : ℚ) * j) * constantCoeff (q2 q j) := by
  simp [q2, qb, ql, qM]

private theorem qj (q j : ℕ) :
    derivative ℚ (q2 q j) =
      q2 q (j + 1) - C (((q : ℚ) - 1) * j) * q2 q j := by
  ext n
  simp only [q2, qv, map_sub, coeff_C_mul, qf, qz,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  ring

private def q8 (a : ℚ) : PowerSeries ℚ :=
  egf fun
    | 0 => 0
    | n + 1 => a ^ n

private noncomputable def qp (a : ℚ) : PowerSeries ℚ := 1 - q8 a

private theorem qe (a : ℚ) : constantCoeff (qp a) = 1 := by
  simp [qp, q8, qb]

private theorem qD (a : ℚ) :
    derivative ℚ (q8 a) = 1 + C a * q8 a := by
  unfold q8
  rw [qv]
  ext n
  simp only [qf, map_add, coeff_C_mul, coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, zero_add, pow_succ' a]
    ring

private theorem qm (a : ℚ) :
    derivative ℚ (qp a) = C a * qp a - C (a + 1) := by
  simp only [qp, map_sub, derivative_one, qD, map_add, map_one]
  ring

private theorem qP : qp 1 = 2 - exp ℚ := by
  have h : q8 1 = exp ℚ - 1 := by
    ext n
    simp only [q8, qf, map_sub, coeff_exp, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_one]
    cases n <;> simp
  rw [qp, h]
  ring

/-- A homogeneous differential chain is determined by the constant terms of
all its members, by simultaneous induction on the coefficient degree. -/
private theorem qH (a c d : ℚ) (F : ℕ → PowerSeries ℚ)
    (hD : ∀ j, derivative ℚ (F j) = C c * F (j + 1) - C (a * ((j : ℚ) + d)) * F j)
    (h0 : ∀ j, constantCoeff (F j) = 0) : ∀ j, F j = 0 := by
  have hcoeff : ∀ n j, coeff n (F j) = 0 := by
    intro n
    induction n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n ih =>
      intro j
      have h := congrArg (coeff n) (hD j)
      simp only [coeff_derivative, map_sub, coeff_C_mul, ih, mul_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (by positivity)
  intro j
  ext n
  rw [hcoeff, map_zero]

/-- The differences between adjacent series satisfy the same differential
chain when their proposed ratios progress arithmetically. -/
private theorem qr (a c d u v : ℚ) (F : ℕ → PowerSeries ℚ)
    (hcv : c * v = a + 1)
    (hD : ∀ j, derivative ℚ (F j) = C c * F (j + 1) - C (a * ((j : ℚ) + d)) * F j)
    (h0 : ∀ j, constantCoeff (F (j + 1)) = (u + v * j) * constantCoeff (F j)) :
    ∀ j, qp a * F (j + 1) = C (u + v * j) * F j := by
  let G (j : ℕ) := qp a * F (j + 1) - C (u + v * j) * F j
  have hG : ∀ j, derivative ℚ (G j) = C c * G (j + 1) - C (a * ((j : ℚ) + d)) * G j := by
    intro j
    have hc : C c * C v = (C a : PowerSeries ℚ) + 1 := by
      rw [← map_mul, hcv, map_add, map_one]
    simp only [G, map_sub, Derivation.leibniz, smul_eq_mul, derivative_C, mul_zero, add_zero,
      qm, hD, Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
    linear_combination F (j + 1) * hc
  have hG0 (j : ℕ) : constantCoeff (G j) = 0 := by
    simp only [G, map_sub, map_mul, qe, one_mul, constantCoeff_C, h0, sub_self]
  intro j
  exact sub_eq_zero.mp (qH a c d G hG hG0 j)

private theorem qC (q : ℕ) :
    qp ((q : ℚ) - 1) * derivative ℚ (q2 q 0) = q2 q 0 := by
  have hD (j : ℕ) : derivative ℚ (q2 q j) =
      C 1 * q2 q (j + 1) -
        C (((q : ℚ) - 1) * ((j : ℚ) + 0)) * q2 q j := by
    simpa using qj q j
  have h := qr ((q : ℚ) - 1) 1 0 1 q (q2 q)
    (by ring) hD (qw q) 0
  simpa [qj] using h

private theorem qo (q : ℕ) : constantCoeff (q2 q 0) = 1 := by
  simp [q2, qb, ql, qs]

private def q3 (a : ℚ) (j : ℕ) : PowerSeries ℚ :=
  egf fun n =>
    q0 Nat.stirlingSecond a (fun k : ℕ => ((j + k).factorial : ℚ)) n

private theorem q7 (a : ℚ) (j : ℕ) :
    constantCoeff (q3 a j) = (j.factorial : ℚ) := by
  simp [q3, qb, q0]

private theorem qd (a : ℚ) (j : ℕ) :
    derivative ℚ (q3 a j) =
      C (a + 1) * q3 a (j + 1) - C (a * ((j : ℚ) + 1)) * q3 a j := by
  have hweight (k : ℕ) :
      ((j + (k + 1)).factorial : ℚ) + a * k * ((j + k).factorial : ℚ) =
        (a + 1) * ((j + 1 + k).factorial : ℚ) + (-(a * ((j : ℚ) + 1))) * ((j + k).factorial : ℚ) := by
    rw [show j + (k + 1) = j + k + 1 by omega, show j + 1 + k = j + k + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
    ring
  ext n
  simp only [q3, qv, map_sub, coeff_C_mul, qf]
  rw [qq]
  simp_rw [hweight]
  rw [qn, qa, qa]
  ring

/-- The factorial-weighted Stirling transform is the reciprocal of the
series multiplying the derivative of the dyadic generating function. -/
private theorem qu (a : ℚ) : qp a * q3 a 0 = 1 := by
  have h0 (j : ℕ) : constantCoeff (q3 a (j + 1)) =
      (1 + 1 * (j : ℚ)) * constantCoeff (q3 a j) := by
    simp [q7, Nat.factorial_succ, add_comm]
  have h : qp a * q3 a 1 = q3 a 0 := by
    simpa using qr a (a + 1) 1 1 1 (q3 a)
      (mul_one _) (qd a) h0 0
  apply derivative.ext
  · rw [Derivation.leibniz, qm, qd, derivative_one]
    simp only [smul_eq_mul, Nat.cast_zero, zero_add, mul_one]
    linear_combination C (a + 1) * h
  · simp [qe, q7]

private theorem qJ (q : ℕ) :
    derivative ℚ (exponent q) = q3 ((q : ℚ) - 1) 0 := by
  ext n
  simp only [coeff_derivative, exponent, coeff_mk, q3, qf, q0,
    zero_add]
  have hsum : ∑ k ∈ range (n + 1),
      (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) * ((q : ℚ) - 1) ^ (n - k) =
        ∑ k ∈ range (n + 1),
          (Nat.stirlingSecond n k : ℚ) * ((q : ℚ) - 1) ^ (n - k) * (k.factorial : ℚ) := by
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private theorem qB (H F G : PowerSeries ℚ)
    (hF : derivative ℚ F = H * F) (hG : derivative ℚ G = H * G)
    (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1) : F = G := by
  have hunit := PowerSeries.mul_inv_cancel G (by rw [hG0]; exact one_ne_zero)
  have heq : F * G⁻¹ = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, derivative_inv', derivative_one, hF, hG]
      simp only [smul_eq_mul]
      linear_combination -(H * F * G⁻¹) * hunit
    · simp [hF0, hG0]
  calc
    F = (F * G⁻¹) * G := by rw [mul_assoc, mul_comm G⁻¹ G, hunit, mul_one]
    _ = G := by rw [heq, one_mul]

private theorem qL (q : ℕ) :
    partialSumEGF (q5 q) = (exp ℚ).subst (exponent q) := by
  rw [qi]
  have hE : constantCoeff (exponent q) = 0 := rfl
  have hsubst := HasSubst.of_constantCoeff_zero' hE
  have hG0 : constantCoeff ((exp ℚ).subst (exponent q)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' hsubst, finsum_eq_single _ 0]
    · simp
    · intro j hj
      simp only [coeff_zero_eq_constantCoeff, map_pow, hE, zero_pow hj, smul_zero]
  have hH : qp ((q : ℚ) - 1) * derivative ℚ (exponent q) = 1 := by
    rw [qJ, qu]
  apply qB (derivative ℚ (exponent q))
    _ _ _ _ (qo q) hG0
  · linear_combination derivative ℚ (exponent q) * qC q -
      derivative ℚ (q2 q 0) * hH
  · rw [derivative_subst hsubst, derivative_exp, mul_comm]

private theorem qO :
    partialSumEGF (q5 (2 : ℕ)) ^ 2 * (2 - exp ℚ) = exp ℚ := by
  rw [qi 2, ← qP]
  have h := qC 2
  norm_num at h
  apply exp_unique_of_derivative_eq_self
  · rw [Derivation.leibniz, qm, derivative_pow]
    norm_num [smul_eq_mul, map_ofNat]
    linear_combination 2 * q2 2 0 * h
  · simp [qo, qe]

end OMA.M7

open OMA.M7 in
theorem OMA.solution : type_of% @OMA.S_mo_474865.main := by
  constructor
  · intro b hb
    rw [qy 2 hb (qh 2)]
    exact qO
  · intro q _
    refine ⟨⟨q5 q, qh q⟩, ?_⟩
    intro b hb
    rw [qy q hb (qh q)]
    exact qL q
