import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2

/-
# Least exceptional intervals in the skewed second Hardy–Littlewood problem

Take a shortest counterexample with x > 2y. Every shorter subinterval of
length at least two satisfies the desired inequality. Both endpoints are prime,
the excess is exactly one, and every internal split y = u + v with u,v ≥ 2
has π(u)+π(v) > π(y). Equality at the lower bound π(y)+1 forces simultaneous
saturation at both ends. If y-2 is prime there must be two pairs of twins,
x ≡ 4 and y ≡ 3 modulo 6, and y-4 cannot also be prime.

The short-interval calculation certifies lengths 2 through 218 using the
modulus 30030. The bounded check is performed by the Lean kernel.

The endpoint observation and the 30030-wheel experiment appear in
@perturbedmuffin's desk note #887176. See also @Bondyboy2001's mod-30
bound through 68 (note #72454) and @Oceanswave's endpoint reduction
HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2.R1.
Source: https://lefttosolve.com/p/HardyLittlewood.second_hardy_littlewood_conjecture
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H2_R1

open scoped Nat.Prime

/-- A geometric string with one set bit every b places. -/
private lemma geom_step (b n : ℕ) (hb : 0 < b) :
    (2 ^ (b * (n + 1)) - 1) / (2 ^ b - 1) =
      2 ^ b * ((2 ^ (b * n) - 1) / (2 ^ b - 1)) + 1 := by
  have h₁ : 1 < (2 : ℕ) ^ b := one_lt_pow₀ (by decide) hb.ne'
  have h₂ := Nat.two_pow_pos (b * n)
  have hd : 2 ^ b - 1 ∣ 2 ^ (b * n) - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.pow_sub_one_mod_pow_sub_one, Nat.mod_eq_zero_of_dvd (dvd_mul_right b n)]
    simp
  apply Nat.div_eq_of_eq_mul_right (show 0 < 2 ^ b - 1 by omega)
  rw [mul_add (2 ^ b - 1) _ 1, mul_one, mul_left_comm (2 ^ b - 1), Nat.mul_div_cancel' hd,
    Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm (2 ^ b)]
  have hrel := Nat.le_mul_of_pos_left (2 ^ b) h₂
  omega

private lemma geom_bit (b n i : ℕ) (hb : 0 < b) :
    Nat.testBit ((2 ^ (b * n) - 1) / (2 ^ b - 1)) i =
      decide (i < b * n ∧ i % b = 0) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hb' : 1 < (2 : ℕ) ^ b := one_lt_pow₀ (by decide) hb.ne'
    rw [geom_step b n hb, Nat.testBit_two_pow_mul_add _ hb', Nat.mul_add, Nat.mul_one]
    split
    next hi =>
      have ht : i < b * n + b := by omega
      have h1 : Nat.testBit 1 i = decide (0 = i) := Nat.testBit_two_pow (n := 0)
      rw [h1, Nat.mod_eq_of_lt hi]
      simp [ht, eq_comm]
    next hi =>
      have hm : (i - b) % b = i % b := by
        simpa [Nat.sub_add_cancel (show b ≤ i by omega)] using
          (Nat.add_mod_right (i - b) b).symm
      rw [ih, hm]
      simp only [show i - b < b * n ↔ i < b * n + b by omega]

/-- Addition is componentwise if no 9-bit column overflows. -/
private lemma digit_add {a b : ℕ}
    (h : ∀ i : ℕ, a / 512 ^ i % 512 + b / 512 ^ i % 512 < 512) (i : ℕ) :
    (a + b) / 512 ^ i % 512 = a / 512 ^ i % 512 + b / 512 ^ i % 512 := by
  have aux (j : ℕ) : (a + b) / 512 ^ j = a / 512 ^ j + b / 512 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, Nat.add_div (by decide : 0 < 512),
        if_neg (not_le.mpr (h j)), add_zero, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [aux, Nat.add_mod, Nat.mod_eq_of_lt (h i)]

private lemma shift_digit (a i : ℕ) :
    (512 * a) / 512 ^ (i + 1) % 512 = a / 512 ^ i % 512 := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 512)]

private lemma repeated_digit (c n i : ℕ) (hc : c < 512) :
    c * ((2 ^ (9 * n) - 1) / (2 ^ 9 - 1)) / 512 ^ i % 512 = if i < n then c else 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [geom_step 9 n (by decide), mul_add, mul_one, mul_left_comm c,
      show (2 : ℕ) ^ 9 = 512 by decide]
    rw [show (2 : ℕ) ^ 9 = 512 by decide] at ih
    cases i with
    | zero => simp [Nat.mod_eq_of_lt hc]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < 512),
        Nat.div_eq_of_lt hc, add_zero, ih]
      simp

/-- A digit of the combined mask is at most one. It is one at each
position surviving division by the six sieving primes. -/
private lemma wheel_bits :
  let R := fun (b n : ℕ) => ((1 <<< (b * n)) - 1) / ((1 <<< b) - 1)
  let O := R 9 60060
  let M := O ^^^ (R 18 30030 ||| R 27 20020 ||| R 45 12012 |||
    R 63 8580 ||| R 99 5460 ||| R 117 4620)
  ∀ i : ℕ, M / 512 ^ i % 512 ≤ 1 ∧
    (i < 60060 → i % 2 ≠ 0 → i % 3 ≠ 0 → i % 5 ≠ 0 →
      i % 7 ≠ 0 → i % 11 ≠ 0 → i % 13 ≠ 0 → 1 ≤ M / 512 ^ i % 512) := by
  intro R O M i
  let v := M / 512 ^ i % 512
  have rep (b n k : ℕ) (hb : 0 < b) :
      (R b n).testBit k = decide (k < b * n ∧ k % b = 0) := by
    simp only [R, Nat.shiftLeft_eq, one_mul]
    exact geom_bit b n k hb
  have col (k : ℕ) : v.testBit k = (decide (k < 9) && M.testBit (k + 9 * i)) := by
    have hpow : (512 : ℕ) ^ i = 2 ^ (9 * i) := by rw [pow_mul]; rfl
    dsimp only [v]
    rw [hpow, show 512 = (2 : ℕ) ^ 9 by decide, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have vle : v ≤ 1 := by
    have hmod : v = v % 2 ^ 1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_mod_two_pow]
      by_cases hk : k = 0
      · simp [hk]
      rw [col]
      by_cases h : k < 9
      · have aux (b n : ℕ) (hb : 0 < b) (hd : 9 ∣ b) : (R b n).testBit (k + 9 * i) = false := by
          rw [rep b n _ hb, decide_eq_false_iff_not]
          rintro ⟨_, hm⟩
          have := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero hm))
          omega
        simp only [M, O, Nat.testBit_xor, Nat.testBit_or, aux 9 60060 (by decide) (by decide),
          aux 18 30030 (by decide) (by decide),
          aux 27 20020 (by decide) (by decide),
          aux 45 12012 (by decide) (by decide),
          aux 63 8580 (by decide) (by decide),
          aux 99 5460 (by decide) (by decide),
          aux 117 4620 (by decide) (by decide)]
        simp
      · simp [h]
    have hm := Nat.mod_lt v (by decide : 0 < 2 ^ 1)
    omega
  refine ⟨vle, ?_⟩
  intro hi h2 h3 h5 h7 h11 h13
  have hbit : v.testBit 0 = true := by
    rw [col]
    simp only [M, O, Nat.testBit_xor, Nat.testBit_or, rep 9 60060 _ (by decide),
      rep 18 30030 _ (by decide),
      rep 27 20020 _ (by decide),
      rep 45 12012 _ (by decide),
      rep 63 8580 _ (by decide),
      rep 99 5460 _ (by decide),
      rep 117 4620 _ (by decide)]
    simp [show 9 * i < 9 * 60060 by omega, show 9 * i % 9 = 0 by omega,
      show 9 * i % 18 ≠ 0 by omega,
      show 9 * i % 27 ≠ 0 by omega,
      show 9 * i % 45 ≠ 0 by omega,
      show 9 * i % 63 ≠ 0 by omega,
      show 9 * i % 99 ≠ 0 by omega,
      show 9 * i % 117 ≠ 0 by omega]
  change 1 ≤ v
  rw [Nat.testBit_zero, decide_eq_true_eq] at hbit
  omega

/-- Multiplication by a geometric string convolves the wheel with a window.
At most 218 ones accumulate in any column, hence there is no carry. -/
private lemma wheel_window (M x : ℕ) (hx : 13 ≤ x)
    (hm : ∀ i : ℕ, M / 512 ^ i % 512 ≤ 1 ∧
      (i < 60060 → i % 2 ≠ 0 → i % 3 ≠ 0 → i % 5 ≠ 0 →
        i % 7 ≠ 0 → i % 11 ≠ 0 → i % 13 ≠ 0 → 1 ≤ M / 512 ^ i % 512))
    (n : ℕ) (hn : n ≤ 218) :
    let W := M * ((2 ^ (9 * n) - 1) / (2 ^ 9 - 1))
    (∀ i : ℕ, W / 512 ^ i % 512 ≤ n) ∧
      π (x + n) ≤ π x + W / 512 ^ (x % 30030 + n) % 512 := by
  let W (r : ℕ) := M * ((2 ^ (9 * r) - 1) / (2 ^ 9 - 1))
  change (∀ i : ℕ, W n / 512 ^ i % 512 ≤ n) ∧
      π (x + n) ≤ π x + W n / 512 ^ (x % 30030 + n) % 512
  induction n with
  | zero => simp [W]
  | succ n ih =>
    obtain ⟨hbound, hpi⟩ := ih (by omega)
    have step : W (n + 1) = M + 512 * W n := by
      unfold W
      rw [geom_step 9 n (by decide)]
      change M * (512 * _ + 1) = M + 512 * _
      ring
    have hshift (i : ℕ) : 512 * W n / 512 ^ i % 512 ≤ n := by
      cases i with
      | zero => simp
      | succ i => rw [shift_digit]; exact hbound i
    have hsum (i : ℕ) :
        W (n + 1) / 512 ^ i % 512 =
        M / 512 ^ i % 512 + 512 * W n / 512 ^ i % 512 := by
      rw [step]
      apply digit_add
      intro k
      have := (hm k).1
      have := hshift k
      omega
    constructor
    · intro i
      rw [hsum]
      have := (hm i).1
      have := hshift i
      omega
    · rw [hsum, ← add_assoc (x % 30030) n 1, shift_digit]
      have hstep : π (x + (n + 1)) = π (x + n) + (if (x + n + 1).Prime then 1 else 0) := by
        rw [← add_assoc]
        exact Nat.count_succ _ _
      rw [hstep]
      split
      next hp =>
        have hgood (q : ℕ) (h₁ : 2 ≤ q) (h₂ : q ≤ 13) (h₃ : q ∣ 30030) :
            (x % 30030 + n + 1) % q ≠ 0 := by
          have hr := (((Nat.mod_modEq x 30030).of_dvd h₃).add_right n).add_right 1
          intro hz
          have hd := Nat.dvd_of_mod_eq_zero ((show (x + n + 1) % q =
            (x % 30030 + n + 1) % q from hr.symm).trans hz)
          rcases hp.eq_one_or_self_of_dvd q hd with he | he <;> omega
        have hh := (hm (x % 30030 + n + 1)).2 (by omega)
          (hgood 2 (by decide) (by decide) (by decide))
          (hgood 3 (by decide) (by decide) (by decide))
          (hgood 5 (by decide) (by decide) (by decide))
          (hgood 7 (by decide) (by decide) (by decide))
          (hgood 11 (by decide) (by decide) (by decide))
          (hgood 13 (by decide) (by decide) (by decide))
        omega
      next => omega

/-- The eighth bit of each nine-bit column tests whether its count exceeds k.
The offset 255-k is repeated in every column of interest. -/
private lemma clear_columns {A O N k i : ℕ}
    (ho : O = (2 ^ (9 * N) - 1) / (2 ^ 9 - 1))
    (hi : i < N) (hk : k ≤ 255) (ha : ∀ r : ℕ, A / 512 ^ r % 512 ≤ 218)
    (ht : ((A + (255 - k) * O) &&& (O <<< 8)) = 0) :
    A / 512 ^ i % 512 ≤ k := by
  let B := (255 - k) * O
  have hB (r : ℕ) : B / 512 ^ r % 512 = if r < N then 255 - k else 0 := by
    unfold B
    rw [ho]
    exact repeated_digit (255 - k) N r (by omega)
  have hadd : (A + B) / 512 ^ i % 512 = A / 512 ^ i % 512 + (255 - k) := by
    rw [digit_add, hB, if_pos hi]
    intro r
    rw [hB]
    have := ha r
    split <;> omega
  have hmark : (O <<< 8).testBit (8 + 9 * i) = true := by
    rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, ho, geom_bit _ _ _ (by decide)]
    simp [show 9 * i < 9 * N by omega]
  have hbit := congrArg (fun z : ℕ => z.testBit (8 + 9 * i)) ht
  change ((A + B) &&& (O <<< 8)).testBit (8 + 9 * i) = _ at hbit
  rw [Nat.testBit_and, hmark, Bool.and_true] at hbit
  have hlow : ((A + B) / 512 ^ i % 512).testBit 8 = false := by
    rw [show (512 : ℕ) ^ i = 2 ^ (9 * i) by rw [pow_mul]; rfl,
      show 512 = (2 : ℕ) ^ 9 by decide, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      hbit]
    simp
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hlow
  have := Nat.mod_lt ((A + B) / 512 ^ i) (by decide : 0 < 512)
  omega

private lemma segment {x y : ℕ} (hx : 13 ≤ x) (lo n k : ℕ)
    (hl : lo ≤ y) (hu : y ≤ n) (hn : n ≤ 218) (hk : k ≤ 255) (hp : k ≤ π lo)
    (cert :
      let R := fun (b n : ℕ) => ((1 <<< (b * n)) - 1) / ((1 <<< b) - 1)
      let O := R 9 60060
      let M := O ^^^ (R 18 30030 ||| R 27 20020 ||| R 45 12012 |||
        R 63 8580 ||| R 99 5460 ||| R 117 4620)
      ((M * R 9 n + (255 - k) * O) &&& (O <<< 8)) = 0) :
    π (x + y) ≤ π x + π y := by
  let R := fun (b n : ℕ) => ((1 <<< (b * n)) - 1) / ((1 <<< b) - 1)
  let O := R 9 60060
  let M := O ^^^ (R 18 30030 ||| R 27 20020 ||| R 45 12012 |||
    R 63 8580 ||| R 99 5460 ||| R 117 4620)
  have hr (b r : ℕ) : R b r = (2 ^ (b * r) - 1) / (2 ^ b - 1) := by
    simp only [R, Nat.shiftLeft_eq, one_mul]
  obtain ⟨hwidth, hpi⟩ := wheel_window M x hx wheel_bits n hn
  change ((M * R 9 n + (255 - k) * O) &&& (O <<< 8)) = 0 at cert
  rw [hr 9 n] at cert
  have hcount := clear_columns (i := x % 30030 + n) (hr 9 60060) (by omega) hk
    (fun i => (hwidth i).trans hn) cert
  exact (Nat.monotone_primeCounting (Nat.add_le_add_left hu x)).trans
    (hpi.trans (Nat.add_le_add_left (hcount.trans (hp.trans (Nat.monotone_primeCounting hl))) _))

/-- The coprimality mask is periodic modulo 2·3·5·7·11·13 = 30030.
The first 218 positions of a second period handle windows crossing the seam.
Each checked endpoint covers an interval by monotonicity of prime counting. -/
theorem short_interval {x y : ℕ} (hy : 2 ≤ y) (hxy : 2 * y < x) (hcap : y ≤ 218) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  by_cases hx : 13 ≤ x
  swap
  · have small : ∀ a : Fin 13, ∀ b : Fin 6, 2 ≤ b.val → 2 * b.val < a.val →
        π (a.val + b.val) ≤ π a.val + π b.val := by decide +kernel
    exact small ⟨x, by omega⟩ ⟨y, by omega⟩ hy hxy
  by_cases h2 : y ≤ 2
  · exact segment hx 2 2 1 (by omega) h2 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h6 : y ≤ 6
  · exact segment hx 3 6 2 (by omega) h6 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h12 : y ≤ 12
  · exact segment hx 7 12 4 (by omega) h12 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h20 : y ≤ 20
  · exact segment hx 13 20 6 (by omega) h20 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h30 : y ≤ 30
  · exact segment hx 21 30 8 (by omega) h30 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h42 : y ≤ 42
  · exact segment hx 31 42 11 (by omega) h42 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h56 : y ≤ 56
  · exact segment hx 43 56 14 (by omega) h56 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h66 : y ≤ 66
  · exact segment hx 57 66 16 (by omega) h66 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h80 : y ≤ 80
  · exact segment hx 67 80 19 (by omega) h80 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h92 : y ≤ 92
  · exact segment hx 81 92 22 (by omega) h92 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h108 : y ≤ 108
  · exact segment hx 93 108 24 (by omega) h108 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h134 : y ≤ 134
  · exact segment hx 109 134 29 (by omega) h134 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h150 : y ≤ 150
  · exact segment hx 135 150 32 (by omega) h150 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h168 : y ≤ 168
  · exact segment hx 151 168 36 (by omega) h168 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h182 : y ≤ 182
  · exact segment hx 169 182 39 (by omega) h182 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h196 : y ≤ 196
  · exact segment hx 183 196 42 (by omega) h196 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h212 : y ≤ 212
  · exact segment hx 197 212 45 (by omega) h212 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  exact segment hx 213 218 47 (by omega) hcap (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

/-- In a least exceptional length, every shorter interval starting
at or after its left endpoint satisfies the usual prime count bound. -/
theorem least_skew_window {a b : ℕ} (hb : 2 ≤ b) (hab : 2*b < a)
    (hbad : π a + π b < π (a+b)) :
    ∃ x y : ℕ, 2 ≤ y ∧ 2*y < x ∧ π x + π y < π (x+y) ∧
      ∀ i h : ℕ, 2 ≤ h → h < y → π (x+i+h) ≤ π (x+i) + π h := by
  classical
  have ex : ∃ y : ℕ, 2 ≤ y ∧ ∃ x : ℕ, 2*y < x ∧ π x + π y < π (x+y) :=
    ⟨b, hb, a, hab, hbad⟩
  let y := Nat.find ex
  obtain ⟨hy, x, hxy, he⟩ := Nat.find_spec ex
  refine ⟨x, y, hy, hxy, he, ?_⟩
  intro i h hh hlt
  by_contra! hc
  exact Nat.find_min ex hlt ⟨hh, x+i, by omega, hc⟩

private lemma pi_step (n : ℕ) :
    π (n+1) = π n + (if (n+1).Prime then 1 else 0) :=
  Nat.count_succ _ _

private lemma pi_step_le (n : ℕ) : π (n+1) ≤ π n + 1 := by
  rw [pi_step]
  split <;> omega

private lemma prime_of_jump {n : ℕ} (h : π n < π (n+1)) : (n+1).Prime := by
  rw [pi_step] at h
  split at h
  · assumption
  · omega

private lemma pi_no_jump {n : ℕ} (hp : ¬ (n+1).Prime) : π (n+1) = π n := by
  rw [pi_step, if_neg hp, Nat.add_zero]

private lemma odd_residue {n : ℕ} (hn : 3 < n) (hp : n.Prime) : n%2 = 1 := by
  rcases hp.eq_two_or_odd with h | h <;> omega

private lemma nonzero_mod_three {n : ℕ} (hn : 3 < n) (hp : n.Prime) : n%3 ≠ 0 := by
  intro h
  have hd : 3 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr h
  rcases hp.eq_one_or_self_of_dvd 3 hd with he | he <;> omega

/-- Trimming one site at either end forces both endpoints prime,
the length composite, and the overshoot to be exactly one. -/
theorem skew_ends {x y : ℕ} (hy : 7 ≤ y) (hxy : 2*y < x)
    (he : π x + π y < π (x+y))
    (sub : ∀ i h : ℕ, 2 ≤ h → h < y → π (x+i+h) ≤ π (x+i) + π h) :
    (x+1).Prime ∧ (x+y).Prime ∧ ¬ y.Prime ∧ y%2 = 1 ∧
      π (x+y) = π x + π y + 1 := by
  have l := sub 1 (y-1) (by omega) (by omega)
  have r := sub 0 (y-1) (by omega) (by omega)
  rw [show x+1+(y-1) = x+y by omega] at l
  rw [Nat.add_zero] at r
  have hm : π (y-1) ≤ π y := Nat.monotone_primeCounting (by omega)
  have hu := pi_step_le x
  have hp : (x+1).Prime := prime_of_jump (by omega)
  have hq : (x+y).Prime := by
    have h := prime_of_jump (n := x+(y-1)) (by
      rw [show x+(y-1)+1 = x+y by omega]
      omega)
    rwa [show x+(y-1)+1 = x+y by omega] at h
  have hny : ¬ y.Prime := by
    intro hpy
    have h := pi_step (y-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y), if_pos hpy] at h
    omega
  have h1 := odd_residue (by omega) hp
  have h2 := odd_residue (by omega) hq
  exact ⟨hp, hq, hny, by omega, by omega⟩

/-- Any cut into two intervals of lengths at least two must be a
strict point of subadditivity for the length alone. -/
theorem skew_strict_cuts {x y : ℕ} (he : π x + π y < π (x+y))
    (sub : ∀ i h : ℕ, 2 ≤ h → h < y → π (x+i+h) ≤ π (x+i) + π h)
    (u v : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hs : u+v=y) : π y < π u + π v := by
  have l := sub 0 u hu (by omega)
  have r := sub u v hv (by omega)
  rw [Nat.add_zero] at l
  rw [Nat.add_assoc, hs] at r
  omega

/-- The prime counts at both ends strictly dominate all suffixes of
(0,y] as long as at least two places are left after a trim. -/
theorem skew_end_counts {x y : ℕ} (he : π x + π y < π (x+y))
    (sub : ∀ i h : ℕ, 2 ≤ h → h < y → π (x+i+h) ≤ π (x+i) + π h)
    (d : ℕ) (hd : 1 ≤ d) (ht : d+2 ≤ y) :
    π x + π y < π (x+d) + π (y-d) ∧
    π (x+(y-d)) + π y < π (x+y) + π (y-d) := by
  have l := sub d (y-d) (by omega) (by omega)
  have r := sub 0 (y-d) (by omega) (by omega)
  rw [show x+d+(y-d) = x+y by omega] at l
  rw [Nat.add_zero] at r
  omega
/-- In a tight split, the prefix and suffix of length u both attain
the full allowance π(u). Interchanging u and v gives the other two equalities. -/
theorem skew_cut_profile {x y : ℕ} (he : π x + π y < π (x+y))
    (sub : ∀ i h : ℕ, 2 ≤ h → h < y → π (x+i+h) ≤ π (x+i) + π h)
    (u v : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hs : u+v=y) :
    π y < π u + π v ∧
      (π u + π v = π y + 1 →
        π (x+u) = π x + π u ∧ π (x+y) = π (x+v) + π u) := by
  refine ⟨skew_strict_cuts he sub u v hu hv hs, ?_⟩
  intro hsum
  have l := sub 0 u hu (by omega)
  have r := sub u v hv (by omega)
  have l' := sub 0 v hv (by omega)
  have r' := sub v u hu (by omega)
  rw [Nat.add_zero] at l l'
  rw [Nat.add_assoc, hs] at r
  rw [Nat.add_assoc, Nat.add_comm v u, hs] at r'
  omega


private lemma jump_before {u v : ℕ} (hp : (u+1).Prime) (h : u+1 ≤ v) :
    π u + 1 ≤ π v := by
  have hs := pi_step u
  rw [if_pos hp] at hs
  exact hs.symm.le.trans (Nat.monotone_primeCounting h)

private lemma even_site {u : ℕ} (hu : 3 < u+1) (he : (u+1)%2 = 0) :
    π (u+1) = π u := by
  apply pi_no_jump
  intro hp
  have := odd_residue hu hp
  omega

private lemma twin_if_dense {z : ℕ} (hz : 3 < z) (hpar : z%2 = 0)
    (h : π z + 2 ≤ π (z+3)) : (z+1).Prime ∧ (z+3).Prime := by
  have h1 := pi_step_le z
  have h2 := even_site (u := z+1) (by omega) (by omega)
  have h3 := pi_step_le (z+2)
  change π (z+2) = π (z+1) at h2
  change π (z+3) ≤ π (z+2) + 1 at h3
  refine ⟨prime_of_jump (by omega), prime_of_jump (n := z+2) ?_⟩
  change π (z+2) < π (z+3)
  omega

private lemma twin_residue {z : ℕ} (hz : 3 < z)
    (hp : (z+1).Prime) (hq : (z+3).Prime) : z%6 = 4 := by
  have m1 := nonzero_mod_three (by omega) hp
  have m2 := nonzero_mod_three (by omega) hq
  have m3 := odd_residue (by omega) hp
  rw [Nat.add_mod, ← Nat.mod_mod_of_dvd z (by decide : 3 ∣ 6)] at m1 m2
  rw [Nat.add_mod, ← Nat.mod_mod_of_dvd z (by decide : 2 ∣ 6)] at m3
  have : z%6 = 0 ∨ z%6 = 1 ∨ z%6 = 2 ∨ z%6 = 3 ∨ z%6 = 4 ∨ z%6 = 5 := by omega
  rcases this with h|h|h|h|h|h <;> rw [h] at m1 m2 m3 ⊢ <;> omega

/-- If the length is two past a prime, both extreme pairs are twins.
In particular x is 4 and y is 3 modulo six, and the length cannot also
be four past a prime. -/
theorem skew_twin_ends {x y : ℕ} (hy : 7 ≤ y) (hxy : 2*y < x)
    (he : π x + π y < π (x+y))
    (sub : ∀ i h : ℕ, 2 ≤ h → h < y → π (x+i+h) ≤ π (x+i) + π h)
    (hp : (y-2).Prime) :
    (x+1).Prime ∧ (x+3).Prime ∧ (x+y-2).Prime ∧ (x+y).Prime ∧
      x%6 = 4 ∧ y%6 = 3 ∧ ¬ (y-4).Prime := by
  obtain ⟨hleft, hright, _, hodd, _⟩ := skew_ends hy hxy he sub
  have hl := odd_residue (by omega) hleft
  have hr := odd_residue (by omega) hright
  have hgap : π (y-3) + 1 ≤ π y := by
    apply jump_before _ (by omega)
    rwa [show y-3+1 = y-2 by omega]
  obtain ⟨l, r⟩ := skew_end_counts he sub 3 (by decide) (by omega)
  obtain ⟨_, h3⟩ := twin_if_dense (z := x) (by omega) (by omega) (by omega)
  rw [show x+(y-3) = x+y-3 by omega] at r
  have hr2 : (x+y-2).Prime := by
    have hpair := twin_if_dense (z := x+y-3) (by omega) (by omega) (by
      rw [Nat.sub_add_cancel (by omega : 3 ≤ x+y)]
      omega)
    rw [show x+y-3+1 = x+y-2 by omega] at hpair
    exact hpair.1
  have mx := twin_residue (by omega) hleft h3
  have mr : (x+y-3)%6 = 4 := by
    apply twin_residue (by omega)
    · rwa [show x+y-3+1 = x+y-2 by omega]
    · rwa [Nat.sub_add_cancel (by omega : 3 ≤ x+y)]
  have my : y%6 = 3 := by
    have hsum : (x+y)%6 = 1 := by
      calc
        _ = ((x+y-3)+3)%6 := by rw [Nat.sub_add_cancel (by omega : 3 ≤ x+y)]
        _ = 1 := by rw [Nat.add_mod, mr]
    rw [Nat.add_mod, mx] at hsum
    omega
  refine ⟨hleft, h3, hr2, hright, mx, my, ?_⟩
  intro hp4
  have hgap4 : π (y-5) + 1 ≤ π (y-3) := by
    apply jump_before _ (by omega)
    rwa [show y-5+1 = y-4 by omega]
  have l5 := (skew_end_counts he sub 5 (by decide) (by omega)).1
  have e1 := pi_step_le x
  have e2 := even_site (u := x+1) (by omega) (by omega)
  have e3 := pi_step_le (x+2)
  have e4 := even_site (u := x+3) (by omega) (by omega)
  have e5 : π (x+4+1) = π (x+4) := by
    apply pi_no_jump
    intro hp5
    have m5 := nonzero_mod_three (by omega) hp5
    change (x+5)%3 ≠ 0 at m5
    rw [Nat.add_mod, ← Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6), mx] at m5
    exact m5 rfl
  change π (x+2) = π (x+1) at e2
  change π (x+3) ≤ π (x+2) + 1 at e3
  change π (x+4) = π (x+3) at e4
  change π (x+5) = π (x+4) at e5
  omega

/-- Prime lengths shifted by two force two simultaneous pairs of twins.
Only the indicated exceptional intervals with exact excess one remain. -/
def H1 : Prop :=
  ∀ x y : ℕ, 218 < y → 2*y < x → (y-2).Prime → ¬ (y-4).Prime →
    x%6 = 4 → y%6 = 3 → ¬ y.Prime →
    (x+1).Prime → (x+3).Prime → (x+y-2).Prime → (x+y).Prime →
    (∀ u v : ℕ, 2 ≤ u → 2 ≤ v → u+v=y → π y < π u + π v ∧
      (π u + π v = π y + 1 →
        π (x+u) = π x + π u ∧ π (x+y) = π (x+v) + π u)) →
    (∀ i h : ℕ, 2 ≤ h → h < y → i+h ≤ y → π (x+i+h) ≤ π (x+i) + π h) →
    π (x+y) ≠ π x + π y + 1

/-- The other possible least exception has both y and y-2 composite.
All shorter subintervals inside it obey the prime count bound. -/
def H2 : Prop :=
  ∀ x y : ℕ, 218 < y → 2*y < x → ¬ (y-2).Prime → ¬ y.Prime → y%2 = 1 →
    (x+1).Prime → (x+y).Prime →
    (∀ u v : ℕ, 2 ≤ u → 2 ≤ v → u+v=y → π y < π u + π v ∧
      (π u + π v = π y + 1 →
        π (x+u) = π x + π u ∧ π (x+y) = π (x+v) + π u)) →
    (∀ i h : ℕ, 2 ≤ h → h < y → i+h ≤ y → π (x+i+h) ≤ π (x+i) + π h) →
    π (x+y) ≠ π x + π y + 1

theorem reduce_skew
    (short : ∀ {x y : ℕ}, 2 ≤ y → 2*y < x → y ≤ 218 → π (x+y) ≤ π x + π y)
    (h1 : H1) (h2 : H2) (a b : ℕ) (hb : 2 ≤ b) (hab : 2*b < a) :
    π (a+b) ≤ π a + π b := by
  by_contra! bad
  obtain ⟨x, y, hy, hxy, he, sub⟩ := least_skew_window hb hab bad
  have hbig : 218 < y := lt_of_not_ge fun hs => (not_lt_of_ge (short hy hxy hs)) he
  obtain ⟨hp, hq, hny, ho, heq⟩ := skew_ends (by omega) hxy he sub
  have cuts := skew_cut_profile he sub
  have inside : ∀ i h : ℕ, 2 ≤ h → h < y → i+h ≤ y → π (x+i+h) ≤ π (x+i) + π h :=
    fun i h hh hlt _ => sub i h hh hlt
  by_cases ht : (y-2).Prime
  · obtain ⟨_, h3, hr, _, mx, my, hn4⟩ := skew_twin_ends (by omega) hxy he sub ht
    exact h1 x y hbig hxy ht hn4 mx my hny hp h3 hr hq cuts inside heq
  · exact h2 x y hbig hxy ht hny ho hp hq cuts inside heq

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 x y hy hxy _ _ _ _
  exact reduce_skew short_interval h1 h2 x y (by omega) hxy

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H2_R1
