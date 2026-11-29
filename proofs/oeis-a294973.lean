import OMAStatements.S_oeis_a294973
import Mathlib

/-!
# oeis-a294973: recurrence and generating function for the convergents to sqrt(7)/2

Write sqrt 7 / 2 = (sqrt 28 + 0) / 4. The integer algorithm for the continued fraction tracks the
complete quotients as (sqrt 28 + m) / d; its states are periodic (period 4) and a decidable check
shows that each step agrees with the real computation in Mathlib. So the partial quotients are
1, 3, 10, 3, 2, 3, 10, 3, 2, ... and the denominators satisfy the three-term recurrence with
these coefficients. The shift u(n) = x(n + 8) - 254 x(n + 4) + x(n) solves the same recurrence
and vanishes at n = 0, 1, which gives Barker's recurrence. The generating function follows by
comparing coefficients: the recurrence for n >= 8 and the computed initial terms below.

Source: OEIS A294973, https://oeis.org/A294973.
-/
namespace OMA.P_oeis_a294973

open GenContFract

/-- One step of the integer algorithm for the continued fraction of `sqrt 28`:
the complete quotient `(sqrt 28 + m) / d` goes to `(sqrt 28 + m') / d'`. -/
def nxt (x : ℤ × ℤ) : ℤ × ℤ :=
  ((x.1 + 5) / x.2 * x.2 - x.1, (28 - ((x.1 + 5) / x.2 * x.2 - x.1) ^ 2) / x.2)

/-- The states `(m, d)` of the algorithm. -/
def st : ℕ → ℤ × ℤ
  | 0 => (0, 4)
  | n + 1 => nxt (st n)

/-- The partial quotients. -/
def pq (n : ℕ) : ℤ := ((st n).1 + 5) / (st n).2

/-- The state conditions that make one step of the algorithm agree with the real computation. -/
def Good (x : ℤ × ℤ) : Prop :=
  0 < x.2 ∧ 0 < (nxt x).2 ∧ (x.1 + 5) / x.2 * x.2 - x.1 ≤ 5 ∧
    6 ≤ ((x.1 + 5) / x.2 + 1) * x.2 - x.1 ∧
    x.2 * (nxt x).2 = 28 - (nxt x).1 ^ 2

instance (x : ℤ × ℤ) : Decidable (Good x) := by unfold Good; infer_instance

theorem st_period (n : ℕ) : st (n + 5) = st (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => show nxt (st (n + 5)) = nxt (st (n + 1)); rw [ih]

theorem good_st (n : ℕ) : Good (st n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      rw [st_period]; exact ih _ (by omega)

theorem pq_period (n : ℕ) : pq (n + 5) = pq (n + 1) := by
  simp only [pq, st_period]

lemma sqrt_lo : (5 : ℝ) < Real.sqrt 28 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt_hi : Real.sqrt 28 < 6 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt_sq : Real.sqrt 28 ^ 2 = 28 := Real.sq_sqrt (by norm_num)

/-- The real step, given the integer conditions. -/
lemma real_step (x : ℤ × ℤ) (h : Good x) :
    ⌊(Real.sqrt 28 + x.1) / x.2⌋ = (x.1 + 5) / x.2 ∧
    Int.fract ((Real.sqrt 28 + x.1) / x.2) ≠ 0 ∧
    (Int.fract ((Real.sqrt 28 + x.1) / x.2))⁻¹ =
      (Real.sqrt 28 + (nxt x).1) / (nxt x).2 := by
  obtain ⟨hQ, hQ', h1, h2, h3⟩ := h
  set q := (x.1 + 5) / x.2 with hq
  have hm : (nxt x).1 = q * x.2 - x.1 := rfl
  set m' := (nxt x).1
  set Q' := (nxt x).2
  have hQr : (0 : ℝ) < x.2 := by exact_mod_cast hQ
  have hQr' : (0 : ℝ) < Q' := by exact_mod_cast hQ'
  have h1r : ((q * x.2 - x.1 : ℤ) : ℝ) ≤ 5 := by exact_mod_cast h1
  have h2r : (6 : ℝ) ≤ (((q + 1) * x.2 - x.1 : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h1r h2r
  have hfl : ⌊(Real.sqrt 28 + x.1) / x.2⌋ = q := by
    rw [Int.floor_eq_iff, le_div_iff₀ hQr, div_lt_iff₀ hQr]
    constructor <;> nlinarith [sqrt_lo, sqrt_hi]
  have hfr : Int.fract ((Real.sqrt 28 + x.1) / x.2) = (Real.sqrt 28 - m') / x.2 := by
    rw [Int.fract, hfl, hm]; push_cast; field_simp; ring
  have hne : Real.sqrt 28 - m' ≠ 0 := by
    have : ((x.2 * Q' : ℤ) : ℝ) = 28 - (m' : ℝ) ^ 2 := by rw [h3]; push_cast; ring
    push_cast at this
    intro h0
    have : (m' : ℝ) = Real.sqrt 28 := by linarith
    have hm1 : (m' : ℝ) ≤ 5 := by rw [hm]; push_cast; linarith
    linarith [sqrt_lo]
  refine ⟨hfl, ?_, ?_⟩
  · rw [hfr]; exact div_ne_zero hne hQr.ne'
  · rw [hfr, inv_div]
    have h3r : ((x.2 * Q' : ℤ) : ℝ) = 28 - (m' : ℝ) ^ 2 := by rw [h3]; push_cast; ring
    push_cast at h3r
    rw [div_eq_div_iff hne hQr'.ne']
    nlinarith [sqrt_sq]

lemma stream_eq (n : ℕ) : IntFractPair.stream (Real.sqrt 7 / 2) n =
    some (IntFractPair.of ((Real.sqrt 28 + (st n).1) / (st n).2)) := by
  induction n with
  | zero =>
    rw [IntFractPair.stream_zero]
    have h28 : Real.sqrt 28 = 2 * Real.sqrt 7 := by
      rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    simp only [st, h28]; push_cast; ring_nf
  | succ n ih =>
    obtain ⟨-, hfr, hinv⟩ := real_step (st n) (good_st n)
    rw [IntFractPair.stream_succ_of_some ih (by simpa [IntFractPair.of] using hfr)]
    simp only [IntFractPair.of] at hinv ⊢
    rw [hinv]; rfl

lemma s_get (n : ℕ) : (GenContFract.of (Real.sqrt 7 / 2)).s.get? n =
    some ⟨1, (pq (n + 1) : ℝ)⟩ := by
  rw [get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_eq (n + 1))]
  obtain ⟨hfl, -, -⟩ := real_step (st (n + 1)) (good_st (n + 1))
  simp only [IntFractPair.of, hfl, pq]

/-- Integer coefficients expressing a solution of the recurrence via its first two terms:
`cf n = ((α n, β n), (α (n+1), β (n+1)))` with `x n = α n * x 0 + β n * x 1`. -/
def cf : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | n + 1 => ((cf n).2, (pq (n + 2) * (cf n).2.1 + (cf n).1.1, pq (n + 2) * (cf n).2.2 + (cf n).1.2))

theorem rec (n : ℕ) : OMA.S_oeis_a294973.a (n + 2) =
    (pq (n + 2) : ℝ) * OMA.S_oeis_a294973.a (n + 1) + OMA.S_oeis_a294973.a n := by
  have := dens_recurrence (g := GenContFract.of (Real.sqrt 7 / 2)) (s_get (n + 1)) rfl rfl
  simpa [OMA.S_oeis_a294973.a] using this

theorem closed (n : ℕ) :
    OMA.S_oeis_a294973.a n = (cf n).1.1 * OMA.S_oeis_a294973.a 0 +
        (cf n).1.2 * OMA.S_oeis_a294973.a 1 ∧
    OMA.S_oeis_a294973.a (n + 1) = (cf n).2.1 * OMA.S_oeis_a294973.a 0 +
        (cf n).2.2 * OMA.S_oeis_a294973.a 1 := by
  induction n with
  | zero => simp [cf]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [rec, ih.1, ih.2]
    simp only [cf]; push_cast; ring

theorem main : ∀ n : ℕ, OMA.S_oeis_a294973.a (n + 8) =
    254 * OMA.S_oeis_a294973.a (n + 4) - OMA.S_oeis_a294973.a n := by
  let u : ℕ → ℝ := fun n => OMA.S_oeis_a294973.a (n + 8) -
    254 * OMA.S_oeis_a294973.a (n + 4) + OMA.S_oeis_a294973.a n
  have hu : ∀ n, u (n + 2) = (pq (n + 2) : ℝ) * u (n + 1) + u n := by
    intro n
    have e1 := rec n
    have e2 := rec (n + 4)
    have e3 := rec (n + 8)
    have q1 : pq (n + 4 + 2) = pq (n + 2) := by
      rw [show n + 4 + 2 = (n + 1) + 5 by omega, pq_period]
    have q2 : pq (n + 8 + 2) = pq (n + 2) := by
      rw [show n + 8 + 2 = (n + 5) + 5 by omega, pq_period,
        show n + 5 + 1 = (n + 1) + 5 by omega, pq_period]
    rw [q1] at e2; rw [q2] at e3
    simp only [u, show n + 2 + 8 = n + 8 + 2 by omega, show n + 2 + 4 = n + 4 + 2 by omega,
      show n + 1 + 8 = n + 8 + 1 by omega, show n + 1 + 4 = n + 4 + 1 by omega]
    rw [e1, e2, e3]; ring
  have c0 : (cf 8).1.1 - 254 * (cf 4).1.1 + 1 = 0 ∧
      (cf 8).1.2 - 254 * (cf 4).1.2 = 0 ∧
      (cf 8).2.1 - 254 * (cf 4).2.1 = 0 ∧
      (cf 8).2.2 - 254 * (cf 4).2.2 + 1 = 0 := by
    set_option maxRecDepth 100000 in decide
  obtain ⟨hA, hB, hA1, hB1⟩ := c0
  have hA' : (((cf 8).1.1 - 254 * (cf 4).1.1 + 1 : ℤ) : ℝ) = 0 := by rw [hA]; simp
  have hB' : (((cf 8).1.2 - 254 * (cf 4).1.2 : ℤ) : ℝ) = 0 := by rw [hB]; simp
  have hA1' : (((cf 8).2.1 - 254 * (cf 4).2.1 : ℤ) : ℝ) = 0 := by rw [hA1]; simp
  have hB1' : (((cf 8).2.2 - 254 * (cf 4).2.2 + 1 : ℤ) : ℝ) = 0 := by rw [hB1]; simp
  push_cast at hA' hB' hA1' hB1'
  have u0 : u 0 = 0 := by
    simp only [u]; rw [(closed 8).1, (closed 4).1]
    linear_combination OMA.S_oeis_a294973.a 0 * hA' + OMA.S_oeis_a294973.a 1 * hB'
  have u1 : u 1 = 0 := by
    simp only [u]; rw [(closed 8).2, (closed 4).2]
    linear_combination OMA.S_oeis_a294973.a 0 * hA1' + OMA.S_oeis_a294973.a 1 * hB1'
  have hz : ∀ n, u n = 0 ∧ u (n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨u0, u1⟩
    | succ n ih => exact ⟨ih.2, by rw [hu, ih.1, ih.2]; ring⟩
  intro n
  have := (hz n).1
  simp only [u] at this
  linarith


lemma a_zero : OMA.S_oeis_a294973.a 0 = 1 := GenContFract.zeroth_den_eq_one

lemma a_one : OMA.S_oeis_a294973.a 1 = 3 := by
  have := GenContFract.first_den_eq (s_get 0)
  rw [OMA.S_oeis_a294973.a, this]
  have : pq (0 + 1) = 3 := by decide
  rw [this]; norm_num

lemma a_val (n : ℕ) : OMA.S_oeis_a294973.a n = (cf n).1.1 + 3 * (cf n).1.2 := by
  rw [(closed n).1, a_zero, a_one]; ring

open PowerSeries in
theorem full :
    (∀ n : ℕ, OMA.S_oeis_a294973.a (n + 8) = 254 * OMA.S_oeis_a294973.a (n + 4) -
      OMA.S_oeis_a294973.a n) ∧
    PowerSeries.mk OMA.S_oeis_a294973.a *
        ((1 - 16 * X ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4)) =
      (1 + 3 * X - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4) := by
  refine ⟨main, ?_⟩
  have hD : ((1 - 16 * X ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4) : ℝ⟦X⟧) =
      1 - C (254 : ℝ) * X ^ 4 + X ^ 8 := by rw [map_ofNat C 254]; ring
  have hN : ((1 + 3 * X - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4) : ℝ⟦X⟧) =
      1 + C (3 : ℝ) * X ^ 1 + C (31 : ℝ) * X ^ 2 + C (96 : ℝ) * X ^ 3 - C (31 : ℝ) * X ^ 4 +
        C (3 : ℝ) * X ^ 5 - C (1 : ℝ) * X ^ 6 := by
    rw [map_ofNat C 3, map_ofNat C 31, map_ofNat C 96, map_one]; ring
  rw [hD, hN]
  ext n
  have e : ∀ k : ℕ, coeff n (PowerSeries.mk OMA.S_oeis_a294973.a * X ^ k) =
      if k ≤ n then OMA.S_oeis_a294973.a (n - k) else 0 := by
    intro k; rw [coeff_mul_X_pow']; simp
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (PowerSeries.mk _) (C _),
    coeff_C_mul, e, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp [a_val, coeff_X] <;> norm_num [cf, pq, st, nxt]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have := main m
    simp only [show m + 8 - 8 = m by omega, show m + 8 - 4 = m + 4 by omega]
    simp [coeff_X, show (4 ≤ m + 8) by omega]
    linarith

end OMA.P_oeis_a294973

theorem OMA.solution : type_of% @OMA.S_oeis_a294973.main := OMA.P_oeis_a294973.full
