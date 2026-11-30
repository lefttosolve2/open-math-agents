import OMAStatements.S_oeis_a022030

-- Problem: A022030: For even n, a(n+2) is the greatest integer such that a(n+2)/a(n+1) < a(n+1)/a(n); for odd n, the least integer such that a(n+2)/a(n+1) > a(n+1)/a(n); a(0) = 4, a(1) = 16.
-- Upstream: formal-conjectures statements/oeis-a022030.lean:0 (declaration OMA.S_oeis_a022030.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea. Barker's part: b is the linear sequence 4, 16, 63, 249, b(n+4) = 4b(n+3) - b(n+1) + b(n),
-- D(n) = b(n+1)^2 - b(n)b(n+2) and G(n) = (-1)^n D(n). G satisfies a linear recurrence of order 6, and
-- multiplying it by 10x^4 + 30x^2 + 5x + 2 gives 10G(n+10) = 145G(n+7) + 58G(n+6) + 465G(n+5) + G(n+4)
-- + 15G(n+3) + 24G(n+2) + 5G(n+1) + 2G(n) with nonnegative coefficients; with 39b(n) <= 10b(n+1) this
-- carries 0 < G(n) <= b(n) from n..n+9 to n+10. That is the window of the mixed rule (0 < D <= b for even
-- n, -b <= D < 0 for odd n), so a = b. Hasler's part: t' is the linear sequence 4, 16, 63,
-- t'(n+3) = 4t'(n+2) - t'(n); its D satisfies D(n+3) = 4D(n+1) + D(n), so 0 < D(n) <= t'(n) by
-- induction, which is the window of the original rule, so t = t'. The g.f.s follow by comparing
-- coefficients.

namespace P1A022030

/-- Barker's linear sequence as 4-tuples. -/
def bt : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (4, 16, 63, 249)
  | n + 1 => ((bt n).2.1, (bt n).2.2.1, (bt n).2.2.2,
      4 * (bt n).2.2.2 - (bt n).2.1 + (bt n).1)

/-- b(n). -/
def b (n : ℕ) : ℤ := (bt n).1

theorem b_rec (n : ℕ) : b (n + 4) = 4 * b (n + 3) - b (n + 1) + b n := rfl

theorem b_grow (n : ℕ) : 0 < b n ∧ 39 * b n ≤ 10 * b (n + 1) ∧ 39 * b (n + 1) ≤ 10 * b (n + 2) ∧
    39 * b (n + 2) ≤ 10 * b (n + 3) := by
  induction n with
  | zero => decide
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have r : b (k + 4) = 4 * b (k + 3) - b (k + 1) + b k := b_rec k
    show 0 < b (k + 1) ∧ 39 * b (k + 1) ≤ 10 * b (k + 2) ∧ 39 * b (k + 2) ≤ 10 * b (k + 3) ∧
      39 * b (k + 3) ≤ 10 * b (k + 4)
    refine ⟨by omega, h2, h3, by omega⟩

/-- D(n) = b(n+1)^2 - b(n) b(n+2). -/
def D (n : ℕ) : ℤ := b (n + 1) ^ 2 - b n * b (n + 2)

/-- G(n) = (-1)^n D(n). -/
def G (n : ℕ) : ℤ := (-1) ^ n * D n

theorem D_rec (n : ℕ) : D (n + 6) = D n - 3 * D (n + 2) - 15 * D (n + 3) + 3 * D (n + 4) := by
  simp only [D, b_rec]; ring

theorem G_rec (n : ℕ) : G (n + 6) = G n - 3 * G (n + 2) + 15 * G (n + 3) + 3 * G (n + 4) := by
  unfold G
  rw [D_rec n]
  ring

theorem G_mul (n : ℕ) : 10 * G (n + 10) = 145 * G (n + 7) + 58 * G (n + 6) + 465 * G (n + 5) +
    G (n + 4) + 15 * G (n + 3) + 24 * G (n + 2) + 5 * G (n + 1) + 2 * G n := by
  linear_combination 10 * G_rec (n + 4) + 30 * G_rec (n + 2) + 5 * G_rec (n + 1) + 2 * G_rec n

theorem G_win (n : ℕ) : 0 < G n ∧ G n ≤ b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    have := G_mul k
    have := ih k (by omega); have := ih (k + 1) (by omega); have := ih (k + 2) (by omega)
    have := ih (k + 3) (by omega); have := ih (k + 4) (by omega); have := ih (k + 5) (by omega)
    have := ih (k + 6) (by omega); have := ih (k + 7) (by omega)
    have := b_grow k; have := b_grow (k + 3); have := b_grow (k + 6); have := b_grow (k + 7)
    simp only [add_assoc, Nat.reduceAdd] at *
    omega

theorem window (n : ℕ) : 0 < b n ∧ (n % 2 = 0 → 0 < D n ∧ D n ≤ b n) ∧
    (n % 2 = 1 → -b n ≤ D n ∧ D n < 0) := by
  have hg := G_win n
  unfold G at hg
  refine ⟨(b_grow n).1, fun h => ?_, fun h => ?_⟩
  · rwa [(Nat.even_iff.2 h).neg_one_pow, one_mul] at hg
  · rw [(Nat.odd_iff.2 h).neg_one_pow] at hg
    omega

/-- Hasler's linear sequence as triples. -/
def tt : ℕ → ℤ × ℤ × ℤ
  | 0 => (4, 16, 63)
  | n + 1 => ((tt n).2.1, (tt n).2.2, 4 * (tt n).2.2 - (tt n).1)

/-- t'(n). -/
def tb (n : ℕ) : ℤ := (tt n).1

theorem tb_rec (n : ℕ) : tb (n + 3) = 4 * tb (n + 2) - tb n := rfl

theorem tinv (n : ℕ) : 0 < tb n ∧ 3 * tb n ≤ tb (n + 1) ∧ 3 * tb (n + 1) ≤ tb (n + 2) ∧
    0 < tb (n + 1) ^ 2 - tb n * tb (n + 2) ∧ tb (n + 1) ^ 2 - tb n * tb (n + 2) ≤ tb n ∧
    0 < tb (n + 2) ^ 2 - tb (n + 1) * tb (n + 3) ∧
    tb (n + 2) ^ 2 - tb (n + 1) * tb (n + 3) ≤ tb (n + 1) ∧
    0 < tb (n + 3) ^ 2 - tb (n + 2) * tb (n + 4) ∧
    tb (n + 3) ^ 2 - tb (n + 2) * tb (n + 4) ≤ tb (n + 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
    obtain ⟨p0, p1, p2, q0, q0', q1, q1', q2, q2'⟩ := ih
    have := tb_rec k
    have hD : tb (k + 4) ^ 2 - tb (k + 3) * tb (k + 5) =
        4 * (tb (k + 2) ^ 2 - tb (k + 1) * tb (k + 3)) + (tb (k + 1) ^ 2 - tb k * tb (k + 2)) := by
      rw [tb_rec (k + 2), tb_rec (k + 1), tb_rec k]
      ring
    simp only [add_assoc, Nat.reduceAdd]
    refine ⟨by linarith, p2, by linarith, q1, q1', q2, q2', by linarith, by linarith⟩

theorem ceil1_lem (x y m : ℤ) (hy : 0 < y) (h1 : 0 < x - y * m) (h2 : x - y * m ≤ y) :
    ⌈(x : ℚ) / (y : ℚ)⌉ - 1 = m := by
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff, lt_div_iff₀ (by exact_mod_cast hy), div_le_iff₀ (by exact_mod_cast hy)]
  constructor <;> push_cast <;> norm_cast <;> linarith

theorem floor1_lem (x y m : ℤ) (hy : 0 < y) (h1 : -y ≤ x - y * m) (h2 : x - y * m < 0) :
    ⌊(x : ℚ) / (y : ℚ)⌋ + 1 = m := by
  rw [← eq_sub_iff_add_eq, Int.floor_eq_iff, le_div_iff₀ (by exact_mod_cast hy), div_lt_iff₀ (by exact_mod_cast hy)]
  constructor <;> push_cast <;> norm_cast <;> linarith

end P1A022030

open OMA.S_oeis_a022030 P1A022030 in
theorem OMA.solution : type_of% @OMA.S_oeis_a022030.main := by
  have ha : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨hp, hev, hod⟩ := window k
      show (if k % 2 = 0 then ⌈((a (k + 1) : ℚ) ^ 2 / (a k : ℚ))⌉ - 1
          else ⌊((a (k + 1) : ℚ) ^ 2 / (a k : ℚ))⌋ + 1) = b (k + 2)
      rw [ih.1, ih.2]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [if_pos h]
        exact_mod_cast ceil1_lem (b (k + 1) ^ 2) (b k) (b (k + 2)) hp (hev h).1 (hev h).2
      · rw [if_neg (by omega)]
        exact_mod_cast floor1_lem (b (k + 1) ^ 2) (b k) (b (k + 2)) hp (hod h).1 (hod h).2
  have ht : ∀ n, t n = tb n ∧ t (n + 1) = tb (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨hp, -, -, d1, d2, -⟩ := tinv k
      show ⌈((t (k + 1) : ℚ) ^ 2 / (t k : ℚ))⌉ - 1 = tb (k + 2)
      rw [ih.1, ih.2]
      exact_mod_cast ceil1_lem (tb (k + 1) ^ 2) (tb k) (tb (k + 2)) hp d1 d2
  have hrec : ∀ m, (a (m + 4) : ℚ) = 4 * (a (m + 3) : ℚ) - (a (m + 1) : ℚ) + (a m : ℚ) := by
    push_cast [ha, b_rec]; simp
  have hrecT : ∀ m, (t (m + 3) : ℚ) = 4 * (t (m + 2) : ℚ) - (t m : ℚ) := by
    push_cast [ht, tb_rec]; simp
  have v : b 0 = 4 ∧ b 1 = 16 ∧ b 2 = 63 ∧ b 3 = 249 ∧ tb 0 = 4 ∧ tb 1 = 16 ∧ tb 2 = 63 := by decide
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp [ha, b_rec]
  · have e : PowerSeries.mk (fun n => (a n : ℚ)) *
        (1 - 4 * PowerSeries.X + PowerSeries.X ^ 3 - PowerSeries.X ^ 4) =
        PowerSeries.mk (fun n => (a n : ℚ))
          - (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4 *
            (PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 1)
          + PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 3
          - PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 4 := by
      rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4]
      ring
    have e2 : (4 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 : PowerSeries ℚ) =
        (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4 + PowerSeries.X ^ 3 - PowerSeries.X ^ 2 := by
      rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4]
      ring
    rw [e, e2]
    ext m
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_X_pow]
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> norm_num [ha, v]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      simp (disch := omega) only [if_pos, if_neg, hrec, Nat.reduceSubDiff]
      ring
  · have e : PowerSeries.mk (fun n => (t n : ℚ)) * (1 - 4 * PowerSeries.X + PowerSeries.X ^ 3) =
        PowerSeries.mk (fun n => (t n : ℚ))
          - (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4 *
            (PowerSeries.mk (fun n => (t n : ℚ)) * PowerSeries.X ^ 1)
          + PowerSeries.mk (fun n => (t n : ℚ)) * PowerSeries.X ^ 3 := by
      rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4]
      ring
    have e2 : (4 - PowerSeries.X ^ 2 : PowerSeries ℚ) =
        -PowerSeries.X ^ 2 + (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4 := by
      rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4]
      ring
    rw [e, e2]
    ext m
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_X_pow]
    rcases Nat.lt_or_ge m 3 with hm | hm
    · interval_cases m <;> norm_num [ht, v]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      simp (disch := omega) only [if_pos, if_neg, hrecT, Nat.reduceSubDiff]
      ring
