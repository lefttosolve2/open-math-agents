import OMAReductions.R_oeis_a224241_R1

/-!
# OEIS A224241, step R1.H1: squares modulo every power of two

For `k : ℕ` put `F = k ^ 2 ^^^ (k + 1) ^ 2` and `S = k ^ 2 ^^^ (k + 2) ^ 2`. The step claims that
both are squares modulo every `2 ^ n` exactly when `k % 8 = 0` or `k % 32 ∈ {3, 27}`.

* `SqAll y` says that `y` is a square modulo every power of two. It holds when `y % 8 = 1`
  (Hensel lifting, `sqAll_of_mod_eight`), passes from `y` to `4 * y` and back
  (`sqAll_mul_four`, `sqAll_of_pow_four`), and forces `y % 8 ∈ {0, 1, 4}` (`sqAll_mod_eight`).
* XOR commutes with reduction modulo `2 ^ n` (`Nat.xor_mod_two_pow`), and
  `(2 ^ j * X + c) ^^^ (2 ^ j * Y + c) = 2 ^ j * (X ^^^ Y)` when `c < 2 ^ j` (`xor_shift`).
* `x ^ 2 ^^^ (x + 1) ^ 2` is `1` or `5` modulo `8` according to `x % 4` (`xor_succ_sq_mod`).
  This settles `F`, and for even `k = 2 j` also `S = 4 * (j ^ 2 ^^^ (j + 1) ^ 2)`.
* For `k ≡ 3 (mod 4)` write `k + 1 = 2 ^ (m + 2) * (2 v + 1)`. Then
  `S = 2 ^ (m + 4) * (X ^^^ (X + 2 v + 1))` where `X + v + 1 = 2 ^ m * (2 v + 1) ^ 2`
  (`odd_decomp`). The XOR factor is odd. For odd `m` the power of two has odd exponent; for even
  `m ≥ 2` the XOR factor is `7` modulo `8`; for `m = 0` it is `1` or `5` modulo `8` according
  to `v % 4`, which is exactly the condition `k % 32 ∈ {3, 27}`.
-/

namespace OMA.Q4_oeis_a224241_R1_H1

/-- `y` is a square modulo every power of two. -/
def SqAll (y : ℕ) : Prop := ∀ n : ℕ, ∃ a : ℕ, y ≡ a ^ 2 [MOD 2 ^ n]

theorem sqAll_mul_four {y : ℕ} (h : SqAll y) : SqAll (4 * y) := by
  intro n
  obtain ⟨a, ha⟩ := h n
  refine ⟨2 * a, ?_⟩
  have e : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
  rw [e]
  exact ha.mul_left 4

theorem sqAll_of_mul_four {y : ℕ} (h : SqAll (4 * y)) : SqAll y := by
  intro n
  obtain ⟨a, ha⟩ := h (n + 2)
  have hd : 4 ∣ 2 ^ (n + 2) := ⟨2 ^ n, by ring⟩
  have h4 : 4 * y ≡ a ^ 2 [MOD 4] := ha.of_dvd hd
  obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' a
  · refine ⟨b, ?_⟩
    have e1 : (2 * b) ^ 2 = 4 * b ^ 2 := by ring
    have e2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
    rw [e1, e2] at ha
    exact Nat.ModEq.mul_left_cancel' (by norm_num) ha
  · exfalso
    have e : (2 * b + 1) ^ 2 = 4 * (b ^ 2 + b) + 1 := by ring
    rw [e] at h4
    unfold Nat.ModEq at h4
    omega

theorem sqAll_of_pow_four {y : ℕ} : ∀ r : ℕ, SqAll (4 ^ r * y) → SqAll y
  | 0, h => by simpa using h
  | r + 1, h => by
    apply sqAll_of_pow_four r
    apply sqAll_of_mul_four
    have e : 4 ^ (r + 1) * y = 4 * (4 ^ r * y) := by ring
    rw [← e]
    exact h

theorem sqAll_mod_eight {y : ℕ} (h : SqAll y) : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 4 := by
  obtain ⟨a, ha⟩ := h 3
  have ha' : y % 8 = (a % 8) ^ 2 % 8 := by
    rw [← Nat.pow_mod]
    exact ha
  have key : ∀ r, r < 8 → r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4 := by decide
  rw [ha']
  exact key _ (Nat.mod_lt _ (by norm_num))

theorem sqAll_of_mod_eight {y : ℕ} (hy : y % 8 = 1) : SqAll y := by
  have key : ∀ n : ℕ, ∃ a : ℤ, Odd a ∧ (2 : ℤ) ^ (n + 3) ∣ a ^ 2 - y := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, odd_one, ?_⟩
      norm_num
      omega
    | succ n ih =>
      obtain ⟨a, ⟨r, hr⟩, t, ht⟩ := ih
      rcases Int.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
      · refine ⟨a, ⟨r, hr⟩, s, ?_⟩
        rw [ht, hs]
        ring
      · refine ⟨a + 2 ^ (n + 2), ⟨r + 2 ^ (n + 1), ?_⟩, s + r + 1 + 2 ^ n, ?_⟩
        · rw [hr]
          ring
        · linear_combination ht + 2 ^ (n + 3) * hs + 2 ^ (n + 3) * hr
  intro n
  obtain ⟨a, -, h⟩ := key n
  refine ⟨a.natAbs, ?_⟩
  rw [Nat.modEq_iff_dvd]
  have e : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  rw [e]
  push_cast
  exact (pow_dvd_pow 2 (by omega)).trans h

theorem xor_mod_eight (a b : ℕ) : (a ^^^ b) % 8 = (a % 8) ^^^ (b % 8) :=
  Nat.xor_mod_two_pow (n := 3)

theorem xor_shift (c X Y j : ℕ) (hc : c < 2 ^ j) :
    (2 ^ j * X + c) ^^^ (2 ^ j * Y + c) = 2 ^ j * (X ^^^ Y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul, Nat.testBit_xor]
  by_cases h : i < j
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

theorem sq_mod_of_mod {a b n : ℕ} (h : a % n = b % n) : a ^ 2 % n = b ^ 2 % n := by
  rw [Nat.pow_mod, h, ← Nat.pow_mod]

theorem xor_succ_sq_mod (x : ℕ) :
    ((x % 4 = 0 ∨ x % 4 = 3) ∧ (x ^ 2 ^^^ (x + 1) ^ 2) % 8 = 1) ∨
    ((x % 4 = 1 ∨ x % 4 = 2) ∧ (x ^ 2 ^^^ (x + 1) ^ 2) % 8 = 5) := by
  rw [xor_mod_eight, sq_mod_of_mod (show x % 8 = x % 8 % 8 by omega),
    sq_mod_of_mod (show (x + 1) % 8 = (x % 8 + 1) % 8 by omega),
    show x % 4 = x % 8 % 4 by omega]
  have h8 : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize x % 8 = r at h8 ⊢
  revert r
  decide

theorem quad_mod (a b c v : ℕ) :
    (a * v ^ 2 + b * v + c) % 8 = (a * (v % 8) ^ 2 + b * (v % 8) + c) % 8 := by
  have h : v ≡ v % 8 [MOD 8] := (Nat.mod_modEq v 8).symm
  exact (((h.pow 2).mul_left a).add (h.mul_left b)).add_right c

theorem xor_of_sum_seven {X Y : ℕ} (h : (X + Y) % 8 = 7) : (X ^^^ Y) % 8 = 7 := by
  rw [xor_mod_eight]
  have hX : X % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hY : Y % 8 = (15 - X % 8) % 8 := by omega
  rw [hY]
  generalize X % 8 = a at hX ⊢
  revert a
  decide

theorem xor_add_odd (X v : ℕ) : (X ^^^ (X + (2 * v + 1))) % 2 = 1 := by
  have h := Nat.xor_mod_two_pow (a := X) (b := X + (2 * v + 1)) (n := 1)
  rw [pow_one] at h
  rw [h]
  have h1 : X % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : (X + (2 * v + 1)) % 2 = 1 - X % 2 := by omega
  rw [h2]
  generalize X % 2 = a at h1 ⊢
  revert a
  decide

theorem odd_decomp {k m v : ℕ} (h : k + 1 = 2 ^ (m + 2) * (2 * v + 1)) :
    ∃ X : ℕ, X + (v + 1) = 2 ^ m * (2 * v + 1) ^ 2 ∧
      k ^ 2 ^^^ (k + 2) ^ 2 = 2 ^ (m + 4) * (X ^^^ (X + (2 * v + 1))) := by
  have hle : v + 1 ≤ 2 ^ m * (2 * v + 1) ^ 2 :=
    calc v + 1 ≤ (2 * v + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ m * (2 * v + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨X, hX⟩ : ∃ X, X + (v + 1) = 2 ^ m * (2 * v + 1) ^ 2 :=
    ⟨2 ^ m * (2 * v + 1) ^ 2 - (v + 1), Nat.sub_add_cancel hle⟩
  refine ⟨X, hX, ?_⟩
  have e1 : k ^ 2 = 2 ^ (m + 4) * X + (1 + 2 ^ (m + 3)) := by
    zify at h hX ⊢
    linear_combination ((k : ℤ) + 2 ^ (m + 2) * (2 * v + 1) - 1) * h - 2 ^ (m + 4) * hX
  have e2 : (k + 2) ^ 2 = 2 ^ (m + 4) * (X + (2 * v + 1)) + (1 + 2 ^ (m + 3)) := by
    zify at h hX ⊢
    linear_combination ((k : ℤ) + 2 ^ (m + 2) * (2 * v + 1) + 3) * h - 2 ^ (m + 4) * hX
  rw [e1, e2]
  apply xor_shift
  have h1 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by ring
  have h2 : 1 < 2 ^ (m + 3) := Nat.one_lt_two_pow (by omega)
  omega

theorem pow_four_eq (t : ℕ) : (2 : ℕ) ^ (2 * t + 4) = 4 ^ (t + 2) := by
  rw [show 2 * t + 4 = 2 * (t + 2) by ring, pow_mul]
  norm_num

theorem main_iff (k : ℕ) :
    (SqAll (k ^ 2 ^^^ (k + 1) ^ 2) ∧ SqAll (k ^ 2 ^^^ (k + 2) ^ 2)) ↔
      (k % 8 = 0 ∨ k % 32 = 3 ∨ k % 32 = 27) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · -- even `k = 2 j`
    have hS : (2 * j) ^ 2 ^^^ (2 * j + 2) ^ 2 = 4 * (j ^ 2 ^^^ (j + 1) ^ 2) := by
      have e1 : (2 * j) ^ 2 = 2 ^ 2 * j ^ 2 + 0 := by ring
      have e2 : (2 * j + 2) ^ 2 = 2 ^ 2 * (j + 1) ^ 2 + 0 := by ring
      rw [e1, e2, xor_shift 0 _ _ 2 (by norm_num)]
      norm_num
    rw [hS]
    have hF := xor_succ_sq_mod (2 * j)
    have hZ := xor_succ_sq_mod j
    constructor
    · rintro ⟨h1, h2⟩
      have m1 := sqAll_mod_eight h1
      have m2 := sqAll_mod_eight (sqAll_of_mul_four h2)
      omega
    · intro hk
      have hj : j % 4 = 0 := by omega
      exact ⟨sqAll_of_mod_eight (by omega), sqAll_mul_four (sqAll_of_mod_eight (by omega))⟩
  · -- odd `k = 2 j + 1`
    have hF := xor_succ_sq_mod (2 * j + 1)
    by_cases hk1 : (2 * j + 1) % 4 = 1
    · constructor
      · rintro ⟨h1, -⟩
        have := sqAll_mod_eight h1
        omega
      · intro hk
        omega
    have hk3 : (2 * j + 1) % 4 = 3 := by omega
    have hF1 : SqAll ((2 * j + 1) ^ 2 ^^^ (2 * j + 1 + 1) ^ 2) := sqAll_of_mod_eight (by omega)
    obtain ⟨w, u, ⟨v, rfl⟩, hwu⟩ :=
      Nat.exists_eq_two_pow_mul_odd (show 2 * j + 1 + 1 ≠ 0 by omega)
    have hw : 2 ≤ w := by
      by_contra hlt
      interval_cases w <;> norm_num at hwu <;> omega
    obtain ⟨m, rfl⟩ : ∃ m, w = m + 2 := ⟨w - 2, by omega⟩
    obtain ⟨X, hX, hS⟩ := odd_decomp hwu
    rw [hS]
    have hodd := xor_add_odd X v
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · -- `m = 0`, so `k = 8 v + 3`
        have hX' : X = 4 * v ^ 2 + 3 * v + 0 := by
          have e : 2 ^ (2 * 0) * (2 * v + 1) ^ 2 = 4 * v ^ 2 + 4 * v + 1 := by ring
          omega
        have hY' : X + (2 * v + 1) = 4 * v ^ 2 + 5 * v + 1 := by omega
        have hk' : j = 4 * v + 1 := by
          have e : 2 ^ (2 * 0 + 2) * (2 * v + 1) = 8 * v + 4 := by ring
          omega
        have hZ : ((X ^^^ (X + (2 * v + 1))) % 8 = 1 ∧ (v % 4 = 0 ∨ v % 4 = 3)) ∨
            ((X ^^^ (X + (2 * v + 1))) % 8 = 5 ∧ (v % 4 = 1 ∨ v % 4 = 2)) := by
          rw [xor_mod_eight, hY', hX', quad_mod 4 3 0 v, quad_mod 4 5 1 v,
            show v % 4 = v % 8 % 4 by omega]
          have h8 : v % 8 < 8 := Nat.mod_lt _ (by norm_num)
          generalize v % 8 = r at h8 ⊢
          revert r
          decide
        have e16 : 2 ^ (2 * 0 + 4) * (X ^^^ (X + (2 * v + 1))) =
            4 ^ 2 * (X ^^^ (X + (2 * v + 1))) := by norm_num
        rw [e16]
        constructor
        · rintro ⟨-, h2⟩
          have := sqAll_mod_eight (sqAll_of_pow_four 2 h2)
          omega
        · intro hk
          refine ⟨hF1, ?_⟩
          have hZ1 : SqAll (X ^^^ (X + (2 * v + 1))) := sqAll_of_mod_eight (by omega)
          have e : 4 ^ 2 * (X ^^^ (X + (2 * v + 1))) = 4 * (4 * (X ^^^ (X + (2 * v + 1)))) := by
            ring
          rw [e]
          exact sqAll_mul_four (sqAll_mul_four hZ1)
      · -- `m = 2 t` with `t ≥ 1`
        have h8 : 8 ∣ 2 ^ (2 * t + 2) * (2 * v + 1) :=
          Dvd.dvd.mul_right (by simpa using Nat.pow_dvd_pow 2 (show 3 ≤ 2 * t + 2 by omega)) _
        have h4 : 4 ∣ 2 ^ (2 * t) * (2 * v + 1) ^ 2 :=
          Dvd.dvd.mul_right (by simpa using Nat.pow_dvd_pow 2 (show 2 ≤ 2 * t by omega)) _
        have h7 : (X ^^^ (X + (2 * v + 1))) % 8 = 7 := xor_of_sum_seven (by omega)
        rw [pow_four_eq]
        constructor
        · rintro ⟨-, h2⟩
          have := sqAll_mod_eight (sqAll_of_pow_four _ h2)
          omega
        · intro hk
          omega
    · -- `m = 2 t + 1`
      have h8 : 8 ∣ 2 ^ (2 * t + 1 + 2) * (2 * v + 1) :=
        Dvd.dvd.mul_right
          (by simpa using Nat.pow_dvd_pow 2 (show 3 ≤ 2 * t + 1 + 2 by omega)) _
      have e : 2 ^ (2 * t + 1 + 4) * (X ^^^ (X + (2 * v + 1))) =
          4 ^ (t + 2) * (2 * (X ^^^ (X + (2 * v + 1)))) := by
        rw [show 2 * t + 1 + 4 = 2 * (t + 2) + 1 by ring, pow_succ, pow_mul]
        ring
      rw [e]
      constructor
      · rintro ⟨-, h2⟩
        have := sqAll_mod_eight (sqAll_of_pow_four _ h2)
        omega
      · intro hk
        omega

end OMA.Q4_oeis_a224241_R1_H1

theorem OMA.solution : OMA.R_oeis_a224241_R1.H1 := by
  intro k
  refine Iff.trans ?_ (OMA.Q4_oeis_a224241_R1_H1.main_iff k)
  constructor
  · intro h
    refine ⟨fun n => ?_, fun n => ?_⟩
    · obtain ⟨a, b, ha, hb⟩ := h n
      exact ⟨a, ha⟩
    · obtain ⟨a, b, ha, hb⟩ := h n
      exact ⟨b, hb⟩
  · rintro ⟨h1, h2⟩ n
    obtain ⟨a, ha⟩ := h1 n
    obtain ⟨b, hb⟩ := h2 n
    exact ⟨a, b, ha, hb⟩
