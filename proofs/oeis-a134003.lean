import OMAStatements.S_oeis_a134003
import Mathlib

/-!
# A134003: if `n² + (n + 5)²` is prime, `n (n + 5)` is not `a (a + 5) + b (b + 5)` with `a, b > 0`

Put `p = n² + (n + 5)²`. Multiplying the equation by `4` and adding `50` gives
`(2a + 5)² + (2b + 5)² = 2p = (2n + 5)² + 5²`. A number `2p` with `p` prime has only one
representation as a sum of two positive squares, up to order (`key`). Hence `2a + 5 = 5` or
`2b + 5 = 5`, against `a, b > 0`.

For `key`: if `X² + Y² = U² + V² = 2p`, then `(XV - YU)(XV + YU) = p (2X² + 2V² - 4p)`, so `p` divides
one factor. The identities `(XU + YV)² + (XV - YU)² = 4p² = (XU - YV)² + (XV + YU)²` then leave
only `XV = YU` (so `Y = V`) or `XU = YV` (so `X = V`), because `3p²` is never a square.
-/

namespace OMA.P134003

lemma not_three (p : ℕ) (hp : p.Prime) (s : ℤ) (hs : s ^ 2 = 3 * (p : ℤ) ^ 2) : False := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hd : (p : ℤ) ∣ s ^ 2 := ⟨3 * p, by rw [hs]; ring⟩
  obtain ⟨m, rfl⟩ := hpz.dvd_of_dvd_pow hd
  have hm : m ^ 2 = 3 := by
    have : (p : ℤ) ^ 2 * (m ^ 2 - 3) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  rcases le_or_gt m 1 with h1 | h1
  · rcases le_or_gt (-1) m with h2 | h2
    · nlinarith
    · nlinarith
  · nlinarith

lemma key (p : ℕ) (hp : p.Prime) (X Y U V : ℤ) (hX : 0 < X) (hY : 0 < Y) (hU : 0 < U)
    (hV : 0 < V) (h1 : X ^ 2 + Y ^ 2 = 2 * p) (h2 : U ^ 2 + V ^ 2 = 2 * p) : Y = V ∨ X = V := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hprod : (p : ℤ) ∣ (X * V - Y * U) * (X * V + Y * U) :=
    ⟨2 * X ^ 2 + 2 * V ^ 2 - 4 * p, by linear_combination (-U ^ 2) * h1 + (X ^ 2 - 2 * p) * h2⟩
  rcases hpz.dvd_or_dvd hprod with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `p ∣ XV - YU`
    have hid : (X * U + Y * V) ^ 2 + (p * k) ^ 2 = 4 * (p : ℤ) ^ 2 := by
      rw [← hk]; linear_combination (U ^ 2 + V ^ 2) * h1 + 2 * p * h2
    have hs : 0 < X * U + Y * V := by positivity
    have hk2 : k ^ 2 < 4 := by nlinarith
    have hk1 : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
    · exact (not_three p hp (X * U + Y * V) (by linarith)).elim
    · left
      have : (V - Y) * ((V + Y) * (2 * p)) = 0 := by
        linear_combination (X * V + Y * U) * hk - V ^ 2 * h1 + Y ^ 2 * h2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h (by positivity)
    · exact (not_three p hp (X * U + Y * V) (by linarith)).elim
  · -- `p ∣ XV + YU`
    have hid : (X * U - Y * V) ^ 2 + (p * k) ^ 2 = 4 * (p : ℤ) ^ 2 := by
      rw [← hk]; linear_combination (U ^ 2 + V ^ 2) * h1 + 2 * p * h2
    have hpos : 0 < (p : ℤ) * k := by rw [← hk]; positivity
    have hk0 : 0 < k := pos_of_mul_pos_right hpos hp0.le
    have hk2 : k ^ 2 ≤ 4 := by nlinarith
    have hk1 : k ≤ 2 := by nlinarith
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact (not_three p hp (X * U - Y * V) (by linarith)).elim
    · right
      have h0 : (X * U - Y * V) ^ 2 = 0 := by linarith
      have h0' : X * U - Y * V = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h0
      have : (X - V) * ((X + V) * (2 * p)) = 0 := by
        linear_combination (X * U + Y * V) * h0' - X ^ 2 * h2 + V ^ 2 * h1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h (by positivity)

theorem main' :
    ∀ n : ℕ, 0 < n → (n ^ 2 + (n + 5) ^ 2).Prime →
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5) := by
  rintro n - hp ⟨a, b, ha, hb, hab⟩
  have hab' : (n : ℤ) * (n + 5) = a * (a + 5) + b * (b + 5) := by exact_mod_cast hab
  have h1 : (2 * (a : ℤ) + 5) ^ 2 + (2 * b + 5) ^ 2 = 2 * ((n ^ 2 + (n + 5) ^ 2 : ℕ) : ℤ) := by
    push_cast; linear_combination (-4) * hab'
  have h2 : (2 * (n : ℤ) + 5) ^ 2 + 5 ^ 2 = 2 * ((n ^ 2 + (n + 5) ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  rcases key _ hp _ _ _ _ (by positivity) (by positivity) (by positivity) (by norm_num) h1 h2
    with h | h
  · have : (b : ℤ) = 0 := by linarith
    omega
  · have : (a : ℤ) = 0 := by linarith
    omega

end OMA.P134003

theorem OMA.solution : type_of% @OMA.S_oeis_a134003.main := OMA.P134003.main'
