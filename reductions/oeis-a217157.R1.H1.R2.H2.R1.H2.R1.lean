import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1

/-!
# A217157, the remaining 105 branch

Write n = 5m. Combining the two congruences on n gives five possible
residues of m modulo 3276800. Four of the five classes close completely.
In the class corresponding to n ≡ 59393 (mod 131072), only thirteen
residues of m modulo 204800000000 remain. This settles 312487 of the
312500 lifts of the five initial progressions.

The search tree multiplies the modulus by 2 or 5 at each level.
A witness (k,i) fixes the two equal digits in positions i and i+1
from the right in (5m)^k. The size condition prevents using leading
zeros. A branch stops at a witness or at one of the explicitly
listed exceptions. The kernel checks every branch using the small
list of possible digit witnesses supplied for each level.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1 (digit_eq)

private def hit (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

private def good (v a : ℕ) (w : ℕ × ℕ) : Bool :=
  let k := w.1
  let i := w.2
  let x := (5 * a) ^ k
  decide (1 ≤ k ∧ k ≤ 15 ∧ 10 ^ (i + 2) ∣ 5 ^ k * v ∧
    10 ^ (i + 1) ≤ x ∧ x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10)

private theorem reduce_digit (x i d : ℕ) (h : i < d) :
    x / 10 ^ i % 10 = (x % 10 ^ d) / 10 ^ i % 10 := by
  have split : 10 ^ d = 10 ^ i * 10 ^ (d - i) := by rw [← pow_add, Nat.add_sub_of_le h.le]
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem lift_digit (m v : ℕ) (w : ℕ × ℕ)
    (hw : good v (m % v) w = true) : hit m := by
  obtain ⟨k, i⟩ := w
  simp only [good, decide_eq_true_eq] at hw
  obtain ⟨hk, hu, hd, hs, he⟩ := hw
  have hm : m ≡ m % v [MOD v] := by simp [Nat.ModEq]
  have hc := ((hm.pow k).mul_left' (5 ^ k)).of_dvd hd
  rw [← mul_pow, ← mul_pow] at hc
  have hl : i + 1 < (Nat.digits 10 ((5 * m) ^ k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 (Nat.mod_le _ _)) k)
  refine ⟨k, hk, hu, i, hl, ?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hl,
      reduce_digit _ i (i + 2) (by omega), reduce_digit _ (i + 1) (i + 2) (by omega),
      (show (5 * m) ^ k % 10 ^ (i + 2) =
        (5 * (m % v)) ^ k % 10 ^ (i + 2) from hc),
      ← reduce_digit _ i (i + 2) (by omega), ← reduce_digit _ (i + 1) (i + 2) (by omega)]
  exact he

private def residual : List ℕ :=
  [1828361421, 22308361421, 32548361421, 34596361421, 53028361421, 73508361421, 85796361421] ++
  [104228361421, 134948361421, 136996361421, 165668361421, 175908361421, 188196361421]

private def check : List (ℕ × List (ℕ × ℕ)) → ℕ → ℕ → Bool
  | [], _, _ => false
  | (p, ws) :: rest, v, a =>
      decide (0 < p) && (List.range p).all fun j =>
        let r := a + v * j
        decide (v * p = 204800000000 ∧ r ∈ residual) ||
          ws.any (good (v * p) r) || check rest (v * p) r

private theorem check_sound (m : ℕ) (steps : List (ℕ × List (ℕ × ℕ))) (v : ℕ)
    (h : check steps v (m % v) = true) :
    hit m ∨ m % 204800000000 ∈ residual := by
  induction steps generalizing v with
  | nil => simp [check] at h
  | cons step rest ih =>
    obtain ⟨p, ws⟩ := step
    rw [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    have hz := h.2 (m / v % p) (List.mem_range.mpr (Nat.mod_lt _ h.1))
    have eq : m % v + v * (m / v % p) = m % (v * p) := by
      have hh := Nat.mod_add_div (m % (v * p)) v
      rwa [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right v p)] at hh
    simp only [eq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hz
    rcases hz with (⟨e, he⟩ | ⟨w, _, hw⟩) | rec
    · exact Or.inr (by rwa [e] at he)
    · exact Or.inl (lift_digit m (v * p) w hw)
    · exact ih _ rec

private def schedule : List (ℕ × List (ℕ × ℕ)) :=
  [ (5, [(1, 2), (3, 4), (7, 8), (9, 10), (11, 12), (13, 14)]),
    (5, [(1, 3), (2, 4), (3, 5), (5, 7), (7, 9), (8, 10), (9, 11), (12, 14)]),
    (5, [(1, 4), (2, 5), (7, 10)]),
    (5, [(1, 5), (2, 6), (3, 7), (4, 8), (5, 9), (7, 11), (11, 15)]),
    (5, [(1, 6), (2, 7), (3, 8), (4, 9), (6, 11), (7, 12), (8, 13), (9, 14), (10, 15)]),
    (2, [(11, 16), (12, 16)]),
    (2, [(13, 17), (14, 17)]),
    (5, [(4, 10), (6, 12), (7, 13), (9, 15), (10, 16), (11, 17)]),
    (2, [(12, 18)]),
    (5, [(1, 8), (2, 9), (4, 11), (6, 13), (8, 15), (10, 17), (11, 18)]),
    (2, [(12, 19), (14, 19)]),
    (5, [(1, 9), (2, 10), (3, 11), (4, 12), (6, 14), (8, 16), (9, 17), (11, 19)]),
    (2, [(13, 20), (14, 20), (15, 20)]),
    (5, [(2, 11), (3, 12), (4, 13), (5, 14), (7, 16), (9, 18), (10, 19), (11, 20)]),
    (2, [(12, 21)]),
    (5, [(1, 11), (5, 15), (7, 17), (8, 18), (10, 20)]) ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem covered : ∀ a ∈ ([3183821, 1545421, 2966221, 1327821, 2147021] : List ℕ),
    check schedule 3276800 a = true := by
  decide +kernel

private theorem combine (m a : ℕ) (ha : a < 3276800)
    (h : 5 * m ≡ 5 * a [MOD 1000]) (g : 5 * m ≡ 5 * a [MOD 131072]) :
    m % 3276800 = a := by
  have hh := Nat.mod_lcm h g
  rw [show Nat.lcm 1000 131072 = 5 * 3276800 by decide] at hh
  have hc : m ≡ a [MOD 3276800] := Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) hh
  exact Eq.trans (show m % 3276800 = a % 3276800 from hc) (Nat.mod_eq_of_lt ha)

private theorem initial (m : ℕ) (h : (5 * m) % 1000 = 105)
    (g : (5 * m) % 131072 ∈ ([59393, 124929, 19969, 85505, 118273] : List ℕ)) :
    m % 3276800 ∈ ([3183821, 1545421, 2966221, 1327821, 2147021] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g ⊢
  rcases g with g | g | g | g | g
  · exact .inl (combine m 3183821 (by decide) h g)
  · exact .inr (.inl (combine m 1545421 (by decide) h g))
  · exact .inr (.inr (.inl (combine m 2966221 (by decide) h g)))
  · exact .inr (.inr (.inr (.inl (combine m 1327821 (by decide) h g))))
  · exact .inr (.inr (.inr (.inr (combine m 2147021 (by decide) h g))))

/-- The remaining progressions in the lower half of the modulus. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 204800000000 ∈ ([1828361421, 22308361421, 32548361421, 34596361421, 53028361421, 73508361421, 85796361421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

/-- The remaining progressions in the upper half of the modulus. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 204800000000 ∈ ([104228361421, 134948361421, 136996361421, 165668361421, 175908361421, 188196361421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1_H1_R2_H2_R1.H2 := by
  intro h₁ h₂ n _ hn hr
  obtain ⟨m, rfl⟩ : 5 ∣ n := by omega
  rcases check_sound m schedule 3276800 (covered _ (initial m hn hr)) with done | rem
  · exact done
  · rcases List.mem_append.mp rem with l | r
    · exact h₁ m l
    · exact h₂ m r

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1
