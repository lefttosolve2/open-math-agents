import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1

/-!
# A217157, powers of 5m

The progression m ≡ 1341961421 (mod 2048000000) closes completely.
In total this settles 199968 of the 200000 lifts to modulus 204800000000000.

The search tree multiplies the modulus by 2 or 5 at each level.
A witness (k,i) fixes the two equal digits in positions i and i+1
from the right in (5m)^k. The size condition prevents using leading
zeros. A branch stops at a witness or at one of the explicitly
listed exceptions. The kernel checks every branch using the small
list of possible digit witnesses supplied for each level.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1_H3_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1 (digit_eq)
open OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1 (digit_reduce)

private def hit (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

private def good (v a : ℕ) (w : ℕ × ℕ) : Bool :=
  let k := w.1
  let i := w.2
  let x := (5 * a) ^ k
  decide (1 ≤ k ∧ k ≤ 15 ∧ 10 ^ (i + 2) ∣ 5 ^ k * v ∧
    10 ^ (i + 1) ≤ x ∧ x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10)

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
      digit_reduce _ i (i + 2) (by omega), digit_reduce _ (i + 1) (i + 2) (by omega),
      (show (5 * m) ^ k % 10 ^ (i + 2) =
        (5 * (m % v)) ^ k % 10 ^ (i + 2) from hc),
      ← digit_reduce _ i (i + 2) (by omega), ← digit_reduce _ (i + 1) (i + 2) (by omega)]
  exact he

private def residual : List ℕ :=
  [463370761421, 9935370761421, 26063370761421, 30415370761421,
    43983370761421, 47731210761421, 49103370761421, 63183370761421,
    69583370761421, 73679370761421, 82383370761421, 86479370761421,
    98931210761421] ++
  [102863370761421, 107983370761421, 112335370761421, 124879370761421,
    129651210761421, 132815370761421, 142451210761421, 145103370761421,
    146383370761421, 150131210761421, 151503370761421, 165583370761421,
    176079370761421, 180851210761421, 184783370761421, 188879370761421,
    189043210761421, 189903370761421, 192463370761421]

private def check : List (ℕ × List (ℕ × ℕ)) → ℕ → ℕ → Bool
  | [], _, _ => false
  | (p, ws) :: rest, v, a =>
      decide (0 < p) && (List.range p).all fun j =>
        let r := a + v * j
        decide (v * p = 204800000000000 ∧ r ∈ residual) ||
          ws.any (good (v * p) r) || check rest (v * p) r

private theorem check_sound (m : ℕ) (steps : List (ℕ × List (ℕ × ℕ))) (v : ℕ)
    (h : check steps v (m % v) = true) :
    hit m ∨ m % 204800000000000 ∈ residual := by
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
  [ (5, [(1, 6), (3, 8), (4, 9), (7, 12), (8, 13), (9, 14)]),
    (2, [(11, 16)]),
    (2, [(12, 17), (13, 17)]),
    (5, [(3, 9), (8, 14), (9, 15), (11, 17)]),
    (2, [(12, 18), (13, 18)]),
    (5, [(1, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15), (9, 16), (10, 17), (11, 18)]),
    (2, [(12, 19), (13, 19), (15, 19)]),
    (5, [(1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (7, 15), (8, 16), (9, 17), (10, 18), (11, 19)]),
    (2, [(12, 20), (13, 20), (14, 20), (15, 20)]),
    (5, [(1, 10), (2, 11), (3, 12), (4, 13), (6, 15), (7, 16), (8, 17), (9, 18), (11, 20)]),
    (2, [(12, 21), (13, 21), (14, 21), (15, 21)]),
    (5, [(1, 11), (2, 12), (3, 13), (4, 14), (5, 15), (6, 16), (7, 17), (8, 18), (9, 19), (11, 21)]),
    (2, [(12, 22), (13, 22), (14, 22), (15, 22)]),
    (5, [(1, 12), (2, 13), (3, 14), (4, 15), (5, 16), (6, 17), (7, 18), (9, 20), (10, 21), (11, 22)]),
    (2, [(12, 23), (13, 23), (14, 23)]),
    (5, [(1, 13), (2, 14), (3, 15), (4, 16), (6, 18), (7, 19), (8, 20), (9, 21), (10, 22), (11, 23)]),
    (2, [(12, 24), (13, 24), (14, 24)]),
    (5, [(1, 14), (2, 15), (3, 16), (4, 17), (5, 18), (6, 19), (7, 20), (8, 21), (10, 23)]) ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem covered : ∀ a ∈ ([522761421, 1341961421] : List ℕ),
    check schedule 2048000000 a = true := by
  decide +kernel

/-- The remaining progressions in the lower half of the modulus. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 204800000000000 ∈ ([463370761421, 9935370761421, 26063370761421, 30415370761421,
    43983370761421, 47731210761421, 49103370761421, 63183370761421,
    69583370761421, 73679370761421, 82383370761421, 86479370761421,
    98931210761421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

/-- The remaining progressions in the upper half of the modulus. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 204800000000000 ∈ ([102863370761421, 107983370761421, 112335370761421, 124879370761421,
    129651210761421, 132815370761421, 142451210761421, 145103370761421,
    146383370761421, 150131210761421, 151503370761421, 165583370761421,
    176079370761421, 180851210761421, 184783370761421, 188879370761421,
    189043210761421, 189903370761421, 192463370761421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1.H3 := by
  intro h₁ h₂ m hm
  rcases check_sound m schedule 2048000000 (covered _ hm) with done | rem
  · exact done
  · rcases List.mem_append.mp rem with l | r
    · exact h₁ m l
    · exact h₂ m r

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1_H3_R1
