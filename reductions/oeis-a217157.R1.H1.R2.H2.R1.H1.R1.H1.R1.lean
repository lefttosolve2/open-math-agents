import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1

/-!
# A217157, powers of 5m

The progression m ≡ 1853961421 (mod 2048000000) closes completely.
In total this settles 299980 of the 300000 lifts to modulus 204800000000000.

The search tree multiplies the modulus by 2 or 5 at each level.
A witness (k,i) fixes the two equal digits in positions i and i+1
from the right in (5m)^k. The size condition prevents using leading
zeros. A branch stops at a witness or at one of the explicitly
listed exceptions. The kernel checks every branch using the small
list of possible digit witnesses supplied for each level.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1_H1_R1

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
  [10451978761421, 15674378761421, 44571658761421, 65051658761421,
    90323978761421, 92371978761421, 112851978761421, 118074378761421,
    126491658761421, 128314378761421, 141523978761421, 146971658761421,
    167451658761421, 169274378761421, 199891978761421] ++
  [23213476361421, 43693476361421, 125613476361421, 146093476361421,
    158893476361421]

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
  [ (5, [(1, 6), (2, 7), (3, 8), (4, 9), (6, 11), (7, 12), (8, 13), (9, 14)]),
    (2, [(11, 16), (12, 16)]),
    (2, [(12, 17)]),
    (5, [(3, 9), (4, 10), (6, 12), (7, 13), (9, 15)]),
    (2, [(13, 18), (14, 18), (15, 18)]),
    (5, [(1, 8), (2, 9), (3, 10), (4, 11), (6, 13), (7, 14), (9, 16), (11, 18)]),
    (2, [(12, 19), (13, 19), (14, 19), (15, 19)]),
    (5, [(1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 16), (9, 17), (10, 18), (11, 19)]),
    (2, [(12, 20), (13, 20), (14, 20)]),
    (5, [(1, 10), (2, 11), (3, 12), (4, 13), (5, 14), (6, 15), (7, 16), (8, 17), (9, 18), (10, 19), (11, 20)]),
    (2, [(12, 21), (13, 21), (14, 21), (15, 21)]),
    (5, [(1, 11), (2, 12), (3, 13), (5, 15), (6, 16), (7, 17), (8, 18), (9, 19), (10, 20), (11, 21)]),
    (2, [(12, 22), (13, 22), (14, 22)]),
    (5, [(1, 12), (2, 13), (3, 14), (4, 15), (5, 16), (6, 17), (7, 18), (8, 19), (9, 20), (10, 21), (11, 22)]),
    (2, [(12, 23), (13, 23), (14, 23)]),
    (5, [(1, 13), (2, 14), (4, 16), (9, 21), (10, 22), (11, 23)]),
    (2, [(14, 24)]) ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem covered : ∀ a ∈ ([1034761421, 1444361421, 1853961421] : List ℕ),
    check schedule 2048000000 a = true := by
  decide +kernel

/-- The remaining progressions above 1034761421 modulo 2048000000. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 204800000000000 ∈ ([10451978761421, 15674378761421, 44571658761421, 65051658761421,
    90323978761421, 92371978761421, 112851978761421, 118074378761421,
    126491658761421, 128314378761421, 141523978761421, 146971658761421,
    167451658761421, 169274378761421, 199891978761421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

/-- The remaining progressions above 1444361421 modulo 2048000000. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 204800000000000 ∈ ([23213476361421, 43693476361421, 125613476361421, 146093476361421,
    158893476361421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ m hm
  rcases check_sound m schedule 2048000000 (covered _ hm) with done | rem
  · exact done
  · rcases List.mem_append.mp rem with l | r
    · exact h₁ m l
    · exact h₂ m r

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1_H1_R1
