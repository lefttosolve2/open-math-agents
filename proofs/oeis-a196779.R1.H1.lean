import OMAReductions.R_oeis_a196779_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# A196779 for bases from 5 to 100

For each base we exhibit an exponent and check all four sign choices at every lower exponent.
An even code stores twice a proper divisor. An odd code stores twice a base plus one for
which the Fermat congruence fails. These tests are proved sound before applying the tables.
The OEIS table gives the initial exponent choices. The proof only needs some admissible exponent.
-/

namespace A196779Check

open OMA.S_oeis_a196779

private def fourthSquare (x n : ℕ) : ℕ :=
  let x2 := x * x % n
  let x4 := x2 * x2 % n
  let x8 := x4 * x4 % n
  x8 * x8 % n

private theorem fourthSquare_pow (a e n : ℕ) :
    fourthSquare (a ^ e % n) n = a ^ (e * 16) % n := by
  unfold fourthSquare
  simp only [← Nat.mul_mod, ← pow_add]
  congr 2
  omega

private def powStep : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, n => a ^ e % n
  | fuel + 1, a, e, n =>
    if e = 0 then 1 % n
    else (fourthSquare (powStep fuel a (e / 16) n) n * (a ^ (e % 16) % n)) % n

private theorem powStep_eq (fuel a e n : ℕ) : powStep fuel a e n = a ^ e % n := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [powStep]
    by_cases he : e = 0
    · simp [he]
    · rw [if_neg he, ih, fourthSquare_pow, ← Nat.mul_mod, ← pow_add]
      congr 2
      omega

private def compositeCheck (fuel : Nat) (q : Int) (code : Nat) : Bool :=
  let n := q.natAbs
  let c := code / 2
  if code % 2 = 0 then decide (2 ≤ c ∧ c < n ∧ n % c = 0)
  else decide (powStep fuel c n n ≠ c % n)

private theorem compositeCheck_sound (fuel : Nat) (q : Int) (code : Nat) :
    compositeCheck fuel q code = true → ¬ Prime q := by
  simp only [compositeCheck]
  by_cases hc : code % 2 = 0
  · rw [if_pos hc, decide_eq_true_eq]
    rintro ⟨h1, h2, h3⟩ hp
    have pp := Int.prime_iff_natAbs_prime.mp hp
    obtain h | h := pp.eq_one_or_self_of_dvd (code / 2) (Nat.dvd_iff_mod_eq_zero.mpr h3)
    · omega
    · omega
  · rw [if_neg hc, decide_eq_true_eq, powStep_eq]
    intro h hp
    let n := q.natAbs
    let c := code / 2
    letI : Fact (Nat.Prime n) := ⟨Int.prime_iff_natAbs_prime.mp hp⟩
    apply h
    apply (ZMod.natCast_eq_natCast_iff (c ^ n) c n).mp
    simpa only [Nat.cast_pow] using ZMod.pow_card (c : ZMod n)

private def candidate (n m k j : Nat) : Int :=
  (powStep 16 n m 0 : Int) + (if j < 2 then -1 else 1) * (powStep 16 n k 0 : Int) +
    if j % 2 = 0 then -1 else 1

private theorem candidate_eq (n m k j : ℕ) :
    candidate n m k j =
      (n : Int) ^ m + (if j < 2 then -1 else 1) * (n : Int) ^ k +
        if j % 2 = 0 then -1 else 1 := by
  simp only [candidate, powStep_eq, Nat.mod_zero, Nat.cast_pow]

private def verifyBlock (n m start count : Nat) (cert : List Nat) : Bool :=
  (List.range count).all fun i =>
    ([0, 1, 2, 3] : List Nat).all fun j =>
      compositeCheck (8 * m + 4) (candidate n m (start + i) j) (cert.getD (4 * i + j) 0)

private theorem verifyBlock_sound (n m start count : Nat) (cert : List Nat)
    (hv : verifyBlock n m start count cert = true) (k j : Nat)
    (hk : start ≤ k) (hu : k < start + count) (hj : j < 4) :
    ¬ Prime (candidate n m k j) := by
  have hi : k - start ∈ List.range count := List.mem_range.mpr (by omega)
  have hj' : j ∈ ([0, 1, 2, 3] : List Nat) := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp hv _ hi) _ hj'
  have he : start + (k - start) = k := by omega
  rw [he] at h
  exact compositeCheck_sound _ _ _ h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_0 :
    verifyBlock 5 1147 0 24
      [6, 10, 10, 14, 58, 5, 6, 34, 6, 74, 14998, 62, 974, 14, 6, 326, 6, 2894, 22, 122, 52034, 13058,
       6, 58, 6, 482, 5, 14, 34, 398, 6, 82, 6, 22, 58, 62, 794, 14, 6, 38, 6, 422, 206, 2402, 202, 86,
       6, 62, 6, 58, 118, 14, 94, 22, 6, 5, 6, 250214, 22, 62, 58, 14, 6, 5, 6, 1333022, 71186, 505474,
       5, 82, 6, 34, 6, 22, 86, 14, 998, 122, 6, 58, 6, 134, 314, 46, 74, 14, 6, 206, 6, 4474, 58,
       54958, 34, 22, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_24 :
    verifyBlock 5 1147 24 24
      [6, 202, 22, 14, 38, 34, 6, 502, 6, 58, 346, 62, 12902, 14, 6, 38, 6, 22, 1142326, 5, 58, 5, 6,
       62, 6, 326, 974, 14, 22634, 46, 6, 134, 6, 538, 358, 62, 394, 14, 6, 34, 6, 5, 22, 122, 5, 6722,
       6, 62, 6, 15854, 58, 14, 514, 82, 6, 106, 6, 22, 146, 62, 34, 14, 6, 2846, 6, 58, 5, 5, 538, 34,
       6, 62, 6, 134, 5, 14, 38, 22, 6, 5, 6, 24074, 22, 62, 106, 14, 6, 38, 6, 274, 50642, 334, 422,
       5, 6, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_48 :
    verifyBlock 5 1147 48 24
      [6, 22, 1594, 14, 5, 122, 6, 34, 6, 2966, 58, 62, 5, 14, 6, 794, 6, 2462, 5, 1574, 5, 22, 6, 62,
       6, 58, 22, 14, 34, 5, 6, 1048114, 6, 5, 5, 62, 58, 14, 6, 326, 6, 22, 90466, 41386, 94, 5, 6,
       62, 6, 4282, 86, 14, 38, 109154, 6, 58, 6, 5, 5, 62, 121378, 14, 6, 38, 6, 134, 22, 46, 6718,
       278, 6, 34, 6, 218, 612958, 14, 5, 158, 6, 82, 6, 22, 2306, 62, 5, 14, 6, 5, 6, 364946, 118,
       899942, 34, 5086, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_72 :
    verifyBlock 5 1147 72 24
      [6, 206, 5, 14, 12094, 22, 6, 5, 6, 74, 22, 62, 5, 14, 6, 58, 6, 5, 5, 24194, 382, 82, 6, 62, 6,
       22, 58, 14, 38, 122, 6, 622, 6, 422, 4894, 62, 86, 14, 6, 34, 6, 58, 94, 706, 218, 22, 6, 62, 6,
       326, 22, 14, 58, 149218, 6, 1505618, 6, 134, 158, 46, 34, 14, 6, 82, 6, 22, 1632634, 1174,
       40538, 34, 6, 58, 6, 146, 5, 14, 8002, 8882, 6, 816994, 6, 5, 58, 62, 74, 14, 6, 4106, 6, 586,
       22, 122, 5, 86, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_96 :
    verifyBlock 5 1147 96 24
      [6, 58, 5, 14, 38, 46, 6, 34, 6, 22, 25706, 62, 58, 14, 6, 38, 6, 5, 5, 502, 5, 5, 6, 62, 6, 5,
       86, 14, 34, 22, 6, 58, 6, 5, 22, 62, 94, 14, 6, 5, 6, 158, 58, 482, 38942, 5, 6, 62, 6, 22, 5,
       14, 5, 122, 6, 8522, 6, 58, 146, 62, 202, 14, 6, 326, 6, 5, 206, 69614, 58, 22, 6, 34, 6, 49034,
       22, 14, 38, 106, 6, 5, 6, 1286, 5, 62, 422, 14, 6, 38, 6, 22, 5, 16118, 34, 46, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_120 :
    verifyBlock 5 1147 120 24
      [6, 218, 58, 14, 758, 34, 6, 5, 6, 39986, 25642, 62, 86, 14, 6, 206, 6, 58, 22, 122, 5, 5, 6, 62,
       6, 482, 4474, 14, 58, 118, 6, 82, 6, 22, 94, 62, 74, 14, 6, 34, 6, 134, 278, 46, 95026, 1198, 6,
       58, 6, 446, 38158, 14, 38, 22, 6, 5, 6, 278, 22, 62, 34, 14, 6, 38, 6, 1142, 10762, 5, 218, 34,
       6, 62, 6, 22, 974, 14, 1754, 122, 6, 5, 6, 5, 5, 62, 58, 14, 6, 106, 6, 5, 1574, 38638, 1874,
       22, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_144 :
    verifyBlock 5 1147 144 24
      [6, 5, 22, 14, 5, 158, 6, 34, 6, 74, 914, 62, 5, 14, 6, 82, 6, 22, 58, 15278, 106, 202, 6, 62, 6,
       422, 15014, 14, 34, 18982, 6, 766, 6, 58, 5422, 46, 382, 14, 6, 38, 6, 10226, 22, 122, 58, 4306,
       6, 62, 6, 118, 226, 14, 5, 82, 6, 43298, 6, 22, 274, 62, 5, 14, 6, 58, 6, 5, 194, 5, 202, 18374,
       6, 34, 6, 146, 58, 14, 206, 22, 6, 134, 6, 37958, 22, 62, 74, 14, 6, 326, 6, 58, 3758, 5, 34,
       106, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_168 :
    verifyBlock 5 1147 168 24
      [6, 22, 1514, 14, 38, 34, 6, 5, 6, 5, 5, 62, 72322, 14, 6, 38, 6, 398, 6274, 5, 2038, 22, 6, 58,
       6, 134, 22, 14, 538, 5, 6, 502, 6, 5, 58, 62, 5, 14, 6, 34, 6, 22, 5, 5, 2554, 86, 6, 62, 6, 58,
       55478, 14, 5, 104774, 6, 5, 6, 74, 146, 62, 34, 14, 6, 4222, 6, 158, 22, 122, 5, 34, 6, 62, 6,
       83294, 86, 14, 38, 5, 6, 58, 6, 22, 10022, 62, 1466, 14, 6, 38, 6, 166, 58, 5, 218, 5, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_192 :
    verifyBlock 5 1147 192 24
      [6, 326, 974, 14, 914918, 22, 6, 34, 6, 58, 22, 62, 4918, 14, 6, 5, 6, 134, 5, 46, 58, 82, 6, 62,
       6, 22, 346, 14, 34, 122, 6, 842, 6, 226, 5, 62, 74, 14, 6, 58, 6, 1322, 5, 94, 5, 22, 6, 62, 6,
       5426, 22, 14, 38, 398, 6, 566, 6, 482, 5, 62, 86, 14, 6, 38, 6, 22, 137782, 3394, 5, 5, 6, 34,
       6, 2554, 358, 14, 58, 194, 6, 5, 6, 1942, 1402, 62, 5, 14, 6, 1516222, 6, 118, 22, 122, 34, 838,
       6, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_216 :
    verifyBlock 5 1147 216 24
      [6, 926, 262, 14, 501958, 34, 6, 314, 6, 22, 58, 46, 974, 14, 6, 326, 6, 422, 94, 5, 5, 86, 6,
       62, 6, 58, 11366, 14, 38, 22, 6, 1094, 6, 202, 22, 62, 58, 14, 6, 34, 6, 5, 5, 482, 5, 5, 6, 62,
       6, 22, 86, 14, 382, 46, 6, 58, 6, 121298, 5, 62, 34, 14, 6, 166, 6, 7606, 58, 5, 5, 22, 6, 62,
       6, 146, 22, 14, 7418, 5, 6, 2018, 6, 58, 2122, 62, 74, 14, 6, 302, 6, 22, 2614, 3098, 58, 5, 6,
       62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_240 :
    verifyBlock 5 1147 240 24
      [6, 134, 5, 14, 38, 5, 6, 34, 6, 5, 158, 62, 94, 14, 6, 38, 6, 394, 22, 122, 218, 842162, 6, 62,
       6, 326, 58, 14, 34, 466, 6, 82, 6, 22, 526, 62, 86, 14, 6, 262, 6, 58, 318334, 274, 5, 46, 6,
       62, 6, 933074, 2434, 14, 58, 22, 6, 5942, 6, 74, 22, 62, 5, 14, 6, 5, 6, 5, 194, 226, 422, 82,
       6, 34, 6, 22, 5, 14, 38, 122, 6, 194, 6, 5, 58, 62, 202, 14, 6, 38, 6, 134, 28778, 46, 34, 22,
       6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_264 :
    verifyBlock 5 1147 264 24
      [6, 58, 22, 14, 206, 34, 6, 60682, 6, 746, 94, 62, 58, 14, 6, 82, 6, 22, 226, 5, 5, 623486, 6,
       62, 6, 5, 86, 14, 5, 94, 6, 58, 6, 118, 14566, 62, 74, 14, 6, 34, 6, 202, 22, 122, 5, 1354, 6,
       62, 6, 206, 5, 14, 38, 82, 6, 997382, 6, 22, 36734, 62, 34, 14, 6, 38, 6, 5, 4742, 5, 58, 34, 6,
       62, 6, 218, 2722, 14, 5, 22, 6, 4678, 6, 134, 22, 46, 5, 14, 6, 58, 6, 482, 5, 5, 5, 5, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_288 :
    verifyBlock 5 1147 288 24
      [6, 22, 58, 14, 94, 122, 6, 34, 6, 74, 3062, 62, 86, 14, 6, 5, 6, 58, 1882, 5, 514, 22, 6, 62, 6,
       6542, 22, 14, 34, 46, 6, 134, 6, 5834, 5, 62, 5, 14, 6, 38, 6, 22, 914, 1502, 218, 202, 6, 58,
       6, 326, 974, 14, 5242, 118, 6, 5, 6, 862, 58, 62, 413002, 14, 6, 5, 6, 398, 22, 122, 106, 86, 6,
       34, 6, 58, 586, 14, 454, 194, 6, 82, 6, 22, 117926, 62, 58, 14, 6, 5, 6, 2402, 5, 3554, 34, 5,
       6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_312 :
    verifyBlock 5 1147 312 24
      [6, 226, 86, 14, 38, 22, 6, 58, 6, 458, 22, 62, 5, 14, 6, 38, 6, 372082, 58, 5, 5, 46, 6, 62, 6,
       22, 5, 14, 718, 122, 6, 8254, 6, 58, 158, 62, 508874, 14, 6, 34, 6, 8522, 5, 5, 58, 22, 6, 62,
       6, 202, 22, 14, 5, 422, 6, 502, 6, 74, 146, 62, 34, 14, 6, 58, 6, 22, 144338, 46, 29894, 34, 6,
       62, 6, 118, 58, 14, 38, 6926, 6, 5, 6, 2038, 314, 62, 86, 14, 6, 38, 6, 58, 22, 122, 94, 4126,
       6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_336 :
    verifyBlock 5 1147 336 24
      [6, 218, 5, 14, 58, 82, 6, 34, 6, 22, 5, 62, 5, 14, 6, 134, 6, 158, 5, 94, 878, 278, 6, 58, 6,
       766, 1858, 14, 34, 22, 6, 1018, 6, 5, 22, 62, 74, 14, 6, 142682, 6, 566, 262, 482, 3418, 86, 6,
       62, 6, 22, 396694, 14, 38, 122, 6, 106, 6, 134, 68674, 46, 58, 14, 6, 38, 6, 5, 194, 5, 218, 22,
       6, 34, 6, 166, 22, 14, 5, 11014, 6, 58, 6, 4702, 4486, 62, 106, 14, 6, 5, 6, 22, 58, 638954, 34,
       118, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_360 :
    verifyBlock 5 1147 360 24
      [6, 422, 118, 14, 202, 34, 6, 134, 6, 58, 5, 62, 10162, 14, 6, 466, 6, 5, 22, 122, 58, 5, 6, 62,
       6, 386, 1326926, 14, 38, 538, 6, 82, 6, 22, 1006, 62, 5, 14, 6, 34, 6, 398, 346, 5, 5, 10358, 6,
       62, 6, 134, 58, 14, 758, 22, 6, 314, 6, 202, 22, 62, 34, 14, 6, 502, 6, 58, 3166, 922, 5, 34, 6,
       62, 6, 22, 26374, 14, 58, 122, 6, 262, 6, 204158, 226, 62, 74, 14, 6, 326, 6, 5, 5, 214, 5, 22,
       6, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_384 :
    verifyBlock 5 1147 384 24
      [6, 67822, 22, 14, 38, 20198, 6, 34, 6, 586, 58, 62, 1402, 14, 6, 38, 6, 22, 358, 5, 506642, 86,
       6, 62, 6, 58, 1611014, 14, 34, 27238, 6, 5062, 6, 5, 5, 62, 58, 14, 6, 8522, 6, 134, 22, 46, 5,
       422, 6, 62, 6, 4478, 86, 14, 422, 82, 6, 58, 6, 22, 146, 62, 5, 14, 6, 526, 6, 919238, 58, 502,
       5, 31342, 6, 34, 6, 5, 5, 14, 38, 22, 6, 5, 6, 58, 22, 62, 794, 14, 6, 38, 6, 482, 278, 5, 34,
       5, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_408 :
    verifyBlock 5 1147 408 24
      [6, 22, 974, 14, 106, 34, 6, 842, 6, 278, 7214, 62, 202, 14, 6, 58, 6, 189902, 5314, 634, 1318,
       22, 6, 62, 6, 183146, 22, 14, 758, 4078, 6, 346, 6, 134, 746, 46, 74, 14, 6, 34, 6, 22, 118, 5,
       382, 5, 6, 62, 6, 5, 454, 14, 38, 1142, 6, 16754, 6, 64742, 2462, 62, 34, 14, 6, 38, 6, 202, 22,
       122, 394, 34, 6, 58, 6, 44494, 128806, 14, 94, 46, 6, 82, 6, 22, 58, 62, 5, 14, 6, 206, 6, 422,
       274, 449842, 38762, 86, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_432 :
    verifyBlock 5 1147 432 24
      [6, 58, 5, 14, 1466, 22, 6, 34, 6, 74, 22, 62, 58, 14, 6, 326, 6, 166, 5, 6646, 1142, 82, 6, 62,
       6, 22, 86, 14, 34, 122, 6, 58, 6, 394, 1900922, 62, 7418, 14, 6, 38, 6, 4486, 58, 1128874, 538,
       22, 6, 62, 6, 218, 22, 14, 478, 1574, 6, 5, 6, 58, 5, 62, 5, 14, 6, 82, 6, 22, 194, 5, 58, 46,
       6, 34, 6, 146, 94, 14, 5, 314, 6, 194, 6, 998, 5, 62, 74, 14, 6, 58, 6, 274, 22, 122, 34, 94, 6,
       62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_456 :
    verifyBlock 5 1147 456 24
      [6, 6914, 58, 14, 38, 34, 6, 3862, 6, 22, 7586, 62, 86, 14, 6, 38, 6, 58, 3062, 46, 106, 334, 6,
       62, 6, 326, 974, 14, 58, 22, 6, 1280014, 6, 8522, 22, 62, 5, 14, 6, 34, 6, 5, 215482, 482, 422,
       873662, 6, 58, 6, 22, 5, 14, 206, 122, 6, 5, 6, 74, 58, 62, 34, 14, 6, 134, 6, 5, 9314, 5, 94,
       22, 6, 62, 6, 58, 22, 14, 38, 118, 6, 502, 6, 5, 118, 62, 58, 14, 6, 38, 6, 22, 15518, 94,
       494134, 106, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_480 :
    verifyBlock 5 1147 480 24
      [6, 206, 86, 14, 282122, 2302, 6, 34, 6, 134, 3862, 46, 5, 14, 6, 5, 6, 5, 22, 122, 5, 73574, 6,
       62, 6, 482, 39206, 14, 34, 2018, 6, 82, 6, 22, 314, 62, 74, 14, 6, 326, 6, 1754, 5, 5, 58, 6038,
       6, 62, 6, 514, 226, 14, 38, 22, 6, 134, 6, 5, 22, 62, 382, 14, 6, 38, 6, 158, 94, 3098, 4766,
       82, 6, 34, 6, 22, 58, 14, 758, 122, 6, 5, 6, 422, 694, 62, 86, 14, 6, 4534, 6, 58, 2974, 5, 34,
       22, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_504 :
    verifyBlock 5 1147 504 24
      [6, 118, 22, 14, 58, 34, 6, 106, 6, 74, 5, 62, 268942, 14, 6, 82, 6, 22, 24506, 56774, 260402, 5,
       6, 58, 6, 45802, 526, 14, 38, 5, 6, 5, 6, 4274, 58, 62, 106, 14, 6, 34, 6, 842, 22, 122, 218,
       46, 6, 62, 6, 58, 974, 14, 866, 82, 6, 5, 6, 22, 5, 62, 34, 14, 6, 11434, 6, 4754, 206, 5,
       14834, 34, 6, 62, 6, 146, 86, 14, 322922, 22, 6, 58, 6, 202, 22, 62, 74, 14, 6, 502, 6, 134, 58,
       46, 3694, 10826, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_528 :
    verifyBlock 5 1147 528 24
      [6, 22, 5, 14, 38, 122, 6, 34, 6, 58, 16754, 62, 49778, 14, 6, 38, 6, 886, 5, 586, 58, 22, 6, 62,
       6, 778, 22, 14, 34, 158, 6, 3662, 6, 226, 7226, 62, 422, 14, 6, 58, 6, 22, 5158, 394, 5, 3098,
       6, 62, 6, 20326, 58, 14, 758, 214, 6, 1214, 6, 74, 94, 62, 86, 14, 6, 326, 6, 58, 22, 122, 5,
       866, 6, 34, 6, 895142, 1726, 14, 38, 94, 6, 82, 6, 22, 1346, 46, 514, 14, 6, 38, 6, 1726, 5,
       502, 34, 5, 6, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_552 :
    verifyBlock 5 1147 552 24
      [6, 218, 30322, 14, 28306, 22, 6, 2122, 6, 155374, 22, 62, 1714, 14, 6, 5, 6, 89878, 30802, 3254,
       1718, 82, 6, 62, 6, 22, 156934, 14, 5, 46, 6, 134, 6, 37486, 192518, 62, 58, 14, 6, 34, 6, 118,
       1402, 13726, 5242, 22, 6, 62, 6, 179306, 22, 14, 38, 5, 6, 58, 6, 482, 274, 62, 34, 14, 6, 38,
       6, 22, 58, 5, 218, 34, 6, 62, 6, 134, 974, 14, 206, 4714, 6, 5, 6, 58, 18086, 62, 5806, 14, 6,
       5, 6, 158, 22, 122, 58, 5, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_576 :
    verifyBlock 5 1147 576 24
      [6, 446, 5, 14, 538, 82, 6, 34, 6, 22, 5, 62, 5, 14, 6, 58, 6, 19534, 5, 5, 5, 46, 6, 62, 6, 206,
       58, 14, 34, 22, 6, 5, 6, 5, 22, 62, 86, 14, 6, 38, 6, 58, 5, 482, 488486, 5, 6, 62, 6, 22, 94,
       14, 58, 122, 6, 3166, 6, 274, 5, 62, 5, 14, 6, 5, 6, 134, 118, 46, 5, 22, 6, 34, 6, 146, 22, 14,
       10898, 194, 6, 358, 6, 5, 58, 62, 74, 14, 6, 326, 6, 22, 586, 81386, 34, 86, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_600 :
    verifyBlock 5 1147 600 24
      [6, 58, 5, 14, 38, 34, 6, 5, 6, 339874, 914, 62, 58, 14, 6, 38, 6, 5, 22, 122, 64594, 422, 6, 62,
       6, 218, 86, 14, 422, 314, 6, 58, 6, 22, 1106342, 62, 382, 14, 6, 34, 6, 706, 58, 2402, 94, 8794,
       6, 62, 6, 5, 1678, 14, 302, 22, 6, 1354, 6, 58, 22, 46, 34, 14, 6, 5, 6, 5, 159878, 94, 58, 34,
       6, 62, 6, 22, 5, 14, 38, 122, 6, 842, 6, 118, 6274, 62, 394, 14, 6, 38, 6, 5, 206, 110518, 218,
       22, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_624 :
    verifyBlock 5 1147 624 24
      [6, 202, 22, 14, 758, 46, 6, 34, 6, 1173142, 5, 62, 86, 14, 6, 82, 6, 22, 68842, 5, 5, 5, 6, 62,
       6, 3898, 3062, 14, 34, 778, 6, 10942, 6, 2126, 158, 62, 74, 14, 6, 206, 6, 398, 22, 122, 304246,
       106, 6, 58, 6, 134, 5, 14, 38, 82, 6, 1814, 6, 22, 58, 62, 5, 14, 6, 38, 6, 422, 194, 5422, 526,
       86, 6, 34, 6, 58, 634, 14, 9206, 22, 6, 194, 6, 1486, 22, 62, 58, 14, 6, 5, 6, 482, 454, 8882,
       34, 46, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_648 :
    verifyBlock 5 1147 648 24
      [6, 22, 86, 14, 5, 34, 6, 58, 6, 74, 118, 62, 974, 14, 6, 326, 6, 158, 58, 5, 532318, 22, 6, 62,
       6, 5, 22, 14, 38, 19582, 6, 7166, 6, 58, 10594, 62, 94, 14, 6, 34, 6, 22, 5, 46, 58, 40346, 6,
       62, 6, 218, 16222, 14, 202, 16582, 6, 106, 6, 2986, 5, 62, 34, 14, 6, 58, 6, 5, 22, 122, 5, 34,
       6, 62, 6, 146, 58, 14, 758, 398, 6, 82, 6, 22, 5, 62, 74, 14, 6, 134, 6, 58, 12794, 469498,
       15034, 119318, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_672 :
    verifyBlock 5 1147 672 24
      [6, 37106, 5, 14, 38, 22, 6, 34, 6, 202, 22, 62, 5, 14, 6, 38, 6, 1006, 5, 458278, 218, 82, 6,
       58, 6, 22, 974, 14, 34, 122, 6, 2578, 6, 134, 58, 46, 22514, 14, 6, 39686, 6, 166, 278, 12406,
       478, 22, 6, 62, 6, 58, 22, 14, 382, 94, 6, 314, 6, 74, 146, 62, 58, 14, 6, 82, 6, 22, 1438, 5,
       2966, 5, 6, 34, 6, 1954, 86, 14, 38, 46, 6, 58, 6, 4798, 5, 62, 5, 14, 6, 38, 6, 52958, 22, 122,
       34, 3334, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_696 :
    verifyBlock 5 1147 696 24
      [6, 5, 1814, 14, 2902, 34, 6, 1322, 6, 22, 5, 62, 24314, 14, 6, 454, 6, 398, 5, 214, 58, 998, 6,
       62, 6, 134, 274, 14, 94, 22, 6, 2426, 6, 456362, 22, 62, 74, 14, 6, 34, 6, 1142, 5, 482,
       1272086, 118, 6, 62, 6, 22, 58, 14, 38, 122, 6, 8434, 6, 422, 158, 62, 34, 14, 6, 38, 6, 58,
       122726, 5, 5, 22, 6, 62, 6, 218, 22, 14, 58, 5, 6, 9938, 6, 28286, 226, 62, 5, 14, 6, 5354, 6,
       22, 5, 876262, 976298, 911158, 6, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_720 :
    verifyBlock 5 1147 720 24
      [6, 6866, 873742, 14, 106, 2878, 6, 34, 6, 74, 58, 62, 382, 14, 6, 166, 6, 134, 22, 46, 451922,
       86, 6, 62, 6, 58, 94, 14, 34, 13214, 6, 82, 6, 22, 5, 62, 58, 14, 6, 38, 6, 158, 2878, 5, 218,
       94, 6, 62, 6, 326, 86, 14, 5, 22, 6, 58, 6, 3274, 22, 62, 5, 14, 6, 134, 6, 118, 58, 5, 1402,
       82, 6, 34, 6, 22, 37738, 14, 12622, 106, 6, 194, 6, 58, 706, 62, 74, 14, 6, 17726, 6, 5, 5, 5,
       34, 22, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_744 :
    verifyBlock 5 1147 744 24
      [6, 5, 22, 14, 38, 34, 6, 5, 6, 134, 5, 46, 422, 14, 6, 38, 6, 22, 1174, 382322, 94, 202, 6, 62,
       6, 386, 58, 14, 758, 5, 6, 5, 6, 619198, 5266, 62, 86, 14, 6, 34, 6, 58, 22, 94, 5, 278, 6, 62,
       6, 5, 5, 14, 58, 46, 6, 134, 6, 22, 146, 62, 34, 14, 6, 326, 6, 226, 2374, 5, 202, 34, 6, 58, 6,
       5, 1882, 14, 38, 22, 6, 5, 6, 166, 22, 62, 5, 14, 6, 38, 6, 398, 118, 5, 43742, 86, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_768 :
    verifyBlock 5 1147 768 24
      [6, 22, 126422, 14, 18782, 122, 6, 34, 6, 458, 5, 62, 58, 14, 6, 5, 6, 1154, 94, 24022, 106, 22,
       6, 62, 6, 202, 22, 14, 34, 694, 6, 58, 6, 5, 5, 62, 74, 14, 6, 5, 6, 22, 58, 1822, 878, 46, 6,
       62, 6, 422, 74114, 14, 38, 13526, 6, 5, 6, 58, 5, 62, 5, 14, 6, 38, 6, 1838, 22, 122, 58, 83602,
       6, 34, 6, 206, 974, 14, 79418, 194, 6, 82, 6, 22, 158, 62, 9574, 14, 6, 58, 6, 134, 5, 46, 34,
       106, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_792 :
    verifyBlock 5 1147 792 24
      [6, 526, 58, 14, 758, 22, 6, 5, 6, 74, 22, 62, 86, 14, 6, 5, 6, 58, 5, 361258, 31778, 82, 6, 62,
       6, 22, 73426, 14, 38, 122, 6, 5, 6, 5, 314, 62, 794, 14, 6, 34, 6, 5, 335726, 5, 5, 22, 6, 58,
       6, 5, 22, 14, 514, 5722, 6, 166, 6, 482, 58, 62, 34, 14, 6, 82, 6, 22, 4534, 792062, 5, 34, 6,
       62, 6, 58, 1094, 14, 202, 14302, 6, 637622, 6, 134, 5, 46, 58, 14, 6, 326, 6, 5578, 22, 122,
       1234, 422, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_816 :
    verifyBlock 5 1147 816 24
      [6, 5, 86, 14, 38, 82, 6, 34, 6, 22, 94, 62, 196114, 14, 6, 38, 6, 13966, 58, 5, 622, 3574, 6,
       62, 6, 218, 5, 14, 34, 22, 6, 134, 6, 58, 22, 62, 106, 14, 6, 502, 6, 10522, 206, 482, 58, 3254,
       6, 62, 6, 22, 226, 14, 5, 122, 6, 842, 6, 74, 146, 62, 5, 14, 6, 58, 6, 394, 194, 2602, 15094,
       22, 6, 34, 6, 134, 22, 14, 38, 386306, 6, 194, 6, 538, 24482, 62, 86, 14, 6, 38, 6, 22, 274,
       1574, 34, 624686, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_840 :
    verifyBlock 5 1147 840 24
      [6, 326, 974, 14, 58, 34, 6, 314, 6, 838, 5, 62, 10882, 14, 6, 794, 6, 1214, 22, 122, 538, 46, 6,
       58, 6, 166, 694, 14, 11794, 158, 6, 82, 6, 22, 58, 62, 74, 14, 6, 34, 6, 422, 3518, 502, 404254,
       86, 6, 62, 6, 58, 17126, 14, 38, 22, 6, 5, 6, 5, 22, 62, 34, 14, 6, 38, 6, 134, 5, 46, 1144046,
       34, 6, 62, 6, 22, 86, 14, 23054, 122, 6, 58, 6, 5, 2474, 62, 202, 14, 6, 2186, 6, 274, 58, 358,
       5, 22, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_864 :
    verifyBlock 5 1147 864 24
      [6, 5, 22, 14, 5, 398, 6, 34, 6, 58, 158, 62, 974, 14, 6, 82, 6, 22, 68314, 4274, 58, 94, 6, 62,
       6, 1198618, 1006, 14, 34, 266782, 6, 5, 6, 226, 454, 62, 20446, 14, 6, 38, 6, 202, 22, 122, 382,
       5, 6, 62, 6, 218, 58, 14, 106, 82, 6, 5, 6, 22, 12686, 46, 86, 14, 6, 15754, 6, 58, 5, 4954,
       452398, 118, 6, 34, 6, 146, 118, 14, 58, 22, 6, 5, 6, 458, 22, 62, 74, 14, 6, 5, 6, 158, 346,
       24482, 34, 8894, 6, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_888 :
    verifyBlock 5 1147 888 24
      [6, 22, 5, 14, 38, 34, 6, 134, 6, 8522, 58, 62, 2614, 14, 6, 38, 6, 13822, 5, 94, 218, 22, 6, 62,
       6, 58, 22, 14, 5, 106, 6, 5, 6, 5, 1402894, 62, 58, 14, 6, 34, 6, 22, 481906, 5, 36826, 202, 6,
       62, 6, 134, 86, 14, 5, 2326, 6, 58, 6, 74, 146, 62, 34, 14, 6, 1238338, 6, 5, 22, 122, 5, 34, 6,
       62, 6, 39986, 466, 14, 38, 286886, 6, 82, 6, 22, 5, 62, 5, 14, 6, 38, 6, 118, 94, 5, 58, 46, 6,
       62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_912 :
    verifyBlock 5 1147 912 24
      [6, 5, 1402, 14, 302, 22, 6, 34, 6, 53986, 22, 62, 45614, 14, 6, 58, 6, 5, 5, 478, 5, 82, 6, 62,
       6, 22, 58, 14, 34, 122, 6, 5, 6, 422, 278042, 62, 74, 14, 6, 106, 6, 58, 358, 46, 5, 22, 6, 62,
       6, 202, 22, 14, 38, 158, 6, 454, 6, 482, 5, 62, 5, 14, 6, 38, 6, 22, 194, 226, 106, 5, 6, 34, 6,
       218, 5, 14, 5, 398, 6, 194, 6, 5, 58, 62, 94, 14, 6, 134, 6, 842, 22, 122, 34, 86, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_936 :
    verifyBlock 5 1147 936 24
      [6, 58, 2578, 14, 5, 34, 6, 5, 6, 22, 300646, 62, 58, 14, 6, 206, 6, 19042, 118, 8782, 5, 3142,
       6, 62, 6, 386, 86, 14, 38, 22, 6, 58, 6, 134, 22, 46, 5, 14, 6, 34, 6, 60506, 58, 482, 218, 106,
       6, 62, 6, 22, 974, 14, 866, 122, 6, 74434, 6, 58, 15926, 62, 34, 14, 6, 358, 6, 5, 5, 5, 58, 22,
       6, 62, 6, 146, 22, 14, 298646, 46, 6, 134, 6, 5, 94, 62, 74, 14, 6, 58, 6, 22, 278, 5, 5, 334,
       6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_960 :
    verifyBlock 5 1147 960 24
      [6, 21662, 58, 14, 38, 94, 6, 34, 6, 278, 2722, 62, 86, 14, 6, 38, 6, 58, 22, 122, 5, 214, 6, 62,
       6, 134, 5, 14, 34, 1174, 6, 82, 6, 22, 5, 62, 5, 14, 6, 166, 6, 538, 3062, 934, 13646, 5, 6, 58,
       6, 1286, 5, 14, 2642, 22, 6, 106, 6, 74, 22, 62, 974, 14, 6, 326, 6, 2734, 5, 19478, 1726, 46,
       6, 34, 6, 22, 25154, 14, 38, 122, 6, 1701262, 6, 574466, 5, 62, 58, 14, 6, 38, 6, 22942, 4682,
       2174, 34, 22, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_984 :
    verifyBlock 5 1147 984 24
      [6, 218, 22, 14, 454, 34, 6, 58, 6, 554, 5, 62, 5, 14, 6, 82, 6, 22, 58, 46, 382, 18442, 6, 62,
       6, 206, 554, 14, 17054, 1142, 6, 5, 6, 58, 3826, 62, 74, 14, 6, 34, 6, 78626, 22, 122, 58,
       528422, 6, 62, 6, 5, 262, 14, 38, 82, 6, 314, 6, 22, 118, 62, 34, 14, 6, 38, 6, 5, 7834, 502,
       218, 34, 6, 62, 6, 326, 58, 14, 758, 22, 6, 5, 6, 514, 22, 62, 86, 14, 6, 52994, 6, 58, 346594,
       10226, 1142, 94, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_1008 :
    verifyBlock 5 1147 1008 24
      [6, 22, 79438, 14, 58, 122, 6, 34, 6, 74, 5, 46, 202, 14, 6, 1226, 6, 5, 5, 3098, 394, 22, 6, 58,
       6, 2566, 22, 14, 34, 5, 6, 1486, 6, 78226, 58, 62, 24562, 14, 6, 38, 6, 22, 110914, 214, 694,
       86, 6, 62, 6, 58, 5, 14, 1762394, 46, 6, 134, 6, 5, 158, 62, 58, 14, 6, 958, 6, 202, 22, 122,
       94, 422, 6, 34, 6, 118, 86, 14, 382, 1678, 6, 58, 6, 22, 18926, 62, 74, 14, 6, 262, 6, 398, 58,
       94, 34, 278, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_1032 :
    verifyBlock 5 1147 1032 24
      [6, 134, 5, 14, 38, 22, 6, 85546, 6, 58, 22, 62, 718, 14, 6, 38, 6, 60394, 28738, 306998, 58, 82,
       6, 62, 6, 22, 1858, 14, 5, 122, 6, 842, 6, 5, 5, 62, 1174, 14, 6, 34, 6, 158, 5, 334, 5, 22, 6,
       62, 6, 229618, 22, 14, 758, 101938, 6, 5, 6, 74, 146, 62, 34, 14, 6, 82, 6, 22, 94, 1502, 5, 34,
       6, 62, 6, 5, 18674, 14, 38, 106, 6, 166, 6, 127382, 226, 62, 13898, 14, 6, 38, 6, 134, 22, 46,
       218, 118, 6, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_1056 :
    verifyBlock 5 1147 1056 24
      [6, 326, 118, 14, 4846, 82, 6, 34, 6, 22, 58, 62, 7418, 14, 6, 466, 6, 422, 178834, 1154, 202,
       86, 6, 62, 6, 58, 5, 14, 34, 22, 6, 643486, 6, 868534, 22, 62, 58, 14, 6, 134, 6, 802682, 5,
       274, 5, 1311298, 6, 62, 6, 22, 86, 14, 38, 122, 6, 58, 6, 23234, 5, 62, 94, 14, 6, 38, 6, 5, 58,
       5, 834338, 22, 6, 34, 6, 202, 22, 14, 142258, 194, 6, 502, 6, 58, 5, 46, 1154, 14, 6, 106, 6,
       22, 5, 1642, 34, 5, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_1080 :
    verifyBlock 5 1147 1080 24
      [6, 5, 2062, 14, 206, 34, 6, 722026, 6, 74, 5, 62, 974, 14, 6, 58, 6, 118, 22, 122, 106, 5, 6,
       62, 6, 482, 58, 14, 38, 46, 6, 82, 6, 22, 5, 62, 86, 14, 6, 34, 6, 58, 1672478, 5, 8002, 3734,
       6, 62, 6, 166, 706, 14, 58, 22, 6, 5, 6, 5, 22, 62, 34, 14, 6, 5, 6, 226, 278, 1306, 422, 34, 6,
       58, 6, 22, 454, 14, 5, 94, 6, 5, 6, 278, 58, 62, 74, 14, 6, 5, 6, 5, 489878, 2518, 382, 22, 6,
       62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_1104 :
    verifyBlock 5 1147 1104 24
      [6, 58, 22, 14, 38, 1186, 6, 34, 6, 766, 5, 62, 58, 14, 6, 38, 6, 22, 5, 5, 218, 46, 6, 62, 6,
       326, 86, 14, 34, 5, 6, 58, 6, 458, 314, 62, 538, 14, 6, 46394, 6, 5, 22, 122, 5, 5, 6, 62, 6,
       778, 74926, 14, 94, 82, 6, 5, 6, 22, 146, 62, 5, 14, 6, 5, 6, 134, 194, 46, 58, 694, 6, 34, 6,
       6626, 5, 14, 38, 22, 6, 194, 6, 202, 22, 62, 1351022, 14, 6, 38, 6, 482, 262, 394, 34, 5, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_5_1128 :
    verifyBlock 5 1147 1128 19
      [6, 22, 58, 14, 758, 34, 6, 106, 6, 422, 33646, 62, 86, 14, 6, 134, 6, 58, 206, 514, 285422, 22,
       6, 62, 6, 274, 22, 14, 58, 5, 6, 5, 6, 1594, 3646, 62, 74, 14, 6, 34, 6, 22, 466, 706, 5, 61114,
       6, 58, 6, 926, 94, 14, 38, 3098, 6, 43298, 6, 118, 58, 46, 34, 14, 6, 38, 6, 842, 22, 122,
       38102, 34, 6, 62, 6, 58, 5, 14]
        = true := by decide +kernel

private theorem good_5 : Good 5 1147 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 5 1147 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_5_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_5_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_5_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_5_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_5_96 k j (by omega) (by omega) hj
    by_cases below_144 : k < 144
    · exact verifyBlock_sound _ _ _ _ _ block_5_120 k j (by omega) (by omega) hj
    by_cases below_168 : k < 168
    · exact verifyBlock_sound _ _ _ _ _ block_5_144 k j (by omega) (by omega) hj
    by_cases below_192 : k < 192
    · exact verifyBlock_sound _ _ _ _ _ block_5_168 k j (by omega) (by omega) hj
    by_cases below_216 : k < 216
    · exact verifyBlock_sound _ _ _ _ _ block_5_192 k j (by omega) (by omega) hj
    by_cases below_240 : k < 240
    · exact verifyBlock_sound _ _ _ _ _ block_5_216 k j (by omega) (by omega) hj
    by_cases below_264 : k < 264
    · exact verifyBlock_sound _ _ _ _ _ block_5_240 k j (by omega) (by omega) hj
    by_cases below_288 : k < 288
    · exact verifyBlock_sound _ _ _ _ _ block_5_264 k j (by omega) (by omega) hj
    by_cases below_312 : k < 312
    · exact verifyBlock_sound _ _ _ _ _ block_5_288 k j (by omega) (by omega) hj
    by_cases below_336 : k < 336
    · exact verifyBlock_sound _ _ _ _ _ block_5_312 k j (by omega) (by omega) hj
    by_cases below_360 : k < 360
    · exact verifyBlock_sound _ _ _ _ _ block_5_336 k j (by omega) (by omega) hj
    by_cases below_384 : k < 384
    · exact verifyBlock_sound _ _ _ _ _ block_5_360 k j (by omega) (by omega) hj
    by_cases below_408 : k < 408
    · exact verifyBlock_sound _ _ _ _ _ block_5_384 k j (by omega) (by omega) hj
    by_cases below_432 : k < 432
    · exact verifyBlock_sound _ _ _ _ _ block_5_408 k j (by omega) (by omega) hj
    by_cases below_456 : k < 456
    · exact verifyBlock_sound _ _ _ _ _ block_5_432 k j (by omega) (by omega) hj
    by_cases below_480 : k < 480
    · exact verifyBlock_sound _ _ _ _ _ block_5_456 k j (by omega) (by omega) hj
    by_cases below_504 : k < 504
    · exact verifyBlock_sound _ _ _ _ _ block_5_480 k j (by omega) (by omega) hj
    by_cases below_528 : k < 528
    · exact verifyBlock_sound _ _ _ _ _ block_5_504 k j (by omega) (by omega) hj
    by_cases below_552 : k < 552
    · exact verifyBlock_sound _ _ _ _ _ block_5_528 k j (by omega) (by omega) hj
    by_cases below_576 : k < 576
    · exact verifyBlock_sound _ _ _ _ _ block_5_552 k j (by omega) (by omega) hj
    by_cases below_600 : k < 600
    · exact verifyBlock_sound _ _ _ _ _ block_5_576 k j (by omega) (by omega) hj
    by_cases below_624 : k < 624
    · exact verifyBlock_sound _ _ _ _ _ block_5_600 k j (by omega) (by omega) hj
    by_cases below_648 : k < 648
    · exact verifyBlock_sound _ _ _ _ _ block_5_624 k j (by omega) (by omega) hj
    by_cases below_672 : k < 672
    · exact verifyBlock_sound _ _ _ _ _ block_5_648 k j (by omega) (by omega) hj
    by_cases below_696 : k < 696
    · exact verifyBlock_sound _ _ _ _ _ block_5_672 k j (by omega) (by omega) hj
    by_cases below_720 : k < 720
    · exact verifyBlock_sound _ _ _ _ _ block_5_696 k j (by omega) (by omega) hj
    by_cases below_744 : k < 744
    · exact verifyBlock_sound _ _ _ _ _ block_5_720 k j (by omega) (by omega) hj
    by_cases below_768 : k < 768
    · exact verifyBlock_sound _ _ _ _ _ block_5_744 k j (by omega) (by omega) hj
    by_cases below_792 : k < 792
    · exact verifyBlock_sound _ _ _ _ _ block_5_768 k j (by omega) (by omega) hj
    by_cases below_816 : k < 816
    · exact verifyBlock_sound _ _ _ _ _ block_5_792 k j (by omega) (by omega) hj
    by_cases below_840 : k < 840
    · exact verifyBlock_sound _ _ _ _ _ block_5_816 k j (by omega) (by omega) hj
    by_cases below_864 : k < 864
    · exact verifyBlock_sound _ _ _ _ _ block_5_840 k j (by omega) (by omega) hj
    by_cases below_888 : k < 888
    · exact verifyBlock_sound _ _ _ _ _ block_5_864 k j (by omega) (by omega) hj
    by_cases below_912 : k < 912
    · exact verifyBlock_sound _ _ _ _ _ block_5_888 k j (by omega) (by omega) hj
    by_cases below_936 : k < 936
    · exact verifyBlock_sound _ _ _ _ _ block_5_912 k j (by omega) (by omega) hj
    by_cases below_960 : k < 960
    · exact verifyBlock_sound _ _ _ _ _ block_5_936 k j (by omega) (by omega) hj
    by_cases below_984 : k < 984
    · exact verifyBlock_sound _ _ _ _ _ block_5_960 k j (by omega) (by omega) hj
    by_cases below_1008 : k < 1008
    · exact verifyBlock_sound _ _ _ _ _ block_5_984 k j (by omega) (by omega) hj
    by_cases below_1032 : k < 1032
    · exact verifyBlock_sound _ _ _ _ _ block_5_1008 k j (by omega) (by omega) hj
    by_cases below_1056 : k < 1056
    · exact verifyBlock_sound _ _ _ _ _ block_5_1032 k j (by omega) (by omega) hj
    by_cases below_1080 : k < 1080
    · exact verifyBlock_sound _ _ _ _ _ block_5_1056 k j (by omega) (by omega) hj
    by_cases below_1104 : k < 1104
    · exact verifyBlock_sound _ _ _ _ _ block_5_1080 k j (by omega) (by omega) hj
    by_cases below_1128 : k < 1128
    · exact verifyBlock_sound _ _ _ _ _ block_5_1104 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_5_1128 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_6_0 :
    verifyBlock 6 113 0 24
      [4, 4, 4, 4, 22, 38, 62, 86, 158, 58, 146, 22, 7262, 131266, 34, 154094, 38, 118, 82, 86, 926,
       34, 206, 1238, 5, 421846, 22, 18302, 540646, 22, 62, 86, 1238, 26, 118, 478, 106718, 614, 5, 58,
       62, 38, 382, 86, 22, 3866, 13382, 6362, 26, 5, 178, 22, 38, 206, 62, 34, 94, 5, 15658, 26, 46,
       5, 566, 142, 62, 58, 22, 86, 5, 22, 254894, 214, 5, 3022, 26, 2426, 5, 38, 34, 86, 106, 26, 58,
       81218, 22, 34, 5, 76226, 38, 886, 5, 22, 706, 5, 5, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_6_24 :
    verifyBlock 6 113 24 24
      [26, 218, 5, 46, 2078, 5, 62, 86, 46, 5, 22, 26, 34, 22, 166, 522458, 62, 38, 5, 86, 1306, 1454,
       134, 34, 7234, 58, 26, 398, 22, 10814, 62, 86, 514, 26, 5, 22, 3898, 94, 106, 118, 62, 31258,
       58, 86, 852622, 5, 34, 46, 26, 334, 22, 82, 46, 22, 62, 58, 5, 5, 146, 26, 5, 3218, 302, 5, 38,
       5, 254, 86, 22, 1226, 158, 1714, 3694, 166, 26, 22, 34, 10862, 62, 86, 5, 26, 82, 1138, 758,
       1402, 974, 34, 62, 38, 22, 46, 5, 22, 5, 134]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_6_48 :
    verifyBlock 6 113 48 24
      [26, 314, 58, 226, 38, 486866, 62, 86, 5, 5, 5, 26, 22, 141874, 34, 58, 62, 16022, 866, 22,
       1777442, 34, 8306, 5, 2374, 158, 26, 24958, 58, 38, 62, 86, 146, 26, 22, 254, 5, 22, 718, 46,
       38, 58, 5, 86, 34, 229598, 106, 478, 26, 614, 142, 542, 22, 462446, 62, 34, 5, 118, 58, 22,
       1574, 866402, 958, 5, 62, 38, 8462, 86, 33214, 19862, 2474, 58, 5, 22738, 22, 358, 38, 22, 34,
       86, 166, 26, 5638, 46, 58, 34, 1262, 1198, 46, 214, 1514, 86, 22, 5, 226, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_6_72 :
    verifyBlock 6 113 72 24
      [26, 58, 5, 22, 5, 38, 62, 86, 11294, 5, 146, 26, 34, 674, 5, 5, 38, 1356826, 22, 82, 1170922,
       22, 21382, 34, 5, 262, 26, 218, 4474, 94, 62, 46, 158, 26, 1518718, 134, 22, 113066, 298,
       554314, 62, 38, 5, 22, 58, 6178, 34, 166, 26, 7142, 82, 3898, 38, 34, 62, 86, 5, 58, 22, 26,
       706, 22, 5, 466, 62, 5, 586, 86, 5, 136622, 5, 734, 18274, 1318, 26, 46, 22, 38, 62, 86, 46, 26,
       5, 22, 5, 1346, 5, 34, 38, 5938, 5, 86, 118, 298, 134, 2602]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_6_96 :
    verifyBlock 6 113 96 17
      [26, 82, 22, 9182, 58, 22, 62, 86, 106, 766, 119222, 26, 314434, 191942, 34, 5498, 62, 38, 178,
       86, 22, 34, 454, 46, 5, 94, 26, 22, 38, 5, 62, 86, 82, 26, 58, 5, 3746, 5, 274, 7382, 62, 626,
       22, 86, 34, 22, 206, 58, 26, 6718, 15986, 37586, 466, 38, 62, 34, 218, 5, 146, 26, 22, 614, 106,
       5, 38, 5, 1618, 22]
        = true := by decide +kernel

private theorem good_6 : Good 6 113 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 6 113 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_6_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_6_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_6_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_6_72 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_6_96 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_7_0 :
    verifyBlock 7 113 0 24
      [10, 14, 14, 6, 538, 5, 86, 6, 26, 1546, 10, 6, 158, 10, 392006, 6, 10, 22, 58, 6, 5, 49054, 22,
       6, 106, 26, 10, 6, 122, 10, 86, 6, 10, 106, 26, 6, 166, 231538, 82, 6, 22, 142, 10, 6, 5, 10,
       58, 6, 10, 74, 5, 6, 34, 94, 86, 6, 26, 22, 10, 6, 5, 10, 22, 6, 10, 643966, 2902, 6, 2138, 82,
       13742, 6, 5, 26, 10, 6, 5, 10, 86, 6, 10, 226742, 26, 6, 1046, 74, 34, 6, 86, 134, 10, 6, 254,
       10, 202, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_7_24 :
    verifyBlock 7 113 24 24
      [10, 22, 46, 6, 5, 262, 22, 6, 26, 5, 10, 6, 502, 10, 5042, 6, 10, 118, 214, 6, 34, 5, 5, 6, 22,
       26, 10, 6, 5, 10, 86, 6, 10, 2642, 26, 6, 3062, 46, 5, 6, 86, 22, 10, 6, 46, 10, 22, 6, 10, 94,
       2174, 6, 842, 158, 34, 6, 26, 982, 10, 6, 7858, 10, 58, 6, 10, 5, 5, 6, 5, 5, 58418, 6, 5, 26,
       10, 6, 46654, 10, 86, 6, 10, 22, 26, 6, 34, 7262, 22, 6, 86, 34, 10, 6, 5, 10, 13162, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_7_48 :
    verifyBlock 7 113 48 24
      [10, 74, 886, 6, 5, 69638, 82, 6, 22, 5, 10, 6, 134, 10, 5, 6, 10, 2206, 218, 6, 47638, 24406,
       34, 6, 746, 22, 10, 6, 49526, 10, 22, 6, 10, 5, 26, 6, 46, 74, 6506, 6, 86, 13274, 10, 6, 62,
       10, 10646, 6, 10, 106, 58, 6, 34, 194, 86, 6, 26, 34, 10, 6, 778, 10, 5, 6, 10, 22, 11014, 6,
       758, 277126, 22, 6, 5, 26, 10, 6, 122, 10, 58, 6, 10, 5, 26, 6, 82, 5, 34, 6, 22, 3578, 10, 6,
       27422, 10, 106, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_7_72 :
    verifyBlock 7 113 72 24
      [10, 1294, 842, 6, 194, 1186, 86, 6, 26, 22, 10, 6, 5, 10, 22, 6, 10, 5, 588922, 6, 34, 46, 5, 6,
       5, 26, 10, 6, 46, 10, 86, 6, 10, 142, 26, 6, 158, 345374, 58, 6, 86, 94, 10, 6, 982, 10, 142, 6,
       10, 22, 134, 6, 5, 5, 22, 6, 26, 106, 10, 6, 1174, 10, 674, 6, 10, 134, 58, 6, 62, 5, 82, 6, 22,
       26, 10, 6, 166, 10, 86, 6, 10, 2878, 26, 6, 34, 74, 326, 6, 86, 22, 10, 6, 1306, 10, 22, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_7_96 :
    verifyBlock 7 113 96 17
      [10, 178, 1622, 6, 5, 82, 86, 6, 26, 218, 10, 6, 5, 10, 5, 6, 10, 478, 398, 6, 46, 2218, 34, 6,
       206, 26, 10, 6, 118, 10, 86, 6, 10, 22, 26, 6, 2098, 94, 22, 6, 86, 122, 10, 6, 842, 10, 482, 6,
       10, 3442, 5, 6, 34, 42326, 58, 6, 22, 34, 10, 6, 5, 10, 5, 6, 10, 106, 46, 6]
        = true := by decide +kernel

private theorem good_7 : Good 7 113 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 7 113 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_7_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_7_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_7_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_7_72 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_7_96 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_0 :
    verifyBlock 8 400 0 24
      [4, 4, 4, 4, 134, 6, 226, 10, 326, 62, 603346, 6, 58, 6, 38534, 514, 106, 1858, 56554, 6, 4262,
       6, 5, 10, 1354, 4622, 5, 6, 414034, 6, 554, 34, 5, 1154, 6038, 6, 5, 6, 5, 10, 1546, 46, 47266,
       6, 46, 6, 118, 146, 4682, 62, 134, 6, 422, 6, 5, 10, 5, 74, 252062, 6, 226, 6, 526, 34, 5, 214,
       5, 6, 5, 6, 58, 10, 2918, 5, 34642, 6, 5, 6, 3986, 514, 3814, 866, 298, 6, 3086, 6, 30242, 10,
       46, 62, 2066, 6, 134, 6, 963098, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_24 :
    verifyBlock 8 400 24 24
      [154634, 783694, 5, 6, 5, 6, 5, 10, 166, 74, 5, 6, 131074, 6, 5, 5, 76522, 2566, 5, 6, 85114, 6,
       226, 10, 5, 898, 106, 6, 58, 6, 38978, 34, 1502, 46, 40058, 6, 46, 6, 4162, 10, 2566, 53642,
       134, 6, 478, 6, 32722, 146, 126886, 274, 496922, 6, 2894, 6, 5, 10, 12146, 74, 4166, 6, 5, 6, 5,
       34, 118, 12538, 94, 6, 38894, 6, 2974, 10, 9866, 62, 394, 6, 226, 6, 1438, 5, 46, 458, 958, 6,
       134, 6, 58, 10, 208946, 398, 5, 6, 7214, 6, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_48 :
    verifyBlock 8 400 48 24
      [1234, 94, 422, 6, 25846, 6, 5, 10, 1382, 74, 127562, 6, 5, 6, 486062, 514, 5, 62, 5, 6, 554, 6,
       88742, 10, 5182, 46, 214, 6, 46, 6, 5, 34, 106, 766, 134, 6, 476794, 6, 226, 10, 258458, 166,
       150058, 6, 58, 6, 5, 146, 5, 2066, 5506, 6, 604106, 6, 5, 10, 2474, 62, 542, 6, 926, 6, 94, 34,
       634, 5, 718, 6, 2066, 6, 11878, 10, 46, 5, 326218, 6, 134, 6, 166, 514, 5, 866, 562, 6, 261046,
       6, 118, 10, 538, 334, 5, 6, 226, 6, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_72 :
    verifyBlock 8 400 72 24
      [5, 62, 5, 6, 886, 6, 58, 10, 5, 74, 12346, 6, 5, 6, 131074, 5, 40094, 46, 334, 6, 46, 6, 5398,
       10, 5, 4882, 134, 6, 9518, 6, 5, 34, 54254, 262, 694, 6, 358, 6, 162086, 10, 5, 62, 106, 6, 422,
       6, 326, 146, 30062, 206002, 5, 6, 5, 6, 226, 10, 5378, 74, 94, 6, 58, 6, 5, 34, 46, 2102, 5, 6,
       134, 6, 5854, 10, 1522, 106, 231526, 6, 131074, 6, 262, 3946, 5, 62, 8198, 6, 5, 6, 38146, 10,
       298, 94, 758, 6, 3994, 6, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_96 :
    verifyBlock 8 400 96 24
      [446, 244654, 231698, 6, 57686, 6, 4954, 10, 118, 46, 2038, 6, 46, 6, 554, 166, 5, 5, 134, 6,
       142, 6, 58, 10, 5, 62, 5, 6, 562, 6, 5, 34, 1294, 274, 5, 6, 5, 6, 1006, 10, 5, 26342, 3518, 6,
       214, 6, 542, 146, 106, 3334, 2066, 6, 1858, 6, 94, 10, 46, 74, 133082, 6, 134, 6, 30242, 34, 5,
       62, 5, 6, 3758, 6, 226, 10, 2798, 1186, 2042, 6, 58, 6, 3662, 514, 5, 866, 148882, 6, 3958, 6,
       1318, 10, 13106, 5, 422, 6, 5, 6, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_120 :
    verifyBlock 8 400 120 24
      [5, 46, 5, 6, 46, 6, 1591754, 10, 1486, 62, 134, 6, 131074, 6, 5, 9754, 13042, 5, 5, 6, 5, 6,
       1234, 10, 95866, 5, 5722, 6, 226, 6, 118, 34, 2306, 5102, 115358, 6, 6742, 6, 58, 10, 5, 132322,
       5, 6, 5, 6, 5, 146, 46, 62, 94, 6, 134, 6, 5, 10, 5, 74, 106, 6, 5, 6, 414994, 34, 142, 5686,
       343078, 6, 5, 6, 326, 10, 241838, 1954, 562, 6, 382, 6, 9094, 454, 394, 94, 586, 6, 5, 6, 226,
       10, 5, 46, 4682, 6, 46, 6, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_144 :
    verifyBlock 8 400 144 24
      [5, 36262, 134, 6, 554, 6, 1174, 10, 5926, 74, 526, 6, 17338, 6, 1126, 514, 838, 110434, 1714, 6,
       75694, 6, 166, 10, 87886, 946178, 150694, 6, 2066, 6, 53786, 34, 2558, 62, 542, 6, 422, 6, 1706,
       10, 46, 248342, 5, 6, 134, 6, 94, 146, 118, 5, 5, 6, 758, 6, 58, 10, 3194, 74, 489686, 6, 12598,
       6, 334, 34, 106, 930814, 214, 6, 58274, 6, 580046, 10, 45358, 62, 5, 6, 5, 6, 974, 514, 326, 46,
       5, 6, 46, 6, 1382, 10, 26594, 934, 134, 6, 393158, 6, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_168 :
    verifyBlock 8 400 168 24
      [5, 2038, 298, 6, 181318, 6, 226, 10, 446, 74, 358, 6, 58, 6, 1654, 1234, 1114, 62, 5, 6, 562, 6,
       1602074, 10, 5, 5, 238366, 6, 5, 6, 5, 34, 46, 86882, 2306, 6, 134, 6, 1774, 10, 5, 398, 94, 6,
       5, 6, 5, 146, 2918, 5, 11678, 6, 5, 6, 5, 10, 94862, 62, 5, 6, 226, 6, 5, 34, 236746, 49034, 5,
       6, 778, 6, 58, 10, 5, 46, 106, 6, 46, 6, 1018, 5, 3106, 866, 134, 6, 67594, 6, 5, 10, 166, 5,
       7846, 6, 5, 6, 326, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_192 :
    verifyBlock 8 400 192 24
      [5, 62, 5, 6, 5, 6, 5, 10, 4414, 74, 2066, 6, 5, 6, 303466, 514, 13106, 458, 5, 6, 1882, 6, 226,
       10, 46, 24194, 4274, 6, 58, 6, 5, 34, 922, 1154, 1042, 6, 5, 6, 94, 10, 1234, 62, 5, 6, 5, 6,
       131074, 146, 2638, 5, 538, 6, 5, 6, 5, 10, 142, 74, 1387366, 6, 446, 6, 5, 34, 5, 46, 562, 6,
       46, 6, 5, 10, 6458, 262, 134, 6, 226, 6, 88358, 514, 106, 62, 5, 6, 214, 6, 58, 10, 118, 5,
       2554, 6, 5, 6, 12158, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_216 :
    verifyBlock 8 400 216 24
      [5, 5, 62078, 6, 926, 6, 5, 10, 326, 74, 5, 6, 20674, 6, 5, 25786, 46, 5, 454, 6, 134, 6, 262,
       10, 109738, 62, 634, 6, 422, 6, 11794, 34, 2306, 87322, 94, 6, 869146, 6, 226, 10, 5, 5, 5, 6,
       58, 6, 5, 146, 1198, 214, 3394, 6, 5, 6, 5, 10, 5878, 46, 105262, 6, 46, 6, 166, 34, 5, 62, 134,
       6, 5, 6, 46994, 10, 382, 287998, 36362, 6, 13106, 6, 131074, 5, 5, 334, 3398, 6, 554, 6, 5, 10,
       21418, 120206, 106, 6, 226, 6, 55382, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_240 :
    verifyBlock 8 400 240 24
      [1954, 274, 5, 6, 142, 6, 58, 10, 46, 62, 334, 6, 134, 6, 118, 514, 446, 398, 974, 6, 5, 6, 326,
       10, 30242, 106, 1822, 6, 5, 6, 94, 34, 5, 1154, 5, 6, 5, 6, 4594, 10, 25778, 5, 346, 6, 2722, 6,
       5, 146, 3022, 46, 610474, 6, 46, 6, 226, 10, 5, 74, 134, 6, 58, 6, 5, 34, 5, 5, 5, 6, 5, 6,
       952286, 10, 17074, 5638, 422, 6, 358, 6, 5, 514, 1658, 866, 7726, 6, 5, 6, 2918, 10, 3494, 62,
       109006, 6, 4714, 6, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_264 :
    verifyBlock 8 400 264 24
      [46, 5, 660658, 6, 134, 6, 5, 10, 960034, 74, 214, 6, 226, 6, 131074, 142, 141314, 5, 2474, 6,
       198554, 6, 58, 10, 5, 8438, 94, 6, 5, 6, 4198, 34, 118, 62, 2306, 6, 478, 6, 5, 10, 13106, 46,
       5, 6, 46, 6, 5, 146, 142, 5, 134, 6, 6866, 6, 526, 10, 2894, 74, 562, 6, 5, 6, 1234, 34, 1382,
       47602, 1522, 6, 446, 6, 226, 10, 1502, 62, 556382, 6, 58, 6, 554, 6926, 2042, 866, 5078, 6,
       134422, 6, 3106, 10, 46, 5, 5, 6, 134, 6, 542, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_288 :
    verifyBlock 8 400 288 24
      [6362, 3086, 5, 6, 5, 6, 5, 10, 93494, 74, 106, 6, 5, 6, 30242, 514, 5, 62, 5, 6, 422, 6, 94, 10,
       926, 5, 886, 6, 226, 6, 1726, 34, 11614, 46, 5, 6, 46, 6, 58, 10, 5, 106, 134, 6, 5, 6, 326,
       146, 2302, 3622, 43534, 6, 8038, 6, 118, 10, 43298, 62, 5, 6, 49934, 6, 5, 34, 178522, 166, 5,
       6, 46142, 6, 1238, 10, 359246, 5, 63314, 6, 4762, 6, 5, 514, 46, 274, 116378, 6, 134, 6, 226,
       10, 5378, 398, 5, 6, 58, 6, 474818, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_312 :
    verifyBlock 8 400 312 24
      [5, 62, 5, 6, 562, 6, 166, 10, 5, 74, 8434, 6, 131074, 6, 7438, 38762, 106, 5, 94, 6, 5, 6,
       314606, 10, 446, 46, 5, 6, 46, 6, 5, 34, 2306, 5, 134, 6, 5, 6, 5, 10, 5, 62, 5, 6, 226, 6,
       2878, 146, 1237958, 94, 19078, 6, 5, 6, 58, 10, 326, 74, 3754, 6, 52238, 6, 1322, 34, 5, 5, 422,
       6, 382, 6, 100882, 10, 46, 7082, 5, 6, 134, 6, 131074, 17126, 233846, 62, 542, 6, 454, 6,
       684482, 10, 11486, 214, 16438, 6, 34766, 6, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_336 :
    verifyBlock 8 400 336 24
      [346, 21986, 5, 6, 5, 6, 226, 10, 538, 74, 31454, 6, 58, 6, 94, 514, 5, 46, 29734, 6, 46, 6,
       1858, 10, 2918, 62, 106, 6, 5, 6, 49834, 34, 5, 1154, 1354, 6, 40046, 6, 1618, 10, 142, 6334,
       758, 6, 2798, 6, 40258, 146, 5, 458, 358, 6, 40234, 6, 5, 10, 484454, 74, 26002, 6, 226, 6, 262,
       34, 46, 62, 5, 6, 134, 6, 58, 10, 166, 7534, 5, 6, 446, 6, 45134, 514, 766, 866, 1006, 6, 5, 6,
       838, 10, 5, 694, 29506, 6, 29938, 6, 118, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_360 :
    verifyBlock 8 400 360 24
      [5, 19286, 4262, 6, 5, 6, 5, 10, 1714, 46, 94, 6, 46, 6, 34586, 5, 5, 5, 134, 6, 2558, 6, 226,
       10, 1911418, 13526, 2066, 6, 58, 6, 127234, 34, 106, 5, 2306, 6, 5, 6, 24142, 10, 16726, 94,
       7666, 6, 926, 6, 5, 146, 5, 62, 214, 6, 6934, 6, 5, 10, 46, 74, 143834, 6, 134, 6, 554, 34,
       4274, 274, 5, 6, 64166, 6, 542, 10, 3574, 5, 5, 6, 226, 6, 778, 443746, 326, 866, 522338, 6,
       142, 6, 58, 10, 3106, 62, 8818, 6, 562, 6, 7862, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_8_384 :
    verifyBlock 8 400 384 16
      [6658, 46, 254642, 6, 46, 6, 94, 10, 34682, 74, 134, 6, 5, 6, 16022, 214, 118, 5326, 243926, 6,
       2062, 6, 79334, 10, 298, 61882, 195946, 6, 13106, 6, 145286, 34, 446, 62, 20782, 6, 5, 6, 226,
       10, 6826, 5, 106, 6, 58, 6, 166, 146, 46, 5, 1546, 6, 134, 6, 5, 10, 5, 74, 422, 6, 5, 6, 3518,
       34]
        = true := by decide +kernel

private theorem good_8 : Good 8 400 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 8 400 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_8_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_8_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_8_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_8_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_8_96 k j (by omega) (by omega) hj
    by_cases below_144 : k < 144
    · exact verifyBlock_sound _ _ _ _ _ block_8_120 k j (by omega) (by omega) hj
    by_cases below_168 : k < 168
    · exact verifyBlock_sound _ _ _ _ _ block_8_144 k j (by omega) (by omega) hj
    by_cases below_192 : k < 192
    · exact verifyBlock_sound _ _ _ _ _ block_8_168 k j (by omega) (by omega) hj
    by_cases below_216 : k < 216
    · exact verifyBlock_sound _ _ _ _ _ block_8_192 k j (by omega) (by omega) hj
    by_cases below_240 : k < 240
    · exact verifyBlock_sound _ _ _ _ _ block_8_216 k j (by omega) (by omega) hj
    by_cases below_264 : k < 264
    · exact verifyBlock_sound _ _ _ _ _ block_8_240 k j (by omega) (by omega) hj
    by_cases below_288 : k < 288
    · exact verifyBlock_sound _ _ _ _ _ block_8_264 k j (by omega) (by omega) hj
    by_cases below_312 : k < 312
    · exact verifyBlock_sound _ _ _ _ _ block_8_288 k j (by omega) (by omega) hj
    by_cases below_336 : k < 336
    · exact verifyBlock_sound _ _ _ _ _ block_8_312 k j (by omega) (by omega) hj
    by_cases below_360 : k < 360
    · exact verifyBlock_sound _ _ _ _ _ block_8_336 k j (by omega) (by omega) hj
    by_cases below_384 : k < 384
    · exact verifyBlock_sound _ _ _ _ _ block_8_360 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_8_384 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_0 :
    verifyBlock 9 866 0 24
      [16738, 6, 6, 22, 86, 146, 7058, 14, 46, 422, 14, 931666, 94, 1346, 22, 58, 4894, 38, 18274, 14,
       218, 246406, 14, 22, 5, 382, 5, 302, 38, 146, 838, 14, 9986, 778, 14, 326, 134, 5, 58, 5, 766,
       58, 12962, 14, 9182, 334, 14, 466, 3862, 634, 158, 46, 46, 38, 22, 14, 1354, 478, 14, 5, 752938,
       86, 33058, 22, 38, 5374, 346, 14, 59638, 5, 14, 58, 118, 898, 22, 62, 362, 146, 206, 14, 134,
       106, 14, 22, 9574, 3106, 562, 348482, 86, 38, 12962, 14, 226, 298, 14, 46]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_24 :
    verifyBlock 9 866 24 24
      [46, 58, 5, 118, 38, 146, 5, 14, 94, 278, 14, 674, 5, 115834, 5, 5, 12962, 5, 22, 14, 50254,
       77354, 14, 206, 58, 1226, 586, 22, 134, 38, 16582, 14, 218, 1814, 14, 5, 278, 8146, 22, 62, 38,
       6718, 5722, 14, 46, 5, 14, 22, 1366, 86, 206, 998, 5, 146, 58, 14, 38882, 58, 14, 1574, 5, 5,
       6742, 378874, 214, 38, 5, 14, 502, 5, 14, 62182, 134, 46862, 554, 218, 38, 146, 22, 14, 58,
       9038, 14, 178, 1318, 5, 5, 22, 46, 106, 12962, 14, 118, 458, 14, 1894]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_48 :
    verifyBlock 9 866 48 24
      [9586, 5414, 22, 62, 94, 38, 5, 14, 24754, 5, 14, 22, 27182, 5, 58, 1202, 38, 58, 5, 14, 134, 5,
       14, 118, 13954, 5, 1138, 148286, 1706, 146, 925394, 14, 5, 2974, 14, 46, 46, 86, 5, 2902, 58,
       38, 22, 14, 218, 1934, 14, 58, 5, 5, 5, 22, 38, 146, 398, 14, 3046, 5, 14, 254, 6506, 237802,
       22, 62, 86, 5, 274, 14, 142, 958, 14, 22, 542026, 58, 454, 398858, 1366, 38, 5, 14, 46, 674, 14,
       94, 5, 466, 5, 158, 38, 5, 166, 14, 176938, 1142, 14, 562]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_72 :
    verifyBlock 9 866 72 24
      [58, 106, 1646, 5, 566, 146, 22, 14, 662, 5, 14, 1282, 134, 1234, 1262, 22, 118, 38, 202418, 14,
       2098, 698, 14, 5, 5, 86, 22, 46, 38, 146, 58, 14, 5, 58, 14, 22, 614, 166, 5, 302, 5, 746,
       12962, 14, 382, 346, 14, 802, 5, 694, 1478, 39154, 86, 38, 718, 14, 58, 1006, 14, 56458, 5,
       1346, 206, 58, 38, 271298, 22, 14, 186566, 15094, 14, 46, 46, 47246, 158, 22, 358, 146, 108818,
       14, 394, 39854, 14, 1382, 214, 5, 22, 62, 104474, 38, 12962, 14, 94, 278, 14, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_96 :
    verifyBlock 9 866 96 24
      [1126, 4754, 16934, 218, 38, 146, 334, 14, 274, 106, 14, 67126, 5, 86, 21374, 6242, 58, 6238,
       466, 14, 46, 382, 14, 58, 278, 10006, 346, 294194, 586, 38, 22, 14, 220678, 458, 14, 5, 118,
       70178, 409562, 22, 38, 5, 12962, 14, 5, 422, 14, 68534, 134, 58, 22, 62, 362, 146, 746, 14,
       3974, 178, 14, 22, 5, 4882, 166, 46, 46, 38, 5, 14, 218, 162314, 14, 926, 58, 23266, 5, 94, 38,
       146, 17246, 14, 429974, 1486, 14, 5, 5, 5, 326, 5, 94, 384766, 22, 14, 134, 39854, 14, 998]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_120 :
    verifyBlock 9 866 120 24
      [5, 86, 1682654, 22, 1931246, 38, 58, 14, 5, 58, 14, 46, 46, 97294, 22, 62, 38, 106, 5, 14, 5,
       2122, 14, 22, 1706, 3574, 1814, 346, 86, 146, 45566, 14, 58, 454, 14, 262, 1018, 662, 158, 58,
       134, 38, 12962, 14, 5, 5, 14, 206, 614, 1226, 274, 178, 38, 146, 22, 14, 46, 6598, 14, 298, 142,
       5, 58, 22, 12962, 58, 1658, 14, 5674, 19814, 14, 94, 5, 5, 22, 62, 1282, 38, 958, 14, 218, 2426,
       14, 22, 94, 86, 394, 5, 38, 5, 12962, 14, 1198, 5, 14, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_144 :
    verifyBlock 9 866 144 24
      [1234, 974, 131902, 46, 46, 146, 5, 14, 214, 7022, 14, 22262, 290974, 3566, 146738, 158, 86, 38,
       22, 14, 614, 5, 14, 5, 5, 58, 91514, 22, 38, 146, 665498, 14, 134, 674, 14, 5, 264734, 36626,
       22, 62, 362, 178, 3106, 14, 2798, 5422, 14, 22, 46, 5, 5, 214, 5, 38, 2206, 14, 466, 1114, 14,
       5, 634, 5, 5, 20486, 38, 7118, 398, 14, 5, 458, 14, 5, 5, 86, 5, 193286, 118, 146, 22, 14, 94,
       58, 14, 5, 1596526, 5, 2326, 22, 274, 38, 982, 14, 46, 5, 14, 8926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_168 :
    verifyBlock 9 866 168 24
      [5, 2182, 22, 62, 38, 146, 5, 14, 58, 634, 14, 22, 278, 298, 5, 58, 4262, 5, 206, 14, 758, 934,
       14, 5, 134, 5, 5, 9206, 622, 38, 5, 14, 1882, 106, 14, 178, 422, 334, 58, 46, 38, 58, 22, 14,
       1714, 5, 14, 5, 358, 5, 334, 22, 245942, 146, 891766, 14, 89618, 5, 14, 206, 614, 86, 22, 62,
       58, 38, 5, 14, 134, 466, 14, 22, 20266, 1198, 5, 158, 38, 146, 5, 14, 5, 358, 14, 46, 46, 2858,
       206, 106, 86, 205906, 2474, 14, 226, 87338, 14, 1740806]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_192 :
    verifyBlock 9 866 192 24
      [118, 58, 5, 112598, 5114, 38, 22, 14, 218, 5, 14, 674, 802, 5, 5, 22, 38, 382, 526, 14, 1706,
       7214, 14, 7078, 58, 178, 22, 62, 214, 146, 5, 14, 46, 39854, 14, 22, 766, 469142, 73126, 1202,
       5, 38, 746, 14, 5, 6542, 14, 5, 5414, 86, 143974, 218, 38, 146, 58, 14, 842, 58, 14, 94, 134, 5,
       158, 42766, 12962, 5, 22, 14, 5, 5, 14, 214, 94, 20494, 694, 22, 46, 38, 2518, 14, 58, 422, 14,
       346, 1587094, 55922, 22, 58, 38, 5, 12962, 14, 1822, 13562, 14, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_216 :
    verifyBlock 9 866 216 24
      [5, 5, 466, 206, 614, 146, 191942, 14, 134, 458, 14, 13526, 602026, 566, 58, 446, 12962, 38,
       9722, 14, 118, 4762, 14, 46, 46, 502, 5, 134614, 38, 146, 22, 14, 3118, 5, 14, 5, 801238, 86, 5,
       22, 58, 5582, 4474, 14, 38882, 39854, 14, 58, 697478, 106, 22, 62, 134, 38, 17462, 14, 1546,
       13586, 14, 22, 346, 4406, 4022, 218, 38, 7054, 605714, 14, 46, 278, 14, 206, 274, 58, 166, 526,
       5, 146, 5, 14, 17146, 674, 14, 14254, 5, 5, 10294, 1882, 5, 38, 22, 14, 662, 4574, 14, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_240 :
    verifyBlock 9 866 240 24
      [58, 1964114, 206, 22, 38, 146, 5, 14, 5, 178, 14, 5, 4262, 1714, 22, 46, 46, 3494, 998, 14,
       64598, 166, 14, 22, 5, 86, 158, 5, 226, 38, 58, 14, 218, 58, 14, 5, 586, 2218, 554, 634, 38, 5,
       12962, 14, 134, 698, 14, 254, 214, 478, 1472722, 94, 86, 146, 22, 14, 58, 106, 14, 46, 46, 346,
       3202, 22, 94, 38, 1018, 14, 5, 694, 14, 5, 207958, 41842, 22, 62, 38, 146, 398, 14, 5, 334, 14,
       22, 5, 2246, 58, 5, 134, 58, 12962, 14, 262, 5, 14, 172478]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_264 :
    verifyBlock 9 866 264 24
      [5, 5, 718, 158, 5, 38, 99046, 14, 46, 11138, 14, 167546, 5, 86, 926, 106, 38, 746, 22, 14, 358,
       7894, 14, 58, 5, 7694, 2138, 22, 1502, 146, 5, 14, 42638, 5, 14, 5, 134, 1138, 22, 62, 86, 38,
       206, 14, 142, 458, 14, 22, 2722, 58, 5242, 46, 38, 146, 3446, 14, 5, 5, 14, 674, 94, 1642, 326,
       3758, 1142, 106, 5, 14, 9182, 562, 14, 302, 58, 2174, 5, 298, 1438, 38, 22, 14, 134, 5, 14, 206,
       614, 1226, 158, 22, 38, 166, 12962, 14, 5942, 192922, 14, 46]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_288 :
    verifyBlock 9 866 288 24
      [46, 86, 22, 62, 362, 146, 58, 14, 3622, 58, 14, 22, 502, 382, 206, 5, 12962, 38, 454, 14,
       425582, 102878, 14, 106, 3022, 662, 5, 3254, 38, 146, 746, 14, 58, 5, 14, 5, 25274, 5, 5, 58,
       5638, 3314, 22, 14, 46, 5, 14, 778, 2558, 5, 254542, 22, 1736662, 38, 562, 14, 94, 278, 14, 5,
       226, 1126, 22, 62, 38, 58, 302378, 14, 214, 5, 14, 22, 134, 106, 5, 302, 112906, 146, 1594, 14,
       118, 12202, 14, 178, 278, 86, 5, 46, 46, 38, 12962, 14, 842, 5, 14, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_312 :
    verifyBlock 9 866 312 24
      [5, 317522, 5, 218, 38, 146, 22, 14, 4262, 5, 14, 118, 1366, 5, 151594, 22, 86, 38518, 166, 14,
       134, 422, 14, 23846, 151106, 58, 22, 62, 614, 38, 26294, 14, 5, 674, 14, 22, 46, 5, 3518, 94,
       38, 273118, 586, 14, 1894, 5, 14, 262, 58, 18926, 158, 5, 94, 146, 206, 14, 5, 1881826, 14, 5,
       1174, 166, 526, 5, 134, 38, 22, 14, 218, 5, 14, 17678, 622, 86, 3646, 22, 38, 146, 58, 14, 46,
       58, 14, 326, 487246, 5, 22, 62, 362, 5, 12962, 14, 38882, 39854, 14, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_336 :
    verifyBlock 9 866 336 24
      [614, 1226, 274, 758, 86, 38, 394, 14, 58, 698, 14, 264338, 134, 1346, 2098, 58, 38, 1632226,
       791746, 14, 1141054, 346, 14, 5, 13522, 5, 206, 46, 46, 146, 22, 14, 5, 88526, 14, 94, 142,
       13726, 58, 22, 1366, 38, 334, 14, 20338, 502, 14, 60274, 94, 7246, 22, 62, 38, 146, 5, 14, 134,
       5, 14, 22, 478, 86, 5, 562, 58, 5, 4358, 14, 614, 19846, 14, 46, 46, 454, 66602, 898, 566, 38,
       5, 14, 218, 1142, 14, 298, 5, 26354, 166, 223898, 38, 106, 22, 14, 226, 74318, 14, 466]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_360 :
    verifyBlock 9 866 360 24
      [5, 58, 326, 22, 134, 146, 1762, 14, 758, 39854, 14, 674, 5, 783466, 22, 62, 12962, 38, 823682,
       14, 46, 35702, 14, 22, 58, 358, 5, 218, 38, 146, 5, 14, 382, 166, 14, 214, 5, 1082, 5, 206, 274,
       5, 12962, 14, 94, 278, 14, 106, 134, 86, 5, 118, 5, 38, 22, 14, 1318, 58, 14, 136454, 5, 28298,
       11714, 22, 38, 5, 206, 14, 1126, 5218, 14, 254, 278, 8546, 22, 62, 86, 146, 1726, 14, 58, 4426,
       14, 22, 6082, 1934, 5, 58, 25778, 38, 3086, 14, 134, 802, 14, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_384 :
    verifyBlock 9 866 384 24
      [7166, 106, 5, 346, 38, 146, 5, 14, 394, 382, 14, 46, 46, 974, 58, 5, 2798, 58, 22, 14, 38882,
       458, 14, 1042, 466, 5, 1262, 22, 5, 38, 7606, 14, 766, 206158, 14, 24098, 262, 86, 22, 62, 38,
       108202, 3814, 14, 118, 5, 14, 22, 5, 778, 634, 178, 5, 146, 5, 14, 46, 109246, 14, 48758, 5, 5,
       13438, 177494, 86, 38, 5, 14, 5, 4534, 14, 118, 5, 58, 158, 28306, 38, 146, 22, 14, 614, 674,
       14, 138626, 134, 525614, 454, 22, 5, 934, 12962, 14, 5242, 5, 14, 634]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_408 :
    verifyBlock 9 866 408 24
      [58, 5, 22, 46, 46, 38, 109958, 14, 218, 106, 14, 22, 214, 7346, 982, 5, 38, 5, 5, 14, 5, 60862,
       14, 94, 5, 86, 2174, 5, 142, 146, 58, 14, 134, 58, 14, 5, 94, 466, 5, 1318, 10814, 38, 22, 14,
       5, 17378, 14, 46, 46, 16486, 6614, 22, 38, 146, 14998, 14, 58, 422, 14, 622, 5, 1346, 22, 58,
       118, 5158, 4274, 14, 8842, 698, 14, 22, 5794, 334, 592538, 1202, 134, 38, 206, 14, 5, 5, 14,
       113402, 10618, 93914, 58, 5, 38, 58, 12962, 14, 46, 5, 14, 302]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_432 :
    verifyBlock 9 866 432 24
      [94414, 5, 5878, 81218, 217598, 146, 22, 14, 5, 21278, 14, 5, 1789378, 86, 394, 22, 58, 38, 5,
       14, 218, 5, 14, 58, 134, 1226, 22, 62, 38, 146, 166, 14, 94, 278, 14, 22, 5, 249646, 158, 46,
       46, 72938, 1294, 14, 1006, 2426, 14, 5, 5, 58, 206, 5, 3022, 38, 43786, 14, 91282, 458, 14, 674,
       278, 5, 5, 218, 38, 1478, 22, 14, 134, 5, 14, 106, 58, 166, 4702, 22, 66098, 146, 2582, 14,
       1234, 244942, 14, 46, 46, 5, 22, 62, 525386, 38, 12962, 14, 614, 358, 14, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_456 :
    verifyBlock 9 866 456 24
      [4262, 86, 554, 302, 38, 146, 58, 14, 262, 58, 14, 5, 1282, 662, 5, 94, 134, 5, 982, 14, 7454, 5,
       14, 2854, 5, 106, 974, 57146, 86, 38, 22, 14, 46, 5, 14, 819194, 1093198, 1636226, 5, 22, 38,
       898, 1486, 14, 5, 298, 14, 5, 5, 201862, 22, 62, 362, 146, 22186, 14, 478, 16634, 14, 22, 134,
       5, 58, 206, 614, 38, 274, 14, 5, 5, 14, 5, 5, 5758, 5594, 46, 38, 146, 5, 14, 628718, 5, 14, 5,
       5, 86, 5, 4882, 58, 1214, 22, 14, 1942, 185366, 14, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_480 :
    verifyBlock 9 866 480 24
      [1138, 5, 158, 22, 1706, 38, 746, 14, 118, 5, 14, 94, 5, 428998, 22, 62, 38, 5, 3898, 14, 142,
       1198, 14, 22, 46, 58, 44102, 3118, 5, 146, 542254, 14, 28142, 106, 14, 118, 346, 1226, 5, 5,
       77954, 38, 7078, 14, 218, 166, 14, 562, 58, 5, 5, 7534, 38, 146, 22, 14, 5, 6518, 14, 326, 5,
       2182, 206, 22, 566, 1294, 252646, 14, 46, 10558, 14, 288062, 5, 86, 22, 62, 5, 38, 58, 14, 5,
       58, 14, 22, 1366, 566, 3338, 106, 38, 5, 12962, 14, 5, 458, 14, 254]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_504 :
    verifyBlock 9 866 504 24
      [134, 1082, 5, 298, 86, 146, 5, 14, 58, 178, 14, 302, 3418, 1346, 5, 46, 46, 38, 22, 14, 94, 278,
       14, 17882, 5, 21226, 1018, 22, 38, 146, 5, 14, 5, 698, 14, 5, 5, 346, 22, 62, 362, 58, 6074, 14,
       134, 5, 14, 22, 278, 5, 30574, 6326, 214, 38, 5, 14, 218, 5, 14, 46, 46, 86, 158, 14026, 38,
       45754, 21958, 14, 842, 5, 14, 58, 20186, 5, 326, 206, 262, 146, 22, 14, 38882, 4546, 14, 97078,
       3746, 5, 554, 22, 86, 38, 12962, 14, 226, 422, 14, 106]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_528 :
    verifyBlock 9 866 528 24
      [5, 58, 22, 62, 38, 146, 206, 14, 46, 10958, 14, 22, 4754, 5, 129358, 302, 94, 166, 346, 14,
       7858, 466, 14, 5, 58, 183154, 4166, 998, 5, 38, 978986, 14, 358, 5, 14, 5, 134, 5, 2138, 158,
       38, 42122, 22, 14, 5, 5, 14, 206, 118, 86, 274, 22, 46, 146, 58, 14, 3106, 58, 14, 3998, 754462,
       958, 22, 62, 12962, 38, 5, 14, 218, 5, 14, 22, 6638, 2858, 206, 118, 38, 146, 5, 14, 58, 5234,
       14, 5, 5, 5, 5, 58, 31166, 178, 1658, 14, 758, 7022, 14, 46]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_552 :
    verifyBlock 9 866 552 24
      [46, 4006, 12074, 446, 5, 38, 22, 14, 6778, 1282, 14, 5, 94, 949006, 58, 22, 38, 58, 398, 14,
       614, 1138, 14, 156518, 382, 23918, 22, 62, 134, 146, 5, 14, 1983482, 458, 14, 22, 5, 86, 5,
       188114, 58, 38, 166, 14, 46, 153694, 14, 58, 5, 5, 466, 456602, 38, 146, 1654, 14, 1107086, 106,
       14, 254, 5, 5, 6122, 5, 86, 5, 22, 14, 118, 19802, 14, 5, 134, 58, 5, 22, 1678, 38, 5, 14, 218,
       674, 14, 178, 251854, 166, 22, 46, 38, 5, 746, 14, 346, 2386, 14, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_576 :
    verifyBlock 9 866 576 24
      [58, 382, 998, 158, 5, 146, 7666, 14, 94, 278, 14, 298, 4178, 4222, 1814, 106, 12962, 38, 206,
       14, 134, 78818, 14, 302, 394, 86, 47654, 218, 38, 146, 22, 14, 5, 58, 14, 46, 46, 5, 5, 22, 5,
       5, 12962, 14, 5, 5, 14, 800642, 262, 1006, 22, 62, 86, 38, 526, 14, 58, 778, 14, 22, 614, 1226,
       5, 58, 38, 106, 18838, 14, 12434, 669022, 14, 5, 1366, 178, 554, 5, 802, 146, 334, 14, 46,
       57518, 14, 3946, 422, 502, 58, 94, 118, 38, 22, 14, 218, 346, 14, 75034]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_600 :
    verifyBlock 9 866 600 24
      [568258, 5, 5, 22, 38, 146, 5, 14, 16474, 5, 14, 5, 134, 86, 22, 62, 58, 2182, 111898, 14, 6506,
       2302, 14, 22, 5, 73798, 1234, 46, 46, 38, 982, 14, 614, 1310446, 14, 18254, 5, 478, 5, 218, 38,
       5, 12962, 14, 5, 5, 14, 5, 5, 58, 4406, 5, 1485998, 146, 22, 14, 134, 166, 14, 674, 217418, 298,
       5, 22, 1546, 38, 2722, 14, 5, 458, 14, 46, 46, 106, 22, 62, 38, 146, 1282, 14, 1174, 4574, 14,
       22, 2798, 58202, 5, 631118, 466, 29254, 718, 14, 214, 2846, 14, 71066]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_624 :
    verifyBlock 9 866 624 24
      [94, 86, 5, 206, 134, 38, 58, 14, 218, 58, 14, 820238, 118, 5, 5422, 526, 38, 1354, 22, 14, 46,
       19226, 14, 254, 5, 974, 18562, 22, 86, 146, 206, 14, 58, 422, 14, 5, 634, 358, 22, 58, 5, 38,
       838, 14, 5, 838, 14, 22, 134, 2062, 158, 218, 38, 146, 2654, 14, 5, 178, 14, 5, 226, 934, 58,
       46, 46, 58, 3338, 14, 5, 1142, 14, 206, 274, 566, 5386, 346, 4934, 38, 22, 14, 87442, 106, 14,
       472798, 5, 86, 43514, 22, 38, 5, 12962, 14, 94, 278, 14, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_648 :
    verifyBlock 9 866 648 24
      [5, 106462, 22, 62, 362, 146, 5, 14, 5, 5, 14, 22, 46, 5, 5, 1202, 86, 38, 4954, 14, 218, 3418,
       14, 69262, 278, 58, 5, 158, 38, 146, 398, 14, 118, 674, 14, 302, 112298, 5, 10202, 106, 134,
       766, 22, 14, 614, 39854, 14, 5, 58, 123014, 32534, 22, 346, 38, 1868158, 14, 46, 26066, 14, 118,
       5, 33766, 22, 62, 38, 6982, 5, 14, 5, 5, 14, 22, 502, 86, 44134, 94, 1673678, 146, 58, 14, 5,
       58, 14, 1678, 134, 1471114, 5, 7058, 94, 38, 12962, 14, 5, 382, 14, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_672 :
    verifyBlock 9 866 672 24
      [5, 377878, 15118, 46, 38, 146, 22, 14, 58, 458, 14, 5, 5, 334, 158, 22, 214, 5, 274, 14, 191638,
       704654, 14, 8458, 39874, 5, 22, 62, 2902, 38, 31358, 14, 134, 5, 14, 22, 5, 5, 58, 302, 38, 58,
       206, 14, 7094, 5, 14, 46, 46, 11366, 326, 8698, 118, 146, 166, 14, 9182, 698, 14, 214, 586, 86,
       5, 778, 58, 38, 22, 14, 5, 298, 14, 58, 1354, 898, 5, 22, 38, 146, 4274, 14, 11278, 5, 14, 206,
       94, 454, 22, 62, 86, 1287046, 12962, 14, 46, 5, 14, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_696 :
    verifyBlock 9 866 696 24
      [8782, 58, 236438, 5, 31166, 38, 37274, 14, 5, 19394, 14, 674, 24602, 5674, 206, 1138, 38, 13322,
       891014, 14, 48214, 562, 14, 341798, 58, 5, 5, 5, 1318, 146, 22, 14, 650602, 5, 14, 178, 786662,
       1012654, 974, 22, 46, 38, 12962, 14, 218, 178274, 14, 466, 478, 86, 22, 62, 38, 146, 58, 14,
       274, 58, 14, 22, 5, 109838, 5, 7114, 12962, 3314, 634, 14, 134, 2182, 14, 262, 118, 1114, 158,
       758, 86, 38, 4358, 14, 58, 278, 14, 46, 46, 45574, 5, 58, 38, 120182, 22, 14, 17698, 5, 14,
       10826]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_720 :
    verifyBlock 9 866 720 24
      [5, 34642, 526, 22, 5, 146, 562, 14, 11806, 106, 14, 5, 278, 5, 22, 62, 134, 38, 823682, 14,
       660206, 5, 14, 22, 3334, 178, 166, 206, 38, 146, 5, 14, 46, 478, 14, 346, 214, 86, 394, 5, 58,
       11138, 12962, 14, 842, 458, 14, 58, 7534, 602858, 554, 158, 2966, 38, 22, 14, 218, 54154, 14,
       43126, 134, 5, 99622, 22, 38, 204794, 7058, 14, 79766, 166, 14, 326, 466, 58, 22, 46, 46, 146,
       5, 14, 758, 674, 14, 22, 1198, 3566, 61078, 5, 5, 38, 998, 14, 118, 5, 14, 206]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_744 :
    verifyBlock 9 866 744 24
      [58, 1226, 274, 218, 38, 146, 127706, 14, 134, 2426, 14, 1318, 346, 4106, 1414642, 5, 382, 106,
       22, 14, 1366, 16774, 14, 46, 46, 86, 206, 22, 226, 38, 58, 14, 7382, 58, 14, 123958, 5, 5, 22,
       62, 38, 5, 398, 14, 282046, 5, 14, 22, 5, 819466, 1120894, 302, 86, 146, 1658, 14, 58, 334, 14,
       94, 6746, 1346, 3746, 58, 1234, 38, 586, 14, 46, 942178, 14, 106, 94, 5342, 5, 1352018, 38, 146,
       22, 14, 1138, 5, 14, 9046, 142, 466, 58, 22, 728578, 58, 12962, 14, 3566, 16634, 14, 496042]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_768 :
    verifyBlock 9 866 768 24
      [134, 5, 22, 62, 5, 38, 33038, 14, 24326, 178, 14, 22, 21278, 86, 666646, 46, 38, 5, 5, 14, 5,
       698, 14, 58, 766, 106, 223838, 446, 5, 146, 19774, 14, 5, 694, 14, 5, 80302, 5, 5, 206, 86, 38,
       22, 14, 134, 1042, 14, 5, 1366, 58, 5, 22, 38, 146, 8102, 14, 214, 958, 14, 46, 46, 566, 22, 62,
       362, 778, 206, 14, 94, 278, 14, 22, 58, 30542, 3274, 5, 5, 38, 13198, 14, 218, 458, 14, 5, 5,
       662, 5, 5, 38, 4222, 346, 14, 502, 5, 14, 3226]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_792 :
    verifyBlock 9 866 792 24
      [278, 86, 158, 178, 5, 146, 22, 14, 46, 58, 14, 206, 614, 1226, 11734, 22, 1894, 38, 466, 14, 5,
       3106, 14, 1354, 101186, 7214, 22, 62, 38, 146, 5, 14, 58, 106, 14, 22, 118, 5, 206, 58, 5, 634,
       12962, 14, 358, 2218, 14, 12158, 5, 5, 2138, 46, 46, 38, 5, 14, 4054, 454, 14, 302, 226, 9286,
       58, 118, 38, 58, 22, 14, 5, 5, 14, 59894, 83938, 34862, 1726, 22, 1366, 146, 5, 14, 134, 27418,
       14, 5, 185842, 86, 22, 62, 58, 38, 12962, 14, 218, 4442, 14, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_816 :
    verifyBlock 9 866 816 24
      [46, 5, 5, 4762, 38, 146, 30274, 14, 495758, 435146, 14, 254, 5, 166, 111806, 5, 86, 5, 37006,
       14, 9182, 7022, 14, 5, 5, 58, 1478, 5, 134, 38, 22, 14, 92894, 674, 14, 1574, 5, 2174, 998, 22,
       38, 106, 12962, 14, 46, 5, 14, 94, 58, 122338, 22, 62, 362, 146, 31982, 14, 118, 5, 14, 22, 94,
       1098626, 158, 302, 5114, 38, 5, 14, 346, 5, 14, 5, 134, 86, 93778, 107098, 38, 146, 58, 14, 842,
       58, 14, 118, 1466, 298, 1486, 46, 46, 12574, 22, 14, 5462, 1006, 14, 106]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_840 :
    verifyBlock 9 866 840 24
      [9986, 5, 2518, 22, 86, 38, 15146, 14, 58, 422, 14, 5, 382, 1346, 22, 58, 38, 838, 334, 14, 134,
       458, 14, 22, 274, 1226, 326, 2474, 5, 146, 5, 14, 262, 39854, 14, 46, 46, 766, 58, 158, 1142,
       38, 12962, 14, 39982, 569462, 14, 5, 1495658, 106, 206, 218, 38, 146, 22, 14, 94, 278, 14,
       38002, 8458, 86, 5, 22, 58, 5, 958, 14, 5, 346, 14, 58, 5, 178, 22, 62, 118, 38, 1354, 14, 46,
       166, 14, 22, 278, 382, 562, 5, 38, 1466, 12962, 14, 226, 5, 14, 71998]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_9_864 :
    verifyBlock 9 866 864 2
      [5, 58, 5, 614182, 5, 146, 5, 14]
        = true := by decide +kernel

private theorem good_9 : Good 9 866 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 9 866 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_9_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_9_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_9_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_9_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_9_96 k j (by omega) (by omega) hj
    by_cases below_144 : k < 144
    · exact verifyBlock_sound _ _ _ _ _ block_9_120 k j (by omega) (by omega) hj
    by_cases below_168 : k < 168
    · exact verifyBlock_sound _ _ _ _ _ block_9_144 k j (by omega) (by omega) hj
    by_cases below_192 : k < 192
    · exact verifyBlock_sound _ _ _ _ _ block_9_168 k j (by omega) (by omega) hj
    by_cases below_216 : k < 216
    · exact verifyBlock_sound _ _ _ _ _ block_9_192 k j (by omega) (by omega) hj
    by_cases below_240 : k < 240
    · exact verifyBlock_sound _ _ _ _ _ block_9_216 k j (by omega) (by omega) hj
    by_cases below_264 : k < 264
    · exact verifyBlock_sound _ _ _ _ _ block_9_240 k j (by omega) (by omega) hj
    by_cases below_288 : k < 288
    · exact verifyBlock_sound _ _ _ _ _ block_9_264 k j (by omega) (by omega) hj
    by_cases below_312 : k < 312
    · exact verifyBlock_sound _ _ _ _ _ block_9_288 k j (by omega) (by omega) hj
    by_cases below_336 : k < 336
    · exact verifyBlock_sound _ _ _ _ _ block_9_312 k j (by omega) (by omega) hj
    by_cases below_360 : k < 360
    · exact verifyBlock_sound _ _ _ _ _ block_9_336 k j (by omega) (by omega) hj
    by_cases below_384 : k < 384
    · exact verifyBlock_sound _ _ _ _ _ block_9_360 k j (by omega) (by omega) hj
    by_cases below_408 : k < 408
    · exact verifyBlock_sound _ _ _ _ _ block_9_384 k j (by omega) (by omega) hj
    by_cases below_432 : k < 432
    · exact verifyBlock_sound _ _ _ _ _ block_9_408 k j (by omega) (by omega) hj
    by_cases below_456 : k < 456
    · exact verifyBlock_sound _ _ _ _ _ block_9_432 k j (by omega) (by omega) hj
    by_cases below_480 : k < 480
    · exact verifyBlock_sound _ _ _ _ _ block_9_456 k j (by omega) (by omega) hj
    by_cases below_504 : k < 504
    · exact verifyBlock_sound _ _ _ _ _ block_9_480 k j (by omega) (by omega) hj
    by_cases below_528 : k < 528
    · exact verifyBlock_sound _ _ _ _ _ block_9_504 k j (by omega) (by omega) hj
    by_cases below_552 : k < 552
    · exact verifyBlock_sound _ _ _ _ _ block_9_528 k j (by omega) (by omega) hj
    by_cases below_576 : k < 576
    · exact verifyBlock_sound _ _ _ _ _ block_9_552 k j (by omega) (by omega) hj
    by_cases below_600 : k < 600
    · exact verifyBlock_sound _ _ _ _ _ block_9_576 k j (by omega) (by omega) hj
    by_cases below_624 : k < 624
    · exact verifyBlock_sound _ _ _ _ _ block_9_600 k j (by omega) (by omega) hj
    by_cases below_648 : k < 648
    · exact verifyBlock_sound _ _ _ _ _ block_9_624 k j (by omega) (by omega) hj
    by_cases below_672 : k < 672
    · exact verifyBlock_sound _ _ _ _ _ block_9_648 k j (by omega) (by omega) hj
    by_cases below_696 : k < 696
    · exact verifyBlock_sound _ _ _ _ _ block_9_672 k j (by omega) (by omega) hj
    by_cases below_720 : k < 720
    · exact verifyBlock_sound _ _ _ _ _ block_9_696 k j (by omega) (by omega) hj
    by_cases below_744 : k < 744
    · exact verifyBlock_sound _ _ _ _ _ block_9_720 k j (by omega) (by omega) hj
    by_cases below_768 : k < 768
    · exact verifyBlock_sound _ _ _ _ _ block_9_744 k j (by omega) (by omega) hj
    by_cases below_792 : k < 792
    · exact verifyBlock_sound _ _ _ _ _ block_9_768 k j (by omega) (by omega) hj
    by_cases below_816 : k < 816
    · exact verifyBlock_sound _ _ _ _ _ block_9_792 k j (by omega) (by omega) hj
    by_cases below_840 : k < 840
    · exact verifyBlock_sound _ _ _ _ _ block_9_816 k j (by omega) (by omega) hj
    by_cases below_864 : k < 864
    · exact verifyBlock_sound _ _ _ _ _ block_9_840 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_9_864 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_10_0 :
    verifyBlock 10 131 0 24
      [4, 4, 4, 4, 5, 178, 14, 6, 3086, 34, 61514, 6, 50378, 14, 57158, 6, 14, 398, 34, 6, 514, 5, 226,
       6, 46, 58, 5, 6, 566, 62, 14, 6, 5, 1989734, 38, 6, 694, 14, 5, 6, 14, 5, 214, 6, 94, 2234, 106,
       6, 34, 218, 5722, 6, 1858, 6506, 14, 6, 1180726, 142, 706, 6, 44494, 14, 573394, 6, 14, 38,
       1198, 6, 38, 6998, 46, 6, 218, 34, 4882, 6, 62, 118438, 14, 6, 178, 5, 34, 6, 206, 14, 1354, 6,
       14, 62, 5, 6, 802, 1084502, 1882, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_10_24 :
    verifyBlock 10 131 24 24
      [5, 46, 106, 6, 86, 1142, 14, 6, 95246, 14662, 38, 6, 5, 14, 5, 6, 14, 118, 1006, 6, 12622,
       148102, 982, 6, 706, 194, 302, 6, 5, 278, 14, 6, 2362, 5, 5, 6, 118774, 14, 5, 6, 14, 34, 94, 6,
       38, 5, 5, 6, 554, 1774, 34, 6, 5, 62, 14, 6, 254, 5, 206, 6, 5, 14, 46, 6, 14, 5, 170042, 6,
       14458, 551534, 134, 6, 1766, 5, 178, 6, 5, 76078, 14, 6, 34, 386, 38, 6, 9446, 14, 1214, 6, 14,
       46, 706, 6, 5, 382, 1138, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_10_48 :
    verifyBlock 10 131 48 24
      [2434, 4306, 58502, 6, 62, 142, 14, 6, 46, 34, 106, 6, 1994, 14, 5, 6, 14, 38, 34, 6, 38, 5, 5,
       6, 7558, 214, 58, 6, 206, 794, 14, 6, 5, 5, 5, 6, 94, 14, 262, 6, 14, 1262, 166, 6, 5, 5, 254,
       6, 34, 5, 5, 6, 226, 1126, 14, 6, 706, 58, 38, 6, 1726, 14, 106, 6, 14, 7418, 5, 6, 5, 3142, 5,
       6, 1198642, 34, 5, 6, 86, 62, 14, 6, 58, 46, 34, 6, 2138, 14, 382, 6, 14, 38, 5, 6, 38, 5, 334,
       6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_10_72 :
    verifyBlock 10 131 72 24
      [46, 226, 206, 6, 386, 13138, 14, 6, 772262, 314, 134, 6, 6718, 14, 118, 6, 14, 334, 106, 6, 5,
       278, 58654, 6, 5, 5, 706, 6, 62, 5, 14, 6, 254, 4934, 38, 6, 5482, 14, 5942, 6, 14, 34, 58, 6,
       5, 31286, 46, 6, 5, 142, 34, 6, 878, 2878, 14, 6, 5, 118, 178, 6, 2062, 14, 1377086, 6, 14, 38,
       6602, 6, 38, 178, 106, 6, 9818, 46, 142, 6, 194, 842, 14, 6, 34, 298, 34886, 6, 7694, 14, 298,
       6, 14, 5, 5, 6, 5, 5, 5, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_10_96 :
    verifyBlock 10 131 96 24
      [58, 303766, 5, 6, 3974, 62, 14, 6, 5, 34, 38, 6, 326, 14, 166, 6, 14, 5, 34, 6, 5, 5, 254, 6,
       6914, 2978, 106, 6, 94, 398, 14, 6, 118, 10786, 178546, 6, 554, 14, 46, 6, 14, 38, 206, 6, 38,
       214, 134, 6, 34, 94, 1216246, 6, 62, 1238, 14, 6, 35158, 1502, 58, 6, 5, 14, 5, 6, 14, 46, 5, 6,
       5, 5, 55654, 6, 3898, 34, 5, 6, 3158, 1018, 14, 6, 46, 5, 34, 6, 5, 14, 226, 6, 14, 58, 31466,
       6, 358, 142, 398, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_10_120 :
    verifyBlock 10 131 120 11
      [5, 218, 2174, 6, 5, 5, 14, 6, 254, 5, 27826, 6, 206, 14, 802, 6, 14, 38, 262714, 6, 38, 5, 142,
       6, 218, 194, 94, 6, 5, 62, 14, 6, 2102, 5, 106, 6, 5, 14, 874642, 6, 14, 34, 178, 6]
        = true := by decide +kernel

private theorem good_10 : Good 10 131 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 10 131 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_10_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_10_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_10_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_10_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_10_96 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_10_120 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_0 :
    verifyBlock 11 399 0 24
      [6, 22, 22, 446, 58, 158, 6, 94, 6, 14, 5, 34, 4226, 662846, 6, 86, 6, 5, 34, 5, 6022, 14, 6, 26,
       6, 5, 398, 5, 5, 314, 6, 1234, 6, 14, 26, 58, 46, 5, 6, 134, 6, 34, 166, 46, 958, 14, 6, 7034,
       6, 5, 1714, 29534, 214, 4946, 6, 1226, 6, 14, 5, 5, 5, 5, 6, 5, 6, 5, 5, 202, 398, 14, 6, 26, 6,
       542, 5, 34, 62, 398, 6, 86998, 6, 14, 26, 202442, 298, 46, 6, 5, 6, 58, 5, 1858, 5, 14, 6, 1238]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_24 :
    verifyBlock 11 399 24 24
      [6, 94, 202, 86, 274, 346, 6, 41962, 6, 14, 134, 62, 5, 47942, 6, 218, 6, 12022, 398, 82, 58, 14,
       6, 26, 6, 5, 898, 398, 46, 1018, 6, 86, 6, 14, 26, 46, 5, 2138, 6, 5, 6, 1774, 62, 34, 82, 14,
       6, 2906, 6, 5, 34, 58, 5, 5, 6, 5942, 6, 14, 5, 86, 398, 32458, 6, 5, 6, 158, 1294, 498682, 5,
       14, 6, 26, 6, 34, 46, 254, 1522, 46, 6, 12146, 6, 14, 26, 5, 5, 13898, 6, 86, 6, 314, 5, 5, 5,
       14, 6, 94]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_48 :
    verifyBlock 11 399 48 24
      [6, 82, 5, 2326, 62, 5, 6, 5, 6, 14, 398, 34, 5, 614, 6, 5, 6, 14422, 34, 86, 46, 14, 6, 26, 6,
       358, 5, 46, 5, 5, 6, 262, 6, 14, 26, 62, 58, 5, 6, 5, 6, 34, 5218, 104018, 134, 14, 6, 86, 6,
       44134, 150554, 5, 398, 206, 6, 459434, 6, 14, 5, 50194, 5, 394, 6, 466, 6, 5, 46, 58, 5, 14, 6,
       26, 6, 202, 4282, 34, 172922, 174814, 6, 634, 6, 14, 26, 82, 866, 193906, 6, 1438, 6, 94, 5,
       14318, 45538, 14, 6, 3202]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_72 :
    verifyBlock 11 399 72 24
      [6, 5, 398, 3898, 5, 322402, 6, 86, 6, 14, 694, 398, 46, 5, 6, 134, 6, 166, 15706, 46, 566, 14,
       6, 26, 6, 58, 1438, 5, 62, 158, 6, 214, 6, 14, 26, 86, 334, 218, 6, 5, 6, 5, 5, 34, 398, 14, 6,
       454, 6, 6274, 34, 778, 58, 314, 6, 298, 6, 14, 46, 62, 662, 46, 6, 86, 6, 82, 218, 2458, 804446,
       14, 6, 26, 6, 34, 1718, 5, 5, 6166, 6, 1602938, 6, 14, 26, 58, 274, 5534, 6, 94, 6, 5, 62, 86,
       3118, 14, 6, 3662]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_96 :
    verifyBlock 11 399 96 24
      [6, 2374, 394, 398, 46, 554, 6, 5, 6, 14, 358, 34, 5, 1833674, 6, 4258, 6, 65882, 34, 5, 5, 14,
       6, 26, 6, 5, 1486, 126946, 56422, 5, 6, 2558, 6, 14, 26, 146, 398, 1882, 6, 254, 6, 34, 394126,
       5, 24502, 14, 6, 934, 6, 134, 46, 82, 62, 46, 6, 5, 6, 14, 302, 5, 84902, 118, 6, 346, 6, 5,
       409022, 206, 58, 14, 6, 26, 6, 5, 5, 34, 82, 71606, 6, 86, 6, 14, 26, 62, 126946, 166, 6, 5, 6,
       158, 1994, 398, 46, 14, 6, 27458]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_120 :
    verifyBlock 11 399 120 24
      [6, 5, 9034, 46, 1354, 1211414, 6, 5, 6, 14, 33758, 86, 5, 5, 6, 5, 6, 314, 62, 107194, 134, 14,
       6, 26, 6, 5, 1951342, 5, 398, 13106, 6, 5, 6, 14, 26, 265058, 1006634, 398, 6, 86, 6, 1191902,
       46, 34, 6242, 14, 6, 5, 6, 5, 34, 214, 5, 8926, 6, 5, 6, 14, 92306, 1618, 4934, 2102, 6, 218, 6,
       5, 5, 86, 5, 14, 6, 26, 6, 34, 398, 5, 62, 5, 6, 94, 6, 14, 26, 118, 46, 5578, 6, 134, 6, 5,
       898, 46, 37822, 14, 6, 86]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_144 :
    verifyBlock 11 399 144 24
      [6, 746, 13402, 794, 194, 31534, 6, 13654, 6, 14, 5, 34, 5, 5, 6, 478, 6, 5, 34, 58, 398, 14, 6,
       26, 6, 1546, 1858, 86, 184066, 398, 6, 5, 6, 14, 26, 5, 5, 46, 6, 11698, 6, 34, 62, 5, 82, 14,
       6, 1379734, 6, 2018, 5, 178142, 5, 158, 6, 86, 6, 14, 134, 1018, 1198, 298, 6, 587198, 6, 5,
       346, 5, 274, 14, 6, 26, 6, 58, 5, 34, 46, 206, 6, 5, 6, 14, 26, 46, 718, 5, 6, 5, 6, 202, 526,
       5, 68938, 14, 6, 2906]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_168 :
    verifyBlock 11 399 168 24
      [6, 82, 5, 254, 58, 118, 6, 78362, 6, 14, 5, 6082, 398, 233374, 6, 86, 6, 40682, 11282, 1706,
       2594, 14, 6, 26, 6, 134, 46, 2798, 562, 46, 6, 5, 6, 14, 26, 58, 746, 20534, 6, 982, 6, 142, 5,
       34, 5, 14, 6, 3442, 6, 302378, 34, 73798, 3746, 5, 6, 778, 6, 14, 398, 562, 1157942, 5, 6,
       902618, 6, 54862, 62, 398, 46, 14, 6, 26, 6, 34, 62138, 46, 158, 1514, 6, 1726, 6, 14, 26, 82,
       5, 218, 6, 5, 6, 58, 833894, 5, 134, 14, 6, 278]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_192 :
    verifyBlock 11 399 192 24
      [6, 5, 5, 86, 194, 20134, 6, 5, 6, 14, 17774, 34, 82, 398, 6, 4954, 6, 158, 34, 454, 58, 14, 6,
       26, 6, 3398, 898, 118, 62, 166, 6, 86, 6, 14, 26, 2906, 5, 1043846, 6, 5, 6, 34, 2458, 5, 3778,
       14, 6, 12226, 6, 614, 398, 58, 5, 5, 6, 302, 6, 14, 73258, 62, 46, 5, 6, 134, 6, 82, 5, 46, 5,
       14, 6, 26, 6, 1994, 1678, 34, 5, 4478, 6, 5, 6, 14, 26, 1006, 55546, 5, 6, 86, 6, 5, 62, 206,
       398, 14, 6, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_216 :
    verifyBlock 11 399 216 24
      [6, 5, 5, 202, 54394, 398, 6, 61298, 6, 14, 46, 13306, 5, 46, 6, 1138, 6, 5, 802, 86, 5, 14, 6,
       26, 6, 6406, 122938, 446, 6778, 4006, 6, 5578, 6, 14, 26, 30106, 58, 93286, 6, 634, 6, 5, 398,
       34, 2942, 14, 6, 86, 6, 13058, 34, 82, 46, 5462, 6, 2126, 6, 14, 24286, 46, 2326, 662, 6, 94, 6,
       358, 5, 58, 1718, 14, 6, 26, 6, 34, 5, 86, 82, 158, 6, 554, 6, 14, 26, 62, 398, 293438, 6,
       44134, 6, 226054, 134978, 214, 232682, 14, 6, 1552942]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_240 :
    verifyBlock 11 399 240 24
      [6, 134, 46, 5, 194, 46, 6, 86, 6, 14, 1954, 34, 214142, 1814, 6, 218, 6, 3142, 34, 5, 5, 14, 6,
       26, 6, 58, 262, 5, 334, 37174, 6, 5, 6, 14, 26, 86, 277478, 5, 6, 5, 6, 34, 254, 262, 46, 14, 6,
       5, 6, 1354, 662, 46, 58, 875438, 6, 2578, 6, 14, 278, 1282, 10118, 5, 6, 86, 6, 1331578, 166,
       118, 134, 14, 6, 26, 6, 5, 1724942, 34, 62, 394, 6, 1142, 6, 14, 26, 58, 1466, 398, 6, 5, 6, 5,
       46, 86, 381086, 14, 6, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_264 :
    verifyBlock 11 399 264 24
      [6, 5, 318674, 5, 158, 206, 6, 8318, 6, 14, 1042, 62, 862, 54206, 6, 5, 6, 5, 5, 82, 478, 14, 6,
       26, 6, 5, 398, 5, 5, 276394, 6, 13894, 6, 14, 26, 398, 46, 4534, 6, 134, 6, 58, 62, 34, 82, 14,
       6, 5, 6, 5, 34, 86, 1618, 5, 6, 94, 6, 14, 5, 778, 5, 5, 6, 5, 6, 314, 550262, 302, 58, 14, 6,
       26, 6, 34, 5, 566, 5, 398, 6, 86, 6, 14, 26, 5, 866, 46, 6, 64982, 6, 10702, 4574, 9278, 2962,
       14, 6, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_288 :
    verifyBlock 11 399 288 24
      [6, 82, 1142818, 58, 62, 17414, 6, 16658, 6, 14, 134, 34, 5, 5, 6, 214, 6, 141334, 34, 5, 998,
       14, 6, 26, 6, 586, 1226, 254, 46, 5, 6, 466, 6, 14, 26, 46, 274, 218, 6, 86, 6, 34, 634, 5318,
       1726, 14, 6, 2906, 6, 94, 31298, 886, 3646, 315478, 6, 5, 6, 14, 8914, 117814, 398, 20386, 6, 5,
       6, 5, 62, 86, 5, 14, 6, 26, 6, 134, 46, 34, 5, 46, 6, 7846, 6, 14, 26, 82, 58, 128762, 6, 454,
       6, 406466, 898, 5, 586, 14, 6, 86]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_312 :
    verifyBlock 11 399 312 24
      [6, 5, 5, 283522, 5, 158, 6, 19486, 6, 14, 398, 118, 82, 33622, 6, 262, 6, 2558, 35318, 58, 46,
       14, 6, 26, 6, 142, 5, 46, 62, 314, 6, 41462, 6, 14, 26, 146, 5, 5, 6, 358, 6, 166, 5, 34, 134,
       14, 6, 94, 6, 5, 34, 4678, 398, 4742, 6, 86, 6, 14, 143266, 62, 14698, 398, 6, 5674, 6, 82, 46,
       5, 5854, 14, 6, 26, 6, 34, 11566, 746, 214, 1388626, 6, 54566, 6, 14, 26, 86, 5, 446, 6, 5, 6,
       1282, 62, 36802, 2374, 14, 6, 2182]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_336 :
    verifyBlock 11 399 336 24
      [6, 5, 398, 8518, 58, 5, 6, 12178, 6, 14, 166, 34, 46, 5, 6, 86, 6, 934, 34, 46, 454, 14, 6, 26,
       6, 5, 2518, 794, 158, 118, 6, 1546, 6, 14, 26, 58, 3194, 2638, 6, 4358, 6, 34, 20542, 86, 398,
       14, 6, 5, 6, 1418, 156554, 82, 62, 398, 6, 9314, 6, 14, 46, 326, 13682, 46, 6, 218, 6, 158, 734,
       5, 159098, 14, 6, 26, 6, 5, 5, 34, 82, 470966, 6, 302, 6, 14, 26, 62, 934, 614, 6, 254, 6, 58,
       398, 1268354, 566, 14, 6, 878]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_360 :
    verifyBlock 11 399 360 24
      [6, 22978, 5, 86, 46, 5, 6, 2194, 6, 14, 106534, 46, 1294, 166, 6, 5, 6, 8962, 62, 5, 58, 14, 6,
       26, 6, 202, 898, 4006, 5, 206, 6, 86, 6, 14, 26, 119962, 398, 346, 6, 94, 6, 922, 5, 34, 6242,
       14, 6, 5, 6, 134, 34, 58, 372238, 46, 6, 2342, 6, 14, 5, 86, 630386, 5, 6, 778, 6, 718, 254,
       50458, 5, 14, 6, 26, 6, 34, 1538, 5, 62, 5, 6, 10618, 6, 14, 26, 262, 5, 3758, 6, 86, 6, 36434,
       7166, 398, 46, 14, 6, 634]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_11_384 :
    verifyBlock 11 399 384 15
      [6, 5, 2098, 46, 194, 8222, 6, 478, 6, 14, 34082, 34, 2566, 11486, 6, 5578, 6, 142, 34, 82, 134,
       14, 6, 26, 6, 5, 1402, 5, 398, 158, 6, 5, 6, 14, 26, 146, 58, 398, 6, 1186, 6, 34, 46, 1814, 82,
       14, 6, 86, 6, 17218, 5, 662, 4258, 314, 6, 214, 6, 14, 4946, 278]
        = true := by decide +kernel

private theorem good_11 : Good 11 399 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 11 399 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_11_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_11_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_11_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_11_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_11_96 k j (by omega) (by omega) hj
    by_cases below_144 : k < 144
    · exact verifyBlock_sound _ _ _ _ _ block_11_120 k j (by omega) (by omega) hj
    by_cases below_168 : k < 168
    · exact verifyBlock_sound _ _ _ _ _ block_11_144 k j (by omega) (by omega) hj
    by_cases below_192 : k < 192
    · exact verifyBlock_sound _ _ _ _ _ block_11_168 k j (by omega) (by omega) hj
    by_cases below_216 : k < 216
    · exact verifyBlock_sound _ _ _ _ _ block_11_192 k j (by omega) (by omega) hj
    by_cases below_240 : k < 240
    · exact verifyBlock_sound _ _ _ _ _ block_11_216 k j (by omega) (by omega) hj
    by_cases below_264 : k < 264
    · exact verifyBlock_sound _ _ _ _ _ block_11_240 k j (by omega) (by omega) hj
    by_cases below_288 : k < 288
    · exact verifyBlock_sound _ _ _ _ _ block_11_264 k j (by omega) (by omega) hj
    by_cases below_312 : k < 312
    · exact verifyBlock_sound _ _ _ _ _ block_11_288 k j (by omega) (by omega) hj
    by_cases below_336 : k < 336
    · exact verifyBlock_sound _ _ _ _ _ block_11_312 k j (by omega) (by omega) hj
    by_cases below_360 : k < 360
    · exact verifyBlock_sound _ _ _ _ _ block_11_336 k j (by omega) (by omega) hj
    by_cases below_384 : k < 384
    · exact verifyBlock_sound _ _ _ _ _ block_11_360 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_11_384 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_12_0 :
    verifyBlock 12 32 0 24
      [4, 4, 4, 4, 5, 10, 62, 314, 142, 3826, 14, 5, 5, 46, 5, 10, 5, 142, 4262, 14, 14, 10, 166, 94,
       5, 34, 46582, 302, 3274, 14, 302, 10, 274, 158, 14, 458, 118, 10, 82298, 5, 1126, 166, 295294,
       14, 14, 62, 82, 10, 71054, 5, 5, 746, 31618, 10, 214, 314, 4138, 46, 14, 34, 898, 2906, 5, 10,
       62, 14978, 202, 14, 14, 10, 538, 118, 86, 106, 1484138, 5, 2642, 14, 482, 10, 206, 764534, 14,
       86, 1502, 10, 94, 158, 46, 34, 134, 14, 14, 5, 13558, 10]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_12_24 :
    verifyBlock 12 32 24 8
      [9602, 23662, 5042, 65126, 5, 10, 18686, 314, 5, 1438, 14, 62, 14618, 5, 2038, 10, 554, 386, 5,
       14, 14, 10, 146, 5, 5, 218, 5, 34, 82, 14, 62, 10]
        = true := by decide +kernel

private theorem good_12 : Good 12 32 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 12 32 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_12_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_12_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_13_0 :
    verifyBlock 13 26 0 24
      [226, 26, 26, 6, 10, 94, 86, 6, 5, 38, 134, 6, 22, 214, 10, 6, 7246, 570238, 38, 6, 10, 22, 5266,
       6, 334, 926, 46, 6, 7454, 314, 10, 6, 5, 5, 22, 6, 10, 62, 862, 6, 202, 13154, 58, 6, 1678, 5,
       10, 6, 1466, 24314, 74, 6, 10, 314, 142, 6, 143834, 5854, 5, 6, 4286, 22, 10, 6, 382, 58, 5, 6,
       10, 2858, 46, 6, 5, 23558, 22, 6, 4262, 314, 10, 6, 122926, 38, 5, 6, 10, 89834, 5, 6, 302, 5,
       38, 6, 22, 2602, 10, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_13_24 :
    verifyBlock 13 26 24 2
      [133442, 1714, 58, 6, 10, 22, 82, 6]
        = true := by decide +kernel

private theorem good_13 : Good 13 26 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 13 26 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_13_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_13_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_14_0 :
    verifyBlock 14 29 0 24
      [4, 4, 4, 4, 22, 38, 6, 58, 6, 358, 45442, 62, 5, 22, 6, 194, 6, 478, 34, 422, 1234382, 166, 6,
       5, 6, 5, 38, 46, 62, 34, 6, 226, 6, 22, 5, 690826, 3338, 5, 6, 94, 6, 1619498, 86, 38, 22, 278,
       6, 333202, 6, 106, 2186, 86, 809054, 22, 6, 422, 6, 194762, 15902, 5, 38, 58, 6, 34, 6, 5, 106,
       422, 158, 46, 6, 62, 6, 22, 5, 5, 5, 38, 6, 422, 6, 1238, 34, 108806, 22, 226, 6, 86126, 6, 178,
       302, 422, 5, 22, 6, 204734]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_14_24 :
    verifyBlock 14 29 24 5
      [6, 329026, 38, 5, 4306, 386, 6, 422, 6, 2858, 922, 5, 5, 446, 6, 5, 6, 22, 134, 38]
        = true := by decide +kernel

private theorem good_14 : Good 14 29 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 14 29 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_14_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_14_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_15_0 :
    verifyBlock 15 23 0 23
      [38, 6, 6, 22, 562678, 362, 422, 458, 466, 2302, 5, 38, 5086, 26, 206, 2306, 422, 562, 22, 482,
       26, 802, 82, 22, 1954, 86, 1453682, 106, 178, 1346, 422, 34, 24014, 206, 76226, 5834, 46, 1094,
       22, 26, 202, 5, 218, 22, 458, 34, 26, 5, 142, 42986, 3574, 58, 86, 914, 58, 482, 298, 5, 22,
       188198, 19658, 26, 3242, 22, 74, 46, 766, 314, 26, 5, 118, 398, 38, 897994, 334, 5, 24298, 34,
       22, 106, 134, 458, 46, 22, 454, 206782, 24782, 26, 346, 158, 262, 202]
        = true := by decide +kernel

private theorem good_15 : Good 15 23 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 15 23 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_15_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_16_0 :
    verifyBlock 16 58 0 24
      [4, 4, 4, 4, 3758, 22, 274, 6, 22, 46, 194, 6, 14, 274, 346, 6, 5506, 58, 5, 6, 38, 482, 458, 6,
       14, 22, 5, 6, 22, 1940126, 2654, 6, 166, 38, 5, 6, 14, 201098, 1402, 6, 5, 5578, 5, 6, 46, 22,
       5, 6, 14, 5, 922, 6, 278, 46, 5, 6, 38, 5, 194, 6, 14, 74, 5, 6, 2458, 22, 206, 6, 22, 38,
       132218, 6, 14, 58, 274, 6, 58, 5, 5, 6, 194, 274, 33986, 6, 14, 22, 5, 6, 22, 466, 5, 6, 38,
       122, 6242, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_16_24 :
    verifyBlock 16 58 24 24
      [14, 46, 458, 6, 5, 58, 67502, 6, 58, 22, 194, 6, 14, 5, 8042, 6, 254, 2186, 13714, 6, 3338, 482,
       21002, 6, 14, 5, 538, 6, 1418, 22, 73394, 6, 22, 58, 358, 6, 14, 74, 47098, 6, 5, 5, 2186, 6,
       254, 38, 274, 6, 14, 22, 5, 6, 22, 274, 4786, 6, 142, 122, 194, 6, 14, 58, 5, 6, 58, 5, 362, 6,
       38, 22, 5, 6, 14, 74, 6934, 6, 1018, 1114, 458, 6, 46, 38, 5, 6, 14, 25934, 5, 6, 23558, 22,
       346, 6, 22, 482, 5, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_16_48 :
    verifyBlock 16 58 48 10
      [14, 5, 862, 6, 166, 200258, 5398, 6, 38, 5, 194, 6, 14, 22, 3778, 6, 22, 802, 274, 6, 11566, 38,
       40718, 6, 14, 274, 698, 6, 46, 458, 5, 6, 194, 22, 5, 6, 14, 46, 5, 6]
        = true := by decide +kernel

private theorem good_16 : Good 16 58 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 16 58 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_16_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_16_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_16_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_17_0 :
    verifyBlock 17 77 0 24
      [6, 34, 34, 14, 5, 586, 6, 10, 6, 562, 10, 118, 22, 10, 6, 12982, 6, 22, 134, 614, 46, 2042, 6,
       10, 6, 38, 10, 14, 38, 10, 6, 86, 6, 146, 22, 5, 214, 14, 6, 10, 6, 3574, 10, 614, 5, 10, 6, 5,
       6, 14426, 20222, 14, 22, 446, 6, 10, 6, 22, 10, 82, 166, 10, 6, 394, 6, 326, 46, 158, 2894,
       3778, 6, 10, 6, 42538, 10, 14, 1762, 10, 6, 22, 6, 608134, 86, 146, 12982, 14, 6, 10, 6, 5, 10,
       134, 22, 10, 6, 8486]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_17_24 :
    verifyBlock 17 77 24 24
      [6, 22, 1418, 14, 38, 4534, 6, 10, 6, 42002, 10, 62, 46, 10, 6, 82514, 6, 24322, 22, 86, 206,
       158, 6, 10, 6, 5, 10, 14, 5, 10, 6, 118, 6, 146, 708614, 5, 22, 14, 6, 10, 6, 22, 10, 614, 3194,
       10, 6, 5, 6, 5, 3142, 14, 2078, 766, 6, 10, 6, 254, 10, 5, 122, 10, 6, 22, 6, 2854, 778, 166,
       1174, 62, 6, 10, 6, 38, 10, 14, 22, 10, 6, 326, 6, 22, 5, 146, 118, 14, 6, 10, 6, 5, 10, 614,
       458, 10, 6, 3022]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_17_48 :
    verifyBlock 17 77 48 24
      [6, 226, 22, 14, 46, 5, 6, 10, 6, 446, 10, 5, 226, 10, 6, 1262, 6, 19562, 5, 614, 22, 11054, 6,
       10, 6, 22, 10, 14, 45622, 10, 6, 134, 6, 146, 314, 62, 3214, 14, 6, 10, 6, 334, 10, 614, 74, 10,
       6, 22, 6, 38, 46, 14, 38, 5, 6, 10, 6, 302, 10, 554, 22, 10, 6, 1645646, 6, 22, 9818, 614,
       844618, 1142, 6, 10, 6, 33758, 10, 14, 5, 10, 6, 614, 6, 5, 22, 146, 862, 14, 6, 10, 6, 326, 10,
       86, 46, 10, 6, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_17_72 :
    verifyBlock 17 77 72 5
      [6, 11566, 97814, 14, 22, 1149454, 6, 10, 6, 22, 10, 8842, 1454, 10, 6, 63502, 6, 3778, 5, 614]
        = true := by decide +kernel

private theorem good_17 : Good 17 77 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 17 77 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_17_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_17_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_17_48 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_17_72 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_18_0 :
    verifyBlock 18 21 0 21
      [4, 4, 4, 4, 42454, 1538, 10, 94, 526, 10, 22, 62, 10, 482, 1042, 46, 5, 54722, 24866, 10, 94,
       14, 10, 214, 46, 10, 62, 302, 10, 24562, 15658, 5, 690946, 14, 5, 10, 1239998, 22, 10, 1186,
       718, 10, 35962, 1145806, 10, 14, 5, 5, 30034, 746, 22, 10, 1294, 106, 10, 122, 758, 10, 1198,
       22, 10, 514, 106, 1982, 1814, 7382, 1042, 10, 22, 14, 10, 62, 298, 10, 202, 5, 10, 22, 5,
       1261682, 186166, 14, 11042, 10]
        = true := by decide +kernel

private theorem good_18 : Good 18 21 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 18 21 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_18_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_19_0 :
    verifyBlock 19 42 0 24
      [57406, 38, 38, 6, 22, 226, 178, 6, 974, 5, 346, 6, 1418, 398, 5, 6, 183878, 14, 62, 6, 5, 22,
       26, 6, 1214, 46642, 22, 6, 5, 5, 71798, 6, 18638, 74, 5606, 6, 5, 142, 341498, 6, 82, 14, 5, 6,
       22, 82, 5, 6, 74, 134, 94, 6, 694, 106, 1546, 6, 29494, 178, 5, 6, 538, 22, 5, 6, 46, 14, 22, 6,
       454, 586, 26, 6, 51154, 3334, 106, 6, 84026, 46, 62, 6, 5, 62, 502, 6, 22, 398, 5, 6, 5, 14,
       674, 6, 26, 5, 922, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_19_24 :
    verifyBlock 19 42 24 18
      [5, 45086, 1226, 6, 734, 22, 58, 6, 5, 5, 22, 6, 2362, 18086, 46, 6, 9346, 14, 5, 6, 974, 1766,
       26, 6, 158, 312982, 74, 6, 22, 314, 5, 6, 206, 5, 1294, 6, 78094, 6434, 5, 6, 180526, 14, 62, 6,
       26, 22, 1766, 6, 5, 5, 22, 6, 10306, 2174, 382, 6, 46, 1750982, 343426, 6, 58, 86, 166, 6, 5,
       14, 5, 6, 22, 46, 26, 6]
        = true := by decide +kernel

private theorem good_19 : Good 19 42 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 19 42 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_19_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_19_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_20_0 :
    verifyBlock 20 3 0 3
      [4, 4, 4, 4, 158, 46, 6, 26, 6, 22, 74, 62]
        = true := by decide +kernel

private theorem good_20 : Good 20 3 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 20 3 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_20_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_0 :
    verifyBlock 21 817 0 24
      [58, 6, 6, 1260058, 2858, 202, 62, 5, 358, 178, 334, 38, 542, 23662, 118, 74, 2246, 46, 6718, 5,
       38, 82, 842, 926, 166, 118, 2606, 206, 458, 2602, 134, 3662, 538, 5, 106, 926, 445022, 146,
       4274, 9046, 23174, 5, 802, 366902, 4546, 38, 842, 58, 5, 74, 5, 106, 466, 5, 5, 5, 794, 626, 38,
       926, 1198, 5, 94, 46, 62, 5294, 46, 210062, 5, 5, 842, 926, 5, 94, 5, 19378, 5, 5, 1094, 5, 842,
       142, 542578, 38, 18302, 1268206, 514, 74, 5, 314, 3062, 5, 38, 121298, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_24 :
    verifyBlock 21 817 24 24
      [5, 5, 194, 178, 224726, 58, 718, 134, 842, 46, 5, 62, 46, 226, 5, 394, 58, 254, 142, 362, 1714,
       38, 842, 926, 4954, 74, 7234, 454, 1454, 812542, 62, 5, 202, 5, 38, 926, 454, 146, 5, 194, 106,
       188662, 298, 682114, 396386, 118, 226, 82, 5, 5, 11974, 514, 274, 5, 478, 46, 842, 106, 46, 38,
       586, 5, 13714, 58, 6662, 9626, 134, 1732202, 38, 62, 842, 926, 382, 5, 58, 744538, 914, 586,
       102814, 5, 842, 125854, 7034, 926, 662, 82, 458, 146, 62, 178, 14834, 6746, 166, 38, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_48 :
    verifyBlock 21 817 48 24
      [5, 46, 5, 1203494, 46, 34082, 1126, 1466, 278, 5, 38, 926, 3554, 202, 5, 5374, 9314, 538, 5, 5,
       85922, 58, 842, 634, 1622, 3946, 53566, 5, 5, 5, 5, 82, 58, 5, 2182, 38, 5, 146, 202, 74, 5,
       622274, 1094, 134, 38, 5, 842, 46, 5, 274, 46, 802, 1198, 349978, 62, 487342, 842, 914, 329326,
       262, 142, 69826, 5, 285806, 5, 94, 5, 106, 958, 38, 842, 926, 16894, 74, 446, 2342, 5, 4798,
       362, 58, 254, 5, 38, 178, 5, 6082, 862, 146, 15446, 46, 58, 5, 46, 62, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_72 :
    verifyBlock 21 817 72 24
      [194, 166714, 5, 466, 4874, 214, 134, 5, 302, 56554, 5, 38, 538, 334, 5, 74, 62, 11558, 46502,
       202, 38, 543386, 842, 758, 5, 526, 23818, 99874, 314, 5, 5462, 5, 842, 5, 6694, 926, 5, 58, 914,
       46, 202, 5, 46, 5, 458, 38, 842, 226, 58, 74, 94, 83806, 514, 82, 334, 2854, 106, 1822, 38, 62,
       626, 94, 5, 5, 166, 15734, 1202, 5, 5, 5, 842, 926, 614, 106, 118, 5, 226, 254, 62, 134, 842,
       46, 4786, 38, 46, 118, 526, 74, 5, 43726, 214, 1154, 38, 1354, 842, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_96 :
    verifyBlock 21 817 96 24
      [837334, 5, 2122, 36602, 1306, 296246, 1094, 4882, 842, 446, 58, 926, 974, 1402, 2606, 1454, 5,
       502, 1486, 314, 70562, 38, 842, 926, 1994, 74, 5, 859174, 180014, 5, 5, 46, 842, 331774, 38,
       926, 5, 82, 274, 2342, 62, 1754, 134, 4766, 1198, 974426, 94, 926, 298, 7274, 4702, 206, 5, 58,
       5, 57818, 842, 94, 206, 38, 5, 14918, 4822, 74, 58, 166, 106, 178, 38, 140354, 842, 926, 163094,
       46, 305714, 4138, 46, 5, 5, 82, 842, 5, 7666, 62, 1154, 9286, 5, 146, 5, 362, 284434, 5, 914,
       38, 118, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_120 :
    verifyBlock 21 817 120 24
      [5, 74, 194, 490502, 17606, 39638, 62, 5, 842, 118, 38, 926, 5, 382, 2566, 58, 78466, 40682, 5,
       134, 1466, 82, 842, 46, 5, 5, 46, 202, 1514, 5, 5, 262, 842, 5, 5, 38, 166, 146, 466, 74, 2374,
       862, 94, 5374, 38, 62, 842, 926, 202, 298, 502, 5, 142, 94, 5, 20222, 842, 178, 130198, 926, 5,
       5, 67234, 82, 62, 46, 838, 25094, 46, 38, 382, 926, 106, 74, 542, 5, 263698, 226, 134, 562, 58,
       5, 38, 278, 1046, 2122, 11714, 146, 538, 106, 1238, 4426, 82114, 20798, 842, 454]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_144 :
    verifyBlock 21 817 144 24
      [2998, 358, 5, 2342, 998, 82, 94258, 11114, 454, 542, 5, 38, 214, 5, 226, 46, 1202, 3254, 46,
       4586, 38, 5, 514, 926, 5, 12622, 3338, 1807298, 5, 118, 62, 58, 842, 662, 5, 926, 1198, 146, 94,
       333358, 353506, 254, 58, 303194, 5, 38, 842, 82, 478, 74, 982, 178, 362, 778, 202, 134, 842, 46,
       38, 926, 46, 206, 5, 5, 13682, 142, 3442, 5, 206, 62, 842, 926, 1954, 5, 622, 5, 5, 3022, 5,
       4006, 842, 5, 106, 38, 18874, 58, 5, 74, 62, 11318, 2078, 42986, 38, 5, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_168 :
    verifyBlock 21 817 168 24
      [58, 5, 142, 106, 5, 5, 17194, 46, 166, 19246, 46, 626, 6502, 5, 2894, 22738, 5, 5, 134, 718,
       274, 38, 842, 926, 1294, 74, 3898, 5, 146126, 5, 1094, 82, 842, 5, 38, 62, 446, 146, 118, 794,
       1366, 178, 22766, 5, 5, 94, 766, 58, 358, 46, 46126, 5, 46, 2866, 62, 5, 202, 5, 58, 38, 886, 5,
       5, 74, 2722, 5, 338194, 5, 38, 82, 842, 926, 5, 538, 1318, 410594, 5, 5, 80942, 886, 278, 466,
       116618, 926, 5, 586, 5, 146, 106, 1519846, 5, 134, 934, 38, 842, 46]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_192 :
    verifyBlock 21 817 192 24
      [5, 74, 46, 262, 1107494, 58, 359558, 5, 254, 106, 38, 926, 914, 4126, 1322186, 82, 58, 274, 5,
       5, 5, 1142, 458, 926, 5, 1058698, 54358, 4918, 1198, 5218, 94, 2098, 842, 5, 214, 38, 5, 146,
       163454, 74, 596446, 46, 5, 5, 38, 5, 842, 926, 718, 2978, 5, 5, 5, 82, 134, 4162, 842, 324574,
       118, 62, 5, 5, 202, 58, 5, 4138, 1202, 362, 538, 38, 842, 446, 662, 74, 58, 206, 166, 634, 62,
       113318, 842, 20338, 38, 926, 514, 5, 5, 46, 5, 914, 46, 5, 5, 5, 842, 82]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_216 :
    verifyBlock 21 817 216 24
      [5, 5, 106, 458, 5, 254, 5, 5, 842, 25006, 806726, 38, 3158, 898, 5, 74, 6122, 302, 260422, 106,
       38, 58, 842, 926, 9518, 178, 94, 2342, 5, 5, 11318, 134, 58, 46, 5, 926, 46, 82, 968038, 194,
       62, 998, 5, 202, 5, 38, 842, 926, 1006, 74, 5, 1449802, 5, 5, 11482, 263866, 842, 142, 38, 926,
       5, 1137286, 394, 13238, 202, 5, 5, 214, 1104254, 10342, 842, 358, 334786, 3226, 172526, 6614,
       314, 166, 118, 46, 842, 5, 46, 38, 5, 5, 262, 74, 5, 118, 58, 5, 38, 2894, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_240 :
    verifyBlock 21 817 240 24
      [34478, 5, 3242, 5, 2026, 334, 62, 63598, 106, 5, 2854, 926, 274294, 5, 614, 5834, 5, 530806,
       300434, 178, 466, 38, 94, 926, 5, 46, 473558, 1618, 46, 1214, 362, 5, 842, 94, 38, 926, 5, 58,
       168782, 5, 5, 2026, 5, 7022, 5, 62, 334, 926, 58, 1754, 5, 914, 214, 538, 1094, 3398, 842, 458,
       2734, 38, 2302, 1134362, 385226, 74, 62, 5, 5, 134, 38, 5, 202, 46, 1966, 5, 46, 3482, 454,
       4762, 226, 1966, 562, 478, 5, 926, 5, 206, 5, 146, 6662, 5, 77446, 586, 206, 38, 842, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_264 :
    verifyBlock 21 817 264 24
      [194, 74, 118, 274, 698, 82, 2062, 142, 842, 178, 38, 62, 5, 118, 37946, 5, 1202, 46, 94, 354946,
       46, 169402, 358, 926, 112934, 5, 1822, 5, 914, 94, 62, 5, 842, 5, 5, 38, 142, 146, 458, 74,
       1478, 5, 5, 5, 38, 5, 478, 82, 538, 166, 5, 202, 634, 58, 514, 5, 842, 32954, 5, 278, 5, 562, 5,
       46, 58, 254, 46, 137542, 5, 38, 842, 542, 202, 74, 2602, 9602, 627442, 4946, 5, 33862, 842,
       39518, 38, 926, 5, 82, 2606, 146, 62, 147214, 7082, 8962, 873058, 41966, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_288 :
    verifyBlock 21 817 288 24
      [5, 1522, 446, 178, 7054, 974, 5, 134, 842, 46, 5, 38, 46, 99566, 94, 58, 1718, 838, 1094, 458,
       38, 90878, 118, 926, 106, 94, 58, 38894, 5, 302, 29366, 82, 842, 118, 9466, 62, 5, 146, 749954,
       5, 1264418, 106, 287894, 17426, 302, 38, 842, 926, 5, 74, 5, 2342, 6778, 202, 62, 46, 842, 5,
       38, 926, 5, 5, 4078, 5, 958, 5, 134, 466, 5, 58, 842, 926, 2386, 1954, 214, 1114, 89786, 5, 202,
       226, 58, 31646, 142, 38, 274, 6022, 914, 74, 7094, 178, 5914, 5, 38, 62, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_312 :
    verifyBlock 21 817 312 24
      [5, 46, 194, 206, 46, 382, 314, 1889422, 842, 5342, 94, 926, 226, 5, 5, 82, 62, 766, 55802, 2374,
       5, 38, 622, 926, 2906, 74, 85858, 3046, 5, 694, 5, 58, 254, 446, 38, 926, 5, 146, 3974, 194,
       583094, 358, 58, 134, 5, 934, 698, 46, 5, 334, 46, 106, 1477694, 82, 778, 1754, 278, 626, 5, 38,
       2798, 5, 382, 74, 5, 5, 1202, 914, 38, 5, 842, 926, 5, 458, 298, 2098, 586, 287614, 62, 5, 202,
       274, 14642, 178, 5, 58, 1642, 146, 166, 46, 334, 5, 46, 38, 842, 82]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_336 :
    verifyBlock 21 817 336 24
      [58, 74, 5, 2234, 362, 5, 94, 5354, 842, 112478, 38, 214, 2078, 5, 5702, 2342, 5, 94, 5, 5, 514,
       62, 842, 926, 974, 5, 3118, 5, 142, 254, 5, 42782, 842, 1006, 329402, 38, 1766, 82, 838, 46, 62,
       5, 46, 14158, 38, 278, 842, 58, 487346, 5, 8054, 786322, 5, 5, 458, 5, 842, 106, 58, 926, 51862,
       202, 118, 778, 5, 1018, 5, 163838, 3518, 38, 842, 926, 2722, 74, 48394, 298, 14834, 205174, 526,
       82, 842, 46, 38, 62, 46, 622, 202, 146, 358, 166, 2858, 9346, 214, 5, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_360 :
    verifyBlock 21 817 360 24
      [194, 5, 94, 938386, 5, 58, 62, 5, 842, 5, 3062, 38, 5, 94, 5, 74, 58, 25598, 5, 20074, 38, 82,
       842, 926, 5, 914, 5, 1156934, 5, 5, 262, 46, 842, 5, 46, 458, 3238, 146, 80246, 454, 5, 142,
       134, 5, 5, 38, 226, 926, 454, 74, 106, 3862, 3566, 34702, 6662, 3662, 302, 145742, 38, 926, 166,
       794, 87586, 58, 62, 1556602, 3194, 106, 2042, 613642, 274, 926, 5, 46, 58, 2342, 46, 1306, 5,
       478, 842, 5, 118, 38, 698, 5, 5, 74, 202, 1154, 502, 146834, 38, 118, 94, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_384 :
    verifyBlock 21 817 384 24
      [5, 5, 5, 5, 1521022, 82, 914, 56858, 842, 94, 5, 62, 458, 538, 5, 262, 1202, 1622, 5, 134,
       55234, 38, 842, 46, 5, 74, 46, 5, 314, 214, 62, 1463278, 58, 5, 38, 926, 201074, 146, 28394,
       32498, 478, 5, 1454, 1174, 5, 5, 278, 82, 614, 4138, 5, 5, 5554, 5, 1138, 469306, 106, 178, 5,
       38, 446, 166, 14458, 74, 165574, 46, 562, 274, 38, 62, 842, 926, 5, 106, 1046, 58874, 8842, 5,
       134, 58, 298, 5, 586, 914, 7402, 82, 514, 142, 62, 254, 58, 5, 5, 38, 202, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_408 :
    verifyBlock 21 817 408 24
      [2362, 74, 194, 382, 45434, 94, 118, 1294, 538, 5, 38, 926, 5, 165218, 5, 46, 3946, 118, 46, 314,
       142, 7594, 842, 926, 5, 1417166, 2582, 206, 5, 1466, 5, 82, 166, 542, 206, 38, 5, 58, 334, 74,
       1286, 379994, 5, 123254, 38, 37438, 842, 226, 58, 466, 5, 178, 1750982, 5, 62, 134, 382, 46, 5,
       926, 46, 5, 1306, 1641362, 934, 7438, 106, 5, 5, 38, 458, 926, 5, 74, 5, 202, 226, 5, 362,
       26498, 842, 298, 38, 106, 1198, 614, 94, 146, 98342, 5, 1174, 37082, 2138, 62, 842, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_432 :
    verifyBlock 21 817 432 24
      [202, 94, 262, 5422, 20138, 1354, 5, 46, 842, 5, 46, 38, 1774, 46378, 634, 74, 62, 5, 134, 23962,
       38, 14414, 842, 926, 5, 7354, 118, 30538, 8306, 5, 698, 5, 842, 142, 10522, 926, 3578, 118, 5,
       174718, 5, 178, 5, 5, 2878, 38, 842, 898, 49382, 46, 2326, 214, 46, 58, 5, 5, 254, 5, 38, 62,
       1814, 24478, 358, 5, 58, 5, 142, 5, 302, 5, 842, 926, 106, 3134, 5, 12178, 1238, 202, 62, 5,
       842, 4534, 94, 38, 107006, 1934, 5, 74, 258898, 106, 3566, 134, 38, 94, 842, 46]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_456 :
    verifyBlock 21 817 456 24
      [194, 2426, 46, 2342, 166, 5294, 202, 61342, 842, 5, 487166, 926, 7558, 141998, 1622, 58, 5, 5,
       5, 802, 4478, 38, 842, 926, 1018274, 74, 58, 5, 458, 4882, 1402, 1486, 278, 5, 38, 178, 214, 82,
       5, 5, 62, 46, 5, 5, 46, 10966, 118, 926, 5, 274, 1357106, 5, 514, 254, 134, 8006, 842, 118, 5,
       38, 1486, 50878, 2606, 74, 5, 185914, 622, 5, 38, 58, 842, 926, 5, 43046, 5, 592498, 898, 226,
       94, 82, 58, 5, 106, 62, 466, 5, 5, 46, 5, 94, 46, 1522, 1006, 38, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_480 :
    verifyBlock 21 817 480 24
      [3694, 74, 5, 106, 5, 166, 62, 1438, 202, 458, 38, 454, 142, 5, 226, 72262, 6662, 514, 11126, 5,
       454, 82, 842, 926, 526, 178, 13966, 5, 5, 948254, 1094, 58, 842, 46, 5, 38, 46, 146, 5, 74, 5,
       314, 58, 4138, 38, 62, 842, 926, 5, 5, 10342, 694, 5, 5, 1882, 32974, 842, 10462, 2026, 926, 5,
       873346, 4622, 82, 62, 17482, 118, 5594, 698, 38, 262, 926, 166, 74, 94, 5, 914, 118, 862, 46,
       842, 358, 38, 926, 4502, 58, 458, 146, 106, 5, 134, 298, 5, 382, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_504 :
    verifyBlock 21 817 504 24
      [58, 308558, 194, 1569662, 1514, 82, 1646, 5, 842, 106, 5, 38, 5, 766, 202, 74, 1202, 5, 5, 178,
       38, 9574, 842, 926, 5, 46, 446, 22094, 46, 5, 62, 309466, 842, 622, 2078, 926, 5, 146, 274, 194,
       84814, 8966, 5, 5, 1318, 38, 842, 58, 5, 74, 5, 206, 362, 394, 382, 262, 842, 914, 38, 926, 778,
       1318, 1366, 3866, 112874, 302, 5, 134, 1198, 62, 94, 46, 2518, 166, 46, 5, 814118, 5, 428042,
       446518, 302, 94, 5, 38, 394, 82, 118, 74, 62, 156158, 1094, 202, 38, 634, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_528 :
    verifyBlock 21 817 528 24
      [5, 118, 106, 1238, 5, 58, 316838, 20546, 842, 178, 6074, 718, 10874, 748702, 23654, 226, 58, 46,
       3062, 106, 46, 38, 278, 926, 5, 74, 56818, 2342, 3566, 1126, 134, 82, 358, 5, 38, 62, 5, 146,
       914, 5, 5, 5, 6518, 5, 166, 2402, 842, 926, 562, 5, 1040042, 5, 5, 242626, 62, 1822, 842, 446,
       1690762, 38, 542, 5266, 6778, 46, 538, 1754, 46, 5, 38, 82, 842, 142, 5, 5, 58, 5602, 314, 94,
       2042, 5, 842, 5, 5, 514, 2186, 203002, 614, 146, 184762, 2566, 586, 214, 5, 38, 842, 542]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_552 :
    verifyBlock 21 817 552 24
      [194, 74, 5, 178, 142, 167158, 5, 134, 106, 46, 38, 278, 46, 15298, 626, 82, 62, 934, 5, 914, 5,
       58, 202, 926, 5, 106, 5, 5, 5, 562, 5, 5, 58, 862, 26002, 38, 385514, 146, 766, 74, 718, 210274,
       262, 27458, 38, 166, 842, 926, 12962, 2614, 2606, 5, 5, 82, 1094, 46, 842, 5, 46, 62, 1198, 206,
       94, 13346, 5, 5, 134, 314, 206, 38, 842, 926, 92674, 74, 1654, 4054, 214, 5, 62, 58, 254, 5, 38,
       926, 20914, 334, 5, 146, 2654, 178, 58, 32138, 914, 50914, 842, 82]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_576 :
    verifyBlock 21 817 576 24
      [15898, 46, 309598, 202, 46, 17774, 458, 5, 842, 5, 5, 38, 4358, 14594, 4546, 74, 166, 142, 106,
       5, 38, 62, 842, 926, 202, 5, 878014, 262, 3022, 4546, 118, 14974, 842, 1114, 434674, 106, 974,
       58, 5, 4882, 62, 118, 5, 134, 5, 38, 842, 46, 58, 74, 46, 56002, 5, 5, 5, 358, 842, 984014, 38,
       926, 68342, 170474, 2578, 5, 6442, 1366, 7118, 1658, 634, 94, 466, 926, 5, 914, 5, 5, 3778, 254,
       226, 82, 818, 5, 5, 38, 514, 5, 177442, 74, 454, 46, 5, 382, 38, 1574, 842, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_600 :
    verifyBlock 21 817 600 24
      [68534, 502, 194, 84974, 5, 202, 62, 5, 278, 526, 58, 926, 1574, 214, 5, 1756906, 2386, 166,
       1094, 5374, 5, 38, 694, 926, 106, 74, 5, 5, 5, 5, 202, 5, 842, 6746, 38, 926, 5, 146, 2138, 46,
       802, 106, 46, 11758, 538, 62, 842, 926, 382, 514, 118, 2342, 698, 58, 94, 344846, 842, 5, 5, 38,
       458, 118, 5, 74, 58, 94, 3566, 12266, 38, 5, 526, 478, 5, 178, 4694, 206, 97558, 27134, 5, 134,
       842, 46, 206, 926, 46, 5, 1114, 146, 9862, 5, 217262, 3314, 142, 38, 394, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_624 :
    verifyBlock 21 817 624 24
      [5, 74, 214, 97558, 886, 82, 314, 5, 842, 6046, 38, 62, 5, 586, 262, 58, 1202, 5, 5006, 580042,
       2582, 511486, 842, 886, 106138, 5, 58, 5, 5342, 5, 62, 46, 202, 5, 46, 38, 5, 146, 5, 74, 27598,
       458, 134, 7118, 38, 55702, 842, 82, 90614, 5, 94, 106, 151318, 15286, 5, 3226, 842, 626, 5, 926,
       11482, 94, 5, 48962, 7082, 10942, 5, 178, 5, 38, 118, 926, 76474, 46, 5, 5, 46, 12634, 1094,
       226, 58, 118, 38, 758, 5, 82, 3242, 146, 62, 314, 982, 5, 5, 662, 842, 262]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_648 :
    verifyBlock 21 817 648 24
      [194, 5, 80714, 5, 4954, 5, 274, 5, 842, 142, 1954, 38, 226, 202, 5, 74, 3974, 466, 5, 134, 38,
       19582, 458, 46, 1186, 5, 46, 5, 5, 538, 5, 58, 842, 334, 5, 62, 934, 146, 202, 8438, 106, 254,
       58, 486454, 1198, 38, 94, 926, 25906, 74, 317818, 2798, 3898, 7142, 62, 5, 166, 94, 38, 926,
       1046, 5, 5, 270638, 5, 46, 6506, 5, 46, 82, 842, 926, 5, 12542, 334, 4538, 1894, 622, 134, 5,
       842, 1522, 207238, 38, 3098, 58, 5, 74, 5, 302, 118, 1154, 38, 62, 278, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_672 :
    verifyBlock 21 817 672 24
      [58, 5, 5, 274, 34802, 118, 5, 9838, 302, 9046, 5, 926, 28586, 5, 509858, 46, 62, 122758, 46,
       202, 214, 38, 842, 926, 538, 74, 542, 4138, 5, 818, 5, 5, 842, 5, 38, 926, 1138, 146, 24974,
       3646, 202, 5, 94, 1379654, 5, 5, 842, 58, 14698, 5, 106, 178, 2078, 82, 5, 134, 842, 46, 58, 38,
       46, 1805942, 59054, 74, 67534, 5, 1202, 106, 38, 2734, 842, 926, 5, 1754, 4786, 2342, 458, 5,
       62, 5, 842, 5, 262, 278, 142, 382, 5, 146, 1514, 5, 5, 5, 5, 38, 842, 82]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_696 :
    verifyBlock 21 817 696 24
      [12898, 74, 194, 1838, 362, 58, 5, 46, 254, 766, 38, 926, 183682, 226, 118, 562, 58, 5722, 134,
       586, 31778, 62, 842, 926, 614, 118, 3062, 5, 166, 5422, 2362, 5, 842, 5, 1982, 38, 662, 82, 94,
       74, 62, 178, 1106942, 5, 38, 4882, 202, 926, 7234, 46, 5, 454, 46, 214, 5, 5, 106, 458, 29278,
       926, 454, 9598, 5, 58, 1084054, 5, 31294, 262, 5, 38, 778, 926, 358, 74, 58, 519466, 2858,
       25078, 5, 82, 842, 5, 38, 62, 274, 5, 102302, 146, 52774, 21766, 5, 134, 5, 119914, 842, 46]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_720 :
    verifyBlock 21 817 720 24
      [25306, 142, 46, 206, 394, 254, 62, 4586, 842, 538, 206, 38, 5, 5, 1174, 74, 5, 298, 6458, 314,
       38, 58, 842, 926, 34214, 5, 4126, 202, 914, 166, 5, 5, 58, 5, 94, 178, 698, 146, 458, 2342,
       1006, 46, 214, 5, 46, 38, 842, 926, 202, 74, 446, 1294, 5, 1018, 134, 526, 842, 43226, 38, 926,
       5, 614, 190466, 82, 62, 478, 106, 5, 1838, 5, 842, 926, 4106, 385394, 9446, 5, 517526, 334,
       1286, 58, 278, 274, 5, 38, 5, 5, 718, 46, 127454, 12394, 46, 5, 38, 2558, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_744 :
    verifyBlock 21 817 744 24
      [166, 30278, 5, 2582, 538, 82, 1796966, 41126, 842, 914, 5, 62, 2026, 5, 477562, 3754, 526, 5, 5,
       362, 302, 38, 334, 926, 5, 74, 2606, 1966, 1198, 202, 62, 134, 842, 46, 38, 926, 46, 58, 5, 5,
       5, 94, 5, 253166, 1295326, 58822, 842, 82, 58, 2026, 5, 5, 1454, 64726, 118, 821638, 842, 5,
       7082, 38, 5, 2426, 5, 74, 5, 118, 1094, 190738, 38, 62, 842, 926, 106, 11054, 13402, 214, 142,
       5, 838, 46, 842, 446, 46, 926, 5314, 82, 914, 146, 62, 106, 134, 2878, 458, 38, 842, 58]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_768 :
    verifyBlock 21 817 768 24
      [251374, 74, 5, 466, 586, 5, 5, 5, 842, 2186, 38, 926, 5, 206, 5, 17882, 117934, 4138, 5, 178,
       206, 586, 842, 926, 5, 46, 94, 202298, 46, 974, 5, 82, 842, 1519402, 5, 38, 6782, 94, 1497554,
       74, 694, 5, 3566, 1970866, 38, 5, 842, 926, 2062, 4174, 5, 5, 26498, 58, 62, 1466, 202, 5, 622,
       926, 214, 5354, 5, 37798, 58, 254, 5, 134, 166, 38, 274, 46, 1766, 74, 46, 5, 2138, 5, 362,
       33854, 842, 557002, 38, 382, 5, 118, 514, 146, 5, 142, 5, 5, 65834, 62, 842, 926]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_792 :
    verifyBlock 21 817 792 24
      [12734, 68974, 194, 106, 1355374, 224134, 53474, 1622, 842, 178, 5, 38, 59266, 43154, 5, 58, 62,
       46, 7418, 3118, 38, 5, 94, 926, 5098, 6718, 58, 298, 5, 1402, 134, 936214, 842, 94, 818, 926, 5,
       146, 5, 194, 382, 314, 106394, 5, 914, 38, 358, 926, 17426, 74, 112718, 514, 3442, 82, 458, 5,
       794, 57406, 38, 62, 5, 5, 202, 46, 5, 5, 46, 274, 16526, 58, 278, 926, 2918, 810058, 802,
       1409734, 5, 226, 62, 394, 58, 662, 5, 38, 542, 99754, 1678, 74, 106, 5, 8002, 5, 38, 214, 118,
       82]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_21_816 :
    verifyBlock 21 817 816 1
      [5, 1126, 2966, 178]
        = true := by decide +kernel

private theorem good_21 : Good 21 817 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 21 817 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_21_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_21_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_21_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_21_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_21_96 k j (by omega) (by omega) hj
    by_cases below_144 : k < 144
    · exact verifyBlock_sound _ _ _ _ _ block_21_120 k j (by omega) (by omega) hj
    by_cases below_168 : k < 168
    · exact verifyBlock_sound _ _ _ _ _ block_21_144 k j (by omega) (by omega) hj
    by_cases below_192 : k < 192
    · exact verifyBlock_sound _ _ _ _ _ block_21_168 k j (by omega) (by omega) hj
    by_cases below_216 : k < 216
    · exact verifyBlock_sound _ _ _ _ _ block_21_192 k j (by omega) (by omega) hj
    by_cases below_240 : k < 240
    · exact verifyBlock_sound _ _ _ _ _ block_21_216 k j (by omega) (by omega) hj
    by_cases below_264 : k < 264
    · exact verifyBlock_sound _ _ _ _ _ block_21_240 k j (by omega) (by omega) hj
    by_cases below_288 : k < 288
    · exact verifyBlock_sound _ _ _ _ _ block_21_264 k j (by omega) (by omega) hj
    by_cases below_312 : k < 312
    · exact verifyBlock_sound _ _ _ _ _ block_21_288 k j (by omega) (by omega) hj
    by_cases below_336 : k < 336
    · exact verifyBlock_sound _ _ _ _ _ block_21_312 k j (by omega) (by omega) hj
    by_cases below_360 : k < 360
    · exact verifyBlock_sound _ _ _ _ _ block_21_336 k j (by omega) (by omega) hj
    by_cases below_384 : k < 384
    · exact verifyBlock_sound _ _ _ _ _ block_21_360 k j (by omega) (by omega) hj
    by_cases below_408 : k < 408
    · exact verifyBlock_sound _ _ _ _ _ block_21_384 k j (by omega) (by omega) hj
    by_cases below_432 : k < 432
    · exact verifyBlock_sound _ _ _ _ _ block_21_408 k j (by omega) (by omega) hj
    by_cases below_456 : k < 456
    · exact verifyBlock_sound _ _ _ _ _ block_21_432 k j (by omega) (by omega) hj
    by_cases below_480 : k < 480
    · exact verifyBlock_sound _ _ _ _ _ block_21_456 k j (by omega) (by omega) hj
    by_cases below_504 : k < 504
    · exact verifyBlock_sound _ _ _ _ _ block_21_480 k j (by omega) (by omega) hj
    by_cases below_528 : k < 528
    · exact verifyBlock_sound _ _ _ _ _ block_21_504 k j (by omega) (by omega) hj
    by_cases below_552 : k < 552
    · exact verifyBlock_sound _ _ _ _ _ block_21_528 k j (by omega) (by omega) hj
    by_cases below_576 : k < 576
    · exact verifyBlock_sound _ _ _ _ _ block_21_552 k j (by omega) (by omega) hj
    by_cases below_600 : k < 600
    · exact verifyBlock_sound _ _ _ _ _ block_21_576 k j (by omega) (by omega) hj
    by_cases below_624 : k < 624
    · exact verifyBlock_sound _ _ _ _ _ block_21_600 k j (by omega) (by omega) hj
    by_cases below_648 : k < 648
    · exact verifyBlock_sound _ _ _ _ _ block_21_624 k j (by omega) (by omega) hj
    by_cases below_672 : k < 672
    · exact verifyBlock_sound _ _ _ _ _ block_21_648 k j (by omega) (by omega) hj
    by_cases below_696 : k < 696
    · exact verifyBlock_sound _ _ _ _ _ block_21_672 k j (by omega) (by omega) hj
    by_cases below_720 : k < 720
    · exact verifyBlock_sound _ _ _ _ _ block_21_696 k j (by omega) (by omega) hj
    by_cases below_744 : k < 744
    · exact verifyBlock_sound _ _ _ _ _ block_21_720 k j (by omega) (by omega) hj
    by_cases below_768 : k < 768
    · exact verifyBlock_sound _ _ _ _ _ block_21_744 k j (by omega) (by omega) hj
    by_cases below_792 : k < 792
    · exact verifyBlock_sound _ _ _ _ _ block_21_768 k j (by omega) (by omega) hj
    by_cases below_816 : k < 816
    · exact verifyBlock_sound _ _ _ _ _ block_21_792 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_21_816 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_22_0 :
    verifyBlock 22 4 0 4
      [4, 4, 4, 4, 58, 10, 34, 6, 62, 314, 382, 6, 106, 622, 74, 6]
        = true := by decide +kernel

private theorem good_22 : Good 22 4 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 22 4 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_22_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_23_0 :
    verifyBlock 23 2 0 2
      [34, 46, 46, 6, 10, 6, 38, 14]
        = true := by decide +kernel

private theorem good_23 : Good 23 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 23 2 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_23_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_24_0 :
    verifyBlock 24 37 0 24
      [4, 4, 4, 4, 58, 386, 34, 14, 14, 38, 5, 1202, 74, 22, 62, 358, 802, 14, 22, 5, 5, 3334, 14,
       1202, 3662, 26, 5, 1286, 718, 34, 1176086, 14, 14, 106, 122, 22, 22, 5, 186926, 5, 26, 14, 5,
       4682, 5, 38, 14, 1202, 87974, 234382, 5, 26, 202, 22, 276382, 14, 14, 74, 22, 1202, 58, 5, 5,
       34, 326, 14, 26, 262, 38, 2194, 14, 386, 62, 26, 586, 22, 22, 466, 5, 14, 14, 38, 166, 1202,
       4078, 106, 74, 62, 26, 14, 278, 5, 422, 22, 14, 82]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_24_24 :
    verifyBlock 24 37 24 13
      [1046, 202, 22, 26, 34, 5, 614, 14, 14, 5, 94, 274, 123962, 86, 134, 526, 19574, 14, 26, 22, 22,
       38, 14, 1202, 1951298, 26, 370858, 5, 1514, 195218, 5, 14, 14, 1548854, 3118, 74, 5, 22, 34,
       6382, 26, 14, 22, 11042, 38, 362, 14, 1202, 58, 62, 358, 26]
        = true := by decide +kernel

private theorem good_24 : Good 24 37 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 24 37 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_24_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_24_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_25_0 :
    verifyBlock 25 80 0 24
      [14, 10, 10, 6, 5, 1202, 5, 6, 74, 38, 398, 6, 14, 34, 281234, 6, 5, 58, 38, 6, 526, 46, 5, 6,
       14, 862, 58, 6, 94, 1046, 5, 6, 758, 5, 562, 6, 14, 86, 5, 6, 226, 780002, 446, 6, 419402, 34,
       74, 6, 14, 5, 14422, 6, 278, 386, 38, 6, 1478, 1366, 1574, 6, 14, 134, 46, 6, 86, 46, 386, 6, 5,
       538, 5, 6, 14, 58, 118, 6, 6242, 34, 5, 6, 74, 38, 58, 6, 14, 634, 146, 6, 122, 202, 38, 6,
       764726, 158, 450514, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_25_24 :
    verifyBlock 25 80 24 24
      [14, 5, 158, 6, 214, 58, 1114, 6, 358, 134, 46, 6, 14, 34, 58, 6, 8014, 5, 5, 6, 758, 38, 74, 6,
       14, 86, 5, 6, 428878, 1202, 38, 6, 5, 58, 566, 6, 14, 1238, 866, 6, 5, 780002, 58, 6, 166, 34,
       398, 6, 14, 5, 346, 6, 86, 134, 46, 6, 74, 38, 226, 6, 14, 58, 422, 6, 5, 194, 38, 6, 907826,
       1006, 58, 6, 14, 4682, 5, 6, 562, 34, 674, 6, 5, 1934, 5, 6, 14, 3994, 922, 6, 20422, 58, 20686,
       6, 746, 38, 74, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_25_48 :
    verifyBlock 25 80 48 24
      [14, 134, 46, 6, 3314, 46, 38, 6, 758, 5, 2518, 6, 14, 34, 5, 6, 122, 5, 1186, 6, 94, 58, 5, 6,
       14, 622, 2206, 6, 1874, 106, 58, 6, 74, 38, 5, 6, 14, 914, 146, 6, 86, 780002, 38, 6, 5, 34, 46,
       6, 14, 46, 2042, 6, 3398, 1202, 783646, 6, 9742, 158, 58, 6, 14, 2386, 158, 6, 386, 5, 5, 6,
       4058, 38, 74, 6, 14, 346, 5, 6, 122, 34, 38, 6, 5, 5, 398, 6, 14, 262, 58, 6, 164678, 134, 46,
       6, 674, 46, 454, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_25_72 :
    verifyBlock 25 80 72 8
      [14, 86, 323222, 6, 6614, 218, 5386, 6, 74, 38, 422, 6, 14, 34, 1906, 6, 94, 3106, 38, 6, 818, 5,
       5, 6, 14, 5578, 562, 6, 86, 1202, 5, 6]
        = true := by decide +kernel

private theorem good_25 : Good 25 80 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 25 80 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_25_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_25_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_25_48 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_25_72 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_26_0 :
    verifyBlock 26 29 0 24
      [4, 4, 4, 4, 1934, 22, 6, 38, 6, 14, 158, 4138, 86, 122, 6, 58, 6, 1454, 71758, 38, 1343942, 5,
       6, 14, 6, 22, 58, 5, 887878, 134, 6, 38, 6, 14, 22, 2566, 5, 34, 6, 178, 6, 5, 398, 38, 46, 22,
       6, 14, 6, 46, 202, 118, 9166, 422, 6, 34, 6, 14, 195766, 166, 386, 3274, 6, 3746, 6, 22, 382,
       38, 1282, 34, 6, 14, 6, 5, 22, 5, 254, 502, 6, 38, 6, 14, 7606, 158, 36962, 22, 6, 34, 6, 1046,
       5, 38, 206, 46, 6, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_26_24 :
    verifyBlock 26 29 24 5
      [6, 1762, 86, 842, 5, 34, 6, 38, 6, 14, 758, 454, 5, 1126, 6, 9346, 6, 55834, 22, 38]
        = true := by decide +kernel

private theorem good_26 : Good 26 29 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 26 29 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_26_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_26_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_27_0 :
    verifyBlock 27 181 0 24
      [10, 6, 6, 106, 18134, 202, 5, 10, 38, 295142, 10, 1514, 22, 10, 274, 118478, 10, 58, 769558, 5,
       2846, 11434, 38, 10, 132478, 32222, 10, 22, 34, 10, 758, 1858, 10, 1306, 30154, 1514, 106, 34,
       94, 10, 302, 346, 10, 2458, 5, 10, 38, 22, 10, 27422, 454, 5, 22, 166, 58, 10, 38, 5, 10, 1514,
       298, 10, 34, 422, 10, 1042, 46, 22, 1546, 5, 38, 10, 22, 458, 10, 58, 5, 10, 254, 32906, 10, 46,
       326, 1514, 694, 622, 1822, 10, 5, 5, 10, 20354, 22, 10, 38, 1514]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_27_24 :
    verifyBlock 27 181 24 24
      [10, 5, 394, 6998, 134, 34, 466, 10, 38, 106, 10, 22, 58, 10, 46, 5, 10, 5, 5, 262, 1214, 7022,
       38, 10, 982, 5, 10, 5, 1909198, 10, 34, 22, 10, 58, 94, 1514, 22, 514, 166, 10, 706, 5, 10, 562,
       5, 10, 38, 1514, 10, 95014, 134, 22, 5, 458, 5, 10, 22, 3326, 10, 1514, 34, 10, 2746, 934, 10,
       5, 2906, 5, 118, 34, 38, 10, 382, 46, 10, 5, 22, 10, 991334, 214, 10, 16486, 5, 662, 346, 1894,
       72218, 10, 5, 5, 10, 22, 134, 10, 34, 1514]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_27_48 :
    verifyBlock 27 181 48 24
      [10, 5, 5, 2302, 9634, 5, 46, 10, 38, 422, 10, 1514, 5, 10, 145874, 22, 10, 129026, 478, 106, 22,
       46, 38, 10, 17086, 166, 10, 694, 34, 10, 94, 1006, 10, 458, 171322, 22, 1382, 34, 105998, 10,
       22, 974, 10, 4274, 5, 10, 38, 94, 10, 58, 46, 5, 106, 6218, 142, 10, 38, 226, 10, 1514, 22, 10,
       34, 2066, 10, 46, 170738, 5, 29558, 13142, 38, 10, 171382, 5, 10, 22, 9286, 10, 84374, 178, 10,
       5, 214, 1514, 134, 1478, 58, 10, 118, 5, 10, 5218, 34, 10, 38, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_27_72 :
    verifyBlock 27 181 72 24
      [10, 5, 5, 5, 22, 34, 5, 10, 38, 24902, 10, 58, 358, 10, 562, 5, 10, 5, 15874, 22, 5, 1019474,
       38, 10, 22, 106, 10, 334, 982, 10, 34, 46666, 10, 298, 134, 1514, 5, 5906, 935926, 10, 254, 5,
       10, 94, 22, 10, 38, 886, 10, 1226, 5, 5, 5, 5, 302, 10, 38, 46, 10, 22, 34, 10, 106, 3902, 10,
       58, 458, 141142, 5, 34, 38, 10, 5, 596686, 10, 394, 134, 10, 13942, 22, 10, 5, 1346, 1514, 22,
       5, 46, 10, 5, 458, 10, 5, 1418, 10, 34, 1514]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_27_96 :
    verifyBlock 27 181 96 24
      [10, 586, 142, 22, 842, 46, 58, 10, 22, 5, 10, 1514, 118, 10, 217846, 5, 10, 26218, 8678, 5, 326,
       202, 38, 10, 105778, 5, 10, 58, 22, 10, 254, 118, 10, 46538, 46, 106, 4742, 34, 5, 10, 3862, 5,
       10, 22, 80326, 10, 38, 1514, 10, 46, 5, 19094, 121522, 5, 5, 10, 38, 8422, 10, 566, 58, 10, 34,
       22, 10, 5, 558962, 160466, 22, 458, 38, 10, 5366, 5, 10, 16886, 5, 10, 46, 4786, 10, 58, 5834,
       22, 1262, 33622, 178, 10, 22, 1226, 10, 226, 34, 10, 38, 1514]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_27_120 :
    verifyBlock 27 181 120 24
      [10, 422, 5, 57854, 1574, 34, 214, 10, 38, 382, 10, 1514, 22, 10, 5, 674, 10, 718, 94, 19658, 5,
       7862, 38, 10, 5, 5, 10, 22, 5, 10, 34, 634, 10, 1678826, 326, 94, 5, 5, 5, 10, 5, 46, 10, 58,
       514, 10, 38, 22, 10, 458, 11126, 118, 22, 900602, 758, 10, 38, 5, 10, 1514, 34, 10, 302, 1226,
       10, 166, 5, 22, 382, 34, 38, 10, 22, 5, 10, 3118, 58, 10, 106, 974, 10, 538, 5, 766, 466, 46,
       794, 10, 8102, 5, 10, 5, 22, 10, 34, 1514]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_27_144 :
    verifyBlock 27 181 144 24
      [10, 58, 674, 2566, 34634, 893434, 254, 10, 38, 5, 10, 22, 8818, 10, 94, 42646, 10, 454, 46,
       8486, 11006, 2066, 38, 10, 226, 35414, 10, 5, 34, 10, 2818, 22, 10, 46, 263554, 1514, 22, 34,
       58, 10, 1418, 2734, 10, 298, 326, 10, 38, 178, 10, 5, 166, 22, 118, 566, 5, 10, 22, 6334, 10,
       58, 5, 10, 34, 5, 10, 5, 5, 5, 178, 3158, 38, 10, 5, 5, 10, 5, 22, 10, 1858, 5, 10, 5, 458,
       1514, 106, 354538, 5, 10, 254, 5, 10, 22, 34, 10, 38, 1514]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_27_168 :
    verifyBlock 27 181 168 13
      [10, 2386, 134, 5686, 36242, 34, 673598, 10, 38, 458, 10, 1514, 5, 10, 478, 22, 10, 58, 1382,
       13606, 22, 1185686, 38, 10, 718, 46, 10, 94, 622, 10, 34, 102386, 10, 622, 5, 22, 982, 166,
       1018, 10, 22, 1502, 10, 466, 134, 10, 38, 674, 10, 15346, 446, 2962]
        = true := by decide +kernel

private theorem good_27 : Good 27 181 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 27 181 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_27_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_27_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_27_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_27_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_27_96 k j (by omega) (by omega) hj
    by_cases below_144 : k < 144
    · exact verifyBlock_sound _ _ _ _ _ block_27_120 k j (by omega) (by omega) hj
    by_cases below_168 : k < 168
    · exact verifyBlock_sound _ _ _ _ _ block_27_144 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_27_168 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_28_0 :
    verifyBlock 28 39 0 24
      [4, 4, 4, 4, 5, 10, 2186, 6, 34, 22, 10, 6, 398, 498178, 4174, 6, 10, 34, 2218, 6, 21058, 10, 22,
       6, 74, 5, 10, 6, 122, 5, 2246, 6, 10, 26, 142, 6, 1501198, 10, 958, 6, 22, 422, 10, 6, 26, 166,
       858826, 6, 10, 22, 1781998, 6, 38, 10, 94, 6, 134, 5, 10, 6, 62, 17254, 22, 6, 10, 5, 334, 6,
       97738, 10, 26, 6, 34, 346, 10, 6, 7246, 454562, 262, 6, 10, 26, 136778, 6, 46, 10, 86, 6, 38,
       22, 10, 6, 26, 17194, 358, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_28_24 :
    verifyBlock 28 39 24 15
      [10, 55394, 21986, 6, 158, 10, 22, 6, 2062, 967502, 10, 6, 122, 94, 362, 6, 10, 5, 193862, 6, 5,
       10, 26, 6, 22, 46, 10, 6, 38, 142, 631478, 6, 10, 22, 46, 6, 394, 10, 74, 6, 34, 262, 10, 6, 26,
       300442, 22, 6, 10, 34, 94, 6, 4006, 10, 122, 6, 387986, 799142, 10, 6]
        = true := by decide +kernel

private theorem good_28 : Good 28 39 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 28 39 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_28_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_28_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_29_0 :
    verifyBlock 29 120 0 24
      [5, 58, 58, 6, 298, 6, 1514, 62, 4006, 45442, 5, 6, 146, 6, 562, 262, 38, 5, 36986, 6, 106, 6, 5,
       5, 1099006, 62, 34, 6, 46, 6, 818, 5, 1042, 322726, 166, 6, 5, 6, 446, 5, 226, 886, 59726, 6,
       622, 6, 178, 62, 158, 2878, 94, 6, 6662, 6, 38, 158, 34, 202, 5, 6, 514, 6, 5, 28874, 5, 62,
       262874, 6, 90878, 6, 759754, 194, 46, 2342, 106, 6, 1402, 6, 206, 46, 86, 254, 5, 6, 1042, 6, 5,
       62, 38, 118, 34, 6, 103022, 6, 5, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_29_24 :
    verifyBlock 29 120 24 24
      [5, 1126, 274, 6, 480094, 6, 5, 3218, 2638, 62, 5, 6, 142, 6, 1286, 1574, 538, 1094, 838, 6, 46,
       6, 73618, 25426, 34, 478, 214, 6, 106, 6, 38, 62, 5, 334, 5, 6, 8782, 6, 314, 2458, 694, 5, 5,
       6, 94, 6, 118, 3046, 5, 62, 8482, 6, 3958, 6, 1514, 5, 298, 82, 34, 6, 3622, 6, 146, 142, 38, 5,
       5, 6, 2138, 6, 86, 46, 1822, 1514, 1546, 6, 6782, 6, 5, 75142, 674, 94, 106, 6, 5, 6, 218282,
       1954, 34, 62, 4198, 6, 1042, 6, 326, 302]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_29_48 :
    verifyBlock 29 120 48 24
      [2174, 7538, 1114, 6, 202, 6, 38, 573082, 254, 5, 386, 6, 46, 6, 158, 62, 73166, 158, 5, 6,
       18182, 6, 2554, 1186, 5, 763514, 34, 6, 178, 6, 5, 482, 934, 62, 358, 6, 106, 6, 5, 6686, 38,
       554, 94, 6, 314, 6, 12242, 278, 1042, 146, 31582, 6, 51862, 6, 10162, 62, 34, 394, 526, 6, 7466,
       6, 886, 46, 454, 298, 118, 6, 5, 6, 1142, 240134, 17998, 62, 226, 6, 2402, 6, 38, 94, 61562,
       262, 458, 6, 11062, 6, 5, 634, 106958, 5, 34, 6, 8102, 6, 1238, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_29_72 :
    verifyBlock 29 120 72 24
      [1594, 5, 614, 6, 46, 6, 562, 4306, 5, 614, 5, 6, 146, 6, 758, 206, 38, 62, 334, 6, 262, 6, 4574,
       5, 34, 82, 135358, 6, 5, 6, 514, 66422, 441614, 118, 5, 6, 94, 6, 5, 62, 386, 12226, 2306, 6,
       106, 6, 86, 254, 46, 730274, 3866, 6, 5, 6, 38, 46, 1042, 62, 34, 6, 5, 6, 5, 214, 5, 5, 5, 6,
       194, 6, 143054, 818, 158, 94, 166, 6, 1514, 6, 35194, 62, 274, 5, 5, 6, 5, 6, 118, 5, 34, 4594,
       5, 6, 46, 6, 50618, 878606]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_29_96 :
    verifyBlock 29 120 96 24
      [272686, 62, 106, 6, 142, 6, 5086, 302, 5, 347938, 998378, 6, 1042, 6, 178, 1874, 6658, 778, 5,
       6, 5, 6, 68566, 62, 5, 5, 34, 6, 10558, 6, 38, 5, 86, 13942, 94, 6, 5, 6, 2126, 1774, 46, 62,
       56222, 6, 1346, 6, 278, 46, 562, 49318, 5, 6, 106, 6, 1514, 142, 34, 5, 17438, 6, 314, 6, 146,
       62, 38, 5, 5, 6, 502, 6, 254, 94, 5, 202, 386, 6, 101006, 6, 5, 5, 273146, 62, 5, 6, 46, 6,
       437054, 34702, 554, 82, 34, 6, 5, 6, 5, 175226]
        = true := by decide +kernel

private theorem good_29 : Good 29 120 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 29 120 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_29_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_29_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_29_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_29_72 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_29_96 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_0 :
    verifyBlock 30 382 0 24
      [4, 4, 4, 4, 22, 454, 5, 5, 5, 3446, 143194, 14, 14, 5, 437566, 5, 5, 5, 5, 134678, 5, 22, 262,
       14, 14, 8962, 22, 274, 538, 562, 214, 74, 50846, 394, 46, 14, 14, 178, 166, 8182, 5, 46, 5, 22,
       22, 26, 2858, 14, 14, 830294, 626, 214, 5, 5, 5, 706, 74402, 118, 1618202, 14, 14, 22, 13438,
       122, 5294, 74, 22, 158, 118, 26, 5, 14, 14, 5158, 278, 1754, 46, 5, 12202, 7466, 1618202, 86,
       82, 14, 14, 5, 5, 46, 115174, 5, 71986, 5, 5, 26, 5, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_24 :
    verifyBlock 30 382 24 24
      [14, 5, 258922, 5, 158, 22, 5, 74, 7142, 5, 22, 14, 14, 446, 334, 342046, 5, 5, 5, 5, 301838, 26,
       526, 14, 14, 5, 46, 22, 22, 794, 5, 298, 514, 46, 5, 14, 14, 90242, 694, 5, 346, 74, 446, 5,
       1522, 22, 94, 14, 14, 1046, 22, 8926, 5, 2974, 5, 5, 13346, 278, 1618202, 14, 14, 5, 5, 5, 82,
       274, 5, 22, 22, 26, 5, 14, 14, 28898, 3254, 13162, 452126, 5, 5, 46, 2878, 5, 2578, 14, 14, 22,
       5, 82, 218, 5, 22, 914, 1882, 26, 12718, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_48 :
    verifyBlock 30 382 48 24
      [14, 262, 514, 3994, 5, 614, 302, 1198, 122, 797254, 166, 14, 14, 5, 68282, 4822, 394, 74, 46, 5,
       5, 26, 6274, 14, 14, 46, 11378, 78458, 734, 22, 2558, 2614, 1618202, 5, 22, 14, 14, 3746, 1126,
       194, 94, 321758, 5, 2966, 5, 26, 15454, 14, 14, 254, 82, 22, 22, 5818, 2246, 74, 5, 86, 1018,
       14, 14, 94, 55598, 175534, 514, 446, 158, 794, 5, 22, 5, 14, 14, 1142, 22, 2018, 5, 1234, 5,
       302, 2846, 334, 372142, 14, 14, 11758, 5, 709402, 262, 74, 5, 22, 22, 26, 446, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_72 :
    verifyBlock 30 382 72 24
      [14, 118, 458, 526, 622, 194, 398, 254554, 455038, 5, 46, 14, 14, 22, 5, 122, 5, 46, 22, 59762,
       2126, 26, 1186, 14, 14, 5, 86, 16106, 2798, 5, 76574, 74, 82, 878, 122, 14, 14, 5, 94, 7186, 5,
       5, 5, 386, 2018, 26, 5, 14, 14, 2858, 5, 130342, 46, 22, 5, 82, 274, 5, 22, 14, 14, 5, 278, 46,
       5, 74, 5, 5, 5, 26, 5, 14, 14, 58538, 15986, 22, 22, 5, 166, 5, 1618202, 5, 77138, 14, 14,
       29702, 1486, 261314, 1454, 5398, 178, 158, 5, 22, 5, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_96 :
    verifyBlock 30 382 96 24
      [14, 166, 22, 22874, 5, 178, 5, 74, 266306, 46, 1618202, 14, 14, 5, 5, 1646, 1382, 5, 82, 22, 22,
       26, 12494, 14, 14, 5, 4126, 5, 158, 5, 5, 10462, 94, 86, 118, 14, 14, 22, 204002, 298, 5, 74,
       22, 394, 46, 26, 5, 14, 14, 274, 446, 19622, 254, 94, 5, 46, 122, 5, 1762, 14, 14, 5, 1006, 5,
       5, 12706, 514, 89554, 5, 26, 214, 14, 14, 454, 3566, 5, 5, 22, 1083098, 74, 3134, 5, 22, 14, 14,
       5, 5, 5, 5, 5, 46, 214, 662, 26, 306518, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_120 :
    verifyBlock 30 382 120 24
      [14, 46, 86, 22, 22, 5, 1954382, 194, 5, 398, 1618202, 14, 14, 254, 5, 162926, 302, 74, 5, 44762,
       5, 22, 422, 14, 14, 11422, 22, 18554, 4414, 5, 94, 16078, 514, 218, 5, 14, 14, 2962, 998,
       582398, 3046, 118, 270898, 22, 22, 26, 62714, 14, 14, 898, 166, 94, 118, 158, 4306, 74, 5, 5,
       1618202, 14, 14, 22, 262, 122, 2578, 5, 22, 5, 1973134, 26, 5, 14, 14, 446, 5534, 5086, 186266,
       6914, 5, 886, 14002, 5, 46, 14, 14, 5, 2762, 178, 1042, 46, 158, 274, 5, 26, 1726, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_144 :
    verifyBlock 30 382 144 24
      [14, 5, 514, 5, 358, 22, 446, 118814, 552554, 86, 22, 14, 14, 5, 2186, 562, 2026, 51938, 458,
       281818, 778, 26, 5, 14, 14, 5182, 394, 22, 22, 5, 16294, 74, 1618202, 926, 5, 14, 14, 1294, 386,
       46, 218, 3574, 4742, 5242, 5, 22, 5, 14, 14, 12758, 22, 5, 30154, 1125214, 2386, 734, 13654, 5,
       5422, 14, 14, 358, 5, 118, 82, 74, 7246, 22, 22, 26, 5, 14, 14, 57898, 46, 458, 7382, 794, 4406,
       5714, 674854, 46, 5, 14, 14, 22, 614, 82, 352474, 1306, 22, 5, 689306, 26, 586, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_168 :
    verifyBlock 30 382 168 24
      [14, 5, 5, 718, 1382, 194, 24286, 74, 122, 5, 209522, 14, 14, 143698, 5, 214, 254, 15454, 5, 158,
       46, 26, 94, 14, 14, 5, 5, 5, 10418, 22, 5, 46, 1618202, 274, 22, 14, 14, 13742, 1594, 5, 5, 74,
       20666, 94, 5, 26, 5, 14, 14, 53446, 82, 22, 22, 422, 29258, 5, 5, 8438, 178, 14, 14, 5, 66166,
       5, 3554, 842, 46, 3902, 866, 22, 5, 14, 14, 46, 22, 9278, 16858, 409714, 1138, 74, 39154, 86,
       274, 14, 14, 5, 1018, 706, 5, 5, 1982, 22, 22, 26, 5, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_192 :
    verifyBlock 30 382 192 24
      [14, 5, 986242, 5, 1294, 8354, 334, 5, 39374, 16574, 1618202, 14, 14, 22, 3566, 122, 94, 74, 22,
       794, 5, 26, 5, 14, 14, 1654, 3274, 1486, 974, 5, 302, 5, 82, 458, 122, 14, 14, 94, 5, 1154,
       578794, 5, 1418, 614, 878, 26, 5, 14, 14, 394, 86, 1618, 20674, 22, 5, 74, 346, 4478, 22, 14,
       14, 17774, 5, 3946, 5, 46, 218, 862, 19238, 26, 5, 14, 14, 4766, 5, 22, 22, 158, 2746, 5, 886,
       446, 5498, 14, 14, 5, 26294, 5, 5, 74, 166, 958, 1954, 22, 116882, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_216 :
    verifyBlock 30 382 216 24
      [14, 733846, 22, 298, 46, 152158, 401146, 118, 562, 6934, 85114, 14, 14, 166, 94, 46, 914, 5, 82,
       22, 22, 26, 1678, 14, 14, 5, 5, 5, 135094, 5, 5, 74, 514, 33314, 458, 14, 14, 22, 278, 19358,
       178, 1942, 22, 3134, 10174, 26, 5, 14, 14, 5, 46, 5, 149414, 794, 31606, 178, 122, 46, 422, 14,
       14, 7214, 5, 25966, 5342, 74, 1356902, 5, 49586, 26, 35954, 14, 14, 334, 358, 5, 254, 22,
       310334, 1507222, 1618202, 218, 22, 14, 14, 236294, 93778, 662, 734, 5, 5, 458, 46, 26, 5, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_240 :
    verifyBlock 30 382 240 24
      [14, 5, 514, 22, 22, 90262, 1114, 46, 94, 1366, 1618202, 14, 14, 5, 1154, 262, 5, 274, 140018,
       6626, 1077742, 22, 2038, 14, 14, 118, 22, 6362, 5, 94, 1282, 346, 394, 1454, 5, 14, 14, 254,
       85406, 194, 5, 74, 46, 22, 22, 26, 5, 14, 14, 46, 10838, 5, 63326, 20278, 3142, 298, 4006, 2606,
       1618202, 14, 14, 22, 166, 122, 514, 5, 22, 473626, 127682, 26, 5, 14, 14, 5, 502, 6514, 158,
       4258, 750502, 74, 2218, 166, 82, 14, 14, 5, 5, 5, 218, 5, 5, 794, 5, 26, 13562, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_264 :
    verifyBlock 30 382 264 24
      [14, 4222, 3518, 622, 13982, 22, 94, 5, 8546, 4798, 22, 14, 14, 5, 634, 5, 2558, 74, 5, 478, 5,
       26, 5, 14, 14, 5, 178, 22, 22, 5, 398, 1238, 626, 86, 46, 14, 14, 178, 36118, 507602, 302, 46,
       5, 386, 538, 22, 5, 14, 14, 458, 22, 5, 3802, 706, 5, 74, 5, 3022, 118, 14, 14, 282146, 5, 5,
       82, 5, 5234, 22, 22, 26, 5, 14, 14, 265894, 6914, 5, 46, 698, 5, 5, 662, 5, 5, 14, 14, 22, 5,
       46, 15178, 74, 22, 5, 9934, 26, 116062, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_288 :
    verifyBlock 30 382 288 24
      [14, 5, 86, 21542, 478, 158, 2606, 1214, 122, 5, 1618202, 14, 14, 5, 526, 298322, 15286, 302,
       346, 5, 5, 26, 446, 14, 14, 5, 46, 5, 5, 22, 1354, 74, 1618202, 46, 22, 14, 14, 194, 5, 1046,
       254, 5, 158, 41126, 1186, 26, 9206, 14, 14, 88142, 82, 22, 22, 166, 842, 1857854, 5, 331802,
       1618202, 14, 14, 1099634, 5, 2302, 934, 74, 514, 5, 46, 22, 5, 14, 14, 34366, 22, 1235746, 118,
       68246, 5, 46, 1618202, 262, 2302, 14, 14, 5, 698, 5, 261974, 766, 4054, 22, 22, 26, 94, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_312 :
    verifyBlock 30 382 312 24
      [14, 254, 5, 3518, 586, 5, 5, 74, 178, 86, 838, 14, 14, 22, 982, 122, 5, 5, 22, 94, 5, 26, 9098,
       14, 14, 46, 637766, 5, 5, 651886, 5, 934, 82, 398, 122, 14, 14, 5, 71846, 10046, 34786, 74,
       1654, 3238, 358, 26, 5, 14, 14, 19658, 274, 4198, 5, 22, 214, 82, 5, 5, 22, 14, 14, 5, 5, 298,
       285746, 5, 1466, 158, 24982, 26, 5, 14, 14, 5, 86, 22, 22, 5, 2102, 74, 1618202, 11378, 12242,
       14, 14, 346, 5, 118, 94, 12458, 10942, 526, 5, 22, 422, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_336 :
    verifyBlock 30 382 336 24
      [14, 5, 22, 533422, 158, 358, 166, 5, 458, 1966, 46, 14, 14, 94, 5878, 343078, 5, 46, 82, 22, 22,
       26, 10474, 14, 14, 166, 538, 2878, 778, 5, 5, 538, 1306, 218, 5, 14, 14, 22, 386, 194, 626414,
       191978, 22, 274, 18958, 26, 5, 14, 14, 5, 5, 1198, 46, 1126, 302, 74, 122, 5, 9866, 14, 14,
       1142, 5, 46, 514, 458, 1942, 8566, 5, 26, 125366, 14, 14, 5, 5, 5, 5, 22, 5, 5, 343762, 86, 22,
       14, 14, 3338, 94, 5, 274, 74, 178, 5, 5, 26, 334, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_30_360 :
    verifyBlock 30 382 360 22
      [14, 446, 46, 22, 22, 178, 5, 5098, 1006, 46, 1181254, 14, 14, 69922, 278, 541174, 23806, 1478,
       6598, 298, 118, 22, 5, 14, 14, 132898, 22, 15514, 36086, 158, 446, 74, 1618202, 5, 514, 14, 14,
       609578, 5, 5, 218, 386, 8678, 22, 22, 26, 143482, 14, 14, 11302, 86, 96394, 5, 1138, 1186, 46,
       1402, 5, 2174, 14, 14, 22, 757838, 122, 626, 74, 22, 5, 3134, 26, 5, 14, 14, 5, 166, 1082,
       1898878, 2458, 694, 45706, 94, 274, 82, 14, 14, 634, 5, 1574]
        = true := by decide +kernel

private theorem good_30 : Good 30 382 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 30 382 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_30_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_30_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_30_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_30_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_30_96 k j (by omega) (by omega) hj
    by_cases below_144 : k < 144
    · exact verifyBlock_sound _ _ _ _ _ block_30_120 k j (by omega) (by omega) hj
    by_cases below_168 : k < 168
    · exact verifyBlock_sound _ _ _ _ _ block_30_144 k j (by omega) (by omega) hj
    by_cases below_192 : k < 192
    · exact verifyBlock_sound _ _ _ _ _ block_30_168 k j (by omega) (by omega) hj
    by_cases below_216 : k < 216
    · exact verifyBlock_sound _ _ _ _ _ block_30_192 k j (by omega) (by omega) hj
    by_cases below_240 : k < 240
    · exact verifyBlock_sound _ _ _ _ _ block_30_216 k j (by omega) (by omega) hj
    by_cases below_264 : k < 264
    · exact verifyBlock_sound _ _ _ _ _ block_30_240 k j (by omega) (by omega) hj
    by_cases below_288 : k < 288
    · exact verifyBlock_sound _ _ _ _ _ block_30_264 k j (by omega) (by omega) hj
    by_cases below_312 : k < 312
    · exact verifyBlock_sound _ _ _ _ _ block_30_288 k j (by omega) (by omega) hj
    by_cases below_336 : k < 336
    · exact verifyBlock_sound _ _ _ _ _ block_30_312 k j (by omega) (by omega) hj
    by_cases below_360 : k < 360
    · exact verifyBlock_sound _ _ _ _ _ block_30_336 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_30_360 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_31_0 :
    verifyBlock 31 76 0 24
      [2606, 62, 62, 6, 14, 166, 34, 6, 5, 262, 218, 6, 5, 1622, 22, 6, 46, 926, 14, 6, 12146, 14,
       25154, 6, 5, 5, 280318, 6, 14, 386, 1966, 6, 482, 46, 22, 6, 34, 94, 86, 6, 158, 218, 14, 6,
       1726, 14, 5, 6, 206, 634, 58, 6, 14, 34, 22, 6, 326, 226, 5, 6, 46, 86, 16922, 6, 3158, 134, 14,
       6, 12526, 14, 34, 6, 5, 2854, 22, 6, 14, 46, 214, 6, 5578, 346, 2182, 6, 5, 914, 122, 6, 5, 998,
       14, 6, 8846, 14, 22, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_31_24 :
    verifyBlock 31 76 24 24
      [5, 3334, 94, 6, 14, 5, 25022, 6, 46, 1845122, 262, 6, 5, 24802, 5, 6, 1466, 482, 14, 6, 218, 14,
       206, 6, 146, 46, 86, 6, 14, 5, 4538, 6, 134, 5, 8038, 6, 842, 5, 22, 6, 586, 6826, 14, 6, 5, 14,
       12242, 6, 5, 58, 118, 6, 14, 462262, 2018, 6, 1438, 458, 22, 6, 5, 1642, 5, 6, 339674, 118, 14,
       6, 34, 14, 202, 6, 23918, 166, 31522, 6, 14, 2126, 22, 6, 5, 5, 2218, 6, 1202, 34, 2746, 6, 206,
       15874, 14, 6, 94, 14, 386, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_31_48 :
    verifyBlock 31 76 48 24
      [46, 5, 22, 6, 14, 5, 34, 6, 5, 302, 4138, 6, 122, 5, 86, 6, 674, 46, 14, 6, 563786, 14, 22, 6,
       58, 131914, 554, 6, 14, 94, 1214, 6, 5, 274, 218, 6, 34, 86, 1402, 6, 5, 1014694, 14, 6, 46, 14,
       1366, 6, 5, 106, 5, 6, 14, 34, 1646, 6, 178, 230158, 274, 6, 1858, 46, 22, 6, 5, 58, 14, 6, 118,
       14, 34, 6, 514, 36602, 146, 6, 14, 586, 5, 6, 326, 5, 22, 6, 5, 5, 106, 6, 46, 226, 14, 6, 5,
       14, 302, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_31_72 :
    verifyBlock 31 76 72 4
      [214, 5, 86, 6, 14, 1994, 22, 6, 5, 46, 12146, 6, 5, 3578, 458, 6]
        = true := by decide +kernel

private theorem good_31 : Good 31 76 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 31 76 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_31_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_31_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_31_48 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_31_72 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_32_0 :
    verifyBlock 32 5 0 5
      [4, 4, 4, 4, 38, 46, 6, 10, 6, 4622, 10, 26, 14, 10, 6, 458, 6, 2122, 34, 14]
        = true := by decide +kernel

private theorem good_32 : Good 32 5 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 32 5 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_32_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_33_0 :
    verifyBlock 33 29 0 24
      [206, 6, 6, 10, 346, 38, 10, 2246, 26, 10, 4822, 46, 10, 278, 44542, 2614, 14, 82, 62, 10, 22982,
       5, 10, 14, 708062, 10, 38, 206, 10, 694, 14, 2246, 106, 14, 26, 10, 2638, 1838, 10, 5, 14, 10,
       36382, 38, 10, 58, 146, 14, 46, 362, 1522, 10, 241214, 46, 10, 2246, 26, 10, 62, 82, 10, 86,
       458, 298, 14, 358, 326, 10, 122, 106, 10, 14, 54218, 10, 202, 58, 10, 38, 14, 2246, 20318, 14,
       26, 10, 5, 5, 10, 94, 14, 10, 12842, 2246, 10, 5, 46, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_33_24 :
    verifyBlock 33 29 24 5
      [178, 82, 38, 10, 622, 58, 10, 2246, 26, 10, 5, 278, 10, 202, 122, 622, 14, 5158, 472958, 10]
        = true := by decide +kernel

private theorem good_33 : Good 33 29 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 33 29 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_33_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_33_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_34_0 :
    verifyBlock 34 20 0 20
      [4, 4, 4, 4, 38, 194, 314, 6, 2326, 2602, 13646, 6, 12778, 74, 46, 6, 5, 86, 108266, 6, 58, 46,
       5, 6, 94, 5, 6782, 6, 1546, 2246, 262, 6, 86, 58, 4666, 6, 326, 10474, 334, 6, 422, 842, 38, 6,
       2066, 274, 226, 6, 195002, 74, 58, 6, 5, 2246, 1962578, 6, 46, 38, 82, 6, 6134, 4742, 274, 6,
       8674, 5, 614, 6, 1318, 1354, 146, 6, 62, 1762954, 482, 6, 38, 146, 466, 6]
        = true := by decide +kernel

private theorem good_34 : Good 34 20 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 34 20 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_34_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_35_0 :
    verifyBlock 35 48 0 24
      [62, 10, 10, 6, 22, 6, 58, 5, 1726, 22, 38, 6, 214, 6, 3334, 82, 5, 566, 502, 6, 62, 6, 5, 58,
       28738, 74, 22, 6, 178, 6, 266146, 22, 58, 3338, 5, 6, 26938, 6, 10862, 394, 62, 81218, 82, 6,
       22, 6, 38, 758, 46, 22, 5, 6, 307178, 6, 566, 24694, 1214, 5, 326, 6, 62, 6, 58, 38, 5414,
       454906, 22, 6, 2342, 6, 5, 22, 202, 5, 466, 6, 734, 6, 5, 58, 62, 3554, 38, 6, 22, 6, 122,
       213454, 58, 22, 5, 6, 46, 6, 118, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_35_24 :
    verifyBlock 35 48 24 24
      [662, 2306, 288962, 6, 62, 6, 137062, 5, 278, 58, 22, 6, 5, 6, 62066, 22, 57326, 24194, 74, 6,
       914, 6, 38, 5, 62, 326, 5, 6, 22, 6, 262, 122, 134, 22, 758, 6, 121214, 6, 526, 38, 46, 106,
       302, 6, 62, 6, 17638, 202, 58, 117874, 22, 6, 5, 6, 2578, 22, 5, 5, 38, 6, 622, 6, 422, 46, 62,
       58, 2906, 6, 22, 6, 5, 1454, 514, 22, 23102, 6, 5, 6, 58, 82, 8354, 278, 28646, 6, 46, 6, 14138,
       94, 74, 118, 22, 6, 1322, 6, 38, 22]
        = true := by decide +kernel

private theorem good_35 : Good 35 48 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 35 48 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_35_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_35_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_36_0 :
    verifyBlock 36 19 0 19
      [4, 4, 4, 4, 22, 118, 766, 146, 26, 226, 178, 62, 718, 22, 5, 34, 38, 1754, 5, 5, 83894, 834634,
       26, 62, 22, 122, 314, 5366, 926, 34, 878, 5, 26, 22, 794, 62, 298, 46, 5, 38, 68702, 146, 106,
       5, 22, 5, 26, 34, 206, 4822, 16018, 5, 38, 22, 17386, 298, 26, 218, 302, 62, 386, 34, 1202,
       2962, 22, 94, 218, 95126, 5, 262, 26, 62, 3242, 22, 2762, 38]
        = true := by decide +kernel

private theorem good_36 : Good 36 19 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 36 19 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_36_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_37_0 :
    verifyBlock 37 36 0 24
      [5, 74, 74, 6, 5, 10, 1754, 6, 5, 22, 14302, 6, 58, 5, 246182, 6, 22, 14, 1642, 6, 46, 10, 34, 6,
       1018, 5, 8146, 6, 5, 14, 218, 6, 694, 146, 10522, 6, 22, 10, 5, 6, 202, 14, 53678, 6, 5, 61414,
       4358, 6, 30578, 22, 166, 6, 34, 10, 866, 6, 22, 194, 27814, 6, 29558, 46, 6022, 6, 382, 14, 46,
       6, 566, 10, 58, 6, 2458, 218, 5, 6, 22, 14, 5, 6, 1618, 214, 1658, 6, 94, 10, 34, 6, 334, 14,
       298, 6, 538, 5, 302, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_37_24 :
    verifyBlock 37 36 24 12
      [22, 106, 1262374, 6, 63298, 10, 3734, 6, 118, 146, 5, 6, 46, 22, 262, 6, 746, 14, 5, 6, 22, 10,
       2878, 6, 5, 5, 226, 6, 58, 14, 3646, 6, 87266, 22, 376318, 6, 5, 10, 194, 6, 22, 14, 25282, 6,
       202, 146, 382, 6]
        = true := by decide +kernel

private theorem good_37 : Good 37 36 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 37 36 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_37_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_37_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_38_0 :
    verifyBlock 38 7 0 7
      [4, 4, 4, 4, 47954, 10, 6, 14, 6, 94, 10, 2374, 6238, 22, 6, 10, 6, 14, 22, 206, 158, 10, 6,
       2966, 6, 382, 10, 138778]
        = true := by decide +kernel

private theorem good_38 : Good 38 7 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 38 7 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_38_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_39_0 :
    verifyBlock 39 43 0 24
      [5, 6, 6, 5, 22, 958, 14, 34, 2186, 36854, 146, 14, 206, 166, 62, 766, 74, 586, 14, 46, 33862,
       466462, 82, 14, 18362, 458, 22, 278, 34, 22, 14, 5, 46, 5, 62, 14, 58, 34, 218, 12106, 5, 5, 14,
       346, 22, 262, 2966, 14, 674, 58, 5, 22, 166, 5, 14, 5, 106, 1094, 5, 14, 82, 70762, 34, 46, 5,
       5, 14, 122818, 358, 22, 1082, 14, 842, 5, 62, 11714, 46, 94, 14, 214, 2966, 122, 206, 14, 22,
       274, 3134, 118, 633434, 106, 14, 22, 34, 334, 58, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_39_24 :
    verifyBlock 39 43 24 19
      [194, 262, 2326, 5, 3958, 34, 14, 1018, 2966, 120334, 22, 14, 5, 22, 5, 194, 158, 358, 14, 11762,
       5, 278, 326, 14, 46, 5, 134, 4106, 22, 5, 14, 226, 1574, 134, 9406, 14, 274, 8146, 62, 34, 226,
       6502, 14, 2734, 82, 828122, 2966, 14, 94, 698, 22, 5, 58, 22, 14, 46, 146, 5, 62, 14, 34, 542,
       5, 5, 74, 58, 14, 475214, 22, 34, 2966, 14, 5, 218, 398, 22]
        = true := by decide +kernel

private theorem good_39 : Good 39 43 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 39 43 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_39_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_39_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_40_0 :
    verifyBlock 40 7 0 7
      [4, 4, 4, 4, 58, 22, 15838, 6, 14, 1966, 362, 6, 502, 14, 206, 6, 454, 614, 34, 6, 38, 46, 14, 6,
       314, 3326, 746, 6]
        = true := by decide +kernel

private theorem good_40 : Good 40 7 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 40 7 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_40_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_41_0 :
    verifyBlock 41 62 0 24
      [2866, 82, 82, 6, 22, 6, 46, 3446, 254, 538, 94, 6, 206, 6, 482, 26, 26, 30322, 458, 6, 11146, 6,
       62, 14738, 446, 34, 22, 6, 106, 6, 8518, 134, 922, 106, 22054, 6, 397682, 6, 34, 5, 302, 1286,
       26, 6, 22, 6, 5, 10702, 67282, 74, 46, 6, 381646, 6, 38, 86, 5, 5, 233666, 6, 5, 6, 36658, 26,
       26, 5, 22, 6, 34, 6, 382, 5, 166, 62, 1294, 6, 3142, 6, 109126, 46, 1042, 334, 62, 6, 22, 6, 5,
       74, 38, 34, 26, 6, 194, 6, 46, 1418]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_41_24 :
    verifyBlock 41 62 24 24
      [454, 38, 542, 6, 94, 6, 34, 3446, 5, 2426, 22, 6, 1226, 6, 5, 26, 26, 206, 5, 6, 2342, 6,
       265394, 68674, 5, 74, 5, 6, 22, 6, 38, 3446, 5, 12346, 1016546, 6, 34, 6, 106, 38, 362, 166, 26,
       6, 422, 6, 62, 5, 382, 254, 22, 6, 1858, 6, 734, 3446, 5, 34, 5, 6, 2902, 6, 65998, 26, 26, 134,
       5, 6, 22, 6, 34, 46, 1982, 38, 5, 6, 446, 6, 482, 478, 346, 1658, 4798, 6, 8698, 6, 46, 458,
       92654, 5, 22, 6, 298, 6, 5, 226]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_41_48 :
    verifyBlock 41 62 48 14
      [22634, 62, 94, 6, 34, 6, 38, 178, 165626, 118, 62, 6, 22, 6, 325246, 26, 26, 123854, 538, 6,
       4414, 6, 5, 2218, 206, 34, 134, 6, 758, 6, 382, 86, 178, 358, 22, 6, 9626, 6, 34, 74, 38, 5, 26,
       6, 106, 6, 1262, 8482, 302, 38, 5, 6, 22, 6, 632602, 766]
        = true := by decide +kernel

private theorem good_41 : Good 41 62 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 41 62 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_41_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_41_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_41_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_42_0 :
    verifyBlock 42 22 0 22
      [4, 4, 4, 4, 109966, 74, 10, 5, 122, 5, 466, 26, 10, 846254, 334, 422, 5, 22, 254974, 38, 60362,
       3446, 10, 26, 118, 46, 38, 12634, 10, 166, 202, 2798, 22, 62, 6362, 26, 274, 22, 10, 298, 218,
       82822, 204158, 19042, 10, 398, 5, 26, 3578, 5, 5, 94, 22, 898, 10, 38, 94, 22, 62, 26, 10, 746,
       38, 5, 399598, 5, 74, 1594, 122, 158, 10, 26, 22, 5, 257434, 12346, 10, 22, 5, 74, 1346, 1382,
       214, 26, 11714, 122, 10, 5]
        = true := by decide +kernel

private theorem good_42 : Good 42 22 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 42 22 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_42_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_43_0 :
    verifyBlock 43 7 0 7
      [10, 86, 86, 6, 46, 10, 57182, 6, 26, 202, 10, 6, 62, 274, 58, 6, 10, 38, 34, 6, 274, 10, 26, 6,
       2066, 70282, 10, 6]
        = true := by decide +kernel

private theorem good_43 : Good 43 7 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 43 7 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_43_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_44_0 :
    verifyBlock 44 43 0 24
      [4, 4, 4, 4, 1754, 58, 6, 394, 6, 5, 34, 14, 14, 5, 6, 926, 6, 34, 974, 5, 94, 8158, 6, 14, 6, 5,
       38, 106, 46, 141898, 6, 38, 6, 142, 5, 14, 14, 6718, 6, 5, 6, 46, 778, 5, 146, 178, 6, 14, 6,
       158, 5006, 34, 74, 166, 6, 5774, 6, 6046, 5, 14, 14, 1966898, 6, 58, 6, 7754, 6382, 38, 194, 5,
       6, 14, 6, 224122, 34, 94, 5, 5, 6, 106, 6, 34, 142, 14, 14, 382, 6, 46, 6, 122, 5, 178, 158, 5,
       6, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_44_24 :
    verifyBlock 44 43 24 19
      [6, 5, 38, 134, 71926, 1382, 6, 38, 6, 934, 5, 14, 14, 5, 6, 289766, 6, 255634, 94, 34, 46, 58,
       6, 14, 6, 5, 1663106, 5, 74, 5, 6, 2722, 6, 46, 3398, 14, 14, 178, 6, 118, 6, 4282, 34, 38, 218,
       1858, 6, 14, 6, 34, 1471066, 5, 42454, 386, 6, 5, 6, 146, 206, 14, 14, 818, 6, 55526, 6, 2062,
       46, 42002, 5, 94, 6, 14, 6, 5, 38, 12134]
        = true := by decide +kernel

private theorem good_44 : Good 44 43 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 44 43 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_44_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_44_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_45_0 :
    verifyBlock 45 5 0 5
      [26, 6, 6, 14, 254, 34, 14, 38, 118, 58, 19634, 26, 422, 14, 58, 13402, 14, 94, 106, 38]
        = true := by decide +kernel

private theorem good_45 : Good 45 5 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 45 5 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_45_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_46_0 :
    verifyBlock 46 17 0 17
      [4, 4, 4, 4, 5, 358, 38, 6, 26, 2062, 131078, 6, 14, 22, 5, 6, 38, 34, 22, 6, 166, 74, 134, 6,
       14, 26, 181046, 6, 82, 178, 38, 6, 86, 5, 26, 6, 14, 298, 13954, 6, 38, 1718, 139618, 6, 2602,
       5, 34, 6, 14, 1894, 194, 6, 12202, 22, 38, 6, 26, 74, 22, 6, 14, 302, 214, 6, 38, 1486, 709558,
       6]
        = true := by decide +kernel

private theorem good_46 : Good 46 17 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 46 17 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_46_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_47_0 :
    verifyBlock 47 23 0 23
      [6, 94, 94, 10, 10, 5, 6, 74, 6, 10, 5, 415358, 1646, 58, 6, 22, 6, 166886, 326, 10, 10, 5, 6,
       14, 6, 10, 386, 674, 82, 142, 6, 74, 6, 14, 21002, 10, 10, 5, 6, 5, 6, 10, 5, 74, 1766, 5, 6,
       14, 6, 5, 778, 10, 10, 25442, 6, 22, 6, 10, 58, 5, 1954, 5, 6, 367382, 6, 74618, 38, 10, 10, 38,
       6, 14, 6, 10, 5, 22, 22, 5, 6, 74, 6, 14, 698, 10, 10, 802, 6, 5, 6, 10, 146, 74]
        = true := by decide +kernel

private theorem good_47 : Good 47 23 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 47 23 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_47_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_48_0 :
    verifyBlock 48 44 0 24
      [4, 4, 4, 4, 302, 22, 34, 10, 13466, 718, 5, 62, 58, 10, 22, 170894, 274, 34778, 17858, 26, 5,
       202, 38, 10, 818, 22, 614, 2818, 278, 10, 62, 26, 5, 5, 22, 5, 34, 38, 1738042, 10, 86, 5, 1186,
       26, 82, 10, 15578, 218, 7466, 46, 398, 794, 458, 34, 22, 10, 38, 254, 478, 5, 5, 10, 106,
       761246, 1138, 22, 21718, 26, 734, 62, 34, 10, 514, 214, 22, 38, 134, 10, 202, 26, 10786, 3394,
       26294, 86, 146, 22, 5, 10, 62, 5, 358, 26, 5, 10, 22, 116338]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_48_24 :
    verifyBlock 48 44 24 20
      [5, 166, 3622, 1234, 34, 74, 11906, 10, 61342, 22, 158, 1214, 1653994, 10, 17734, 422, 178, 118,
       22, 26, 1006, 34, 566, 10, 262, 5, 278, 297898, 58, 10, 82, 26, 38, 5, 5, 62, 5, 172738, 22, 10,
       422, 46, 4762, 26, 5, 10, 386, 58, 842, 22, 4502, 38, 1838, 74, 62, 10, 5, 206, 22, 106, 206,
       10, 146, 5, 17858, 5, 818, 26, 34, 22, 38, 10, 10834, 5, 166, 334, 482674, 10, 22, 26]
        = true := by decide +kernel

private theorem good_48 : Good 48 44 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 48 44 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_48_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_48_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_49_0 :
    verifyBlock 49 52 0 24
      [8546, 14, 14, 6, 34, 668974, 3602, 6, 36626, 146, 262, 6, 122, 22, 5, 6, 94, 62, 22, 6, 58, 26,
       34, 6, 134, 74, 93838, 6, 1418, 5, 5, 6, 2906, 22, 22982, 6, 34, 5, 22, 6, 1982, 5, 158, 6, 118,
       26, 5, 6, 58, 1045082, 5, 6, 358, 22, 34, 6, 1282, 146, 22, 6, 542, 74, 241442, 6, 166, 94, 878,
       6, 34, 26, 11146, 6, 5, 22, 122, 6, 58, 62, 22, 6, 5, 634, 46, 6, 1522, 17722, 34, 6, 5, 5, 5,
       6, 802, 22, 5, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_49_24 :
    verifyBlock 49 52 24 24
      [5, 74, 22, 6, 34, 54914, 27518, 6, 58, 146, 5, 6, 62, 346, 5, 6, 3166, 22, 5, 6, 202, 26, 22, 6,
       516634, 1514, 5, 6, 5, 178, 46, 6, 5, 1114, 4798, 6, 34, 22, 5, 6, 2174, 62, 22, 6, 838, 26,
       536006, 6, 12514, 69826, 172682, 6, 1718, 166, 34, 6, 24578, 22, 2458, 6, 134, 94, 22, 6, 58,
       42314, 1774, 6, 34, 26, 1154, 6, 62, 74, 46, 6, 12722, 22, 214, 6, 12554, 206, 22, 6, 1046, 5,
       34, 6, 5, 7246, 206, 6, 58, 26, 5, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_49_48 :
    verifyBlock 49 52 48 4
      [5, 22, 122, 6, 34, 62, 22, 6, 94, 146, 7274, 6, 2186, 74, 47438, 6]
        = true := by decide +kernel

private theorem good_49 : Good 49 52 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 49 52 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_49_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_49_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_49_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_50_0 :
    verifyBlock 50 137 0 24
      [4, 4, 4, 4, 62, 482, 6, 5102, 6, 5, 5, 5, 22, 554, 6, 26, 6, 22, 5, 5102, 58, 326, 6, 302, 6,
       122834, 106, 449518, 5, 526, 6, 142, 6, 5, 22, 2446, 382, 26, 6, 22, 6, 58, 5, 5102, 26, 466, 6,
       62, 6, 626, 274, 23234, 22, 818, 6, 118, 6, 22, 5, 10294, 235546, 134, 6, 26, 6, 106, 46, 1306,
       514, 334, 6, 538, 6, 17678, 22, 5, 94702, 278, 6, 22, 6, 46, 74, 1718, 221194, 26, 6, 514, 6,
       49814, 446, 4474, 22, 5, 6, 206]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_50_24 :
    verifyBlock 50 137 24 24
      [6, 22, 5, 58, 202, 5, 6, 5102, 6, 6038, 13942, 62, 5, 18442, 6, 26, 6, 66914, 22, 5102, 362,
       19846, 6, 22, 6, 5, 5, 302, 62, 46, 6, 1942, 6, 9566, 2386, 5, 22, 26, 6, 5, 6, 22, 5, 5102, 26,
       214, 6, 3418, 6, 5, 1646, 5, 118, 190186, 6, 922, 6, 58, 22, 218, 146, 3314, 6, 22, 6, 693002,
       166, 5102, 5, 12538, 6, 62, 6, 46, 2578, 106, 22, 358, 6, 5102, 6, 22, 706, 3086, 400066, 26, 6,
       5, 6, 5, 274, 382, 26, 1454, 6, 1033174]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_50_48 :
    verifyBlock 50 137 48 24
      [6, 5, 22, 134, 5, 5, 6, 22, 6, 2566, 698, 117574, 886, 626, 6, 26, 6, 35018, 43606, 58, 22, 46,
       6, 5, 6, 22, 874282, 1318, 326, 33622, 6, 302, 6, 94, 74, 62, 7538, 26, 6, 5, 6, 5, 22, 5102,
       26, 5, 6, 22, 6, 105134, 46, 886, 58, 734, 6, 482, 6, 576398, 94, 9094, 22, 158, 6, 26, 6, 22,
       179698, 362, 298, 842, 6, 166, 6, 58, 118, 486182, 5, 5, 6, 5102, 6, 106, 22, 5, 334, 26, 6, 22,
       6, 5, 5, 5102, 26, 5, 6, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_50_72 :
    verifyBlock 50 137 72 24
      [6, 5, 5, 454, 22, 5, 6, 5102, 6, 22, 746, 206, 146, 46, 6, 26, 6, 2558, 5, 5102, 1642, 398, 6,
       142, 6, 22354, 22, 12686, 19702, 94, 6, 22, 6, 1642, 274, 58, 166, 26, 6, 5, 6, 2642, 46, 5102,
       22, 394, 6, 5, 6, 22, 458, 535498, 1138, 514, 6, 614, 6, 46, 20626, 62, 478, 298, 6, 26, 6, 5,
       22, 214, 58, 5, 6, 22, 6, 626, 148978, 1906, 62, 2518, 6, 766, 6, 218, 74, 1635682, 22, 26, 6,
       85282, 6, 22, 7346, 106, 26, 5, 6, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_50_96 :
    verifyBlock 50 137 96 24
      [6, 5, 5, 5, 5, 46, 6, 5102, 6, 998, 22, 138038, 6338, 1774, 6, 22, 6, 118, 5, 5102, 958, 1318,
       6, 62, 6, 94, 5, 5, 22, 4262, 6, 662, 6, 22, 46, 5, 6178, 26, 6, 302, 6, 166, 838, 5098, 26, 5,
       6, 2234, 6, 46, 22, 58, 1822, 5414, 6, 22, 6, 346, 106, 14242, 146, 2462, 6, 26, 6, 5, 5, 142,
       22, 5, 6, 5, 6, 22, 274, 134, 346, 1186, 6, 818, 6, 621118, 1502, 62, 58, 26, 6, 5, 6, 63398,
       22, 5102, 26, 46, 6, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_50_120 :
    verifyBlock 50 137 120 17
      [6, 106, 998, 5, 62, 482, 6, 758, 6, 58, 166, 1706, 22, 5, 6, 26, 6, 22, 118, 5102, 202, 94, 6,
       206, 6, 5, 46, 5, 5, 466, 6, 1382, 6, 194998, 22, 2518, 961018, 26, 6, 22, 6, 46, 1602578, 302,
       26, 5, 6, 62, 6, 5, 10046, 358, 22, 121078, 6, 5102, 6, 22, 369134, 12902, 5, 19574, 6, 26, 6,
       5, 326, 58]
        = true := by decide +kernel

private theorem good_50 : Good 50 137 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 50 137 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_50_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_50_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_50_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_50_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_50_96 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_50_120 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_51_0 :
    verifyBlock 51 103 0 24
      [14, 6, 6, 5, 422, 866, 46, 62, 5102, 5, 5, 14, 14, 134, 454, 5, 62, 22, 5, 580766, 38, 46, 22,
       14, 14, 482, 1538, 226, 4198, 5, 86, 3622, 362, 38, 927286, 14, 14, 94, 118, 22, 22, 458, 5,
       274, 1138, 898, 94, 14, 14, 5, 5, 278, 122, 5, 4478, 346, 86, 22, 38, 14, 14, 118, 22, 202, 5,
       5594, 106, 46, 5, 21782, 5102, 14, 14, 298, 214, 5, 62, 974, 6614, 22, 22, 1045886, 5, 14, 14,
       5, 86, 3946, 34994, 1538, 5, 292442, 38, 526, 46, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_51_24 :
    verifyBlock 51 103 24 24
      [14, 22, 13198, 6374, 11498, 106, 22, 478, 5102, 38, 5, 14, 14, 46, 5, 1754, 86, 866, 5, 262, 5,
       5, 5102, 14, 14, 5, 39154, 5, 5, 5042, 346, 62, 5102, 94, 38, 14, 14, 626, 1814, 736058, 46, 22,
       94, 454, 1018, 73838, 22, 14, 14, 5, 5, 134, 5, 5, 5, 1169926, 746, 1382, 118, 14, 14, 72134,
       1142, 22, 22, 5, 890542, 8266, 38, 262, 4954, 14, 14, 9038, 5, 478, 5, 5, 122, 178, 202, 22,
       84646, 14, 14, 166, 22, 765766, 5, 974, 106646, 62, 218, 5, 4594, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_51_48 :
    verifyBlock 51 103 48 24
      [14, 5, 166, 18314, 62, 46, 86, 22, 22, 5, 38, 14, 14, 13418, 5, 106, 69002, 206, 5, 5, 878,
       195854, 5102, 14, 14, 22, 178, 262, 2078, 94, 22, 122, 46, 5, 398, 14, 14, 5, 94, 5714, 274,
       19678, 5, 2174, 38, 422, 1618, 14, 14, 9278, 5, 46, 38546, 1382, 620174, 62, 5102, 38, 9754, 14,
       14, 17146, 86, 9094, 62, 22, 562, 5, 953182, 202, 22, 14, 14, 16474, 1306, 1142, 345038, 262,
       46, 898, 362, 982, 38, 14, 14, 134, 1346, 22, 22, 9286, 542, 5, 214, 46, 5102, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_51_72 :
    verifyBlock 51 103 72 24
      [14, 542, 2942, 394, 122, 118, 5, 1346, 898, 22, 346, 14, 14, 5, 22, 778, 5, 18842, 107306, 62,
       38, 106, 86, 14, 14, 94, 178726, 804598, 62, 13274, 412162, 22, 22, 38, 94, 14, 14, 447938,
       8146, 278, 482, 866, 57394, 46, 5, 261094, 314, 14, 14, 22, 1283686, 11602, 5, 122, 22, 626,
       5102, 166, 38, 14, 14, 178, 309646, 5, 4766, 92294, 5, 5, 5, 214, 46, 14, 14, 226, 36758, 718,
       23882, 643922, 86, 62, 1466, 5, 202766, 14, 14, 46, 2246, 478, 62, 22, 202, 158, 38, 1294, 22,
       14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_51_96 :
    verifyBlock 51 103 96 7
      [14, 1138, 118, 5, 263414, 3986, 81806, 118714, 86, 38, 362, 14, 14, 36238, 5, 22, 22, 974, 3646,
       5, 848242, 94, 218, 14, 14, 118, 514, 134]
        = true := by decide +kernel

private theorem good_51 : Good 51 103 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 51 103 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_51_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_51_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_51_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_51_72 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_51_96 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_52_0 :
    verifyBlock 52 2 0 2
      [4, 4, 4, 4, 22, 14, 10, 6]
        = true := by decide +kernel

private theorem good_52 : Good 52 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 52 2 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_52_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_53_0 :
    verifyBlock 53 5 0 5
      [6, 106, 106, 10, 4714, 134, 6, 14, 6, 10, 398, 38, 10, 178, 6, 38534, 6, 34, 94, 10]
        = true := by decide +kernel

private theorem good_53 : Good 53 5 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 53 5 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_53_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_54_0 :
    verifyBlock 54 49 0 24
      [4, 4, 4, 4, 346, 466, 46, 1174, 14, 4282, 5, 5942, 2722, 14, 622, 46, 1906, 26, 274, 34, 38,
       302, 14, 1318, 2942, 5, 26, 14, 2402, 526, 18682, 5, 14, 38, 116462, 5942, 882458, 14, 5, 218,
       226, 4442, 5, 26, 3902, 5, 14, 5426, 26, 34, 46, 14, 3394, 13742, 5, 36578, 14, 4934, 74, 46, 5,
       14, 166, 2446, 41326, 26, 5294, 5186, 18082, 38, 14, 86, 614, 74, 26, 14, 15178, 118, 5, 245402,
       14, 838, 5, 34, 5, 14, 5, 5, 3446, 300442, 34, 26, 38, 5, 14, 5942]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_54_24 :
    verifyBlock 54 49 24 24
      [26, 67154, 5, 14, 182198, 5, 9862, 46, 14, 38, 118, 5942, 538, 14, 5, 3482, 4846, 26, 1486,
       2426, 3046, 7754, 14, 134, 34, 122, 26, 14, 82, 1080242, 279842, 86, 14, 57626, 758, 5942, 178,
       14, 15838, 94, 5, 1934, 46, 26, 1262, 38, 14, 422, 26, 20666, 206, 14, 14414, 206, 94, 1114, 14,
       166, 34, 82, 838, 14, 134, 1234, 1078678, 26, 5, 346, 38, 71846, 14, 778, 4546, 214, 26, 14, 5,
       274478, 2854, 120502, 14, 34, 346, 2078, 89906, 14, 46, 86, 34, 5, 5, 26, 334, 5, 14, 46]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_54_48 :
    verifyBlock 54 49 48 1
      [26, 1346, 65218, 14]
        = true := by decide +kernel

private theorem good_54 : Good 54 49 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 54 49 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_54_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_54_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_54_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_55_0 :
    verifyBlock 55 31 0 24
      [46, 10, 10, 6, 140398, 38, 5, 6, 5942, 5, 38, 6, 92546, 206, 1658, 6, 1082, 4742, 5, 6, 202,
       458, 5942, 6, 5, 46, 5, 6, 794, 106, 326, 6, 778, 734, 614, 6, 62, 218, 86, 6, 1710854, 38, 5,
       6, 46, 718, 38, 6, 634, 1478, 542, 6, 206, 5, 5, 6, 5942, 94, 58, 6, 12326, 58, 4442, 6, 32278,
       5, 74, 6, 20782, 46, 5942, 6, 146, 5, 334, 6, 62794, 38, 526, 6, 5942, 326, 38, 6, 1894, 5, 358,
       6, 46, 262, 274, 6, 94, 1114, 106, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_55_24 :
    verifyBlock 55 31 24 7
      [5, 166, 62, 6, 5, 16574, 13934, 6, 458, 12182, 262, 6, 146, 74, 5, 6, 58, 38, 5, 6, 5, 346, 38,
       6, 86, 254, 7822, 6]
        = true := by decide +kernel

private theorem good_55 : Good 55 31 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 55 31 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_55_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_55_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_56_0 :
    verifyBlock 56 10 0 10
      [4, 4, 4, 4, 5, 6, 1262, 87994, 34, 458, 46, 6, 5, 6, 58, 178, 82, 5, 15178, 6, 218, 6, 5, 62, 5,
       86, 142, 6, 502, 6, 134, 226, 1766, 20362, 8266, 6, 94, 6, 5, 5]
        = true := by decide +kernel

private theorem good_56 : Good 56 10 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 56 10 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_56_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_57_0 :
    verifyBlock 57 30 0 24
      [94, 6, 6, 118, 1930846, 22, 10, 158, 5, 454, 7054, 15518, 10, 5, 214, 5, 556058, 74, 778, 5,
       166, 586, 10, 34, 34, 46, 74, 22, 10, 17722, 740882, 280474, 69878, 934, 5, 5, 5, 5, 10, 5,
       1822, 5, 3758, 2234, 10, 22, 6718, 5, 3046, 794, 38426, 262, 3518, 34, 10, 2362, 466, 158, 34,
       566, 10, 146, 103498, 1262, 134, 5, 9098, 22, 21766, 878, 10, 46, 207626, 94, 46, 526, 10, 5,
       6686, 2182, 5, 9602, 86, 1214, 2402, 22, 10, 34, 34, 1354, 394, 74, 10, 302, 94, 14786]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_57_24 :
    verifyBlock 57 30 24 6
      [74, 12494, 106, 146, 1718, 334, 10, 16778, 478, 422, 5, 22, 10, 1294, 622, 158, 744262, 46,
       10238, 25918, 46, 34, 10, 118]
        = true := by decide +kernel

private theorem good_57 : Good 57 30 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 57 30 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_57_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_57_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_58_0 :
    verifyBlock 58 5 0 5
      [4, 4, 4, 4, 562, 3086, 10, 6, 6074, 10, 14, 6, 10, 2122, 2326, 6, 6614, 226, 8882, 6]
        = true := by decide +kernel

private theorem good_58 : Good 58 5 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 58 5 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_58_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_59_0 :
    verifyBlock 59 25 0 24
      [6, 118, 118, 74, 194, 46, 6, 14, 6, 718, 74, 38, 13918, 5, 6, 22, 6, 14, 207302, 5, 38, 34, 6,
       62, 6, 166, 142838, 5, 26, 1576306, 6, 14, 6, 19486, 166, 22, 429262, 26, 6, 34, 6, 14, 40694,
       866, 94, 38, 6, 746, 6, 46, 274, 1822, 233578, 34, 6, 14, 6, 446, 38, 7082, 146, 4126, 6, 26, 6,
       14, 158638, 194, 5, 142, 6, 34, 6, 74, 5, 22, 26, 56222, 6, 14, 6, 106, 5, 38, 5, 26, 6, 223562,
       6, 14, 5, 5, 38, 46, 6, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_59_24 :
    verifyBlock 59 25 24 1
      [6, 526, 446, 49354]
        = true := by decide +kernel

private theorem good_59 : Good 59 25 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 59 25 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_59_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_59_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_60_0 :
    verifyBlock 60 25 0 24
      [4, 4, 4, 4, 62, 38, 14, 1094, 7082, 789622, 1245058, 14, 5, 5, 3274, 422, 46, 1966, 14, 22, 34,
       254, 3242, 14, 51994, 1345738, 62, 5, 1186118, 58, 14, 206, 7082, 5, 5, 14, 298, 4502, 34, 22,
       270638, 838, 14, 38, 62, 134, 178, 14, 1543306, 82234, 1421734, 5, 34, 82, 14, 5, 2798, 58258,
       226, 14, 5, 86, 46, 51542, 86, 46, 14, 5, 106, 4166, 34, 14, 38, 7394, 681082, 94, 166, 38, 14,
       22, 458, 273382, 5, 14, 34, 51334, 1654, 58, 94, 2638, 14, 5, 58, 662, 7082, 14]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_60_24 :
    verifyBlock 60 25 24 1
      [5, 270698, 53566, 22]
        = true := by decide +kernel

private theorem good_60 : Good 60 25 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 60 25 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_60_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_60_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_61_0 :
    verifyBlock 61 49 0 24
      [22, 122, 122, 6, 61186, 746, 214, 6, 14, 22, 800614, 6, 5, 14, 46, 6, 94, 14374, 202, 6, 308174,
       118, 14, 6, 34, 279094, 38, 6, 5, 5, 458, 6, 14, 2762, 5, 6, 5, 14, 484138, 6, 22, 5, 82, 6,
       927838, 118238, 14, 6, 58, 22, 5, 6, 5, 34, 5, 6, 14, 158, 34, 6, 478, 14, 22, 6, 5, 454, 178,
       6, 914, 5, 14, 6, 5, 214, 106, 6, 5458, 58, 1568818, 6, 14, 5, 326, 6, 778, 14, 5, 6, 34, 22, 5,
       6, 5, 614, 14, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_61_24 :
    verifyBlock 61 49 24 24
      [94778, 5, 38, 6, 15146, 203026, 22, 6, 14, 482, 58, 6, 94, 14, 5, 6, 134, 2218, 118, 6, 5, 34,
       14, 6, 22, 177614, 34, 6, 1546, 74, 2122, 6, 14, 22, 19678, 6, 75622, 14, 38, 6, 5, 46, 8002, 6,
       74, 4054, 14, 6, 46, 574466, 2078, 6, 5758, 7318, 718, 6, 14, 118798, 6722, 6, 5, 14, 2126, 6,
       22, 158, 5, 6, 4178, 2102, 14, 6, 2246, 22, 38, 6, 166, 2234, 346378, 6, 14, 76642, 499078, 6,
       9886, 14, 22, 6, 746, 146038, 34, 6, 5, 58, 14, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_61_48 :
    verifyBlock 61 49 48 1
      [274, 109202, 5, 6]
        = true := by decide +kernel

private theorem good_61 : Good 61 49 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 61 49 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_61_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_61_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_61_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_62_0 :
    verifyBlock 62 10 0 10
      [4, 4, 4, 4, 94, 6, 10, 5, 382, 38, 29542, 6, 10, 6, 1768502, 5, 1714, 58, 5, 6, 922, 6, 10,
       7814, 8518, 5, 58, 6, 10, 6, 34, 178, 38, 34, 1126, 6, 82, 6, 10, 5]
        = true := by decide +kernel

private theorem good_62 : Good 62 10 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 62 10 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_62_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_63_0 :
    verifyBlock 63 72 0 24
      [5, 6, 6, 22, 22, 158, 58, 10, 202, 46, 6158, 38, 122, 10, 542, 166, 1654, 5602, 1207282, 5, 94,
       22, 4882, 10, 4078, 5, 22, 718, 1695986, 10, 1522, 1202, 58, 134, 86, 206, 5, 81398, 5, 10, 118,
       298, 82, 22, 22, 10, 2614, 38, 458, 398, 302, 5, 802, 18934, 135766, 10, 34, 86, 226, 118, 158,
       10, 58, 2138, 398, 326, 22, 914, 46, 5, 30722, 10, 5, 94, 134, 5, 166, 10, 1214942, 5, 1954,
       242458, 5, 22, 22, 6782, 74078, 10, 58, 5102, 34, 478, 5, 10, 5, 818]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_63_24 :
    verifyBlock 63 72 24 24
      [5, 46, 2062, 3494, 5, 22, 694, 10, 502, 1473778, 22, 364022, 398, 10, 614, 82, 94, 554, 46,
       7466, 86, 142, 58, 10, 34, 514, 5, 22, 22, 10, 1382, 5, 111698, 394, 5, 7418, 35822, 5, 122, 10,
       410126, 362, 5, 5, 214, 10, 14666, 46, 58, 2594, 22, 29594, 16726, 7094, 792754, 10, 398, 37046,
       34, 38, 46, 10, 5, 5, 5, 5, 1882, 22, 22, 94, 14078, 10, 226, 5, 103718, 1622, 5, 10, 58, 118,
       3158, 5, 586, 166, 274, 22, 8054, 10, 34, 46, 22, 5, 5, 10, 47074, 38]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_63_48 :
    verifyBlock 63 72 48 24
      [5, 85334, 1766, 1418, 362, 5, 29182, 10, 58, 3578, 46, 22, 22, 10, 827306, 93538, 1966, 5, 202,
       84814, 1046, 104758, 1822, 10, 1940894, 838, 34, 8594, 314, 10, 5, 2218, 566, 86, 22, 38, 5, 5,
       58, 10, 5, 152962, 66382, 1214, 5, 10, 5, 206, 166, 1454542, 480574, 22, 22, 2098, 1447442, 10,
       34, 314, 274, 67154, 122, 10, 446, 5, 58, 94, 18406, 142, 44266, 22, 88142, 10, 5, 887318, 22,
       382, 5, 10, 206, 82, 118, 46, 50494, 25178, 651998, 2174, 5, 10, 82, 5, 34, 22, 22, 10, 58, 5]
        = true := by decide +kernel

private theorem good_63 : Good 63 72 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 63 72 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_63_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_63_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_63_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_64_0 :
    verifyBlock 64 50 0 24
      [4, 4, 4, 4, 5, 62, 254, 6, 6326, 142, 58, 6, 5, 394, 5, 6, 866, 10522, 5, 6, 5, 7838, 173146, 6,
       4322, 58, 5, 6, 1322, 74, 862, 6, 11602, 12758, 46, 6, 58, 334, 142, 6, 5, 46, 866, 6, 118, 62,
       5, 6, 4622, 18254, 274, 6, 6782, 74, 134, 6, 13474, 118, 1874462, 6, 5, 5, 254, 6, 422, 62, 58,
       6, 5, 3446, 29266, 6, 5, 1514, 11486, 6, 2474, 74, 46, 6, 5, 58, 5, 6, 17338, 46, 5, 6, 1040678,
       5, 254, 6, 58, 5, 346, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_64_24 :
    verifyBlock 64 50 24 24
      [5, 5294, 134, 6, 12158, 74, 358, 6, 16382, 62, 334142, 6, 5, 2942, 5, 6, 458, 5, 466, 6, 274,
       382, 254, 6, 5, 94, 46, 6, 5, 62, 3622, 6, 5, 46, 22786, 6, 5, 914, 166, 6, 446, 58, 866, 6, 5,
       32738, 134, 6, 5, 62, 254, 6, 58, 74, 6002, 6, 1334042, 698, 1174, 6, 16382, 37894, 202822, 6,
       118, 46666, 5, 6, 5, 62, 46, 6, 11738, 106, 5, 6, 586, 46, 254, 6, 45142, 5, 58, 6, 5, 862, 5,
       6, 94, 62, 134, 6, 1042, 446, 458, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_64_48 :
    verifyBlock 64 50 48 2
      [5, 58, 5, 6, 734, 74, 5, 6]
        = true := by decide +kernel

private theorem good_64 : Good 64 50 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 64 50 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_64_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_64_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_64_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_65_0 :
    verifyBlock 65 13 0 13
      [6, 10, 10, 170626, 101818, 29306, 6, 245926, 6, 5, 178, 14, 14, 12538, 6, 74, 6, 7642, 34, 5,
       46142, 7342, 6, 14, 6, 502, 17294, 178, 466, 34, 6, 46, 6, 5, 274, 14, 14, 5, 6, 84718, 6, 62,
       134, 5, 514, 6518, 6, 14, 6, 74, 62, 4678]
        = true := by decide +kernel

private theorem good_65 : Good 65 13 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 65 13 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_65_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_66_0 :
    verifyBlock 66 4 0 4
      [4, 4, 4, 4, 14, 58, 1262, 3134, 38, 74, 2638, 14, 314, 38, 4126, 2722]
        = true := by decide +kernel

private theorem good_66 : Good 66 4 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 66 4 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_66_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_67_0 :
    verifyBlock 67 7 0 7
      [106, 134, 134, 6, 10, 26066, 14, 6, 142, 10, 38, 6, 88142, 433582, 10, 6, 426134, 1466, 14, 6,
       10, 4918, 46, 6, 727366, 10, 166, 6]
        = true := by decide +kernel

private theorem good_67 : Good 67 7 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 67 7 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_67_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_68_0 :
    verifyBlock 68 6 0 6
      [4, 4, 4, 4, 10, 6, 302, 14, 113362, 3518, 8894, 6, 22, 6, 10, 254, 591806, 14, 298, 6, 10, 6,
       58, 326]
        = true := by decide +kernel

private theorem good_68 : Good 68 6 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 68 6 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_68_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_0 :
    verifyBlock 69 281 0 24
      [74, 6, 6, 142, 346, 262, 26, 9662, 5, 12134, 22, 5, 86, 5, 758, 1046, 26, 22, 194, 214, 5, 382,
       21334, 842, 76022, 158, 1202, 5, 5, 58, 22, 9662, 3238, 5, 561842, 62, 394, 22, 3802, 839374,
       26, 118, 95894, 86, 58, 2594, 974, 4358, 386, 96358, 22, 106, 62, 41542, 26, 5374, 4058, 22, 5,
       122, 82, 3194, 307526, 94, 26, 218, 142, 74, 31322, 1502, 22, 82, 336134, 121466, 74, 278, 5,
       22, 26, 158, 194, 898, 1842182, 125602, 48746, 58502, 10666, 58, 26, 17786, 22, 9662, 3446, 458,
       394, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_24 :
    verifyBlock 69 281 24 24
      [206, 22, 86, 665902, 5, 5, 26, 106, 274, 538, 278, 14486, 118, 262, 22, 1865302, 26, 530806,
       386, 9662, 863662, 22, 5, 134, 758, 166, 1954, 4562, 303626, 86, 26, 9662, 5, 158, 22, 67502, 5,
       958, 1454, 5, 26, 22, 3566, 122, 178, 58, 82, 29182, 74, 5, 194, 8102, 394, 82, 22, 514, 5, 94,
       5, 62, 58, 22, 5, 118, 26, 51122, 30298, 262, 326, 5, 206, 5, 207146, 5, 22, 2258, 62, 382, 26,
       4106, 386, 22, 5, 5, 86, 1186, 10966, 158, 26, 48394, 166714, 326, 5, 5, 22, 21946]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_48 :
    verifyBlock 69 281 48 24
      [362, 4258, 5, 626, 5, 22, 26, 58, 254, 362, 214238, 1138, 142, 421678, 394, 106, 26, 1418, 22,
       74, 34246, 262, 58, 62, 118366, 22, 74, 122, 82, 5, 26, 9662, 5, 4126, 118, 1154, 166, 254, 22,
       82, 26, 158, 5602, 5794, 5, 22, 5, 24958, 5, 5, 274, 5, 5, 5, 26, 94, 751574, 134, 22, 1149398,
       248734, 58, 94, 103538, 26, 22, 13766, 106, 394, 7318, 555026, 5, 5, 5, 86, 262, 58, 5, 22,
       9662, 842, 118, 194, 62, 314, 22, 5, 56986, 26, 74, 26098, 142, 1214, 166, 5, 158]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_72 :
    verifyBlock 69 281 72 24
      [74, 9166, 22, 5, 62, 86, 26, 8962, 5, 22, 1154, 122, 328582, 842, 82, 1438, 26, 13418, 1858,
       526, 762638, 82, 22, 58, 49222, 5, 9578, 5, 178, 22, 26, 346, 514, 168446, 8306, 5, 5, 382, 58,
       5, 26, 684842, 22, 9662, 355022, 5, 58042, 62, 194, 22, 5, 20686, 118, 5, 26, 9662, 94, 5, 142,
       878, 86, 5, 22, 278, 26, 5, 1822, 74, 106534, 22, 419618, 1492462, 218, 23918, 74, 106, 422, 58,
       26, 302, 206, 2594, 22, 262, 394, 358, 209578, 5, 26, 22, 5, 86, 58, 395294, 214, 134]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_96 :
    verifyBlock 69 281 96 24
      [8506, 145814, 1042, 16526, 454, 6506, 22, 82, 166, 422, 5, 62, 160478, 22, 5, 3994, 26, 382,
       194, 5686, 5, 5, 178, 5, 5, 2798, 22, 2858, 62, 5, 26, 106, 40958, 22, 5, 562, 2866, 142, 28354,
       58, 26, 74, 5, 7022, 159886, 22874, 22, 94, 74, 922, 86, 5, 5, 22, 26, 9662, 5, 158, 302, 214,
       536086, 24478, 758, 998, 26, 166, 22, 9662, 254, 100574, 1682518, 62, 5, 22, 118, 122, 5, 86,
       26, 1354, 194, 4786, 5, 106, 3086, 82, 22, 4702, 26, 5, 5, 262, 67514, 22, 914, 634]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_120 :
    verifyBlock 69 281 120 24
      [1828922, 254, 5, 5, 142, 5, 26, 614, 326, 5998, 22, 5, 58, 11582, 1822, 158, 26, 22, 386, 74,
       886, 5, 5, 5, 206, 118, 74, 8266, 322066, 5, 22, 326, 5, 134, 274, 62, 86, 22, 2342, 106, 26,
       94, 5, 398, 5, 262, 1594, 6662, 94, 66446, 22, 11614, 62, 63334, 26, 58, 34586, 22, 67622, 122,
       82, 16462, 394, 5, 26, 158, 5, 86, 5, 1774, 22, 82, 758, 382, 362, 5, 166, 22, 26, 9662, 386,
       1814, 1615414, 142, 8894, 5, 172022, 10078, 26, 74, 22, 106, 118, 1618, 206, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_144 :
    verifyBlock 69 281 144 24
      [74, 22, 218, 262, 95182, 5, 26, 842, 482, 5, 1522, 706, 240826, 58, 22, 2186, 26, 5, 214, 2974,
       334, 22, 922, 158, 358, 3142, 86, 1018, 58, 5, 26, 482, 5, 5, 22, 1942, 5114, 166, 5, 94, 26,
       22, 1726, 122, 222986, 5, 82, 106, 1202, 207406, 142, 278, 19258, 82, 22, 9662, 3758, 5, 1766,
       62, 6458, 22, 5, 1306, 26, 5, 3826, 74, 1402, 5594, 5, 58, 274, 158, 22, 5, 62, 5, 26, 214, 5,
       22, 194, 5, 5, 346, 58, 4874, 26, 130814, 5, 302, 178, 11642, 22, 5854]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_168 :
    verifyBlock 69 281 168 24
      [1306, 14002, 5, 106, 1198, 22, 26, 9662, 458, 314, 5, 262, 86, 5, 1238, 5, 26, 734, 22, 9662,
       346, 2594, 5, 62, 59854, 22, 5534, 122, 82, 58, 26, 158, 254, 94, 5, 290278, 394, 5, 22, 82, 26,
       74, 5, 86, 58, 22, 5, 5, 74, 5, 5, 5, 9446, 10018, 26, 106, 16934, 20446, 22, 358, 6158, 254,
       41966, 521722, 26, 22, 5, 5242, 5942, 446, 302, 4574, 4622, 2878, 8354, 5, 5, 43346, 22, 9662,
       4054, 158, 386, 62, 77306, 22, 178, 58, 26, 1646, 5, 9662, 142, 5, 394, 42286]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_192 :
    verifyBlock 69 281 192 24
      [758, 5, 22, 1138, 62, 9298, 26, 9662, 206, 22, 1482818, 106, 6782, 382, 82, 652294, 26, 133838,
       194, 74, 2362, 82, 22, 5, 218, 766, 74, 886, 4274, 22, 26, 94, 5, 934, 5, 508738, 118, 5, 94,
       158, 26, 1006, 22, 9662, 326, 58, 562, 62, 386, 22, 982, 624394, 394, 5, 26, 9662, 11002, 7726,
       8714, 5, 58, 5, 22, 106, 26, 571906, 514, 326, 5, 22, 3314, 5, 454, 23806, 1646, 142, 178,
       578762, 26, 9662, 194, 3746, 22, 312986, 86, 8962, 614, 118, 26, 22, 151142, 122, 82, 842, 5, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_216 :
    verifyBlock 69 281 216 24
      [74, 5, 5, 214, 4226, 5, 22, 58, 1154, 14086, 5, 62, 5, 22, 394, 423938, 26, 3506, 386, 86, 166,
       5, 58, 466, 1522, 94, 22, 262, 62, 296942, 26, 9662, 94, 22, 21778, 7162, 314, 416918, 36734,
       278, 26, 5, 142, 9662, 5, 5, 22, 134, 206, 5, 194, 5, 5, 22, 26, 9662, 274, 362, 118, 7402,
       31454, 58, 734, 5, 26, 218, 22, 74, 394, 382, 178, 62, 1774, 22, 74, 122, 58, 166, 26, 9662,
       386, 5, 2902, 5, 5, 82, 22, 5, 26, 5, 56038, 2186, 254, 22, 358, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_240 :
    verifyBlock 69 281 240 24
      [5, 158, 5714, 2866, 89542, 86, 26, 302, 2126, 118, 22, 570382, 17462, 5, 4574, 694, 26, 22, 878,
       562, 160354, 142, 206, 58, 758, 254, 5, 106, 1223414, 5, 22, 9662, 5, 106654, 2642, 62, 4174,
       22, 58, 5, 26, 74, 926, 9662, 39994, 458, 662, 346, 74, 382, 22, 5, 62, 5, 26, 158, 5, 22, 214,
       122, 82, 5, 9778, 5, 26, 5, 634, 9662, 5, 160042, 22, 82, 189166, 5, 137782, 8462, 118, 22, 26,
       106, 5, 134, 194, 43234, 142, 262, 5, 11302, 26, 5, 22, 86, 58, 5, 1822, 62]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_69_264 :
    verifyBlock 69 281 264 17
      [5, 22, 274, 5, 5, 2194, 26, 9662, 687262, 158, 482, 2582, 17026, 5, 22, 17294, 26, 94, 5, 74, 5,
       22, 5, 214, 94, 454, 74, 15178, 173626, 358, 26, 118, 5, 958, 22, 106, 562, 27238, 758, 58, 26,
       22, 376582, 122, 20782, 778, 82, 5, 194, 166, 86, 4502, 5, 82, 22, 1678, 1006, 3254, 842, 62, 5,
       22, 206, 158, 26, 29938, 5, 142]
        = true := by decide +kernel

private theorem good_69 : Good 69 281 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 69 281 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_69_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_69_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_69_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_69_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_69_96 k j (by omega) (by omega) hj
    by_cases below_144 : k < 144
    · exact verifyBlock_sound _ _ _ _ _ block_69_120 k j (by omega) (by omega) hj
    by_cases below_168 : k < 168
    · exact verifyBlock_sound _ _ _ _ _ block_69_144 k j (by omega) (by omega) hj
    by_cases below_192 : k < 192
    · exact verifyBlock_sound _ _ _ _ _ block_69_168 k j (by omega) (by omega) hj
    by_cases below_216 : k < 216
    · exact verifyBlock_sound _ _ _ _ _ block_69_192 k j (by omega) (by omega) hj
    by_cases below_240 : k < 240
    · exact verifyBlock_sound _ _ _ _ _ block_69_216 k j (by omega) (by omega) hj
    by_cases below_264 : k < 264
    · exact verifyBlock_sound _ _ _ _ _ block_69_240 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_69_264 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_70_0 :
    verifyBlock 70 4 0 4
      [4, 4, 4, 4, 74, 22, 34, 6, 4058, 146, 362, 6, 2434, 382, 22, 6]
        = true := by decide +kernel

private theorem good_70 : Good 70 4 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 70 4 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_70_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_71_0 :
    verifyBlock 71 15 0 15
      [6, 142, 142, 5926, 178, 454, 6, 122, 6, 254, 61942, 38, 15454, 344614, 6, 34, 6, 26, 8842, 22,
       34, 7022, 6, 94, 6, 178, 39398, 44554, 26, 5, 6, 766, 6, 5, 74, 206, 11878, 398, 6, 22, 6, 134,
       614, 26, 334, 34, 6, 24238, 6, 62, 94, 74, 1522, 12514, 6, 1126, 6, 202, 46, 22]
        = true := by decide +kernel

private theorem good_71 : Good 71 15 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 71 15 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_71_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_72_0 :
    verifyBlock 72 3 0 3
      [4, 4, 4, 4, 10, 14, 1154, 26, 62, 10, 446, 22]
        = true := by decide +kernel

private theorem good_72 : Good 72 3 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 72 3 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_72_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_73_0 :
    verifyBlock 73 2 0 2
      [14, 146, 146, 6, 10, 14, 22, 6]
        = true := by decide +kernel

private theorem good_73 : Good 73 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 73 2 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_73_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_74_0 :
    verifyBlock 74 2 0 2
      [4, 4, 4, 4, 22, 6, 62, 14]
        = true := by decide +kernel

private theorem good_74 : Good 74 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 74 2 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_74_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_75_0 :
    verifyBlock 75 68 0 24
      [674, 6, 6, 3826, 118, 14, 22, 262, 3746, 22, 14, 1982, 34, 1814, 698, 46, 206, 538, 103442, 14,
       14, 5, 5, 142, 46, 3862, 22, 171778, 1618, 14, 5, 34, 5, 158, 14, 5, 358, 838, 5, 27518, 166,
       9314, 5, 14, 14, 2206, 22, 5, 99334, 22, 5, 5, 5, 14, 5, 11402, 998, 5, 14, 46, 5, 34, 5, 346,
       982, 398, 22, 14, 14, 22, 5, 3494, 106, 82, 5, 118, 34, 14, 5, 11402, 202, 4322, 14, 586, 278,
       5042, 22, 5, 5, 22, 5, 14, 14, 5, 5, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_75_24 :
    verifyBlock 75 68 24 24
      [2974, 278, 5, 5, 159122, 14, 82, 46, 36082, 5714, 14, 17882, 5, 22, 34, 62, 46, 5, 102842, 14,
       14, 386, 862, 5, 118, 5, 5, 33134, 838, 14, 22, 11402, 698, 22, 14, 5, 5, 504362, 5, 94, 4778,
       818, 178, 14, 14, 7226, 5, 526, 326, 3202, 22, 46, 386, 14, 2734, 11402, 13322, 554, 14, 82, 46,
       89878, 592442, 34, 5, 17386, 1114, 14, 14, 202, 22, 899518, 5, 22, 674, 5, 658334, 14, 34,
       11402, 1654, 5, 14, 326, 82, 51218, 5, 106, 169262, 2858, 22, 14, 14, 22, 502, 46]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_75_48 :
    verifyBlock 75 68 48 20
      [334, 1478, 17354, 1678, 362, 14, 514, 11402, 46, 27266, 14, 5, 34, 154094, 22, 5, 214, 22, 5,
       14, 14, 758, 5, 941986, 5, 298, 94, 6686, 458, 14, 142, 34, 1047898, 5, 14, 94, 5, 22, 5, 62, 5,
       82, 262, 14, 14, 5, 34, 466, 5, 2102, 85138, 63538, 46, 14, 22, 514, 5, 22, 14, 4138, 155054,
       34, 9938, 5, 30658, 1174, 47074, 14, 14, 5, 82, 19498, 454, 5, 22, 262, 34, 14, 226, 502]
        = true := by decide +kernel

private theorem good_75 : Good 75 68 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 75 68 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_75_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_75_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_75_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_76_0 :
    verifyBlock 76 26 0 24
      [4, 4, 4, 4, 74, 166, 446, 6, 58, 62, 6166, 6, 3142, 26, 511678, 6, 26, 1188734, 1124566, 6, 298,
       458, 1114, 6, 62, 5, 5, 6, 5, 4918, 9166, 6, 5, 514, 2194, 6, 9122, 5, 46, 6, 5, 122, 26, 6,
       10198, 5, 5, 6, 81166, 18698, 29642, 6, 5, 314, 1822, 6, 202, 194, 11678, 6, 5, 26, 5, 6, 26, 5,
       58, 6, 974, 62, 94, 6, 5, 386, 166, 6, 5, 9098, 74, 6, 46, 22522, 82, 6, 62, 46, 674, 6, 48338,
       57034, 26, 6, 542, 706, 5, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_76_24 :
    verifyBlock 76 26 24 2
      [5, 58, 1046, 6, 1042, 94, 86, 6]
        = true := by decide +kernel

private theorem good_76 : Good 76 26 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 76 26 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_76_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_76_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_77_0 :
    verifyBlock 77 12 0 12
      [199666, 14, 14, 6, 58, 6, 278, 5, 74, 778, 5, 6, 34, 6, 214, 10, 3226, 5, 398, 6, 314, 6, 46,
       106, 142, 218, 1082, 6, 150506, 6, 34, 10, 134, 734, 118, 6, 4442, 6, 5, 746, 17926, 134, 13714,
       6, 34, 6, 74, 10]
        = true := by decide +kernel

private theorem good_77 : Good 77 12 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 77 12 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_77_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_78_0 :
    verifyBlock 78 7 0 7
      [4, 4, 4, 4, 778, 10, 394, 94, 12014, 53842, 10, 38, 398, 6434, 29518, 10, 10, 866, 142, 398, 38,
       10, 146, 86, 46, 40298, 10, 166]
        = true := by decide +kernel

private theorem good_78 : Good 78 7 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 78 7 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_78_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_79_0 :
    verifyBlock 79 31 0 24
      [14, 158, 158, 6, 2102, 20134, 2362, 6, 458, 74, 122, 6, 14, 1201778, 62, 6, 206, 5, 34, 6, 46,
       38, 22, 6, 14, 5, 178, 6, 5, 2654, 5, 6, 12326, 22, 38, 6, 14, 13942, 48358, 6, 22, 34, 2138, 6,
       394, 567214, 12326, 6, 14, 302, 601346, 6, 5, 58, 5, 6, 12326, 1574, 166, 6, 14, 142, 22, 6,
       36446, 134, 46, 6, 38, 1198, 12326, 6, 14, 22, 94, 6, 302, 46, 850594, 6, 22, 623366, 34, 6, 14,
       5, 202, 6, 58, 166, 5, 6, 226, 38, 746, 6]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_79_24 :
    verifyBlock 79 31 24 7
      [14, 1642, 106, 6, 5938, 94, 22, 6, 134, 34, 38, 6, 14, 5, 734, 6, 34, 22, 5, 6, 707314, 122,
       12326, 6, 14, 5, 262, 6]
        = true := by decide +kernel

private theorem good_79 : Good 79 31 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 79 31 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_79_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_79_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_80_0 :
    verifyBlock 80 10 0 10
      [4, 4, 4, 4, 14, 6, 382594, 26, 34, 454, 26, 6, 62, 6, 5, 46, 58, 1286, 14, 6, 33398, 6, 1982,
       62, 2998, 58, 106, 6, 14, 6, 5, 22, 26, 38, 122, 6, 482, 6, 118, 5]
        = true := by decide +kernel

private theorem good_80 : Good 80 10 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 80 10 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_80_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_81_0 :
    verifyBlock 81 47 0 24
      [14, 6, 6, 466, 22, 982, 2174, 14, 5, 7186, 298, 22, 14, 23662, 1189478, 94, 3326, 1282, 5, 14,
       27758, 5, 398, 302, 14, 38, 74, 5, 226, 214, 12962, 14, 86, 5, 5, 1882, 14, 46, 2978, 5, 38,
       394, 5, 14, 22, 5, 202, 62, 14, 2558, 2182, 22, 58, 2818, 12962, 14, 5, 2906, 5, 5, 14, 38, 74,
       5354, 22, 5, 7166, 14, 12686, 86, 5, 22, 14, 698, 5, 626, 38, 142, 10966, 14, 58, 46, 5, 408794,
       14, 314, 142, 1762, 3974, 166, 1454, 14, 4834, 202, 2374, 165142]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_81_24 :
    verifyBlock 81 47 24 23
      [14, 38, 74, 5, 124426, 126754, 326, 14, 22, 5, 424486, 62, 14, 5, 503786, 22, 38, 1874, 126254,
       14, 86, 466, 5, 5, 14, 5, 5, 302, 22, 46, 2138, 14, 46, 26822, 586, 22, 14, 38, 74, 5458, 58, 5,
       5, 14, 226, 118, 382, 734, 14, 5, 202, 274, 38, 158, 12962, 14, 16234, 86, 94, 5, 14, 554, 298,
       5, 12962, 65834, 458, 14, 22, 6934, 698, 62, 14, 38, 74, 22, 46, 248294, 2606, 14, 5, 334,
       1181858, 358, 14, 105766, 1318, 17638, 22, 1410322, 5182, 14]
        = true := by decide +kernel

private theorem good_81 : Good 81 47 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 81 47 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_81_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_81_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_82_0 :
    verifyBlock 82 2 0 2
      [4, 4, 4, 4, 58, 14, 10, 6]
        = true := by decide +kernel

private theorem good_82 : Good 82 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 82 2 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_82_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_83_0 :
    verifyBlock 83 7 0 7
      [6, 166, 166, 662, 1046, 10, 6, 1658, 6, 122, 10, 38, 22, 34, 6, 10, 6, 22, 86, 262, 298, 10, 6,
       38, 6, 362, 10, 46]
        = true := by decide +kernel

private theorem good_83 : Good 83 7 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 83 7 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_83_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_84_0 :
    verifyBlock 84 41 0 24
      [4, 4, 4, 4, 3442, 194, 38, 74, 46, 6514, 22, 26, 27598, 326, 62, 358, 38, 45134, 562, 22, 82958,
       252986, 214, 58, 2126, 226, 26, 86, 22, 12182, 38, 74, 478, 26, 662, 5, 262, 22, 5, 206, 38,
       900958, 82, 46, 13586, 2866, 5, 5, 26, 5, 22, 118, 9838, 1238038, 38, 62, 5, 94, 206, 22, 4954,
       5, 382, 5, 38, 802, 58, 74, 22, 122, 346, 5, 62, 7978, 26, 5, 5, 22, 38, 74, 82, 26, 253406, 86,
       118, 46, 142, 218, 38, 146, 22, 74, 946018, 5, 146, 1478]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_84_24 :
    verifyBlock 84 41 24 17
      [26, 43126, 458, 22, 1822, 2746, 38, 74, 240566, 298, 106, 26, 22, 5, 5, 86, 38, 62, 62518, 74,
       5, 22, 48946, 1942, 58, 10198, 26, 5, 314, 142, 38, 74, 5, 26, 22, 46, 5, 698, 62, 58, 38, 254,
       23734, 22, 262, 1453798, 46, 302, 26, 5578, 5, 5, 22, 94, 38, 74, 8402, 922, 5, 26, 5, 22, 274,
       694, 38, 1035854, 2138, 74]
        = true := by decide +kernel

private theorem good_84 : Good 84 41 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 84 41 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_84_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_84_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_85_0 :
    verifyBlock 85 22 0 22
      [62, 10, 10, 6, 22, 5, 3866, 6, 38, 1982, 26, 6, 188662, 26, 526, 6, 118, 26902, 262, 6, 3662,
       22, 62, 6, 166, 58, 22, 6, 2326, 5, 2174, 6, 26, 334, 1966, 6, 6442, 5, 158, 6, 62, 3986, 922,
       6, 22, 74, 1718, 6, 614, 38, 458, 6, 94, 125206, 314, 6, 2614, 46, 26, 6, 92438, 22, 62, 6, 274,
       681298, 22, 6, 9742, 74, 478, 6, 5, 5, 8314, 6, 5, 122, 19322, 6, 26, 5, 5, 6, 22, 38, 1154, 6]
        = true := by decide +kernel

private theorem good_85 : Good 85 22 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 85 22 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_85_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_86_0 :
    verifyBlock 86 4 0 4
      [4, 4, 4, 4, 118, 6, 166, 94, 22, 8714, 62, 6, 14, 6, 7022, 38]
        = true := by decide +kernel

private theorem good_86 : Good 86 4 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 86 4 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_86_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_87_0 :
    verifyBlock 87 50 0 24
      [14, 6, 6, 3334, 5, 14, 10, 26, 44546, 5, 278, 118, 10, 4198, 14, 134, 398, 2102, 1020146, 14, 5,
       12514, 10, 4534, 14, 158, 77678, 74, 10, 14, 586, 26, 106, 7118, 46, 2066, 38858, 5, 10, 5458,
       358, 46, 122, 14, 10, 158962, 274, 12262, 14, 124994, 142, 5, 82, 14, 10, 26, 5, 36434, 1282,
       142, 10, 1018, 14, 662, 2306, 362, 5, 14, 262, 5, 10, 866, 14, 2206, 1051826, 94, 10, 14, 46,
       26, 5, 146, 972406, 106, 3778, 46, 10, 1766, 3166, 206, 134, 14, 10, 5, 82, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_87_24 :
    verifyBlock 87 50 24 24
      [14, 74, 1402, 17614, 278, 14, 10, 26, 654638, 5, 5, 90682, 10, 2962, 14, 5, 194, 102878, 118,
       14, 5, 5, 10, 5794, 14, 614, 46, 538, 10, 14, 926, 26, 382, 46, 350158, 5, 82, 2026, 10, 214, 5,
       5, 106, 14, 10, 5, 706, 5, 14, 134, 5, 7034, 958, 14, 10, 26, 94, 194, 298, 1858, 10, 502886,
       14, 418622, 122, 3994, 5, 14, 23806, 94, 10, 162238, 14, 226, 134006, 74, 10, 14, 82, 26, 8402,
       6718, 5042, 5, 214, 158, 10, 7166, 84314, 106, 2306, 14, 10, 23038, 142, 218]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_87_48 :
    verifyBlock 87 50 48 2
      [14, 358, 278, 5, 7082, 14, 10, 26]
        = true := by decide +kernel

private theorem good_87 : Good 87 50 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 87 50 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_87_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_87_24 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_87_48 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_88_0 :
    verifyBlock 88 2 0 2
      [4, 4, 4, 4, 10, 26, 82, 6]
        = true := by decide +kernel

private theorem good_88 : Good 88 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 88 2 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_88_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_89_0 :
    verifyBlock 89 21 0 21
      [6, 178, 178, 89174, 14, 38, 6, 5, 6, 5, 46, 26, 5, 13658, 6, 5, 6, 5, 14, 94, 26, 44342, 6,
       13666, 6, 46, 158, 146, 14, 12538, 6, 5, 6, 26, 122, 74, 5, 142, 6, 9806, 6, 346, 14, 38, 502,
       58, 6, 5, 6, 878, 5, 5, 14, 5, 6, 212038, 6, 34214, 202, 26, 254, 386, 6, 146, 6, 566, 14, 7834,
       26, 3214, 6, 46, 6, 5, 58, 292618, 14, 38, 6, 218, 6, 26, 554, 118]
        = true := by decide +kernel

private theorem good_89 : Good 89 21 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 89 21 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_89_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_90_0 :
    verifyBlock 90 131 0 24
      [4, 4, 4, 4, 34, 206, 94, 8966, 386, 74, 2734, 358, 454, 106, 389638, 22, 16022, 62, 5, 194, 218,
       75286, 22, 3274, 5, 5, 5, 5, 46, 482, 58, 34, 274, 22, 5, 3418, 5, 5, 34, 5, 22, 46, 118, 16382,
       5, 74, 807986, 1182134, 5, 38, 5, 118, 5, 58, 16022, 22, 38, 802, 5, 5, 82, 34, 22, 12962,
       16022, 5, 5, 106, 34, 134, 83938, 5, 794, 22, 46, 206, 85874, 62, 16022, 16382, 22, 74, 134, 5,
       58, 5, 158, 38, 106, 5, 62, 16382, 5, 166, 38, 22]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_90_24 :
    verifyBlock 90 131 24 24
      [94, 7246, 194, 142, 5, 5, 22, 16382, 5, 5, 202, 674, 163102, 226, 33662, 58, 16022, 22, 3826,
       4306, 46, 74, 5, 298, 22, 38, 166, 5, 1333118, 34, 16022, 478, 38, 46, 766, 1726, 34, 5366, 142,
       22, 16022, 62, 154046, 2038, 82, 206, 22, 1382, 214, 5, 382, 98998, 5, 5, 62, 482, 2498, 22, 5,
       862, 118, 422, 262, 34, 22, 5, 46, 16382, 218, 58, 34, 5, 112334, 842, 39958, 106, 178774, 5,
       16022, 22, 50062, 8002, 4322, 5, 11338, 5, 22, 394, 2458, 5, 589102, 1418, 5, 34, 94, 5]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_90_48 :
    verifyBlock 90 131 48 24
      [106, 22, 5, 5, 34, 62, 3442, 16382, 22, 134, 5354, 1282, 46, 1503574, 5, 302, 16022, 194, 62,
       206, 278, 12106, 134, 22, 362, 46, 5, 1466, 82, 106, 22, 34, 778, 74, 794602, 3778, 446, 3394,
       34, 38, 16022, 22, 52774, 16382, 5, 5, 38, 142, 22, 3898, 158, 8006, 5, 958, 106, 694, 5, 382,
       46, 1306, 676846, 34, 58, 22, 16022, 62, 12146, 802, 34, 74, 22, 46, 5, 38, 866, 5, 635806, 482,
       62, 16382, 38, 22, 118, 106, 41018, 58, 5, 262, 22, 706, 2066, 118, 1282, 1322, 166, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_90_72 :
    verifyBlock 90 131 72 24
      [194, 5, 458, 158, 46, 5, 34, 22, 106, 74, 706, 422, 82, 5, 22, 38, 202, 46, 274, 386, 58, 5, 38,
       454, 77906, 22, 5, 8278, 502, 34, 7834, 94, 22, 5, 5, 15286, 34, 106, 1814, 566198, 16022, 446,
       62, 626, 129802, 74, 5, 22, 5, 38, 46, 5, 6778, 5, 22, 16382, 38, 5, 134, 206, 5, 2182, 106, 34,
       14386, 22, 1214, 458, 214, 622, 34, 5, 22, 5, 5, 566, 285146, 358, 58, 16382, 552418, 74,
       384466, 734, 44558, 202, 94, 22, 6814, 62, 5, 106, 46, 34, 22, 59134]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_90_96 :
    verifyBlock 90 131 96 24
      [5, 5, 698, 502, 34, 58, 62, 482, 8894, 22, 386, 5, 8594, 118, 158, 73046, 22, 214, 5, 194, 1126,
       74, 683374, 5, 27238, 38, 1654, 1454534, 5, 206, 142, 22, 38, 5, 5, 2098, 58, 166, 22, 11498,
       16022, 4058, 46, 12022, 5, 106, 514, 8054, 166862, 22, 5, 5, 3254, 62, 16022, 46, 22, 74,
       1795054, 5, 667294, 34, 13474, 38, 16022, 272186, 62, 16382, 34, 12094, 38, 22, 2326, 802, 5, 5,
       82, 514, 22, 16382, 94, 134, 958, 10198, 46, 1346, 3022, 5, 16022, 22, 39986, 16382, 11402, 74,
       58, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_90_120 :
    verifyBlock 90 131 120 11
      [22, 38, 194, 106, 10046, 278, 34, 3218, 38, 1934, 278, 5, 554, 461458, 13894, 22, 16022, 62,
       334, 16382, 5, 58, 22, 94, 106, 1646914, 118, 302, 5, 34, 62, 16382, 782582, 22, 46, 118, 34,
       2458, 5, 38, 22, 42694, 5, 16382]
        = true := by decide +kernel

private theorem good_90 : Good 90 131 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 90 131 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_90_0 k j (by omega) (by omega) hj
    by_cases below_48 : k < 48
    · exact verifyBlock_sound _ _ _ _ _ block_90_24 k j (by omega) (by omega) hj
    by_cases below_72 : k < 72
    · exact verifyBlock_sound _ _ _ _ _ block_90_48 k j (by omega) (by omega) hj
    by_cases below_96 : k < 96
    · exact verifyBlock_sound _ _ _ _ _ block_90_72 k j (by omega) (by omega) hj
    by_cases below_120 : k < 120
    · exact verifyBlock_sound _ _ _ _ _ block_90_96 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_90_120 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_91_0 :
    verifyBlock 91 5 0 5
      [38, 14, 14, 6, 34, 105002, 1658, 6, 1354, 614, 94, 6, 127898, 72638, 218, 6, 802, 106, 134, 6]
        = true := by decide +kernel

private theorem good_91 : Good 91 5 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 91 5 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_91_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_92_0 :
    verifyBlock 92 2 0 2
      [4, 4, 4, 4, 22, 6, 10, 86]
        = true := by decide +kernel

private theorem good_92 : Good 92 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 92 2 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_92_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_93_0 :
    verifyBlock 93 17 0 17
      [118, 6, 6, 10, 5, 446, 10, 14, 50618, 10, 14, 1954, 10, 22, 26, 4798, 86, 362, 22, 10, 3734, 34,
       10, 26, 17938, 10, 20302, 106, 10, 1366, 86, 14, 142178, 22, 14, 10, 26, 1006, 10, 34, 86, 10,
       74, 14, 10, 26, 14, 5, 8566, 1574, 38, 10, 5, 22, 10, 14, 5, 10, 14, 143698, 10, 586, 26, 214,
       86, 5, 778, 10]
        = true := by decide +kernel

private theorem good_93 : Good 93 17 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 93 17 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_93_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_94_0 :
    verifyBlock 94 10 0 10
      [4, 4, 4, 4, 14, 2186, 54062, 6, 2186, 59746, 116218, 6, 39518, 2122, 466, 6, 58, 18322, 14, 6,
       178, 14, 834622, 6, 74, 58, 15454, 6, 14, 46, 65426, 6, 5, 106, 1869158, 6, 158, 22, 478, 6]
        = true := by decide +kernel

private theorem good_94 : Good 94 10 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 94 10 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_94_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_95_0 :
    verifyBlock 95 11 0 11
      [6, 10, 10, 326, 5, 278, 6, 14, 6, 1006, 22, 82, 14, 86, 6, 313438, 6, 34, 5, 14, 62, 74, 6, 5,
       6, 5, 86, 2302, 22, 46, 6, 14, 6, 4322, 1142, 1674922, 14, 22, 6, 3418, 6, 58, 23234, 14]
        = true := by decide +kernel

private theorem good_95 : Good 95 11 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 95 11 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_95_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_96_0 :
    verifyBlock 96 28 0 24
      [4, 4, 4, 4, 2258, 1198, 74, 1133878, 178, 202, 5, 14, 27338, 22, 14, 298, 22, 46, 94, 226, 8458,
       14, 298, 134, 14, 898, 70166, 1438, 54554, 49886, 5, 34, 674, 12302, 3314, 14, 102962, 5, 14,
       218, 146, 3662, 62, 5, 34, 14, 5, 134, 14, 62, 254, 5, 974, 22, 86, 94, 22, 5042, 202, 14, 118,
       34, 14, 2342, 106, 262, 862, 64118, 5, 14, 1138, 134, 14, 166, 502, 22, 74, 18082, 22, 142342,
       187106, 122, 674, 14, 302, 13466, 14, 746, 46, 5, 124262, 5, 5, 14, 1538, 34]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_96_24 :
    verifyBlock 96 28 24 4
      [14, 206, 1546, 23098, 62, 146, 74882, 1138, 2818, 46, 5, 14, 34, 5, 14, 62]
        = true := by decide +kernel

private theorem good_96 : Good 96 28 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 96 28 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_96_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_96_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_97_0 :
    verifyBlock 97 4 0 4
      [178, 194, 194, 6, 34, 10, 166, 6, 22, 26, 38, 6, 26, 158, 262, 6]
        = true := by decide +kernel

private theorem good_97 : Good 97 4 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 97 4 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_97_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_98_0 :
    verifyBlock 98 2 0 2
      [4, 4, 4, 4, 10, 6, 178, 62]
        = true := by decide +kernel

private theorem good_98 : Good 98 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 98 2 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_98_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_99_0 :
    verifyBlock 99 46 0 24
      [34, 6, 6, 818, 134, 1346, 118, 34, 206, 274, 38, 62, 74, 142, 46, 106, 466, 214, 422, 5, 5374,
       62, 5, 19802, 5666, 46, 1654, 5, 302, 326, 5, 1762, 5, 38, 34, 62, 19946, 34, 5, 122, 5, 640438,
       114698, 82, 5638, 62, 38, 19802, 2798, 166, 74, 6218, 18098, 134, 5, 5, 46, 118, 1726, 62, 1094,
       342982, 86, 9566, 34, 262, 5, 106, 2854, 38, 146, 34, 5, 94, 5, 5, 394, 122, 718, 274, 274, 86,
       38, 62, 74, 5, 7054, 56062, 5, 5, 1198, 586, 82, 62, 178, 278]
        = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_99_24 :
    verifyBlock 99 46 24 22
      [674, 158, 34, 5, 5606, 34, 46, 2026, 3142, 38, 202, 62, 21278, 1286, 13438, 5, 7034, 46, 5, 5,
       706, 62, 38, 106, 118, 82, 74, 334, 1882, 1622, 1194338, 1327574, 34, 218282, 142, 62, 382, 5,
       5, 34, 5, 5, 134, 326, 5, 38, 446, 206, 46, 274, 86, 5, 5, 12022, 274, 446, 5, 5, 38, 62, 74,
       122, 5, 46, 458, 5, 34, 5, 194, 34, 1174, 94, 4282, 262, 5, 106, 278, 1718, 82, 118, 5, 38, 5,
       62, 178, 59434, 454, 12394]
        = true := by decide +kernel

private theorem good_99 : Good 99 46 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 99 46 k j) := by
    by_cases below_24 : k < 24
    · exact verifyBlock_sound _ _ _ _ _ block_99_0 k j (by omega) (by omega) hj
    exact verifyBlock_sound _ _ _ _ _ block_99_24 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block_100_0 :
    verifyBlock 100 22 0 22
      [4, 4, 4, 4, 5, 6614, 5722, 6, 862, 122, 257326, 6, 14, 5, 5, 6, 4778, 46, 5, 6, 26842, 19802,
       145094, 6, 14, 313262, 62, 6, 38, 380714, 466, 6, 2062, 5, 134, 6, 14, 5, 35038, 6, 86, 12262,
       5, 6, 5, 19802, 5, 6, 14, 3742, 6238, 6, 166, 302, 1094, 6, 1982, 326, 118, 6, 14, 46, 1618, 6,
       38, 86, 842, 6, 836686, 19802, 1100702, 6, 14, 94, 214, 6, 94, 465706, 5, 6, 926, 5, 72302, 6,
       14, 43786, 62, 6]
        = true := by decide +kernel

private theorem good_100 : Good 100 22 := by
  refine ⟨by decide, ?_⟩
  intro k hk s t hs ht
  have signs (j : ℕ) (hj : j < 4) : ¬ Prime (candidate 100 22 k j) := by
    exact verifyBlock_sound _ _ _ _ _ block_100_0 k j (by omega) (by omega) hj
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have h := signs 3 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 2 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 1 (by decide)
    rw [candidate_eq] at h
    exact h
  · have h := signs 0 (by decide)
    rw [candidate_eq] at h
    exact h

end A196779Check

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a196779_R1.H1 := by
  intro n upper lower
  interval_cases n
  · exact ⟨1147, A196779Check.good_5⟩
  · exact ⟨113, A196779Check.good_6⟩
  · exact ⟨113, A196779Check.good_7⟩
  · exact ⟨400, A196779Check.good_8⟩
  · exact ⟨866, A196779Check.good_9⟩
  · exact ⟨131, A196779Check.good_10⟩
  · exact ⟨399, A196779Check.good_11⟩
  · exact ⟨32, A196779Check.good_12⟩
  · exact ⟨26, A196779Check.good_13⟩
  · exact ⟨29, A196779Check.good_14⟩
  · exact ⟨23, A196779Check.good_15⟩
  · exact ⟨58, A196779Check.good_16⟩
  · exact ⟨77, A196779Check.good_17⟩
  · exact ⟨21, A196779Check.good_18⟩
  · exact ⟨42, A196779Check.good_19⟩
  · exact ⟨3, A196779Check.good_20⟩
  · exact ⟨817, A196779Check.good_21⟩
  · exact ⟨4, A196779Check.good_22⟩
  · exact ⟨2, A196779Check.good_23⟩
  · exact ⟨37, A196779Check.good_24⟩
  · exact ⟨80, A196779Check.good_25⟩
  · exact ⟨29, A196779Check.good_26⟩
  · exact ⟨181, A196779Check.good_27⟩
  · exact ⟨39, A196779Check.good_28⟩
  · exact ⟨120, A196779Check.good_29⟩
  · exact ⟨382, A196779Check.good_30⟩
  · exact ⟨76, A196779Check.good_31⟩
  · exact ⟨5, A196779Check.good_32⟩
  · exact ⟨29, A196779Check.good_33⟩
  · exact ⟨20, A196779Check.good_34⟩
  · exact ⟨48, A196779Check.good_35⟩
  · exact ⟨19, A196779Check.good_36⟩
  · exact ⟨36, A196779Check.good_37⟩
  · exact ⟨7, A196779Check.good_38⟩
  · exact ⟨43, A196779Check.good_39⟩
  · exact ⟨7, A196779Check.good_40⟩
  · exact ⟨62, A196779Check.good_41⟩
  · exact ⟨22, A196779Check.good_42⟩
  · exact ⟨7, A196779Check.good_43⟩
  · exact ⟨43, A196779Check.good_44⟩
  · exact ⟨5, A196779Check.good_45⟩
  · exact ⟨17, A196779Check.good_46⟩
  · exact ⟨23, A196779Check.good_47⟩
  · exact ⟨44, A196779Check.good_48⟩
  · exact ⟨52, A196779Check.good_49⟩
  · exact ⟨137, A196779Check.good_50⟩
  · exact ⟨103, A196779Check.good_51⟩
  · exact ⟨2, A196779Check.good_52⟩
  · exact ⟨5, A196779Check.good_53⟩
  · exact ⟨49, A196779Check.good_54⟩
  · exact ⟨31, A196779Check.good_55⟩
  · exact ⟨10, A196779Check.good_56⟩
  · exact ⟨30, A196779Check.good_57⟩
  · exact ⟨5, A196779Check.good_58⟩
  · exact ⟨25, A196779Check.good_59⟩
  · exact ⟨25, A196779Check.good_60⟩
  · exact ⟨49, A196779Check.good_61⟩
  · exact ⟨10, A196779Check.good_62⟩
  · exact ⟨72, A196779Check.good_63⟩
  · exact ⟨50, A196779Check.good_64⟩
  · exact ⟨13, A196779Check.good_65⟩
  · exact ⟨4, A196779Check.good_66⟩
  · exact ⟨7, A196779Check.good_67⟩
  · exact ⟨6, A196779Check.good_68⟩
  · exact ⟨281, A196779Check.good_69⟩
  · exact ⟨4, A196779Check.good_70⟩
  · exact ⟨15, A196779Check.good_71⟩
  · exact ⟨3, A196779Check.good_72⟩
  · exact ⟨2, A196779Check.good_73⟩
  · exact ⟨2, A196779Check.good_74⟩
  · exact ⟨68, A196779Check.good_75⟩
  · exact ⟨26, A196779Check.good_76⟩
  · exact ⟨12, A196779Check.good_77⟩
  · exact ⟨7, A196779Check.good_78⟩
  · exact ⟨31, A196779Check.good_79⟩
  · exact ⟨10, A196779Check.good_80⟩
  · exact ⟨47, A196779Check.good_81⟩
  · exact ⟨2, A196779Check.good_82⟩
  · exact ⟨7, A196779Check.good_83⟩
  · exact ⟨41, A196779Check.good_84⟩
  · exact ⟨22, A196779Check.good_85⟩
  · exact ⟨4, A196779Check.good_86⟩
  · exact ⟨50, A196779Check.good_87⟩
  · exact ⟨2, A196779Check.good_88⟩
  · exact ⟨21, A196779Check.good_89⟩
  · exact ⟨131, A196779Check.good_90⟩
  · exact ⟨5, A196779Check.good_91⟩
  · exact ⟨2, A196779Check.good_92⟩
  · exact ⟨17, A196779Check.good_93⟩
  · exact ⟨10, A196779Check.good_94⟩
  · exact ⟨11, A196779Check.good_95⟩
  · exact ⟨28, A196779Check.good_96⟩
  · exact ⟨4, A196779Check.good_97⟩
  · exact ⟨2, A196779Check.good_98⟩
  · exact ⟨46, A196779Check.good_99⟩
  · exact ⟨22, A196779Check.good_100⟩
