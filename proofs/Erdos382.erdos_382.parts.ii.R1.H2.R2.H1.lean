import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2
import Mathlib

-- Step Erdos382.erdos_382.parts.ii.R1.H2.R2.H1: 111084983 is prime, and each of the 18 numbers from
-- 111084983^2 - 17 to 111084983^2 has all its prime factors at most 111084983.

/-!
Each number is written as a product of primes, none above 111084983; a prime dividing a product of
primes is one of them. The primes are certified by norm_num.
-/

namespace E382F

theorem sm_mul {B a b : ℕ} (ha : ∀ q : ℕ, q.Prime → q ∣ a → q ≤ B) (hb : ∀ q : ℕ, q.Prime → q ∣ b → q ≤ B) :
    ∀ q : ℕ, q.Prime → q ∣ a * b → q ≤ B :=
  fun q hq h => (hq.dvd_mul.mp h).elim (ha q hq) (hb q hq)

theorem sm_prime {B r : ℕ} (hr : r.Prime) (hle : r ≤ B) : ∀ q : ℕ, q.Prime → q ∣ r → q ≤ B := by
  intro q hq h
  rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp h]
  exact hle

theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr5483 : Nat.Prime 5483 := by norm_num
theorem pr7753 : Nat.Prime 7753 := by norm_num
theorem pr9377 : Nat.Prime 9377 := by norm_num
theorem pr13451 : Nat.Prime 13451 := by norm_num
theorem pr14489 : Nat.Prime 14489 := by norm_num
theorem pr16843 : Nat.Prime 16843 := by norm_num
theorem pr19609 : Nat.Prime 19609 := by norm_num
theorem pr21397 : Nat.Prime 21397 := by norm_num
theorem pr22699 : Nat.Prime 22699 := by norm_num
theorem pr30137 : Nat.Prime 30137 := by norm_num
theorem pr52919 : Nat.Prime 52919 := by norm_num
theorem pr66959 : Nat.Prime 66959 := by norm_num
theorem pr195127 : Nat.Prime 195127 := by norm_num
theorem pr298799 : Nat.Prime 298799 := by norm_num
theorem pr414503 : Nat.Prime 414503 := by norm_num
theorem pr478063 : Nat.Prime 478063 := by norm_num
theorem pr2095943 : Nat.Prime 2095943 := by norm_num
theorem pr3070273 : Nat.Prime 3070273 := by norm_num
theorem pr3268103 : Nat.Prime 3268103 := by norm_num
theorem pr3662683 : Nat.Prime 3662683 := by norm_num
theorem pr4387367 : Nat.Prime 4387367 := by norm_num
theorem pr5543971 : Nat.Prime 5543971 := by norm_num
theorem pr5554249 : Nat.Prime 5554249 := by norm_num
theorem pr8082161 : Nat.Prime 8082161 := by norm_num
theorem pr15084281 : Nat.Prime 15084281 := by norm_num
theorem pr18686749 : Nat.Prime 18686749 := by norm_num
theorem pr25341289 : Nat.Prime 25341289 := by norm_num
theorem pr27957583 : Nat.Prime 27957583 := by norm_num
theorem pr44332831 : Nat.Prime 44332831 := by norm_num
theorem pr64781551 : Nat.Prime 64781551 := by norm_num
theorem pr69586541 : Nat.Prime 69586541 := by norm_num
theorem pr105576319 : Nat.Prime 105576319 := by norm_num
theorem pr106662119 : Nat.Prime 106662119 := by norm_num
theorem pr111084983 : Nat.Prime 111084983 := by norm_num

theorem s0 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110272 → q ≤ 111084983 := by
  have e : 12339873448110272 = 2 * (2 * (2 * (2 * (2 * (2 * (127 * (414503 * (3662683)))))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr127 (by norm_num)) (sm_mul (sm_prime pr414503 (by norm_num)) (sm_prime pr3662683 (by norm_num)))))))))

theorem s1 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110273 → q ≤ 111084983 := by
  have e : 12339873448110273 = 3 * (13 * (17 * (53 * (131 * (1279 * (2095943)))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr3 (by norm_num)) (sm_mul (sm_prime pr13 (by norm_num)) (sm_mul (sm_prime pr17 (by norm_num)) (sm_mul (sm_prime pr53 (by norm_num)) (sm_mul (sm_prime pr131 (by norm_num)) (sm_mul (sm_prime pr1279 (by norm_num)) (sm_prime pr2095943 (by norm_num)))))))

theorem s2 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110274 → q ≤ 111084983 := by
  have e : 12339873448110274 = 2 * (11 * (11 * (478063 * (106662119)))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr11 (by norm_num)) (sm_mul (sm_prime pr11 (by norm_num)) (sm_mul (sm_prime pr478063 (by norm_num)) (sm_prime pr106662119 (by norm_num)))))

theorem s3 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110275 → q ≤ 111084983 := by
  have e : 12339873448110275 = 5 * (5 * (101 * (5483 * (16843 * (52919))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr5 (by norm_num)) (sm_mul (sm_prime pr5 (by norm_num)) (sm_mul (sm_prime pr101 (by norm_num)) (sm_mul (sm_prime pr5483 (by norm_num)) (sm_mul (sm_prime pr16843 (by norm_num)) (sm_prime pr52919 (by norm_num))))))

theorem s4 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110276 → q ≤ 111084983 := by
  have e : 12339873448110276 = 2 * (2 * (3 * (29 * (4387367 * (8082161))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr3 (by norm_num)) (sm_mul (sm_prime pr29 (by norm_num)) (sm_mul (sm_prime pr4387367 (by norm_num)) (sm_prime pr8082161 (by norm_num))))))

theorem s5 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110277 → q ≤ 111084983 := by
  have e : 12339873448110277 = 13451 * (298799 * (3070273)) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr13451 (by norm_num)) (sm_mul (sm_prime pr298799 (by norm_num)) (sm_prime pr3070273 (by norm_num)))

theorem s6 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110278 → q ≤ 111084983 := by
  have e : 12339873448110278 = 2 * (7 * (1451 * (9377 * (64781551)))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr7 (by norm_num)) (sm_mul (sm_prime pr1451 (by norm_num)) (sm_mul (sm_prime pr9377 (by norm_num)) (sm_prime pr64781551 (by norm_num)))))

theorem s7 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110279 → q ≤ 111084983 := by
  have e : 12339873448110279 = 3 * (3 * (31 * (67 * (107 * (409 * (15084281)))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr3 (by norm_num)) (sm_mul (sm_prime pr3 (by norm_num)) (sm_mul (sm_prime pr31 (by norm_num)) (sm_mul (sm_prime pr67 (by norm_num)) (sm_mul (sm_prime pr107 (by norm_num)) (sm_mul (sm_prime pr409 (by norm_num)) (sm_prime pr15084281 (by norm_num)))))))

theorem s8 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110280 → q ≤ 111084983 := by
  have e : 12339873448110280 = 2 * (2 * (2 * (5 * (23 * (1549 * (1559 * (5554249))))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr5 (by norm_num)) (sm_mul (sm_prime pr23 (by norm_num)) (sm_mul (sm_prime pr1549 (by norm_num)) (sm_mul (sm_prime pr1559 (by norm_num)) (sm_prime pr5554249 (by norm_num))))))))

theorem s9 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110281 → q ≤ 111084983 := by
  have e : 12339873448110281 = 41 * (743 * (14489 * (27957583))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr41 (by norm_num)) (sm_mul (sm_prime pr743 (by norm_num)) (sm_mul (sm_prime pr14489 (by norm_num)) (sm_prime pr27957583 (by norm_num))))

theorem s10 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110282 → q ≤ 111084983 := by
  have e : 12339873448110282 = 2 * (3 * (59 * (277 * (22699 * (5543971))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr3 (by norm_num)) (sm_mul (sm_prime pr59 (by norm_num)) (sm_mul (sm_prime pr277 (by norm_num)) (sm_mul (sm_prime pr22699 (by norm_num)) (sm_prime pr5543971 (by norm_num))))))

theorem s11 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110283 → q ≤ 111084983 := by
  have e : 12339873448110283 = 149 * (3268103 * (25341289)) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr149 (by norm_num)) (sm_mul (sm_prime pr3268103 (by norm_num)) (sm_prime pr25341289 (by norm_num)))

theorem s12 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110284 → q ≤ 111084983 := by
  have e : 12339873448110284 = 2 * (2 * (44332831 * (69586541))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr44332831 (by norm_num)) (sm_prime pr69586541 (by norm_num))))

theorem s13 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110285 → q ≤ 111084983 := by
  have e : 12339873448110285 = 3 * (5 * (7 * (11 * (79 * (103 * (19609 * (66959))))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr3 (by norm_num)) (sm_mul (sm_prime pr5 (by norm_num)) (sm_mul (sm_prime pr7 (by norm_num)) (sm_mul (sm_prime pr11 (by norm_num)) (sm_mul (sm_prime pr79 (by norm_num)) (sm_mul (sm_prime pr103 (by norm_num)) (sm_mul (sm_prime pr19609 (by norm_num)) (sm_prime pr66959 (by norm_num))))))))

theorem s14 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110286 → q ≤ 111084983 := by
  have e : 12339873448110286 = 2 * (13 * (1187 * (21397 * (18686749)))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr13 (by norm_num)) (sm_mul (sm_prime pr1187 (by norm_num)) (sm_mul (sm_prime pr21397 (by norm_num)) (sm_prime pr18686749 (by norm_num)))))

theorem s15 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110287 → q ≤ 111084983 := by
  have e : 12339873448110287 = 599 * (195127 * (105576319)) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr599 (by norm_num)) (sm_mul (sm_prime pr195127 (by norm_num)) (sm_prime pr105576319 (by norm_num)))

theorem s16 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110288 → q ≤ 111084983 := by
  have e : 12339873448110288 = 2 * (2 * (2 * (2 * (3 * (3 * (19 * (97 * (199 * (7753 * (30137)))))))))) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr2 (by norm_num)) (sm_mul (sm_prime pr3 (by norm_num)) (sm_mul (sm_prime pr3 (by norm_num)) (sm_mul (sm_prime pr19 (by norm_num)) (sm_mul (sm_prime pr97 (by norm_num)) (sm_mul (sm_prime pr199 (by norm_num)) (sm_mul (sm_prime pr7753 (by norm_num)) (sm_prime pr30137 (by norm_num)))))))))))

theorem s17 : ∀ q : ℕ, q.Prime → q ∣ 12339873448110289 → q ≤ 111084983 := by
  have e : 12339873448110289 = 111084983 * (111084983) := by norm_num
  rw [e]
  exact sm_mul (sm_prime pr111084983 (by norm_num)) (sm_prime pr111084983 (by norm_num))

end E382F

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2.H1 := by
  refine ⟨E382F.pr111084983, ?_⟩
  intro m hm q hq hd
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
  have hc : m = 12339873448110272 ∨ m = 12339873448110273 ∨ m = 12339873448110274 ∨ m = 12339873448110275 ∨ m = 12339873448110276 ∨ m = 12339873448110277 ∨ m = 12339873448110278 ∨ m = 12339873448110279 ∨ m = 12339873448110280 ∨ m = 12339873448110281 ∨ m = 12339873448110282 ∨ m = 12339873448110283 ∨ m = 12339873448110284 ∨ m = 12339873448110285 ∨ m = 12339873448110286 ∨ m = 12339873448110287 ∨ m = 12339873448110288 ∨ m = 12339873448110289 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E382F.s0 q hq hd
  · exact E382F.s1 q hq hd
  · exact E382F.s2 q hq hd
  · exact E382F.s3 q hq hd
  · exact E382F.s4 q hq hd
  · exact E382F.s5 q hq hd
  · exact E382F.s6 q hq hd
  · exact E382F.s7 q hq hd
  · exact E382F.s8 q hq hd
  · exact E382F.s9 q hq hd
  · exact E382F.s10 q hq hd
  · exact E382F.s11 q hq hd
  · exact E382F.s12 q hq hd
  · exact E382F.s13 q hq hd
  · exact E382F.s14 q hq hd
  · exact E382F.s15 q hq hd
  · exact E382F.s16 q hq hd
  · exact E382F.s17 q hq hd
