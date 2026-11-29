import OMAReductions.R_oeis_a000215_R2_H4_R1

-- Reduction oeis-a000215.R2.H4.R1.H1.R1 of step oeis-a000215.R2.H4.R1.H1 (the x = 4 mod 8 case of
-- Hasler's converse).
-- Credit: @thepigeonslastflight
-- It settles the families x = 20 p^k and x = 28 p^k by the predecessor test (as the 40 p^k family in
-- the parent). Only the explicit classes listed in H2, H3 and H4 survive; H1 is the rest of the case.
-- H2 (the 20 p^k classes) and H3 (most 28 p^k classes) are closed by the mod p^2 refinement, with
-- the factorisations of 2^(20 p) - 1 and 2^(28 p) - 1; H4 holds the 28 p^k classes that survive it.

namespace OMA.R_oeis_a000215_R2_H4_R1_H1_R1
open OMA.R_oeis_a000215_R2 OMA.R_oeis_a000215_R2_H4_R1

/-- The case x = 4 mod 8 outside the families x = 20 p^k and x = 28 p^k. -/
def H1 : Prop := ∀ x : ℕ, 4 < x → x % 8 = 4 → ¬ (x - 1).Prime →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
      x ≠ 4 * p ^ k ∧ x ≠ 12 * p ^ k ∧ x ≠ 20 * p ^ k ∧ x ≠ 28 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p ^ a < r → x = 4 * p ^ a * r → p = 3 ∧ 1 < a ∧ 5 ∣ x - 1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36 * 11 ^ k ∧ x ≠ 36 * 71 ^ k) →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

/-- The classes of the family x = 20 p^k that survive the predecessor test. -/
def H2 : Prop := ∀ p k : ℕ, k ≠ 0 →
    ((p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13)) →
    ¬ ((20 * p ^ k) ^ 4 - 1 ∣ 2 ^ (20 * p ^ k) - 1)

/-- Classes of the family x = 28 p^k that survive the predecessor test and that the mod p^2
    refinement settles (2^(28 p) - 1 is fully factored for these p). -/
def H3 : Prop := ∀ p k : ℕ, k ≠ 0 →
    ((p = 3 ∧ k % 84 ≠ 51 ∧ k % 84 ≠ 79) ∨ (p = 5 ∧ k % 4 = 0) ∨ (p = 11 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 112 = 16) ∨ (p = 19 ∧ k % 112 = 80)) →
    ¬ ((28 * p ^ k) ^ 4 - 1 ∣ 2 ^ (28 * p ^ k) - 1)

/-- The remaining classes of the family x = 28 p^k: here a divisor of 2^(28 p) - 1 that is -1 mod p^2
    survives the refinement, so a deeper level (mod p^3) or another argument is needed. -/
def H4 : Prop := ∀ p k : ℕ, k ≠ 0 →
    ((p = 3 ∧ (k % 84 = 51 ∨ k % 84 = 79)) ∨ (p = 5 ∧ k % 14 = 7) ∨ (p = 53 ∧ k % 252 = 7)) →
    ¬ ((28 * p ^ k) ^ 4 - 1 ∣ 2 ^ (28 * p ^ k) - 1)

/-- A divisor of x - 1 is prime to every prime q dividing x, so q^e can be removed. -/
lemma strip_part (x d q e N : ℕ) (hx : 0 < x) (hq : q.Prime) (qx : q ∣ x)
    (hd : d ∣ q ^ e * N) (dx : d ∣ x - 1) : d ∣ N := by
  have qd : ¬ q ∣ d := by
    intro h
    have h3 : q ∣ x - (x - 1) := Nat.dvd_sub qx (h.trans dx)
    rw [show x - (x - 1) = 1 by omega] at h3
    exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
  have cop : Nat.Coprime d (q ^ e) :=
    Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hq).mpr qd).symm
  exact cop.dvd_of_dvd_mul_left hd

-- conclusion for c = 20:
--   (p = 3 ∧ k % 5 = 3) ∨
--      (p = 7 ∧ k % 40 = 34) ∨
--      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13)

set_option maxRecDepth 100000 in
lemma twenty_leaf_0 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 1 * (1 * (1 * 1)) ∣ 20 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * 1)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp (List.replicate 1 2)
    (fun q hq => by rw [List.eq_of_mem_replicate hq]; exact Nat.prime_two) (by simpa using plus)
  exact (two (List.eq_of_mem_replicate this)).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_1 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 1 * (1 * (1 * 41)) ∣ 20 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * 41)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 3, 7] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 20 3 k 41 8 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · clear plus
    have c0 := exact_class 20 7 k 41 40 34 [2, 2, 2, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inr (Or.inl ⟨rfl, c0⟩)

set_option maxRecDepth 100000 in
lemma twenty_leaf_2 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 1 * (1 * (31 * 1)) ∣ 20 * p ^ k - 1) (plus : p ∣ 1 * (1 * (31 * 1)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 2] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_3 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 1 * (1 * (31 * 41)) ∣ 20 * p ^ k - 1) (plus : p ∣ 1 * (1 * (31 * 41)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 3, 53] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 20 3 k 41 8 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · clear plus
    have c0 := exact_class 20 53 k 31 30 26 [2, 3, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 20 53 k 41 40 18 [2, 2, 2, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twenty_leaf_4 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 1 * (11 * (1 * 1)) ∣ 20 * p ^ k - 1) (plus : p ∣ 1 * (11 * (1 * 1)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 2, 3] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 20 3 k 11 5 3 [5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inl ⟨rfl, c0⟩

set_option maxRecDepth 100000 in
lemma twenty_leaf_5 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 1 * (11 * (1 * 41)) ∣ 20 * p ^ k - 1) (plus : p ∣ 1 * (11 * (1 * 41)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 2, 113] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 20 113 k 41 10 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_6 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 1 * (11 * (31 * 1)) ∣ 20 * p ^ k - 1) (plus : p ∣ 1 * (11 * (31 * 1)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 3, 3, 19] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 20 3 k 11 5 3 [5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 20 3 k 31 30 22 [2, 3, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 20 3 k 11 5 3 [5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 20 3 k 31 30 22 [2, 3, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 20 19 k 11 10 8 [2, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 20 19 k 31 15 13 [3, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inr (Or.inr (⟨rfl, ⟨c0, c1⟩⟩))

set_option maxRecDepth 100000 in
lemma twenty_leaf_7 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 1 * (11 * (31 * 41)) ∣ 20 * p ^ k - 1) (plus : p ∣ 1 * (11 * (31 * 41)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 6991] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 20 6991 k 31 5 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_8 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 3 * (1 * (1 * 1)) ∣ 20 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * 1)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 2] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_9 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 3 * (1 * (1 * 41)) ∣ 20 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * 41)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 2, 31] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 20 31 k 3 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_10 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 3 * (1 * (31 * 1)) ∣ 20 * p ^ k - 1) (plus : p ∣ 3 * (1 * (31 * 1)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 47] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 20 47 k 31 5 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_11 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 3 * (1 * (31 * 41)) ∣ 20 * p ^ k - 1) (plus : p ∣ 3 * (1 * (31 * 41)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 1907] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 20 1907 k 31 5 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_12 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 3 * (11 * (1 * 1)) ∣ 20 * p ^ k - 1) (plus : p ∣ 3 * (11 * (1 * 1)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 17] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 20 17 k 3 2 1 [2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 20 17 k 11 10 6 [2, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twenty_leaf_13 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 3 * (11 * (1 * 41)) ∣ 20 * p ^ k - 1) (plus : p ∣ 3 * (11 * (1 * 41)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 677] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 20 677 k 3 2 1 [2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 20 677 k 11 10 6 [2, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 20 677 k 41 20 9 [2, 2, 5] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twenty_leaf_14 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 3 * (11 * (31 * 1)) ∣ 20 * p ^ k - 1) (plus : p ∣ 3 * (11 * (31 * 1)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim

set_option maxRecDepth 100000 in
lemma twenty_leaf_15 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 20 * p ^ k)
    (dh : 3 * (11 * (31 * 41)) ∣ 20 * p ^ k - 1) (plus : p ∣ 3 * (11 * (31 * 41)) + 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 7, 7, 107] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 20 7 k 3 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 20 7 k 3 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 20 107 k 41 10 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem twenty_prime_power (p k : ℕ) (hp : p.Prime) (odd : p ≠ 2) (hk : k ≠ 0)
    (test : (20 * p ^ k) ^ 4 - 1 ∣ 2 ^ (20 * p ^ k) - 1) :
    (p = 3 ∧ k % 5 = 3) ∨
      (p = 7 ∧ k % 40 = 34) ∨
      (p = 19 ∧ k % 10 = 8 ∧ k % 15 = 13) := by
  obtain ⟨d, hd, dh, plus⟩ := divisor_before 20 p k (by decide) hp hk test
  clear test
  have hpos : 0 < 20 * p ^ k := Nat.mul_pos (by norm_num) (Nat.pow_pos hp.pos)
  have two : p ≠ 2 := odd
  have hN : 2 ^ 20 - 1 = 5 ^ 2 * (3 * (11 * (31 * 41))) := by norm_num
  rw [hN] at hd
  have hd' := strip_part _ d 5 2 _ hpos (by norm_num) (dvd_mul_of_dvd_left (by norm_num) _) hd dh
  clear hd
  obtain ⟨a0, d0, ha0, hr0, rfl⟩ := Nat.dvd_mul.mp hd'
  obtain ⟨a1, d1, ha1, hr1, rfl⟩ := Nat.dvd_mul.mp hr0
  obtain ⟨a2, a3, ha2, hr2, rfl⟩ := Nat.dvd_mul.mp hr1
  have h0 := (Nat.dvd_prime (by norm_num)).mp ha0
  have h1 := (Nat.dvd_prime (by norm_num)).mp ha1
  have h2 := (Nat.dvd_prime (by norm_num)).mp ha2
  have h3 := (Nat.dvd_prime (by norm_num)).mp hr2
  rcases h0 with rfl | rfl
  · rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · exact twenty_leaf_0 p k hp two hk hpos dh plus
        · exact twenty_leaf_1 p k hp two hk hpos dh plus
      · rcases h3 with rfl | rfl
        · exact twenty_leaf_2 p k hp two hk hpos dh plus
        · exact twenty_leaf_3 p k hp two hk hpos dh plus
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · exact twenty_leaf_4 p k hp two hk hpos dh plus
        · exact twenty_leaf_5 p k hp two hk hpos dh plus
      · rcases h3 with rfl | rfl
        · exact twenty_leaf_6 p k hp two hk hpos dh plus
        · exact twenty_leaf_7 p k hp two hk hpos dh plus
  · rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · exact twenty_leaf_8 p k hp two hk hpos dh plus
        · exact twenty_leaf_9 p k hp two hk hpos dh plus
      · rcases h3 with rfl | rfl
        · exact twenty_leaf_10 p k hp two hk hpos dh plus
        · exact twenty_leaf_11 p k hp two hk hpos dh plus
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · exact twenty_leaf_12 p k hp two hk hpos dh plus
        · exact twenty_leaf_13 p k hp two hk hpos dh plus
      · rcases h3 with rfl | rfl
        · exact twenty_leaf_14 p k hp two hk hpos dh plus
        · exact twenty_leaf_15 p k hp two hk hpos dh plus

-- conclusion for c = 28:
--   (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
--      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
--      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
--      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
--      (p = 19 ∧ k % 112 = 80) ∨
--      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7)

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_0 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (1 * (1 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * (1 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp (List.replicate 1 2)
    (fun q hq => by rw [List.eq_of_mem_replicate hq]; exact Nat.prime_two) (by simpa using plus)
  exact (two (List.eq_of_mem_replicate this)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_1 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (1 * (1 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * (1 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 2, 2, 2] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_2 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (1 * (1 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * (1 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 3, 19] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inl ⟨rfl, Or.inl c0⟩
  · clear plus
    have c0 := exact_class 28 19 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c0⟩))))

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_3 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (1 * (1 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * (1 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 3, 13, 23] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 13 k 127 63 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · clear plus
    have c0 := exact_class 28 23 k 113 112 32 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 23 k 127 126 77 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_4 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (1 * (43 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * (43 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 11] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 11 k 43 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_5 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (1 * (43 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * (43 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2731] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 2731 k 43 14 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_6 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (1 * (43 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * (43 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 3, 3, 3, 3, 3, 5] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 5 k 43 42 25 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 5 k 113 112 32 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_7 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (1 * (43 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (1 * (43 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 3, 3, 34283] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 34283 k 113 8 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_8 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (29 * (1 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (29 * (1 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 3, 5] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inl ⟨rfl, Or.inr (Or.inl c0)⟩
  · clear plus
    have c0 := exact_class 28 5 k 29 14 7 [2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inr (Or.inl ⟨rfl, Or.inl c0⟩)

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_9 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (29 * (1 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (29 * (1 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 3, 307] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 307 k 29 4 2 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 307 k 127 126 7 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_10 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (29 * (1 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (29 * (1 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 11, 149] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 11 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 11 k 113 56 48 [2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 149 k 29 14 7 [2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 149 k 113 56 16 [2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_11 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (29 * (1 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (29 * (1 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 5, 20809] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 5 k 127 42 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 20809 k 29 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_12 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (29 * (43 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (29 * (43 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 2, 3, 13] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 13 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_13 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (29 * (43 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (29 * (43 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 3, 5, 5279] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 5 k 127 42 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 5279 k 29 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_14 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (29 * (43 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (29 * (43 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 8807] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 8807 k 29 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_15 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (1 * (29 * (43 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (1 * (29 * (43 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2267, 3947] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 2267 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 3947 k 127 42 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_16 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (1 * (1 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (1 * (1 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 3] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl c0))⟩

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_17 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (1 * (1 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (1 * (1 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 3, 53] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1⟩)))⟩
  · clear plus
    have c0 := exact_class 28 53 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 53 k 127 126 7 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, ⟨c0, c1⟩⟩)))))

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_18 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (1 * (1 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (1 * (1 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 283] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 283 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 283 k 113 28 12 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_19 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (1 * (1 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (1 * (1 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 17939] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 17939 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_20 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (1 * (43 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (1 * (43 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 3, 3, 3] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1⟩))))⟩
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1⟩))))⟩
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1⟩))))⟩

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_21 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (1 * (43 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (1 * (43 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 3, 3, 37, 41] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 37 k 43 6 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 41 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_22 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (1 * (43 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (1 * (43 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 3037] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 3037 k 43 14 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_23 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (1 * (43 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (1 * (43 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 17, 90749] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 17 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 90749 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_24 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (29 * (1 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (29 * (1 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 73] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 73 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 73 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_25 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (29 * (1 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (29 * (1 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 1151] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 1151 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_26 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (29 * (1 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (29 * (1 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 3, 2731] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 2731 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_27 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (29 * (1 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (29 * (1 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 2, 2, 2, 3, 5419] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c3 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 5419 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_28 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (29 * (43 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (29 * (43 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 1559] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 1559 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_29 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (29 * (43 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (29 * (43 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 11, 35993] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 11 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 35993 k 43 14 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_30 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (29 * (43 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (29 * (43 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 3, 3, 19571] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c3 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c3 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 19571 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_31 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 1 * (5 * (29 * (43 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 1 * (5 * (29 * (43 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 3, 3, 3, 19, 87211] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c3 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c4 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c3 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c4 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · clear plus
    have c0 := exact_class 28 3 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 3 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 3 k 43 42 37 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c3 := exact_class 28 3 k 113 112 80 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c4 := exact_class 28 3 k 127 126 119 [2, 3, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 19 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 87211 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_32 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (1 * (1 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * (1 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_33 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (1 * (1 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * (1 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 191] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 191 k 127 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_34 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (1 * (1 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * (1 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 5, 17] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 5 k 3 2 0 [2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 5 k 113 112 32 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inr (Or.inl ⟨rfl, Or.inr (⟨c0, c1⟩)⟩)
  · clear plus
    have c0 := exact_class 28 17 k 3 2 0 [2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 17 k 113 112 16 [2, 2, 2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨c0, c1⟩⟩)))

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_35 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (1 * (1 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * (1 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 11, 19, 103] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 11 k 127 63 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 19 k 127 3 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 103 k 127 9 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_36 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (1 * (43 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * (43 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 5, 13] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 5 k 3 2 0 [2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 5 k 43 42 25 [2, 3, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega
  · exact (pow_no_class 28 13 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_37 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (1 * (43 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * (43 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_38 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (1 * (43 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * (43 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 37, 197] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 37 k 43 6 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 197 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_39 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (1 * (43 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (1 * (43 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 5, 73, 317] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 5 k 127 42 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 73 k 113 16 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 317 k 43 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_40 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (29 * (1 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (29 * (1 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 11] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 11 k 3 2 0 [2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 11 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨c0, c1⟩⟩))

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_41 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (29 * (1 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (29 * (1 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 5, 5, 13, 17] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 5 k 127 42 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 5 k 127 42 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 13 k 127 63 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 17 k 127 63 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_42 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (29 * (1 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (29 * (1 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 1229] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 1229 k 3 2 0 [2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 1229 k 29 28 14 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 1229 k 113 28 4 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_43 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (29 * (1 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (29 * (1 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 181, 3449] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 181 k 29 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 3449 k 127 6 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_44 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (29 * (43 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (29 * (43 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 1871] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 1871 k 43 14 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_45 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (29 * (43 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (29 * (43 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 41, 2897] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 41 k 43 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 2897 k 43 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_46 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (29 * (43 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (29 * (43 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 13, 71, 229] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 13 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 71 k 113 16 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 229 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_47 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (1 * (29 * (43 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (1 * (29 * (43 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 53, 157, 1613] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 53 k 29 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 157 k 113 8 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 1613 k 43 14 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_48 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (1 * (1 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (1 * (1 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_49 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (1 * (1 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (1 * (1 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 953] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 953 k 127 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_50 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (1 * (1 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (1 * (1 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 2, 53] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · clear plus
    have c0 := exact_class 28 53 k 3 2 0 [2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c1 := exact_class 28 53 k 5 4 3 [2, 2] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    have c2 := exact_class 28 53 k 113 28 8 [2, 2, 7] (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hpos
      (dvd_trans (by norm_num) dh)
    omega

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_51 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (1 * (1 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (1 * (1 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 37, 2909] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 37 k 127 9 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 2909 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_52 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (1 * (43 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (1 * (43 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 17, 19] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 17 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 19 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_53 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (1 * (43 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (1 * (43 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 20479] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 20479 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_54 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (1 * (43 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (1 * (43 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 11, 3313] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 11 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 3313 k 43 14 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_55 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (1 * (43 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (1 * (43 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 23, 100613] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 23 k 43 21 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 100613 k 43 3 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_56 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (29 * (1 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (29 * (1 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 109] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 109 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_57 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (29 * (1 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (29 * (1 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 23, 1201] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 23 k 29 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 1201 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_58 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (29 * (1 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (29 * (1 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 12289] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 12289 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_59 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (29 * (1 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (29 * (1 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 743, 4201] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 743 k 113 16 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 4201 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_60 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (29 * (43 * (1 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (29 * (43 * (1 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 47, 199] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 47 k 43 7 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim
  · exact (pow_no_class 28 199 k 5 2 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_61 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (29 * (43 * (1 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (29 * (43 * (1 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 148471] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (pow_no_class 28 148471 k 5 1 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_62 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (29 * (43 * (113 * 1)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (29 * (43 * (113 * 1)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 1056833] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact (two rfl).elim
  · exact (pow_no_class 28 1056833 k 43 14 (by decide +kernel) (by decide +kernel) hpos
        (dvd_trans (by norm_num) dh)).elim

set_option maxRecDepth 100000 in
lemma twentyeight_leaf_63 (p k : ℕ) (hp : p.Prime) (two : p ≠ 2) (hk : k ≠ 0) (hpos : 0 < 28 * p ^ k)
    (dh : 3 * (5 * (29 * (43 * (113 * 127)))) ∣ 28 * p ^ k - 1) (plus : p ∣ 3 * (5 * (29 * (43 * (113 * 127)))) + 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  have := prime_mem_of_dvd hp [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by norm_num) (by simpa using plus)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim
  · exact (two rfl).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem twentyeight_prime_power (p k : ℕ) (hp : p.Prime) (odd : p ≠ 2) (hk : k ≠ 0)
    (test : (28 * p ^ k) ^ 4 - 1 ∣ 2 ^ (28 * p ^ k) - 1) :
    (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨ (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7) := by
  obtain ⟨d, hd, dh, plus⟩ := divisor_before 28 p k (by decide) hp hk test
  clear test
  have hpos : 0 < 28 * p ^ k := Nat.mul_pos (by norm_num) (Nat.pow_pos hp.pos)
  have two : p ≠ 2 := odd
  have hd' : d ∣ 3 * (5 * (29 * (43 * (113 * 127)))) := by
    have hN : 2 ^ 28 - 1 = 3 * (5 * (29 * (43 * (113 * 127)))) := by norm_num
    rwa [hN] at hd
  clear hd
  obtain ⟨a0, d0, ha0, hr0, rfl⟩ := Nat.dvd_mul.mp hd'
  obtain ⟨a1, d1, ha1, hr1, rfl⟩ := Nat.dvd_mul.mp hr0
  obtain ⟨a2, d2, ha2, hr2, rfl⟩ := Nat.dvd_mul.mp hr1
  obtain ⟨a3, d3, ha3, hr3, rfl⟩ := Nat.dvd_mul.mp hr2
  obtain ⟨a4, a5, ha4, hr4, rfl⟩ := Nat.dvd_mul.mp hr3
  have h0 := (Nat.dvd_prime (by norm_num)).mp ha0
  have h1 := (Nat.dvd_prime (by norm_num)).mp ha1
  have h2 := (Nat.dvd_prime (by norm_num)).mp ha2
  have h3 := (Nat.dvd_prime (by norm_num)).mp ha3
  have h4 := (Nat.dvd_prime (by norm_num)).mp ha4
  have h5 := (Nat.dvd_prime (by norm_num)).mp hr4
  rcases h0 with rfl | rfl
  · rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_0 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_1 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_2 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_3 p k hp two hk hpos dh plus
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_4 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_5 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_6 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_7 p k hp two hk hpos dh plus
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_8 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_9 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_10 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_11 p k hp two hk hpos dh plus
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_12 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_13 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_14 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_15 p k hp two hk hpos dh plus
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_16 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_17 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_18 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_19 p k hp two hk hpos dh plus
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_20 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_21 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_22 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_23 p k hp two hk hpos dh plus
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_24 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_25 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_26 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_27 p k hp two hk hpos dh plus
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_28 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_29 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_30 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_31 p k hp two hk hpos dh plus
  · rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_32 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_33 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_34 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_35 p k hp two hk hpos dh plus
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_36 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_37 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_38 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_39 p k hp two hk hpos dh plus
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_40 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_41 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_42 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_43 p k hp two hk hpos dh plus
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_44 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_45 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_46 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_47 p k hp two hk hpos dh plus
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_48 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_49 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_50 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_51 p k hp two hk hpos dh plus
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_52 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_53 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_54 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_55 p k hp two hk hpos dh plus
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_56 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_57 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_58 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_59 p k hp two hk hpos dh plus
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_60 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_61 p k hp two hk hpos dh plus
          · rcases h5 with rfl | rfl
            · exact twentyeight_leaf_62 p k hp two hk hpos dh plus
            · exact twentyeight_leaf_63 p k hp two hk hpos dh plus


/-- The classes left by the predecessor test, split into those of H3 and those of H4. -/
lemma split28 (p k : ℕ)
    (h : (p = 3 ∧ (k % 112 = 80 ∨ k % 28 = 14 ∨ k % 4 = 3 ∨ (k % 4 = 3 ∧ k % 126 = 119) ∨
        (k % 4 = 3 ∧ k % 42 = 37))) ∨
      (p = 5 ∧ (k % 14 = 7 ∨ (k % 2 = 0 ∧ k % 112 = 32))) ∨
      (p = 11 ∧ k % 2 = 0 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 2 = 0 ∧ k % 112 = 16) ∨
      (p = 19 ∧ k % 112 = 80) ∨
      (p = 53 ∧ k % 4 = 3 ∧ k % 126 = 7)) :
    ((p = 3 ∧ k % 84 ≠ 51 ∧ k % 84 ≠ 79) ∨ (p = 5 ∧ k % 4 = 0) ∨ (p = 11 ∧ k % 28 = 14) ∨
      (p = 17 ∧ k % 112 = 16) ∨ (p = 19 ∧ k % 112 = 80)) ∨
    ((p = 3 ∧ (k % 84 = 51 ∨ k % 84 = 79)) ∨ (p = 5 ∧ k % 14 = 7) ∨ (p = 53 ∧ k % 252 = 7)) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · by_cases hc : k % 84 = 51 ∨ k % 84 = 79
    · exact Or.inr (Or.inl ⟨rfl, hc⟩)
    · exact Or.inl (Or.inl ⟨rfl, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, h.2⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.2⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000215_R2_H4_R1.H1 := by
  intro g1 g2 g3 g4 x big h4 np fam fam2 fam36 sym mbound split test
  by_cases e20 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 20 * p ^ k
  · obtain ⟨p, k, hp, hp2, hk, rfl⟩ := e20
    exact g2 p k hk (twenty_prime_power p k hp hp2 hk test) test
  by_cases e28 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 28 * p ^ k
  · obtain ⟨p, k, hp, hp2, hk, rfl⟩ := e28
    rcases split28 p k (twentyeight_prime_power p k hp hp2 hk test) with h | h
    · exact g3 p k hk h test
    · exact g4 p k hk h test
  exact g1 x big h4 np
    (fun p k hp hp2 hk => ⟨(fam p k hp hp2 hk).1, (fam p k hp hp2 hk).2,
      fun h => e20 ⟨p, k, hp, hp2, hk, h⟩, fun h => e28 ⟨p, k, hp, hp2, hk, h⟩⟩)
    fam2 fam36 sym mbound split test

end OMA.R_oeis_a000215_R2_H4_R1_H1_R1
