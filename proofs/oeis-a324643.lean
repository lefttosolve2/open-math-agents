import OMAStatements.S_oeis_a324643

namespace OMA_oeis_a324643_disproof

open OMA.S_oeis_a324643

private lemma zmod_pow_even (n : ℕ) (a : ZMod n) (e e' r r' : ℕ) (he : e' = e + e)
    (h : a ^ e = (r : ZMod n))
    (h2 : r * r % n = r' % n) : a ^ e' = (r' : ZMod n) := by
  rw [he, pow_add, h, ← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h2

private lemma zmod_pow_odd (n : ℕ) (a : ZMod n) (b : ℕ) (ha : a = (b : ZMod n))
    (e e' r r' : ℕ) (he : e' = 1 + (e + e))
    (h : a ^ e = (r : ZMod n))
    (h2 : b * (r * r) % n = r' % n) : a ^ e' = (r' : ZMod n) := by
  rw [he, pow_add, pow_one, pow_add, h, ha, ← Nat.cast_mul, ← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h2

private lemma zmod_ne_one {n r : ℕ} (hr : r % n ≠ 1 % n) : (r : ZMod n) ≠ 1 := by
  intro h
  exact hr ((ZMod.natCast_eq_natCast_iff' r 1 n).mp (by simpa using h))

private lemma land_step (a b a' b' c' c : ℕ)
    (ha : a / 2 = a') (hb : b / 2 = b') (hrec : (a' &&& b') = c')
    (hc : (if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) + 2 * c' = c) :
    (a &&& b) = c := by
  rw [← hc]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    split_ifs with h
    · have ha1 : (a % 2 = 1) := h.1
      have hb1 : (b % 2 = 1) := h.2
      simp [ha1, hb1, Nat.add_mod]
    · simp
      omega
  | succ k =>
    simp only [Nat.testBit_succ]
    have hdiv : ((if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) + 2 * c') / 2 = c' := by
      split_ifs <;> omega
    rw [hdiv, ← hrec, Nat.testBit_land, ← ha, ← hb]
    have hdiv_and : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp [Nat.testBit_div_two]
    rw [hdiv_and, Nat.testBit_land]

private lemma p86533_full : (2 : ZMod 86533) ^ 86532 = (1 : ZMod 86533) := by
  have ha : (2 : ZMod 86533) = ((2 : ℕ) : ZMod 86533) := by norm_num
  have h0 : (2 : ZMod 86533) ^ 0 = ((1 : ℕ) : ZMod 86533) := by simp
  have h1 : (2 : ZMod 86533) ^ 1 = ((2 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 0 1 1 2 (by norm_num) h0 (by norm_num)
  have h2 : (2 : ZMod 86533) ^ 2 = ((4 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 1 2 2 4 (by norm_num) h1 (by norm_num)
  have h3 : (2 : ZMod 86533) ^ 5 = ((32 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 2 5 4 32 (by norm_num) h2 (by norm_num)
  have h4 : (2 : ZMod 86533) ^ 10 = ((1024 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 5 10 32 1024 (by norm_num) h3 (by norm_num)
  have h5 : (2 : ZMod 86533) ^ 21 = ((20360 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 10 21 1024 20360 (by norm_num) h4 (by norm_num)
  have h6 : (2 : ZMod 86533) ^ 42 = ((36530 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 21 42 20360 36530 (by norm_num) h5 (by norm_num)
  have h7 : (2 : ZMod 86533) ^ 84 = ((15507 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 42 84 36530 15507 (by norm_num) h6 (by norm_num)
  have h8 : (2 : ZMod 86533) ^ 169 = ((70217 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 84 169 15507 70217 (by norm_num) h7 (by norm_num)
  have h9 : (2 : ZMod 86533) ^ 338 = ((36348 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 169 338 70217 36348 (by norm_num) h8 (by norm_num)
  have h10 : (2 : ZMod 86533) ^ 676 = ((77793 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 338 676 36348 77793 (by norm_num) h9 (by norm_num)
  have h11 : (2 : ZMod 86533) ^ 1352 = ((65494 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 676 1352 77793 65494 (by norm_num) h10 (by norm_num)
  have h12 : (2 : ZMod 86533) ^ 2704 = ((23226 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 1352 2704 65494 23226 (by norm_num) h11 (by norm_num)
  have h13 : (2 : ZMod 86533) ^ 5408 = ((354 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 2704 5408 23226 354 (by norm_num) h12 (by norm_num)
  have h14 : (2 : ZMod 86533) ^ 10816 = ((38783 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 5408 10816 354 38783 (by norm_num) h13 (by norm_num)
  have h15 : (2 : ZMod 86533) ^ 21633 = ((8966 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 10816 21633 38783 8966 (by norm_num) h14 (by norm_num)
  have h16 : (2 : ZMod 86533) ^ 43266 = ((86532 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 21633 43266 8966 86532 (by norm_num) h15 (by norm_num)
  have h17 : (2 : ZMod 86533) ^ 86532 = ((1 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 43266 86532 86532 1 (by norm_num) h16 (by norm_num)
  rw [h17]; norm_num

private lemma p86533_d2 : (2 : ZMod 86533) ^ 43266 = (86532 : ZMod 86533) := by
  have ha : (2 : ZMod 86533) = ((2 : ℕ) : ZMod 86533) := by norm_num
  have h0 : (2 : ZMod 86533) ^ 0 = ((1 : ℕ) : ZMod 86533) := by simp
  have h1 : (2 : ZMod 86533) ^ 1 = ((2 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 0 1 1 2 (by norm_num) h0 (by norm_num)
  have h2 : (2 : ZMod 86533) ^ 2 = ((4 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 1 2 2 4 (by norm_num) h1 (by norm_num)
  have h3 : (2 : ZMod 86533) ^ 5 = ((32 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 2 5 4 32 (by norm_num) h2 (by norm_num)
  have h4 : (2 : ZMod 86533) ^ 10 = ((1024 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 5 10 32 1024 (by norm_num) h3 (by norm_num)
  have h5 : (2 : ZMod 86533) ^ 21 = ((20360 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 10 21 1024 20360 (by norm_num) h4 (by norm_num)
  have h6 : (2 : ZMod 86533) ^ 42 = ((36530 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 21 42 20360 36530 (by norm_num) h5 (by norm_num)
  have h7 : (2 : ZMod 86533) ^ 84 = ((15507 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 42 84 36530 15507 (by norm_num) h6 (by norm_num)
  have h8 : (2 : ZMod 86533) ^ 169 = ((70217 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 84 169 15507 70217 (by norm_num) h7 (by norm_num)
  have h9 : (2 : ZMod 86533) ^ 338 = ((36348 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 169 338 70217 36348 (by norm_num) h8 (by norm_num)
  have h10 : (2 : ZMod 86533) ^ 676 = ((77793 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 338 676 36348 77793 (by norm_num) h9 (by norm_num)
  have h11 : (2 : ZMod 86533) ^ 1352 = ((65494 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 676 1352 77793 65494 (by norm_num) h10 (by norm_num)
  have h12 : (2 : ZMod 86533) ^ 2704 = ((23226 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 1352 2704 65494 23226 (by norm_num) h11 (by norm_num)
  have h13 : (2 : ZMod 86533) ^ 5408 = ((354 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 2704 5408 23226 354 (by norm_num) h12 (by norm_num)
  have h14 : (2 : ZMod 86533) ^ 10816 = ((38783 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 5408 10816 354 38783 (by norm_num) h13 (by norm_num)
  have h15 : (2 : ZMod 86533) ^ 21633 = ((8966 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 10816 21633 38783 8966 (by norm_num) h14 (by norm_num)
  have h16 : (2 : ZMod 86533) ^ 43266 = ((86532 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 21633 43266 8966 86532 (by norm_num) h15 (by norm_num)
  rw [h16]; norm_num

private lemma p86533_d3 : (2 : ZMod 86533) ^ 28844 = (28078 : ZMod 86533) := by
  have ha : (2 : ZMod 86533) = ((2 : ℕ) : ZMod 86533) := by norm_num
  have h0 : (2 : ZMod 86533) ^ 0 = ((1 : ℕ) : ZMod 86533) := by simp
  have h1 : (2 : ZMod 86533) ^ 1 = ((2 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 0 1 1 2 (by norm_num) h0 (by norm_num)
  have h2 : (2 : ZMod 86533) ^ 3 = ((8 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 1 3 2 8 (by norm_num) h1 (by norm_num)
  have h3 : (2 : ZMod 86533) ^ 7 = ((128 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 3 7 8 128 (by norm_num) h2 (by norm_num)
  have h4 : (2 : ZMod 86533) ^ 14 = ((16384 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 7 14 128 16384 (by norm_num) h3 (by norm_num)
  have h5 : (2 : ZMod 86533) ^ 28 = ((10090 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 14 28 16384 10090 (by norm_num) h4 (by norm_num)
  have h6 : (2 : ZMod 86533) ^ 56 = ((45292 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 28 56 10090 45292 (by norm_num) h5 (by norm_num)
  have h7 : (2 : ZMod 86533) ^ 112 = ((13966 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 56 112 45292 13966 (by norm_num) h6 (by norm_num)
  have h8 : (2 : ZMod 86533) ^ 225 = ((7548 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 112 225 13966 7548 (by norm_num) h7 (by norm_num)
  have h9 : (2 : ZMod 86533) ^ 450 = ((33590 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 225 450 7548 33590 (by norm_num) h8 (by norm_num)
  have h10 : (2 : ZMod 86533) ^ 901 = ((55159 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 450 901 33590 55159 (by norm_num) h9 (by norm_num)
  have h11 : (2 : ZMod 86533) ^ 1802 = ((15001 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 901 1802 55159 15001 (by norm_num) h10 (by norm_num)
  have h12 : (2 : ZMod 86533) ^ 3605 = ((1869 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 1802 3605 15001 1869 (by norm_num) h11 (by norm_num)
  have h13 : (2 : ZMod 86533) ^ 7211 = ((63682 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 3605 7211 1869 63682 (by norm_num) h12 (by norm_num)
  have h14 : (2 : ZMod 86533) ^ 14422 = ((28079 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 7211 14422 63682 28079 (by norm_num) h13 (by norm_num)
  have h15 : (2 : ZMod 86533) ^ 28844 = ((28078 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 14422 28844 28079 28078 (by norm_num) h14 (by norm_num)
  rw [h15]; norm_num

private lemma p86533_d7211 : (2 : ZMod 86533) ^ 12 = (4096 : ZMod 86533) := by
  have ha : (2 : ZMod 86533) = ((2 : ℕ) : ZMod 86533) := by norm_num
  have h0 : (2 : ZMod 86533) ^ 0 = ((1 : ℕ) : ZMod 86533) := by simp
  have h1 : (2 : ZMod 86533) ^ 1 = ((2 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 0 1 1 2 (by norm_num) h0 (by norm_num)
  have h2 : (2 : ZMod 86533) ^ 3 = ((8 : ℕ) : ZMod 86533) := zmod_pow_odd 86533 (2 : ZMod 86533) 2 ha 1 3 2 8 (by norm_num) h1 (by norm_num)
  have h3 : (2 : ZMod 86533) ^ 6 = ((64 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 3 6 8 64 (by norm_num) h2 (by norm_num)
  have h4 : (2 : ZMod 86533) ^ 12 = ((4096 : ℕ) : ZMod 86533) := zmod_pow_even 86533 (2 : ZMod 86533) 6 12 64 4096 (by norm_num) h3 (by norm_num)
  rw [h4]; norm_num

private lemma p9691697_full : (3 : ZMod 9691697) ^ 9691696 = (1 : ZMod 9691697) := by
  have ha : (3 : ZMod 9691697) = ((3 : ℕ) : ZMod 9691697) := by norm_num
  have h0 : (3 : ZMod 9691697) ^ 0 = ((1 : ℕ) : ZMod 9691697) := by simp
  have h1 : (3 : ZMod 9691697) ^ 1 = ((3 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 0 1 1 3 (by norm_num) h0 (by norm_num)
  have h2 : (3 : ZMod 9691697) ^ 2 = ((9 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 1 2 3 9 (by norm_num) h1 (by norm_num)
  have h3 : (3 : ZMod 9691697) ^ 4 = ((81 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 2 4 9 81 (by norm_num) h2 (by norm_num)
  have h4 : (3 : ZMod 9691697) ^ 9 = ((19683 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 4 9 81 19683 (by norm_num) h3 (by norm_num)
  have h5 : (3 : ZMod 9691697) ^ 18 = ((9444306 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 9 18 19683 9444306 (by norm_num) h4 (by norm_num)
  have h6 : (3 : ZMod 9691697) ^ 36 = ((8932023 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 18 36 9444306 8932023 (by norm_num) h5 (by norm_num)
  have h7 : (3 : ZMod 9691697) ^ 73 = ((8390142 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 36 73 8932023 8390142 (by norm_num) h6 (by norm_num)
  have h8 : (3 : ZMod 9691697) ^ 147 = ((4181215 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 73 147 8390142 4181215 (by norm_num) h7 (by norm_num)
  have h9 : (3 : ZMod 9691697) ^ 295 = ((1918202 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 147 295 4181215 1918202 (by norm_num) h8 (by norm_num)
  have h10 : (3 : ZMod 9691697) ^ 591 = ((2756504 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 295 591 1918202 2756504 (by norm_num) h9 (by norm_num)
  have h11 : (3 : ZMod 9691697) ^ 1183 = ((3720169 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 591 1183 2756504 3720169 (by norm_num) h10 (by norm_num)
  have h12 : (3 : ZMod 9691697) ^ 2366 = ((1297834 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 1183 2366 3720169 1297834 (by norm_num) h11 (by norm_num)
  have h13 : (3 : ZMod 9691697) ^ 4732 = ((4611441 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 2366 4732 1297834 4611441 (by norm_num) h12 (by norm_num)
  have h14 : (3 : ZMod 9691697) ^ 9464 = ((2222839 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 4732 9464 4611441 2222839 (by norm_num) h13 (by norm_num)
  have h15 : (3 : ZMod 9691697) ^ 18929 = ((5841234 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 9464 18929 2222839 5841234 (by norm_num) h14 (by norm_num)
  have h16 : (3 : ZMod 9691697) ^ 37858 = ((7686376 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 18929 37858 5841234 7686376 (by norm_num) h15 (by norm_num)
  have h17 : (3 : ZMod 9691697) ^ 75716 = ((4318710 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 37858 75716 7686376 4318710 (by norm_num) h16 (by norm_num)
  have h18 : (3 : ZMod 9691697) ^ 151432 = ((1930571 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 75716 151432 4318710 1930571 (by norm_num) h17 (by norm_num)
  have h19 : (3 : ZMod 9691697) ^ 302865 = ((2329223 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 151432 302865 1930571 2329223 (by norm_num) h18 (by norm_num)
  have h20 : (3 : ZMod 9691697) ^ 605731 = ((768964 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 302865 605731 2329223 768964 (by norm_num) h19 (by norm_num)
  have h21 : (3 : ZMod 9691697) ^ 1211462 = ((5507629 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 605731 1211462 768964 5507629 (by norm_num) h20 (by norm_num)
  have h22 : (3 : ZMod 9691697) ^ 2422924 = ((2603220 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 1211462 2422924 5507629 2603220 (by norm_num) h21 (by norm_num)
  have h23 : (3 : ZMod 9691697) ^ 4845848 = ((9691696 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 2422924 4845848 2603220 9691696 (by norm_num) h22 (by norm_num)
  have h24 : (3 : ZMod 9691697) ^ 9691696 = ((1 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 4845848 9691696 9691696 1 (by norm_num) h23 (by norm_num)
  rw [h24]; norm_num

private lemma p9691697_d2 : (3 : ZMod 9691697) ^ 4845848 = (9691696 : ZMod 9691697) := by
  have ha : (3 : ZMod 9691697) = ((3 : ℕ) : ZMod 9691697) := by norm_num
  have h0 : (3 : ZMod 9691697) ^ 0 = ((1 : ℕ) : ZMod 9691697) := by simp
  have h1 : (3 : ZMod 9691697) ^ 1 = ((3 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 0 1 1 3 (by norm_num) h0 (by norm_num)
  have h2 : (3 : ZMod 9691697) ^ 2 = ((9 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 1 2 3 9 (by norm_num) h1 (by norm_num)
  have h3 : (3 : ZMod 9691697) ^ 4 = ((81 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 2 4 9 81 (by norm_num) h2 (by norm_num)
  have h4 : (3 : ZMod 9691697) ^ 9 = ((19683 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 4 9 81 19683 (by norm_num) h3 (by norm_num)
  have h5 : (3 : ZMod 9691697) ^ 18 = ((9444306 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 9 18 19683 9444306 (by norm_num) h4 (by norm_num)
  have h6 : (3 : ZMod 9691697) ^ 36 = ((8932023 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 18 36 9444306 8932023 (by norm_num) h5 (by norm_num)
  have h7 : (3 : ZMod 9691697) ^ 73 = ((8390142 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 36 73 8932023 8390142 (by norm_num) h6 (by norm_num)
  have h8 : (3 : ZMod 9691697) ^ 147 = ((4181215 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 73 147 8390142 4181215 (by norm_num) h7 (by norm_num)
  have h9 : (3 : ZMod 9691697) ^ 295 = ((1918202 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 147 295 4181215 1918202 (by norm_num) h8 (by norm_num)
  have h10 : (3 : ZMod 9691697) ^ 591 = ((2756504 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 295 591 1918202 2756504 (by norm_num) h9 (by norm_num)
  have h11 : (3 : ZMod 9691697) ^ 1183 = ((3720169 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 591 1183 2756504 3720169 (by norm_num) h10 (by norm_num)
  have h12 : (3 : ZMod 9691697) ^ 2366 = ((1297834 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 1183 2366 3720169 1297834 (by norm_num) h11 (by norm_num)
  have h13 : (3 : ZMod 9691697) ^ 4732 = ((4611441 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 2366 4732 1297834 4611441 (by norm_num) h12 (by norm_num)
  have h14 : (3 : ZMod 9691697) ^ 9464 = ((2222839 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 4732 9464 4611441 2222839 (by norm_num) h13 (by norm_num)
  have h15 : (3 : ZMod 9691697) ^ 18929 = ((5841234 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 9464 18929 2222839 5841234 (by norm_num) h14 (by norm_num)
  have h16 : (3 : ZMod 9691697) ^ 37858 = ((7686376 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 18929 37858 5841234 7686376 (by norm_num) h15 (by norm_num)
  have h17 : (3 : ZMod 9691697) ^ 75716 = ((4318710 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 37858 75716 7686376 4318710 (by norm_num) h16 (by norm_num)
  have h18 : (3 : ZMod 9691697) ^ 151432 = ((1930571 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 75716 151432 4318710 1930571 (by norm_num) h17 (by norm_num)
  have h19 : (3 : ZMod 9691697) ^ 302865 = ((2329223 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 151432 302865 1930571 2329223 (by norm_num) h18 (by norm_num)
  have h20 : (3 : ZMod 9691697) ^ 605731 = ((768964 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 302865 605731 2329223 768964 (by norm_num) h19 (by norm_num)
  have h21 : (3 : ZMod 9691697) ^ 1211462 = ((5507629 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 605731 1211462 768964 5507629 (by norm_num) h20 (by norm_num)
  have h22 : (3 : ZMod 9691697) ^ 2422924 = ((2603220 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 1211462 2422924 5507629 2603220 (by norm_num) h21 (by norm_num)
  have h23 : (3 : ZMod 9691697) ^ 4845848 = ((9691696 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 2422924 4845848 2603220 9691696 (by norm_num) h22 (by norm_num)
  rw [h23]; norm_num

private lemma p9691697_d7 : (3 : ZMod 9691697) ^ 1384528 = (8616539 : ZMod 9691697) := by
  have ha : (3 : ZMod 9691697) = ((3 : ℕ) : ZMod 9691697) := by norm_num
  have h0 : (3 : ZMod 9691697) ^ 0 = ((1 : ℕ) : ZMod 9691697) := by simp
  have h1 : (3 : ZMod 9691697) ^ 1 = ((3 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 0 1 1 3 (by norm_num) h0 (by norm_num)
  have h2 : (3 : ZMod 9691697) ^ 2 = ((9 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 1 2 3 9 (by norm_num) h1 (by norm_num)
  have h3 : (3 : ZMod 9691697) ^ 5 = ((243 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 2 5 9 243 (by norm_num) h2 (by norm_num)
  have h4 : (3 : ZMod 9691697) ^ 10 = ((59049 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 5 10 243 59049 (by norm_num) h3 (by norm_num)
  have h5 : (3 : ZMod 9691697) ^ 21 = ((3012140 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 10 21 59049 3012140 (by norm_num) h4 (by norm_num)
  have h6 : (3 : ZMod 9691697) ^ 42 = ((8316080 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 21 42 3012140 8316080 (by norm_num) h5 (by norm_num)
  have h7 : (3 : ZMod 9691697) ^ 84 = ((8599742 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 42 84 8316080 8599742 (by norm_num) h6 (by norm_num)
  have h8 : (3 : ZMod 9691697) ^ 169 = ((8103739 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 84 169 8599742 8103739 (by norm_num) h7 (by norm_num)
  have h9 : (3 : ZMod 9691697) ^ 338 = ((5500910 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 169 338 8103739 5500910 (by norm_num) h8 (by norm_num)
  have h10 : (3 : ZMod 9691697) ^ 676 = ((3261183 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 338 676 5500910 3261183 (by norm_num) h9 (by norm_num)
  have h11 : (3 : ZMod 9691697) ^ 1352 = ((4864478 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 676 1352 3261183 4864478 (by norm_num) h10 (by norm_num)
  have h12 : (3 : ZMod 9691697) ^ 2704 = ((5425951 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 1352 2704 4864478 5425951 (by norm_num) h11 (by norm_num)
  have h13 : (3 : ZMod 9691697) ^ 5408 = ((1384348 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 2704 5408 5425951 1384348 (by norm_num) h12 (by norm_num)
  have h14 : (3 : ZMod 9691697) ^ 10816 = ((2603718 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 5408 10816 1384348 2603718 (by norm_num) h13 (by norm_num)
  have h15 : (3 : ZMod 9691697) ^ 21633 = ((6424375 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 10816 21633 2603718 6424375 (by norm_num) h14 (by norm_num)
  have h16 : (3 : ZMod 9691697) ^ 43266 = ((8189578 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 21633 43266 6424375 8189578 (by norm_num) h15 (by norm_num)
  have h17 : (3 : ZMod 9691697) ^ 86533 = ((5926106 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 43266 86533 8189578 5926106 (by norm_num) h16 (by norm_num)
  have h18 : (3 : ZMod 9691697) ^ 173066 = ((5682703 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 86533 173066 5926106 5682703 (by norm_num) h17 (by norm_num)
  have h19 : (3 : ZMod 9691697) ^ 346132 = ((1006026 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 173066 346132 5682703 1006026 (by norm_num) h18 (by norm_num)
  have h20 : (3 : ZMod 9691697) ^ 692264 = ((3778360 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 346132 692264 1006026 3778360 (by norm_num) h19 (by norm_num)
  have h21 : (3 : ZMod 9691697) ^ 1384528 = ((8616539 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 692264 1384528 3778360 8616539 (by norm_num) h20 (by norm_num)
  rw [h21]; norm_num

private lemma p9691697_d86533 : (3 : ZMod 9691697) ^ 112 = (4199297 : ZMod 9691697) := by
  have ha : (3 : ZMod 9691697) = ((3 : ℕ) : ZMod 9691697) := by norm_num
  have h0 : (3 : ZMod 9691697) ^ 0 = ((1 : ℕ) : ZMod 9691697) := by simp
  have h1 : (3 : ZMod 9691697) ^ 1 = ((3 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 0 1 1 3 (by norm_num) h0 (by norm_num)
  have h2 : (3 : ZMod 9691697) ^ 3 = ((27 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 1 3 3 27 (by norm_num) h1 (by norm_num)
  have h3 : (3 : ZMod 9691697) ^ 7 = ((2187 : ℕ) : ZMod 9691697) := zmod_pow_odd 9691697 (3 : ZMod 9691697) 3 ha 3 7 27 2187 (by norm_num) h2 (by norm_num)
  have h4 : (3 : ZMod 9691697) ^ 14 = ((4782969 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 7 14 2187 4782969 (by norm_num) h3 (by norm_num)
  have h5 : (3 : ZMod 9691697) ^ 28 = ((6887917 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 14 28 4782969 6887917 (by norm_num) h4 (by norm_num)
  have h6 : (3 : ZMod 9691697) ^ 56 = ((4559275 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 28 56 6887917 4559275 (by norm_num) h5 (by norm_num)
  have h7 : (3 : ZMod 9691697) ^ 112 = ((4199297 : ℕ) : ZMod 9691697) := zmod_pow_even 9691697 (3 : ZMod 9691697) 56 112 4559275 4199297 (by norm_num) h6 (by norm_num)
  rw [h7]; norm_num

private lemma land_1 : (213701918850 &&& 222627994758) = 213701918850 := by
  have h0 : (0 &&& 0) = 0 := by simp
  have h1 : (1 &&& 1) = 1 := land_step 1 1 0 0 0 1 (by norm_num) (by norm_num) h0 (by norm_num)
  have h2 : (3 &&& 3) = 3 := land_step 3 3 1 1 1 3 (by norm_num) (by norm_num) h1 (by norm_num)
  have h3 : (6 &&& 6) = 6 := land_step 6 6 3 3 3 6 (by norm_num) (by norm_num) h2 (by norm_num)
  have h4 : (12 &&& 12) = 12 := land_step 12 12 6 6 6 12 (by norm_num) (by norm_num) h3 (by norm_num)
  have h5 : (24 &&& 25) = 24 := land_step 24 25 12 12 12 24 (by norm_num) (by norm_num) h4 (by norm_num)
  have h6 : (49 &&& 51) = 49 := land_step 49 51 24 25 24 49 (by norm_num) (by norm_num) h5 (by norm_num)
  have h7 : (99 &&& 103) = 99 := land_step 99 103 49 51 49 99 (by norm_num) (by norm_num) h6 (by norm_num)
  have h8 : (199 &&& 207) = 199 := land_step 199 207 99 103 99 199 (by norm_num) (by norm_num) h7 (by norm_num)
  have h9 : (398 &&& 414) = 398 := land_step 398 414 199 207 199 398 (by norm_num) (by norm_num) h8 (by norm_num)
  have h10 : (796 &&& 829) = 796 := land_step 796 829 398 414 398 796 (by norm_num) (by norm_num) h9 (by norm_num)
  have h11 : (1592 &&& 1658) = 1592 := land_step 1592 1658 796 829 796 1592 (by norm_num) (by norm_num) h10 (by norm_num)
  have h12 : (3184 &&& 3317) = 3184 := land_step 3184 3317 1592 1658 1592 3184 (by norm_num) (by norm_num) h11 (by norm_num)
  have h13 : (6368 &&& 6634) = 6368 := land_step 6368 6634 3184 3317 3184 6368 (by norm_num) (by norm_num) h12 (by norm_num)
  have h14 : (12737 &&& 13269) = 12737 := land_step 12737 13269 6368 6634 6368 12737 (by norm_num) (by norm_num) h13 (by norm_num)
  have h15 : (25475 &&& 26539) = 25475 := land_step 25475 26539 12737 13269 12737 25475 (by norm_num) (by norm_num) h14 (by norm_num)
  have h16 : (50950 &&& 53078) = 50950 := land_step 50950 53078 25475 26539 25475 50950 (by norm_num) (by norm_num) h15 (by norm_num)
  have h17 : (101901 &&& 106157) = 101901 := land_step 101901 106157 50950 53078 50950 101901 (by norm_num) (by norm_num) h16 (by norm_num)
  have h18 : (203802 &&& 212314) = 203802 := land_step 203802 212314 101901 106157 101901 203802 (by norm_num) (by norm_num) h17 (by norm_num)
  have h19 : (407604 &&& 424629) = 407604 := land_step 407604 424629 203802 212314 203802 407604 (by norm_num) (by norm_num) h18 (by norm_num)
  have h20 : (815208 &&& 849258) = 815208 := land_step 815208 849258 407604 424629 407604 815208 (by norm_num) (by norm_num) h19 (by norm_num)
  have h21 : (1630416 &&& 1698516) = 1630416 := land_step 1630416 1698516 815208 849258 815208 1630416 (by norm_num) (by norm_num) h20 (by norm_num)
  have h22 : (3260832 &&& 3397033) = 3260832 := land_step 3260832 3397033 1630416 1698516 1630416 3260832 (by norm_num) (by norm_num) h21 (by norm_num)
  have h23 : (6521665 &&& 6794067) = 6521665 := land_step 6521665 6794067 3260832 3397033 3260832 6521665 (by norm_num) (by norm_num) h22 (by norm_num)
  have h24 : (13043330 &&& 13588134) = 13043330 := land_step 13043330 13588134 6521665 6794067 6521665 13043330 (by norm_num) (by norm_num) h23 (by norm_num)
  have h25 : (26086660 &&& 27176268) = 26086660 := land_step 26086660 27176268 13043330 13588134 13043330 26086660 (by norm_num) (by norm_num) h24 (by norm_num)
  have h26 : (52173320 &&& 54352537) = 52173320 := land_step 52173320 54352537 26086660 27176268 26086660 52173320 (by norm_num) (by norm_num) h25 (by norm_num)
  have h27 : (104346640 &&& 108705075) = 104346640 := land_step 104346640 108705075 52173320 54352537 52173320 104346640 (by norm_num) (by norm_num) h26 (by norm_num)
  have h28 : (208693280 &&& 217410151) = 208693280 := land_step 208693280 217410151 104346640 108705075 104346640 208693280 (by norm_num) (by norm_num) h27 (by norm_num)
  have h29 : (417386560 &&& 434820302) = 417386560 := land_step 417386560 434820302 208693280 217410151 208693280 417386560 (by norm_num) (by norm_num) h28 (by norm_num)
  have h30 : (834773120 &&& 869640604) = 834773120 := land_step 834773120 869640604 417386560 434820302 417386560 834773120 (by norm_num) (by norm_num) h29 (by norm_num)
  have h31 : (1669546241 &&& 1739281209) = 1669546241 := land_step 1669546241 1739281209 834773120 869640604 834773120 1669546241 (by norm_num) (by norm_num) h30 (by norm_num)
  have h32 : (3339092482 &&& 3478562418) = 3339092482 := land_step 3339092482 3478562418 1669546241 1739281209 1669546241 3339092482 (by norm_num) (by norm_num) h31 (by norm_num)
  have h33 : (6678184964 &&& 6957124836) = 6678184964 := land_step 6678184964 6957124836 3339092482 3478562418 3339092482 6678184964 (by norm_num) (by norm_num) h32 (by norm_num)
  have h34 : (13356369928 &&& 13914249672) = 13356369928 := land_step 13356369928 13914249672 6678184964 6957124836 6678184964 13356369928 (by norm_num) (by norm_num) h33 (by norm_num)
  have h35 : (26712739856 &&& 27828499344) = 26712739856 := land_step 26712739856 27828499344 13356369928 13914249672 13356369928 26712739856 (by norm_num) (by norm_num) h34 (by norm_num)
  have h36 : (53425479712 &&& 55656998689) = 53425479712 := land_step 53425479712 55656998689 26712739856 27828499344 26712739856 53425479712 (by norm_num) (by norm_num) h35 (by norm_num)
  have h37 : (106850959425 &&& 111313997379) = 106850959425 := land_step 106850959425 111313997379 53425479712 55656998689 53425479712 106850959425 (by norm_num) (by norm_num) h36 (by norm_num)
  have h38 : (213701918850 &&& 222627994758) = 213701918850 := land_step 213701918850 222627994758 106850959425 111313997379 106850959425 213701918850 (by norm_num) (by norm_num) h37 (by norm_num)
  exact h38

private lemma land_2 : (106850959425 &&& 115777035333) = 106850959425 := by
  have h0 : (0 &&& 0) = 0 := by simp
  have h1 : (1 &&& 1) = 1 := land_step 1 1 0 0 0 1 (by norm_num) (by norm_num) h0 (by norm_num)
  have h2 : (3 &&& 3) = 3 := land_step 3 3 1 1 1 3 (by norm_num) (by norm_num) h1 (by norm_num)
  have h3 : (6 &&& 6) = 6 := land_step 6 6 3 3 3 6 (by norm_num) (by norm_num) h2 (by norm_num)
  have h4 : (12 &&& 13) = 12 := land_step 12 13 6 6 6 12 (by norm_num) (by norm_num) h3 (by norm_num)
  have h5 : (24 &&& 26) = 24 := land_step 24 26 12 13 12 24 (by norm_num) (by norm_num) h4 (by norm_num)
  have h6 : (49 &&& 53) = 49 := land_step 49 53 24 26 24 49 (by norm_num) (by norm_num) h5 (by norm_num)
  have h7 : (99 &&& 107) = 99 := land_step 99 107 49 53 49 99 (by norm_num) (by norm_num) h6 (by norm_num)
  have h8 : (199 &&& 215) = 199 := land_step 199 215 99 107 99 199 (by norm_num) (by norm_num) h7 (by norm_num)
  have h9 : (398 &&& 431) = 398 := land_step 398 431 199 215 199 398 (by norm_num) (by norm_num) h8 (by norm_num)
  have h10 : (796 &&& 862) = 796 := land_step 796 862 398 431 398 796 (by norm_num) (by norm_num) h9 (by norm_num)
  have h11 : (1592 &&& 1725) = 1592 := land_step 1592 1725 796 862 796 1592 (by norm_num) (by norm_num) h10 (by norm_num)
  have h12 : (3184 &&& 3450) = 3184 := land_step 3184 3450 1592 1725 1592 3184 (by norm_num) (by norm_num) h11 (by norm_num)
  have h13 : (6368 &&& 6900) = 6368 := land_step 6368 6900 3184 3450 3184 6368 (by norm_num) (by norm_num) h12 (by norm_num)
  have h14 : (12737 &&& 13801) = 12737 := land_step 12737 13801 6368 6900 6368 12737 (by norm_num) (by norm_num) h13 (by norm_num)
  have h15 : (25475 &&& 27603) = 25475 := land_step 25475 27603 12737 13801 12737 25475 (by norm_num) (by norm_num) h14 (by norm_num)
  have h16 : (50950 &&& 55206) = 50950 := land_step 50950 55206 25475 27603 25475 50950 (by norm_num) (by norm_num) h15 (by norm_num)
  have h17 : (101901 &&& 110413) = 101901 := land_step 101901 110413 50950 55206 50950 101901 (by norm_num) (by norm_num) h16 (by norm_num)
  have h18 : (203802 &&& 220827) = 203802 := land_step 203802 220827 101901 110413 101901 203802 (by norm_num) (by norm_num) h17 (by norm_num)
  have h19 : (407604 &&& 441654) = 407604 := land_step 407604 441654 203802 220827 203802 407604 (by norm_num) (by norm_num) h18 (by norm_num)
  have h20 : (815208 &&& 883308) = 815208 := land_step 815208 883308 407604 441654 407604 815208 (by norm_num) (by norm_num) h19 (by norm_num)
  have h21 : (1630416 &&& 1766617) = 1630416 := land_step 1630416 1766617 815208 883308 815208 1630416 (by norm_num) (by norm_num) h20 (by norm_num)
  have h22 : (3260832 &&& 3533234) = 3260832 := land_step 3260832 3533234 1630416 1766617 1630416 3260832 (by norm_num) (by norm_num) h21 (by norm_num)
  have h23 : (6521665 &&& 7066469) = 6521665 := land_step 6521665 7066469 3260832 3533234 3260832 6521665 (by norm_num) (by norm_num) h22 (by norm_num)
  have h24 : (13043330 &&& 14132938) = 13043330 := land_step 13043330 14132938 6521665 7066469 6521665 13043330 (by norm_num) (by norm_num) h23 (by norm_num)
  have h25 : (26086660 &&& 28265877) = 26086660 := land_step 26086660 28265877 13043330 14132938 13043330 26086660 (by norm_num) (by norm_num) h24 (by norm_num)
  have h26 : (52173320 &&& 56531755) = 52173320 := land_step 52173320 56531755 26086660 28265877 26086660 52173320 (by norm_num) (by norm_num) h25 (by norm_num)
  have h27 : (104346640 &&& 113063511) = 104346640 := land_step 104346640 113063511 52173320 56531755 52173320 104346640 (by norm_num) (by norm_num) h26 (by norm_num)
  have h28 : (208693280 &&& 226127022) = 208693280 := land_step 208693280 226127022 104346640 113063511 104346640 208693280 (by norm_num) (by norm_num) h27 (by norm_num)
  have h29 : (417386560 &&& 452254044) = 417386560 := land_step 417386560 452254044 208693280 226127022 208693280 417386560 (by norm_num) (by norm_num) h28 (by norm_num)
  have h30 : (834773120 &&& 904508088) = 834773120 := land_step 834773120 904508088 417386560 452254044 417386560 834773120 (by norm_num) (by norm_num) h29 (by norm_num)
  have h31 : (1669546241 &&& 1809016177) = 1669546241 := land_step 1669546241 1809016177 834773120 904508088 834773120 1669546241 (by norm_num) (by norm_num) h30 (by norm_num)
  have h32 : (3339092482 &&& 3618032354) = 3339092482 := land_step 3339092482 3618032354 1669546241 1809016177 1669546241 3339092482 (by norm_num) (by norm_num) h31 (by norm_num)
  have h33 : (6678184964 &&& 7236064708) = 6678184964 := land_step 6678184964 7236064708 3339092482 3618032354 3339092482 6678184964 (by norm_num) (by norm_num) h32 (by norm_num)
  have h34 : (13356369928 &&& 14472129416) = 13356369928 := land_step 13356369928 14472129416 6678184964 7236064708 6678184964 13356369928 (by norm_num) (by norm_num) h33 (by norm_num)
  have h35 : (26712739856 &&& 28944258833) = 26712739856 := land_step 26712739856 28944258833 13356369928 14472129416 13356369928 26712739856 (by norm_num) (by norm_num) h34 (by norm_num)
  have h36 : (53425479712 &&& 57888517666) = 53425479712 := land_step 53425479712 57888517666 26712739856 28944258833 26712739856 53425479712 (by norm_num) (by norm_num) h35 (by norm_num)
  have h37 : (106850959425 &&& 115777035333) = 106850959425 := land_step 106850959425 115777035333 53425479712 57888517666 53425479712 106850959425 (by norm_num) (by norm_num) h36 (by norm_num)
  exact h37

private lemma prime_7211 : Nat.Prime 7211 := by norm_num

private lemma prime_86533 : Nat.Prime 86533 := by
  refine lucas_primality 86533 (2 : ZMod 86533) ?_ ?_
  · rw [show (86533 - 1 : ℕ) = 86532 by norm_num, p86533_full]
  · intro q hq hdvd
    have hfac : 86533 - 1 = 2 ^ 2 * 3 * 7211 := by norm_num
    rw [hfac] at hdvd
    have hq' : q = 2 ∨ q = 3 ∨ q = 7211 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h7211
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · left
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        · right; left
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
      · right; right
        exact (Nat.prime_dvd_prime_iff_eq hq prime_7211).mp h7211
    rcases hq' with rfl | rfl | rfl
    · rw [show (86533 - 1) / 2 = 43266 by norm_num, p86533_d2]
      exact zmod_ne_one (by norm_num)
    · rw [show (86533 - 1) / 3 = 28844 by norm_num, p86533_d3]
      exact zmod_ne_one (by norm_num)
    · rw [show (86533 - 1) / 7211 = 12 by norm_num, p86533_d7211]
      exact zmod_ne_one (by norm_num)

private lemma prime_9691697 : Nat.Prime 9691697 := by
  refine lucas_primality 9691697 (3 : ZMod 9691697) ?_ ?_
  · rw [show (9691697 - 1 : ℕ) = 9691696 by norm_num, p9691697_full]
  · intro q hq hdvd
    have hfac : 9691697 - 1 = 2 ^ 4 * 7 * 86533 := by norm_num
    rw [hfac] at hdvd
    have hq' : q = 2 ∨ q = 7 ∨ q = 86533 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h86533
      · rcases hq.dvd_mul.mp h1 with h2 | h7
        · left
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        · right; left
          exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
      · right; right
        exact (Nat.prime_dvd_prime_iff_eq hq prime_86533).mp h86533
    rcases hq' with rfl | rfl | rfl
    · rw [show (9691697 - 1) / 2 = 4845848 by norm_num, p9691697_d2]
      exact zmod_ne_one (by norm_num)
    · rw [show (9691697 - 1) / 7 = 1384528 by norm_num, p9691697_d7]
      exact zmod_ne_one (by norm_num)
    · rw [show (9691697 - 1) / 86533 = 112 by norm_num, p9691697_d86533]
      exact zmod_ne_one (by norm_num)

private lemma sigma_eq_arith (k : ℕ) :
    OMA.S_oeis_a324643.sigma k = ArithmeticFunction.sigma 1 k := by
  simp [OMA.S_oeis_a324643.sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_mul_of_coprime {a b : ℕ} (hc : Nat.Coprime a b) :
    ArithmeticFunction.sigma 1 (a * b) =
      ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc

private lemma sigma_prime_pow_two {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private lemma sigma_11025 : ArithmeticFunction.sigma 1 11025 = 22971 := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hc35 : Nat.Coprime 3 5 := hp3.coprime_iff_not_dvd.mpr (by norm_num)
  have hc37 : Nat.Coprime 3 7 := hp3.coprime_iff_not_dvd.mpr (by norm_num)
  have hc57 : Nat.Coprime 5 7 := hp5.coprime_iff_not_dvd.mpr (by norm_num)
  have hc2 : Nat.Coprime (3 ^ 2) (5 ^ 2) := (hc35.pow_left 2).pow_right 2
  have hc1 : Nat.Coprime (3 ^ 2 * 5 ^ 2) (7 ^ 2) :=
    ((hc37.pow_left 2).mul_left (hc57.pow_left 2)).pow_right 2
  have h1 : (11025 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 ^ 2 := by norm_num
  calc ArithmeticFunction.sigma 1 11025
      = ArithmeticFunction.sigma 1 (3 ^ 2 * 5 ^ 2 * 7 ^ 2) := congrArg _ h1
    _ = ArithmeticFunction.sigma 1 (3 ^ 2 * 5 ^ 2) * ArithmeticFunction.sigma 1 (7 ^ 2) :=
          sigma_mul_of_coprime hc1
    _ = ArithmeticFunction.sigma 1 (3 ^ 2) * ArithmeticFunction.sigma 1 (5 ^ 2) *
          ArithmeticFunction.sigma 1 (7 ^ 2) := by rw [sigma_mul_of_coprime hc2]
    _ = (1 + 3 + 3 ^ 2) * (1 + 5 + 5 ^ 2) * (1 + 7 + 7 ^ 2) := by
          rw [sigma_prime_pow_two hp3, sigma_prime_pow_two hp5, sigma_prime_pow_two hp7]
    _ = 22971 := by norm_num

private lemma sigma_prime_pow_one {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = 1 + p := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simpa [Finset.sum_range_succ] using h

private lemma sigma_counterexample :
    OMA.S_oeis_a324643.sigma 106850959425 = 222627994758 := by
  rw [sigma_eq_arith]
  have hc : Nat.Coprime 11025 9691697 :=
    (prime_9691697.coprime_iff_not_dvd.mpr (by
      intro hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      omega)).symm
  have h1 : (106850959425 : ℕ) = 11025 * 9691697 := by norm_num
  calc ArithmeticFunction.sigma 1 106850959425
      = ArithmeticFunction.sigma 1 (11025 * 9691697) := congrArg _ h1
    _ = ArithmeticFunction.sigma 1 11025 * ArithmeticFunction.sigma 1 9691697 :=
          sigma_mul_of_coprime hc
    _ = 22971 * (1 + 9691697) := by
          rw [sigma_11025, sigma_prime_pow_one prime_9691697]
    _ = 222627994758 := by norm_num

end OMA_oeis_a324643_disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a324643.main) := by
  intro h
  have hP : OMA.S_oeis_a324643.P 106850959425 := by
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [OMA_oeis_a324643_disproof.sigma_counterexample]
      rw [show 2 * 106850959425 = 213701918850 by norm_num,
          OMA_oeis_a324643_disproof.land_1]
    · rw [OMA_oeis_a324643_disproof.sigma_counterexample]
      rw [show 222627994758 - 106850959425 = 115777035333 by norm_num,
          OMA_oeis_a324643_disproof.land_2]
  have hev : Even (106850959425 : ℕ) := h 106850959425 hP
  have hodd : Odd (106850959425 : ℕ) := ⟨53425479712, by norm_num⟩
  exact (Nat.not_even_iff_odd.mpr hodd) hev
