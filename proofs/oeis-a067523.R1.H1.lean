import OMAReductions.R_oeis_a067523_R1

-- Step oeis-a067523.R1.H1: every admissible digit sum s in [2, 200] is the
-- digit sum of an explicit prime. Primality is certified by recursive
-- Pratt/Lucas certificates; the modular exponentiation and Lucas lemma are
-- adapted from @ehsanmok's proof of OeisA231577.conjecture.R1.H1.R1.H1.

namespace OMA.Step_a067523_H1

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf 400 a (p - 1) p == 1 &&
    L.all (fun qk => pmf 400 a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

end OMA.Step_a067523_H1

open OMA.Step_a067523_H1

theorem pr11 : Nat.Prime 11 :=
  pratt 11 2 [(2, 1), (5, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr3 : Nat.Prime 3 :=
  pratt 3 2 [(2, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> norm_num)

theorem pr13 : Nat.Prime 13 :=
  pratt 13 2 [(2, 2), (3, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr5 : Nat.Prime 5 :=
  pratt 5 2 [(2, 2)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> norm_num)

theorem pr7 : Nat.Prime 7 :=
  pratt 7 3 [(2, 1), (3, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr17 : Nat.Prime 17 :=
  pratt 17 3 [(2, 4)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> norm_num)

theorem pr19 : Nat.Prime 19 :=
  pratt 19 2 [(2, 1), (3, 2)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr47 : Nat.Prime 47 :=
  pratt 47 5 [(2, 1), (23, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr67 : Nat.Prime 67 :=
  pratt 67 2 [(2, 1), (3, 1), (11, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr59 : Nat.Prime 59 :=
  pratt 59 2 [(2, 1), (29, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr79 : Nat.Prime 79 :=
  pratt 79 3 [(2, 1), (3, 1), (13, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr89 : Nat.Prime 89 :=
  pratt 89 3 [(2, 3), (11, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr199 : Nat.Prime 199 :=
  pratt 199 3 [(2, 1), (3, 2), (11, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr389 : Nat.Prime 389 :=
  pratt 389 2 [(2, 2), (97, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr499 : Nat.Prime 499 :=
  pratt 499 7 [(2, 1), (3, 1), (83, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr977 : Nat.Prime 977 :=
  pratt 977 3 [(2, 4), (61, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr997 : Nat.Prime 997 :=
  pratt 997 7 [(2, 2), (3, 1), (83, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr7577 : Nat.Prime 7577 :=
  pratt 7577 3 [(2, 3), (947, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr4789 : Nat.Prime 4789 :=
  pratt 4789 2 [(2, 2), (3, 2), (7, 1), (19, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2999 : Nat.Prime 2999 :=
  pratt 2999 17 [(2, 1), (1499, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr4999 : Nat.Prime 4999 :=
  pratt 4999 3 [(2, 1), (3, 1), (7, 2), (17, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9887 : Nat.Prime 9887 :=
  pratt 9887 5 [(2, 1), (4943, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr74869 : Nat.Prime 74869 :=
  pratt 74869 2 [(2, 2), (3, 1), (17, 1), (367, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8999 : Nat.Prime 8999 :=
  pratt 8999 7 [(2, 1), (11, 1), (409, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr29989 : Nat.Prime 29989 :=
  pratt 29989 2 [(2, 2), (3, 2), (7, 2), (17, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr97499 : Nat.Prime 97499 :=
  pratt 97499 2 [(2, 1), (29, 1), (41, 2)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr49999 : Nat.Prime 49999 :=
  pratt 49999 3 [(2, 1), (3, 1), (13, 1), (641, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr88799 : Nat.Prime 88799 :=
  pratt 88799 7 [(2, 1), (29, 1), (1531, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr79999 : Nat.Prime 79999 :=
  pratt 79999 3 [(2, 1), (3, 1), (67, 1), (199, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr98999 : Nat.Prime 98999 :=
  pratt 98999 19 [(2, 1), (49499, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr298999 : Nat.Prime 298999 :=
  pratt 298999 6 [(2, 1), (3, 3), (7, 2), (113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr578999 : Nat.Prime 578999 :=
  pratt 578999 7 [(2, 1), (7, 1), (41357, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr769999 : Nat.Prime 769999 :=
  pratt 769999 15 [(2, 1), (3, 1), (17, 1), (7549, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr599999 : Nat.Prime 599999 :=
  pratt 599999 7 [(2, 1), (7, 1), (17, 1), (2521, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr799999 : Nat.Prime 799999 :=
  pratt 799999 3 [(2, 1), (3, 1), (151, 1), (883, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr989999 : Nat.Prime 989999 :=
  pratt 989999 19 [(2, 1), (277, 1), (1787, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4789999 : Nat.Prime 4789999 :=
  pratt 4789999 3 [(2, 1), (3, 2), (266111, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2999999 : Nat.Prime 2999999 :=
  pratt 2999999 7 [(2, 1), (211, 1), (7109, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4999999 : Nat.Prime 4999999 :=
  pratt 4999999 3 [(2, 1), (3, 1), (191, 1), (4363, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9797999 : Nat.Prime 9797999 :=
  pratt 9797999 7 [(2, 1), (7, 1), (29, 1), (24133, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8999899 : Nat.Prime 8999899 :=
  pratt 8999899 3 [(2, 1), (3, 1), (149, 1), (10067, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9899999 : Nat.Prime 9899999 :=
  pratt 9899999 7 [(2, 1), (571, 1), (8669, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr19999999 : Nat.Prime 19999999 :=
  pratt 19999999 3 [(2, 1), (3, 2), (239, 1), (4649, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr83999999 : Nat.Prime 83999999 :=
  pratt 83999999 13 [(2, 1), (47, 1), (167, 1), (5351, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr77899999 : Nat.Prime 77899999 :=
  pratt 77899999 3 [(2, 1), (3, 1), (11, 1), (1180303, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2142857 : Nat.Prime 2142857 :=
  pratt 2142857 3 [(2, 3), (267857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr29999999 : Nat.Prime 29999999 :=
  pratt 29999999 7 [(2, 1), (7, 1), (2142857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2142857 | norm_num)

theorem pr59999999 : Nat.Prime 59999999 :=
  pratt 59999999 11 [(2, 1), (29999999, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr29999999 | norm_num)

theorem pr972799999 : Nat.Prime 972799999 :=
  pratt 972799999 13 [(2, 1), (3, 1), (257, 1), (761, 1), (829, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr89999999 : Nat.Prime 89999999 :=
  pratt 89999999 11 [(2, 1), (11, 1), (19, 1), (139, 1), (1549, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr579799999 : Nat.Prime 579799999 :=
  pratt 579799999 6 [(2, 1), (3, 3), (61, 1), (176017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8673913 : Nat.Prime 8673913 :=
  pratt 8673913 5 [(2, 3), (3, 3), (13, 1), (3089, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr398999999 : Nat.Prime 398999999 :=
  pratt 398999999 13 [(2, 1), (23, 1), (8673913, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr8673913 | norm_num)

theorem pr2674031 : Nat.Prime 2674031 :=
  pratt 2674031 19 [(2, 1), (5, 1), (267403, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr689899999 : Nat.Prime 689899999 :=
  pratt 689899999 6 [(2, 1), (3, 1), (43, 1), (2674031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2674031 | norm_num)

theorem pr788999999 : Nat.Prime 788999999 :=
  pratt 788999999 7 [(2, 1), (47, 1), (149, 1), (56333, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr799999999 : Nat.Prime 799999999 :=
  pratt 799999999 3 [(2, 1), (3, 1), (7, 1), (59, 1), (113, 1), (2857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr499499999 : Nat.Prime 499499999 :=
  pratt 499499999 11 [(2, 1), (499, 1), (500501, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr998999999 : Nat.Prime 998999999 :=
  pratt 998999999 7 [(2, 1), (499499999, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr499499999 | norm_num)

theorem pr3898999999 : Nat.Prime 3898999999 :=
  pratt 3898999999 3 [(2, 1), (3, 2), (137, 1), (1009, 1), (1567, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9977789999 : Nat.Prime 9977789999 :=
  pratt 9977789999 7 [(2, 1), (11, 1), (19, 1), (2153, 1), (11087, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7997899999 : Nat.Prime 7997899999 :=
  pratt 7997899999 13 [(2, 1), (3, 1), (11, 1), (1303, 1), (93001, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6999999989 : Nat.Prime 6999999989 :=
  pratt 6999999989 2 [(2, 2), (19, 1), (373, 1), (246931, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr27049153 : Nat.Prime 27049153 :=
  pratt 27049153 5 [(2, 6), (3, 1), (13, 1), (10837, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9899989999 : Nat.Prime 9899989999 :=
  pratt 9899989999 3 [(2, 1), (3, 1), (61, 1), (27049153, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr27049153 | norm_num)

theorem pr2417243 : Nat.Prime 2417243 :=
  pratt 2417243 2 [(2, 1), (79, 1), (15299, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr71999999999 : Nat.Prime 71999999999 :=
  pratt 71999999999 7 [(2, 1), (53, 1), (281, 1), (2417243, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2417243 | norm_num)

theorem pr537037037 : Nat.Prime 537037037 :=
  pratt 537037037 2 [(2, 2), (89, 1), (1508531, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr28999999999 : Nat.Prime 28999999999 :=
  pratt 28999999999 3 [(2, 1), (3, 3), (537037037, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr537037037 | norm_num)

theorem pr46073903 : Nat.Prime 46073903 :=
  pratt 46073903 5 [(2, 1), (7, 1), (1439, 1), (2287, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr39899999999 : Nat.Prime 39899999999 :=
  pratt 39899999999 13 [(2, 1), (433, 1), (46073903, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr46073903 | norm_num)

theorem pr87979999999 : Nat.Prime 87979999999 :=
  pratt 87979999999 3 [(2, 1), (3, 1), (11, 2), (1699, 1), (71327, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr59999999999 : Nat.Prime 59999999999 :=
  pratt 59999999999 7 [(2, 1), (2113, 1), (3767, 1), (3769, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr79999999999 : Nat.Prime 79999999999 :=
  pratt 79999999999 6 [(2, 1), (3, 1), (163, 1), (409, 1), (199999, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3197881 : Nat.Prime 3197881 :=
  pratt 3197881 26 [(2, 3), (3, 5), (5, 1), (7, 1), (47, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr98999999999 : Nat.Prime 98999999999 :=
  pratt 98999999999 17 [(2, 1), (23, 1), (673, 1), (3197881, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3197881 | norm_num)

theorem pr35248201 : Nat.Prime 35248201 :=
  pratt 35248201 34 [(2, 3), (3, 1), (5, 2), (13, 1), (4519, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr577999999999 : Nat.Prime 577999999999 :=
  pratt 577999999999 3 [(2, 1), (3, 2), (911, 1), (35248201, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr35248201 | norm_num)

theorem pr588899999999 : Nat.Prime 588899999999 :=
  pratt 588899999999 11 [(2, 1), (19, 1), (23, 1), (47, 1), (127, 1), (157, 1), (719, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr868999999999 : Nat.Prime 868999999999 :=
  pratt 868999999999 3 [(2, 1), (3, 1), (13, 1), (23971, 1), (464771, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3624529 : Nat.Prime 3624529 :=
  pratt 3624529 7 [(2, 4), (3, 1), (75511, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr959999999999 : Nat.Prime 959999999999 :=
  pratt 959999999999 31 [(2, 1), (13, 1), (61, 1), (167, 1), (3624529, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3624529 | norm_num)

theorem pr20002667 : Nat.Prime 20002667 :=
  pratt 20002667 2 [(2, 1), (191, 1), (52363, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr899999998999 : Nat.Prime 899999998999 :=
  pratt 899999998999 15 [(2, 1), (3, 1), (7499, 1), (20002667, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr20002667 | norm_num)

theorem pr999998999999 : Nat.Prime 999998999999 :=
  pratt 999998999999 17 [(2, 1), (31, 1), (101, 1), (127, 2), (9901, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr33806033 : Nat.Prime 33806033 :=
  pratt 33806033 3 [(2, 4), (13, 1), (162529, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr5699899999999 : Nat.Prime 5699899999999 :=
  pratt 5699899999999 3 [(2, 1), (3, 2), (17, 1), (19, 1), (29, 1), (33806033, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr33806033 | norm_num)

theorem pr3998999999999 : Nat.Prime 3998999999999 :=
  pratt 3998999999999 7 [(2, 1), (223, 1), (60521, 1), (148153, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr23067931 : Nat.Prime 23067931 :=
  pratt 23067931 2 [(2, 1), (3, 1), (5, 1), (768931, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5998999999999 : Nat.Prime 5998999999999 :=
  pratt 5998999999999 3 [(2, 1), (3, 1), (89, 1), (487, 1), (23067931, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr23067931 | norm_num)

theorem pr160756571 : Nat.Prime 160756571 :=
  pratt 160756571 2 [(2, 1), (5, 1), (13, 1), (29, 1), (42641, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10609933687 : Nat.Prime 10609933687 :=
  pratt 10609933687 3 [(2, 1), (3, 1), (11, 1), (160756571, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr160756571 | norm_num)

theorem pr7999889999999 : Nat.Prime 7999889999999 :=
  pratt 7999889999999 14 [(2, 1), (13, 1), (29, 1), (10609933687, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr10609933687 | norm_num)

theorem pr2326019 : Nat.Prime 2326019 :=
  pratt 2326019 2 [(2, 1), (19, 1), (61211, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr8998999999999 : Nat.Prime 8998999999999 :=
  pratt 8998999999999 3 [(2, 1), (3, 1), (41, 1), (15727, 1), (2326019, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2326019 | norm_num)

theorem pr81631377551 : Nat.Prime 81631377551 :=
  pratt 81631377551 11 [(2, 1), (5, 2), (2287, 1), (713873, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4571357142857 : Nat.Prime 4571357142857 :=
  pratt 4571357142857 3 [(2, 3), (7, 1), (81631377551, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr81631377551 | norm_num)

theorem pr63998999999999 : Nat.Prime 63998999999999 :=
  pratt 63998999999999 7 [(2, 1), (7, 1), (4571357142857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4571357142857 | norm_num)

theorem pr3743959 : Nat.Prime 3743959 :=
  pratt 3743959 7 [(2, 1), (3, 1), (29, 1), (21517, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr217149623 : Nat.Prime 217149623 :=
  pratt 217149623 5 [(2, 1), (29, 1), (3743959, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3743959 | norm_num)

theorem pr434299247 : Nat.Prime 434299247 :=
  pratt 434299247 5 [(2, 1), (217149623, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr217149623 | norm_num)

theorem pr3474393977 : Nat.Prime 3474393977 :=
  pratt 3474393977 3 [(2, 3), (434299247, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr434299247 | norm_num)

theorem pr83989999999999 : Nat.Prime 83989999999999 :=
  pratt 83989999999999 3 [(2, 1), (3, 2), (17, 1), (79, 1), (3474393977, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3474393977 | norm_num)

theorem pr11014747 : Nat.Prime 11014747 :=
  pratt 11014747 2 [(2, 1), (3, 1), (23, 1), (79817, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr660884821 : Nat.Prime 660884821 :=
  pratt 660884821 2 [(2, 2), (3, 1), (5, 1), (11014747, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr11014747 | norm_num)

theorem pr79859999999999 : Nat.Prime 79859999999999 :=
  pratt 79859999999999 7 [(2, 1), (31, 1), (1949, 1), (660884821, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr660884821 | norm_num)

theorem pr78889999999999 : Nat.Prime 78889999999999 :=
  pratt 78889999999999 6 [(2, 1), (3, 1), (11, 1), (17, 1), (89, 1), (131, 1), (1049, 1), (5749, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr57921767 : Nat.Prime 57921767 :=
  pratt 57921767 10 [(2, 1), (7, 1), (19, 1), (41, 1), (47, 1), (113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1578947368421 : Nat.Prime 1578947368421 :=
  pratt 1578947368421 2 [(2, 2), (5, 1), (29, 1), (47, 1), (57921767, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr57921767 | norm_num)

theorem pr59999999999999 : Nat.Prime 59999999999999 :=
  pratt 59999999999999 11 [(2, 1), (19, 1), (1578947368421, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1578947368421 | norm_num)

theorem pr18407189 : Nat.Prime 18407189 :=
  pratt 18407189 2 [(2, 2), (659, 1), (6983, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr16499983333333 : Nat.Prime 16499983333333 :=
  pratt 16499983333333 2 [(2, 2), (3, 1), (74699, 1), (18407189, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr18407189 | norm_num)

theorem pr98999899999999 : Nat.Prime 98999899999999 :=
  pratt 98999899999999 3 [(2, 1), (3, 1), (16499983333333, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr16499983333333 | norm_num)

theorem pr238995215311 : Nat.Prime 238995215311 :=
  pratt 238995215311 6 [(2, 1), (3, 1), (5, 1), (79, 1), (353, 1), (463, 1), (617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr99899999999999 : Nat.Prime 99899999999999 :=
  pratt 99899999999999 11 [(2, 1), (11, 1), (19, 1), (238995215311, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr238995215311 | norm_num)

theorem pr27591349739 : Nat.Prime 27591349739 :=
  pratt 27591349739 2 [(2, 1), (19, 1), (563, 1), (1289677, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr41111111111111 : Nat.Prime 41111111111111 :=
  pratt 41111111111111 13 [(2, 1), (5, 1), (149, 1), (27591349739, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr27591349739 | norm_num)

theorem pr739999999999999 : Nat.Prime 739999999999999 :=
  pratt 739999999999999 3 [(2, 1), (3, 2), (41111111111111, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr41111111111111 | norm_num)

theorem pr1192700363 : Nat.Prime 1192700363 :=
  pratt 1192700363 2 [(2, 1), (7, 1), (2857, 1), (29819, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2385400727 : Nat.Prime 2385400727 :=
  pratt 2385400727 5 [(2, 1), (1192700363, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr1192700363 | norm_num)

theorem pr788789999999999 : Nat.Prime 788789999999999 :=
  pratt 788789999999999 7 [(2, 1), (101, 1), (1637, 1), (2385400727, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2385400727 | norm_num)

theorem pr85533376261 : Nat.Prime 85533376261 :=
  pratt 85533376261 6 [(2, 2), (3, 1), (5, 1), (1303, 1), (1094057, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr796999999999999 : Nat.Prime 796999999999999 :=
  pratt 796999999999999 3 [(2, 1), (3, 1), (1553, 1), (85533376261, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr85533376261 | norm_num)

theorem pr10828019 : Nat.Prime 10828019 :=
  pratt 10828019 2 [(2, 1), (41, 1), (132049, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr21656039 : Nat.Prime 21656039 :=
  pratt 21656039 11 [(2, 1), (10828019, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr10828019 | norm_num)

theorem pr43312079 : Nat.Prime 43312079 :=
  pratt 43312079 13 [(2, 1), (21656039, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr21656039 | norm_num)

theorem pr43658575633 : Nat.Prime 43658575633 :=
  pratt 43658575633 5 [(2, 4), (3, 2), (7, 1), (43312079, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr43312079 | norm_num)

theorem pr174634302533 : Nat.Prime 174634302533 :=
  pratt 174634302533 2 [(2, 2), (43658575633, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr43658575633 | norm_num)

theorem pr978999899999999 : Nat.Prime 978999899999999 :=
  pratt 978999899999999 11 [(2, 1), (2803, 1), (174634302533, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr174634302533 | norm_num)

theorem pr998899999999999 : Nat.Prime 998899999999999 :=
  pratt 998899999999999 6 [(2, 1), (3, 1), (1889, 1), (175481, 1), (502237, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6632789 : Nat.Prime 6632789 :=
  pratt 6632789 2 [(2, 2), (17, 1), (103, 1), (947, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr198983671 : Nat.Prime 198983671 :=
  pratt 198983671 12 [(2, 1), (3, 1), (5, 1), (6632789, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6632789 | norm_num)

theorem pr999999999989999 : Nat.Prime 999999999989999 :=
  pratt 999999999989999 7 [(2, 1), (7, 2), (19, 1), (2699, 1), (198983671, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr198983671 | norm_num)

theorem pr775036181 : Nat.Prime 775036181 :=
  pratt 775036181 3 [(2, 2), (5, 1), (3691, 1), (10499, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9479899999999999 : Nat.Prime 9479899999999999 :=
  pratt 9479899999999999 3 [(2, 1), (3, 2), (679531, 1), (775036181, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr775036181 | norm_num)

theorem pr97390243902439 : Nat.Prime 97390243902439 :=
  pratt 97390243902439 11 [(2, 1), (3, 2), (17, 1), (1019, 1), (11633, 1), (26849, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7985999999999999 : Nat.Prime 7985999999999999 :=
  pratt 7985999999999999 23 [(2, 1), (41, 1), (97390243902439, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr97390243902439 | norm_num)

theorem pr7496767 : Nat.Prime 7496767 :=
  pratt 7496767 5 [(2, 1), (3, 3), (138829, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr5358631 : Nat.Prime 5358631 :=
  pratt 5358631 6 [(2, 1), (3, 1), (5, 1), (178621, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6989998999999999 : Nat.Prime 6989998999999999 :=
  pratt 6989998999999999 3 [(2, 1), (3, 1), (29, 1), (5358631, 1), (7496767, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5358631 | exact pr7496767 | norm_num)

theorem pr54168659 : Nat.Prime 54168659 :=
  pratt 54168659 2 [(2, 1), (19, 1), (1425491, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr7776886035313 : Nat.Prime 7776886035313 :=
  pratt 7776886035313 7 [(2, 4), (3, 2), (997, 1), (54168659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr54168659 | norm_num)

theorem pr9689999999999999 : Nat.Prime 9689999999999999 :=
  pratt 9689999999999999 7 [(2, 1), (7, 1), (89, 1), (7776886035313, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr7776886035313 | norm_num)

theorem pr35634545623 : Nat.Prime 35634545623 :=
  pratt 35634545623 3 [(2, 1), (3, 4), (13, 1), (1163, 1), (14549, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9999979999999999 : Nat.Prime 9999979999999999 :=
  pratt 9999979999999999 7 [(2, 1), (3, 1), (46771, 1), (35634545623, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr35634545623 | norm_num)

theorem pr3656699 : Nat.Prime 3656699 :=
  pratt 3656699 2 [(2, 1), (31, 1), (58979, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr160894757 : Nat.Prime 160894757 :=
  pratt 160894757 2 [(2, 2), (11, 1), (3656699, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3656699 | norm_num)

theorem pr9998999999999999 : Nat.Prime 9998999999999999 :=
  pratt 9998999999999999 7 [(2, 1), (13, 1), (73, 1), (137, 1), (239, 1), (160894757, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr160894757 | norm_num)

theorem pr55999999999999999 : Nat.Prime 55999999999999999 :=
  pratt 55999999999999999 6 [(2, 1), (3, 4), (281, 1), (809, 1), (839, 1), (1812409, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr54203105219 : Nat.Prime 54203105219 :=
  pratt 54203105219 6 [(2, 1), (17, 1), (1493, 1), (1067789, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr108406210439 : Nat.Prime 108406210439 :=
  pratt 108406210439 7 [(2, 1), (54203105219, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr54203105219 | norm_num)

theorem pr12358307990047 : Nat.Prime 12358307990047 :=
  pratt 12358307990047 3 [(2, 1), (3, 1), (19, 1), (108406210439, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr108406210439 | norm_num)

theorem pr89399999999999999 : Nat.Prime 89399999999999999 :=
  pratt 89399999999999999 7 [(2, 1), (3617, 1), (12358307990047, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr12358307990047 | norm_num)

theorem pr5453813 : Nat.Prime 5453813 :=
  pratt 5453813 2 [(2, 2), (7, 1), (13, 1), (14983, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10907627 : Nat.Prime 10907627 :=
  pratt 10907627 2 [(2, 1), (5453813, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr5453813 | norm_num)

theorem pr16280353200883 : Nat.Prime 16280353200883 :=
  pratt 16280353200883 3 [(2, 1), (3, 1), (17, 1), (14633, 1), (10907627, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr10907627 | norm_num)

theorem pr9833333333333333 : Nat.Prime 9833333333333333 :=
  pratt 9833333333333333 2 [(2, 2), (151, 1), (16280353200883, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr16280353200883 | norm_num)

theorem pr58999999999999999 : Nat.Prime 58999999999999999 :=
  pratt 58999999999999999 13 [(2, 1), (3, 1), (9833333333333333, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr9833333333333333 | norm_num)

theorem pr43511219 : Nat.Prime 43511219 :=
  pratt 43511219 2 [(2, 1), (271, 1), (80279, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr522134629 : Nat.Prime 522134629 :=
  pratt 522134629 10 [(2, 2), (3, 1), (43511219, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr43511219 | norm_num)

theorem pr484540935713 : Nat.Prime 484540935713 :=
  pratt 484540935713 3 [(2, 5), (29, 1), (522134629, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr522134629 | norm_num)

theorem pr69989999999999999 : Nat.Prime 69989999999999999 :=
  pratt 69989999999999999 17 [(2, 1), (72223, 1), (484540935713, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr484540935713 | norm_num)

theorem pr2278343207251 : Nat.Prime 2278343207251 :=
  pratt 2278343207251 2 [(2, 1), (3, 3), (5, 3), (11, 1), (43, 1), (713599, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr89989999999999999 : Nat.Prime 89989999999999999 :=
  pratt 89989999999999999 3 [(2, 1), (3, 1), (29, 1), (227, 1), (2278343207251, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2278343207251 | norm_num)

theorem pr1929086770321 : Nat.Prime 1929086770321 :=
  pratt 1929086770321 17 [(2, 4), (3, 3), (5, 1), (23, 1), (193, 1), (201193, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr99999999999899999 : Nat.Prime 99999999999899999 :=
  pratt 99999999999899999 17 [(2, 1), (25919, 1), (1929086770321, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1929086770321 | norm_num)

theorem pr273502633 : Nat.Prime 273502633 :=
  pratt 273502633 5 [(2, 3), (3, 1), (13, 1), (876611, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2735026331 : Nat.Prime 2735026331 :=
  pratt 2735026331 2 [(2, 1), (5, 1), (273502633, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr273502633 | norm_num)

theorem pr579825582173 : Nat.Prime 579825582173 :=
  pratt 579825582173 2 [(2, 2), (53, 1), (2735026331, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2735026331 | norm_num)

theorem pr48166111111111111 : Nat.Prime 48166111111111111 :=
  pratt 48166111111111111 6 [(2, 1), (3, 2), (5, 1), (13, 1), (71, 1), (579825582173, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr579825582173 | norm_num)

theorem pr866989999999999999 : Nat.Prime 866989999999999999 :=
  pratt 866989999999999999 3 [(2, 1), (3, 2), (48166111111111111, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr48166111111111111 | norm_num)

theorem pr54860093 : Nat.Prime 54860093 :=
  pratt 54860093 2 [(2, 2), (7, 1), (47, 1), (41687, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr27857142857142857 : Nat.Prime 27857142857142857 :=
  pratt 27857142857142857 3 [(2, 3), (107, 1), (593207, 1), (54860093, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr54860093 | norm_num)

theorem pr389999999999999999 : Nat.Prime 389999999999999999 :=
  pratt 389999999999999999 7 [(2, 1), (7, 1), (27857142857142857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr27857142857142857 | norm_num)

theorem pr6090109 : Nat.Prime 6090109 :=
  pratt 6090109 2 [(2, 2), (3, 1), (19, 1), (26711, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr182703271 : Nat.Prime 182703271 :=
  pratt 182703271 3 [(2, 1), (3, 1), (5, 1), (6090109, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6090109 | norm_num)

theorem pr734101742879 : Nat.Prime 734101742879 :=
  pratt 734101742879 7 [(2, 1), (7, 2), (41, 1), (182703271, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr182703271 | norm_num)

theorem pr688999999999999999 : Nat.Prime 688999999999999999 :=
  pratt 688999999999999999 15 [(2, 1), (3, 1), (19, 1), (8233, 1), (734101742879, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr734101742879 | norm_num)

theorem pr5975197 : Nat.Prime 5975197 :=
  pratt 5975197 5 [(2, 2), (3, 1), (19, 1), (73, 1), (359, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr879999999899999999 : Nat.Prime 879999999899999999 :=
  pratt 879999999899999999 11 [(2, 1), (43, 1), (4259, 1), (402091, 1), (5975197, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5975197 | norm_num)

theorem pr2316553 : Nat.Prime 2316553 :=
  pratt 2316553 11 [(2, 3), (3, 1), (7, 1), (13789, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr277986361 : Nat.Prime 277986361 :=
  pratt 277986361 29 [(2, 3), (3, 1), (5, 1), (2316553, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2316553 | norm_num)

theorem pr998989999999999999 : Nat.Prime 998989999999999999 :=
  pratt 998989999999999999 6 [(2, 1), (3, 1), (11437, 1), (52369, 1), (277986361, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277986361 | norm_num)

theorem pr999998999999999999 : Nat.Prime 999998999999999999 :=
  pratt 999998999999999999 23 [(2, 1), (17, 1), (142969, 1), (333287, 1), (617249, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr30110000873 : Nat.Prime 30110000873 :=
  pratt 30110000873 3 [(2, 3), (7, 1), (19, 1), (53, 1), (509, 1), (1049, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr711679980634229 : Nat.Prime 711679980634229 :=
  pratt 711679980634229 2 [(2, 2), (19, 1), (311, 1), (30110000873, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr30110000873 | norm_num)

theorem pr5879899999999999999 : Nat.Prime 5879899999999999999 :=
  pratt 5879899999999999999 6 [(2, 1), (3, 5), (17, 1), (711679980634229, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr711679980634229 | norm_num)

theorem pr1281118345461509 : Nat.Prime 1281118345461509 :=
  pratt 1281118345461509 2 [(2, 2), (131, 1), (2281, 1), (2677, 1), (400391, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6689999999999999999 : Nat.Prime 6689999999999999999 :=
  pratt 6689999999999999999 17 [(2, 1), (7, 1), (373, 1), (1281118345461509, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1281118345461509 | norm_num)

theorem pr705507318401 : Nat.Prime 705507318401 :=
  pratt 705507318401 3 [(2, 7), (5, 2), (2687, 1), (82051, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1411014636803 : Nat.Prime 1411014636803 :=
  pratt 1411014636803 2 [(2, 1), (705507318401, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr705507318401 | norm_num)

theorem pr7699999999999999999 : Nat.Prime 7699999999999999999 :=
  pratt 7699999999999999999 3 [(2, 1), (3, 1), (19, 1), (47869, 1), (1411014636803, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1411014636803 | norm_num)

theorem pr232693033 : Nat.Prime 232693033 :=
  pratt 232693033 5 [(2, 3), (3, 1), (11, 1), (13, 1), (67801, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr60965574647 : Nat.Prime 60965574647 :=
  pratt 60965574647 5 [(2, 1), (131, 1), (232693033, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr232693033 | norm_num)

theorem pr487724597177 : Nat.Prime 487724597177 :=
  pratt 487724597177 3 [(2, 3), (60965574647, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr60965574647 | norm_num)

theorem pr58208955223880597 : Nat.Prime 58208955223880597 :=
  pratt 58208955223880597 2 [(2, 2), (29837, 1), (487724597177, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr487724597177 | norm_num)

theorem pr7799999999999999999 : Nat.Prime 7799999999999999999 :=
  pratt 7799999999999999999 7 [(2, 1), (67, 1), (58208955223880597, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr58208955223880597 | norm_num)

theorem pr4271696286623 : Nat.Prime 4271696286623 :=
  pratt 4271696286623 5 [(2, 1), (1367, 1), (2351, 1), (664583, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9989899999999999999 : Nat.Prime 9989899999999999999 :=
  pratt 9989899999999999999 3 [(2, 1), (3, 1), (47, 1), (8293, 1), (4271696286623, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4271696286623 | norm_num)

theorem pr2061932897 : Nat.Prime 2061932897 :=
  pratt 2061932897 3 [(2, 5), (19, 1), (491, 1), (6907, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10070480268949 : Nat.Prime 10070480268949 :=
  pratt 10070480268949 2 [(2, 2), (3, 1), (11, 1), (37, 1), (2061932897, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2061932897 | norm_num)

theorem pr9998999999999999999 : Nat.Prime 9998999999999999999 :=
  pratt 9998999999999999999 19 [(2, 1), (17, 1), (19, 1), (29, 1), (53, 1), (10070480268949, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr10070480268949 | norm_num)

theorem pr2449367 : Nat.Prime 2449367 :=
  pratt 2449367 5 [(2, 1), (19, 1), (43, 1), (1499, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4636450882907 : Nat.Prime 4636450882907 :=
  pratt 4636450882907 2 [(2, 1), (946459, 1), (2449367, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2449367 | norm_num)

theorem pr69499999999999999999 : Nat.Prime 69499999999999999999 :=
  pratt 69499999999999999999 3 [(2, 1), (3, 3), (89, 1), (3119, 1), (4636450882907, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4636450882907 | norm_num)

theorem pr29352324697621 : Nat.Prime 29352324697621 :=
  pratt 29352324697621 11 [(2, 2), (3, 1), (5, 1), (139, 1), (3083, 1), (1141571, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr93998999999999999999 : Nat.Prime 93998999999999999999 :=
  pratt 93998999999999999999 17 [(2, 1), (1601219, 1), (29352324697621, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr29352324697621 | norm_num)

theorem pr5004607233356369 : Nat.Prime 5004607233356369 :=
  pratt 5004607233356369 3 [(2, 4), (11, 1), (16421, 1), (32983, 1), (52501, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10009214466712739 : Nat.Prime 10009214466712739 :=
  pratt 10009214466712739 2 [(2, 1), (5004607233356369, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr5004607233356369 | norm_num)

theorem pr86899999999999999999 : Nat.Prime 86899999999999999999 :=
  pratt 86899999999999999999 6 [(2, 1), (3, 1), (1447, 1), (10009214466712739, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr10009214466712739 | norm_num)

theorem pr3980117 : Nat.Prime 3980117 :=
  pratt 3980117 2 [(2, 2), (7, 1), (41, 1), (3467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1106472527 : Nat.Prime 1106472527 :=
  pratt 1106472527 5 [(2, 1), (139, 1), (3980117, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3980117 | norm_num)

theorem pr3193279712923 : Nat.Prime 3193279712923 :=
  pratt 3193279712923 14 [(2, 1), (3, 1), (13, 1), (37, 1), (1106472527, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1106472527 | norm_num)

theorem pr41359358841778697 : Nat.Prime 41359358841778697 :=
  pratt 41359358841778697 3 [(2, 3), (1619, 1), (3193279712923, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3193279712923 | norm_num)

theorem pr79988999999999999999 : Nat.Prime 79988999999999999999 :=
  pratt 79988999999999999999 31 [(2, 1), (967, 1), (41359358841778697, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr41359358841778697 | norm_num)

theorem pr22718341589 : Nat.Prime 22718341589 :=
  pratt 22718341589 2 [(2, 2), (10909, 1), (520633, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr8042292922507 : Nat.Prime 8042292922507 :=
  pratt 8042292922507 3 [(2, 1), (3, 1), (59, 1), (22718341589, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr22718341589 | norm_num)

theorem pr89998999999999999999 : Nat.Prime 89998999999999999999 :=
  pratt 89998999999999999999 3 [(2, 1), (3, 1), (1865119, 1), (8042292922507, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr8042292922507 | norm_num)

theorem pr42547313 : Nat.Prime 42547313 :=
  pratt 42547313 3 [(2, 4), (1289, 1), (2063, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr91136344447 : Nat.Prime 91136344447 :=
  pratt 91136344447 3 [(2, 1), (3, 2), (7, 1), (17, 1), (42547313, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr42547313 | norm_num)

theorem pr911363444471 : Nat.Prime 911363444471 :=
  pratt 911363444471 7 [(2, 1), (5, 1), (91136344447, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr91136344447 | norm_num)

theorem pr89999999999999999999 : Nat.Prime 89999999999999999999 :=
  pratt 89999999999999999999 11 [(2, 1), (11, 1), (59, 1), (76081, 1), (911363444471, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr911363444471 | norm_num)

theorem pr644357809 : Nat.Prime 644357809 :=
  pratt 644357809 11 [(2, 4), (3, 3), (97, 1), (15377, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12919374070451 : Nat.Prime 12919374070451 :=
  pratt 12919374070451 2 [(2, 1), (5, 2), (401, 1), (644357809, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr644357809 | norm_num)

theorem pr14738887037037037037 : Nat.Prime 14738887037037037037 :=
  pratt 14738887037037037037 2 [(2, 2), (17, 1), (19, 1), (883, 1), (12919374070451, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr12919374070451 | norm_num)

theorem pr795899899999999999999 : Nat.Prime 795899899999999999999 :=
  pratt 795899899999999999999 6 [(2, 1), (3, 3), (14738887037037037037, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr14738887037037037037 | norm_num)

theorem pr2288603 : Nat.Prime 2288603 :=
  pratt 2288603 2 [(2, 1), (1144301, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr740043211 : Nat.Prime 740043211 :=
  pratt 740043211 3 [(2, 1), (3, 1), (5, 1), (269, 1), (91703, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr975899999999999999999 : Nat.Prime 975899999999999999999 :=
  pratt 975899999999999999999 7 [(2, 1), (61, 1), (4723, 1), (2288603, 1), (740043211, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2288603 | exact pr740043211 | norm_num)

theorem pr107908353171797 : Nat.Prime 107908353171797 :=
  pratt 107908353171797 2 [(2, 2), (983, 1), (76949, 1), (356647, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr647450119030783 : Nat.Prime 647450119030783 :=
  pratt 647450119030783 5 [(2, 1), (3, 1), (107908353171797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr107908353171797 | norm_num)

theorem pr62155211426955169 : Nat.Prime 62155211426955169 :=
  pratt 62155211426955169 11 [(2, 5), (3, 1), (647450119030783, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr647450119030783 | norm_num)

theorem pr878998999999999999999 : Nat.Prime 878998999999999999999 :=
  pratt 878998999999999999999 3 [(2, 1), (3, 1), (2357, 1), (62155211426955169, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr62155211426955169 | norm_num)

theorem pr129375163 : Nat.Prime 129375163 :=
  pratt 129375163 2 [(2, 1), (3, 2), (7, 1), (37, 1), (27751, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10608763367 : Nat.Prime 10608763367 :=
  pratt 10608763367 5 [(2, 1), (41, 1), (129375163, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr129375163 | norm_num)

theorem pr3213394423864301 : Nat.Prime 3213394423864301 :=
  pratt 3213394423864301 2 [(2, 2), (5, 2), (13, 1), (233, 1), (10608763367, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr10608763367 | norm_num)

theorem pr96401832715929031 : Nat.Prime 96401832715929031 :=
  pratt 96401832715929031 3 [(2, 1), (3, 1), (5, 1), (3213394423864301, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3213394423864301 | norm_num)

theorem pr988889999999999999999 : Nat.Prime 988889999999999999999 :=
  pratt 988889999999999999999 11 [(2, 1), (23, 1), (223, 1), (96401832715929031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr96401832715929031 | norm_num)

theorem pr47454787 : Nat.Prime 47454787 :=
  pratt 47454787 3 [(2, 1), (3, 2), (17, 1), (155081, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr144650533 : Nat.Prime 144650533 :=
  pratt 144650533 2 [(2, 2), (3, 1), (13, 1), (419, 1), (2213, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr867903199 : Nat.Prime 867903199 :=
  pratt 867903199 3 [(2, 1), (3, 1), (144650533, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr144650533 | norm_num)

theorem pr3160903450759 : Nat.Prime 3160903450759 :=
  pratt 3160903450759 3 [(2, 1), (3, 1), (607, 1), (867903199, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr867903199 | norm_num)

theorem pr899999999899999999999 : Nat.Prime 899999999899999999999 :=
  pratt 899999999899999999999 3 [(2, 1), (3, 1), (47454787, 1), (3160903450759, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr47454787 | exact pr3160903450759 | norm_num)

theorem pr3625643041 : Nat.Prime 3625643041 :=
  pratt 3625643041 7 [(2, 5), (3, 1), (5, 1), (17, 1), (43, 1), (10333, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr989999999999999999999 : Nat.Prime 989999999999999999999 :=
  pratt 989999999999999999999 14 [(2, 1), (13, 1), (19, 1), (389, 1), (1420933, 1), (3625643041, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3625643041 | norm_num)

theorem pr552876281 : Nat.Prime 552876281 :=
  pratt 552876281 7 [(2, 3), (5, 1), (11, 1), (83, 1), (15139, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr133796060003 : Nat.Prime 133796060003 :=
  pratt 133796060003 2 [(2, 1), (11, 2), (552876281, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr552876281 | norm_num)

theorem pr8699599999999999999999 : Nat.Prime 8699599999999999999999 :=
  pratt 8699599999999999999999 12 [(2, 1), (3, 2), (17, 1), (4099, 1), (51839, 1), (133796060003, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr133796060003 | norm_num)

theorem pr2660005363 : Nat.Prime 2660005363 :=
  pratt 2660005363 2 [(2, 1), (3, 1), (7, 1), (1423, 1), (44507, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10640021453 : Nat.Prime 10640021453 :=
  pratt 10640021453 2 [(2, 2), (2660005363, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2660005363 | norm_num)

theorem pr7641876207973661 : Nat.Prime 7641876207973661 :=
  pratt 7641876207973661 2 [(2, 2), (5, 1), (35911, 1), (10640021453, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr10640021453 | norm_num)

theorem pr4799999999999999999999 : Nat.Prime 4799999999999999999999 :=
  pratt 4799999999999999999999 7 [(2, 1), (314059, 1), (7641876207973661, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr7641876207973661 | norm_num)

theorem pr6609553 : Nat.Prime 6609553 :=
  pratt 6609553 10 [(2, 4), (3, 1), (137699, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr595759620983633 : Nat.Prime 595759620983633 :=
  pratt 595759620983633 3 [(2, 4), (7, 1), (37, 1), (21751, 1), (6609553, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6609553 | norm_num)

theorem pr9868999999999999999999 : Nat.Prime 9868999999999999999999 :=
  pratt 9868999999999999999999 6 [(2, 1), (3, 1), (11, 1), (13, 1), (43, 1), (449, 1), (595759620983633, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr595759620983633 | norm_num)

theorem pr251090551421 : Nat.Prime 251090551421 :=
  pratt 251090551421 2 [(2, 2), (5, 1), (19, 1), (821, 1), (804829, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6899999999999999999999 : Nat.Prime 6899999999999999999999 :=
  pratt 6899999999999999999999 7 [(2, 1), (28201, 1), (487219, 1), (251090551421, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr251090551421 | norm_num)

theorem pr25010561 : Nat.Prime 25010561 :=
  pratt 25010561 6 [(2, 7), (5, 1), (39079, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr163416888059 : Nat.Prime 163416888059 :=
  pratt 163416888059 2 [(2, 1), (31, 1), (61, 1), (1553, 1), (27823, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8999899999999999999999 : Nat.Prime 8999899999999999999999 :=
  pratt 8999899999999999999999 3 [(2, 1), (3, 1), (367, 1), (25010561, 1), (163416888059, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr25010561 | exact pr163416888059 | norm_num)

theorem pr285134891 : Nat.Prime 285134891 :=
  pratt 285134891 6 [(2, 1), (5, 1), (439, 1), (64951, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9998999999999999999999 : Nat.Prime 9998999999999999999999 :=
  pratt 9998999999999999999999 14 [(2, 1), (13, 1), (41, 1), (79, 1), (8999, 1), (46273, 1), (285134891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr285134891 | norm_num)

theorem pr694584329 : Nat.Prime 694584329 :=
  pratt 694584329 3 [(2, 3), (157, 1), (553013, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr6202296322480133 : Nat.Prime 6202296322480133 :=
  pratt 6202296322480133 2 [(2, 2), (7, 1), (318911, 1), (694584329, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr694584329 | norm_num)

theorem pr446565335218569577 : Nat.Prime 446565335218569577 :=
  pratt 446565335218569577 5 [(2, 3), (3, 2), (6202296322480133, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr6202296322480133 | norm_num)

theorem pr4211111111111111111111 : Nat.Prime 4211111111111111111111 :=
  pratt 4211111111111111111111 7 [(2, 1), (5, 1), (23, 1), (41, 1), (446565335218569577, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr446565335218569577 | norm_num)

theorem pr75799999999999999999999 : Nat.Prime 75799999999999999999999 :=
  pratt 75799999999999999999999 3 [(2, 1), (3, 2), (4211111111111111111111, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4211111111111111111111 | norm_num)

theorem pr14423867390783 : Nat.Prime 14423867390783 :=
  pratt 14423867390783 5 [(2, 1), (71, 1), (64667, 1), (1570763, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr287840909090909090909 : Nat.Prime 287840909090909090909 :=
  pratt 287840909090909090909 2 [(2, 2), (37, 1), (134837, 1), (14423867390783, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr14423867390783 | norm_num)

theorem pr3454090909090909090909 : Nat.Prime 3454090909090909090909 :=
  pratt 3454090909090909090909 2 [(2, 2), (3, 1), (287840909090909090909, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr287840909090909090909 | norm_num)

theorem pr75989999999999999999999 : Nat.Prime 75989999999999999999999 :=
  pratt 75989999999999999999999 7 [(2, 1), (11, 1), (3454090909090909090909, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3454090909090909090909 | norm_num)

theorem OMA.solution : OMA.R_oeis_a067523_R1.H1 := by
  intro s _ _ hadm
  interval_cases s
  · exact ⟨11, pr11, by decide +kernel⟩
  · exact ⟨3, pr3, by decide +kernel⟩
  · exact ⟨13, pr13, by decide +kernel⟩
  · exact ⟨5, pr5, by decide +kernel⟩
  · omega
  · exact ⟨7, pr7, by decide +kernel⟩
  · exact ⟨17, pr17, by decide +kernel⟩
  · omega
  · exact ⟨19, pr19, by decide +kernel⟩
  · exact ⟨47, pr47, by decide +kernel⟩
  · omega
  · exact ⟨67, pr67, by decide +kernel⟩
  · exact ⟨59, pr59, by decide +kernel⟩
  · omega
  · exact ⟨79, pr79, by decide +kernel⟩
  · exact ⟨89, pr89, by decide +kernel⟩
  · omega
  · exact ⟨199, pr199, by decide +kernel⟩
  · exact ⟨389, pr389, by decide +kernel⟩
  · omega
  · exact ⟨499, pr499, by decide +kernel⟩
  · exact ⟨977, pr977, by decide +kernel⟩
  · omega
  · exact ⟨997, pr997, by decide +kernel⟩
  · exact ⟨7577, pr7577, by decide +kernel⟩
  · omega
  · exact ⟨4789, pr4789, by decide +kernel⟩
  · exact ⟨2999, pr2999, by decide +kernel⟩
  · omega
  · exact ⟨4999, pr4999, by decide +kernel⟩
  · exact ⟨9887, pr9887, by decide +kernel⟩
  · omega
  · exact ⟨74869, pr74869, by decide +kernel⟩
  · exact ⟨8999, pr8999, by decide +kernel⟩
  · omega
  · exact ⟨29989, pr29989, by decide +kernel⟩
  · exact ⟨97499, pr97499, by decide +kernel⟩
  · omega
  · exact ⟨49999, pr49999, by decide +kernel⟩
  · exact ⟨88799, pr88799, by decide +kernel⟩
  · omega
  · exact ⟨79999, pr79999, by decide +kernel⟩
  · exact ⟨98999, pr98999, by decide +kernel⟩
  · omega
  · exact ⟨298999, pr298999, by decide +kernel⟩
  · exact ⟨578999, pr578999, by decide +kernel⟩
  · omega
  · exact ⟨769999, pr769999, by decide +kernel⟩
  · exact ⟨599999, pr599999, by decide +kernel⟩
  · omega
  · exact ⟨799999, pr799999, by decide +kernel⟩
  · exact ⟨989999, pr989999, by decide +kernel⟩
  · omega
  · exact ⟨4789999, pr4789999, by decide +kernel⟩
  · exact ⟨2999999, pr2999999, by decide +kernel⟩
  · omega
  · exact ⟨4999999, pr4999999, by decide +kernel⟩
  · exact ⟨9797999, pr9797999, by decide +kernel⟩
  · omega
  · exact ⟨8999899, pr8999899, by decide +kernel⟩
  · exact ⟨9899999, pr9899999, by decide +kernel⟩
  · omega
  · exact ⟨19999999, pr19999999, by decide +kernel⟩
  · exact ⟨83999999, pr83999999, by decide +kernel⟩
  · omega
  · exact ⟨77899999, pr77899999, by decide +kernel⟩
  · exact ⟨59999999, pr59999999, by decide +kernel⟩
  · omega
  · exact ⟨972799999, pr972799999, by decide +kernel⟩
  · exact ⟨89999999, pr89999999, by decide +kernel⟩
  · omega
  · exact ⟨579799999, pr579799999, by decide +kernel⟩
  · exact ⟨398999999, pr398999999, by decide +kernel⟩
  · omega
  · exact ⟨689899999, pr689899999, by decide +kernel⟩
  · exact ⟨788999999, pr788999999, by decide +kernel⟩
  · omega
  · exact ⟨799999999, pr799999999, by decide +kernel⟩
  · exact ⟨998999999, pr998999999, by decide +kernel⟩
  · omega
  · exact ⟨3898999999, pr3898999999, by decide +kernel⟩
  · exact ⟨9977789999, pr9977789999, by decide +kernel⟩
  · omega
  · exact ⟨7997899999, pr7997899999, by decide +kernel⟩
  · exact ⟨6999999989, pr6999999989, by decide +kernel⟩
  · omega
  · exact ⟨9899989999, pr9899989999, by decide +kernel⟩
  · exact ⟨71999999999, pr71999999999, by decide +kernel⟩
  · omega
  · exact ⟨28999999999, pr28999999999, by decide +kernel⟩
  · exact ⟨39899999999, pr39899999999, by decide +kernel⟩
  · omega
  · exact ⟨87979999999, pr87979999999, by decide +kernel⟩
  · exact ⟨59999999999, pr59999999999, by decide +kernel⟩
  · omega
  · exact ⟨79999999999, pr79999999999, by decide +kernel⟩
  · exact ⟨98999999999, pr98999999999, by decide +kernel⟩
  · omega
  · exact ⟨577999999999, pr577999999999, by decide +kernel⟩
  · exact ⟨588899999999, pr588899999999, by decide +kernel⟩
  · omega
  · exact ⟨868999999999, pr868999999999, by decide +kernel⟩
  · exact ⟨959999999999, pr959999999999, by decide +kernel⟩
  · omega
  · exact ⟨899999998999, pr899999998999, by decide +kernel⟩
  · exact ⟨999998999999, pr999998999999, by decide +kernel⟩
  · omega
  · exact ⟨5699899999999, pr5699899999999, by decide +kernel⟩
  · exact ⟨3998999999999, pr3998999999999, by decide +kernel⟩
  · omega
  · exact ⟨5998999999999, pr5998999999999, by decide +kernel⟩
  · exact ⟨7999889999999, pr7999889999999, by decide +kernel⟩
  · omega
  · exact ⟨8998999999999, pr8998999999999, by decide +kernel⟩
  · exact ⟨63998999999999, pr63998999999999, by decide +kernel⟩
  · omega
  · exact ⟨83989999999999, pr83989999999999, by decide +kernel⟩
  · exact ⟨79859999999999, pr79859999999999, by decide +kernel⟩
  · omega
  · exact ⟨78889999999999, pr78889999999999, by decide +kernel⟩
  · exact ⟨59999999999999, pr59999999999999, by decide +kernel⟩
  · omega
  · exact ⟨98999899999999, pr98999899999999, by decide +kernel⟩
  · exact ⟨99899999999999, pr99899999999999, by decide +kernel⟩
  · omega
  · exact ⟨739999999999999, pr739999999999999, by decide +kernel⟩
  · exact ⟨788789999999999, pr788789999999999, by decide +kernel⟩
  · omega
  · exact ⟨796999999999999, pr796999999999999, by decide +kernel⟩
  · exact ⟨978999899999999, pr978999899999999, by decide +kernel⟩
  · omega
  · exact ⟨998899999999999, pr998899999999999, by decide +kernel⟩
  · exact ⟨999999999989999, pr999999999989999, by decide +kernel⟩
  · omega
  · exact ⟨9479899999999999, pr9479899999999999, by decide +kernel⟩
  · exact ⟨7985999999999999, pr7985999999999999, by decide +kernel⟩
  · omega
  · exact ⟨6989998999999999, pr6989998999999999, by decide +kernel⟩
  · exact ⟨9689999999999999, pr9689999999999999, by decide +kernel⟩
  · omega
  · exact ⟨9999979999999999, pr9999979999999999, by decide +kernel⟩
  · exact ⟨9998999999999999, pr9998999999999999, by decide +kernel⟩
  · omega
  · exact ⟨55999999999999999, pr55999999999999999, by decide +kernel⟩
  · exact ⟨89399999999999999, pr89399999999999999, by decide +kernel⟩
  · omega
  · exact ⟨58999999999999999, pr58999999999999999, by decide +kernel⟩
  · exact ⟨69989999999999999, pr69989999999999999, by decide +kernel⟩
  · omega
  · exact ⟨89989999999999999, pr89989999999999999, by decide +kernel⟩
  · exact ⟨99999999999899999, pr99999999999899999, by decide +kernel⟩
  · omega
  · exact ⟨866989999999999999, pr866989999999999999, by decide +kernel⟩
  · exact ⟨389999999999999999, pr389999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨688999999999999999, pr688999999999999999, by decide +kernel⟩
  · exact ⟨879999999899999999, pr879999999899999999, by decide +kernel⟩
  · omega
  · exact ⟨998989999999999999, pr998989999999999999, by decide +kernel⟩
  · exact ⟨999998999999999999, pr999998999999999999, by decide +kernel⟩
  · omega
  · exact ⟨5879899999999999999, pr5879899999999999999, by decide +kernel⟩
  · exact ⟨6689999999999999999, pr6689999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨7699999999999999999, pr7699999999999999999, by decide +kernel⟩
  · exact ⟨7799999999999999999, pr7799999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨9989899999999999999, pr9989899999999999999, by decide +kernel⟩
  · exact ⟨9998999999999999999, pr9998999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨69499999999999999999, pr69499999999999999999, by decide +kernel⟩
  · exact ⟨93998999999999999999, pr93998999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨86899999999999999999, pr86899999999999999999, by decide +kernel⟩
  · exact ⟨79988999999999999999, pr79988999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨89998999999999999999, pr89998999999999999999, by decide +kernel⟩
  · exact ⟨89999999999999999999, pr89999999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨795899899999999999999, pr795899899999999999999, by decide +kernel⟩
  · exact ⟨975899999999999999999, pr975899999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨878998999999999999999, pr878998999999999999999, by decide +kernel⟩
  · exact ⟨988889999999999999999, pr988889999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨899999999899999999999, pr899999999899999999999, by decide +kernel⟩
  · exact ⟨989999999999999999999, pr989999999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨8699599999999999999999, pr8699599999999999999999, by decide +kernel⟩
  · exact ⟨4799999999999999999999, pr4799999999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨9868999999999999999999, pr9868999999999999999999, by decide +kernel⟩
  · exact ⟨6899999999999999999999, pr6899999999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨8999899999999999999999, pr8999899999999999999999, by decide +kernel⟩
  · exact ⟨9998999999999999999999, pr9998999999999999999999, by decide +kernel⟩
  · omega
  · exact ⟨75799999999999999999999, pr75799999999999999999999, by decide +kernel⟩
  · exact ⟨75989999999999999999999, pr75989999999999999999999, by decide +kernel⟩
