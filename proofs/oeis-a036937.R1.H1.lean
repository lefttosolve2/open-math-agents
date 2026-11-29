import OMAReductions.R_oeis_a036937_R1

-- Step oeis-a036937.R1.H1: every digit count n in [1, 100] has an n-digit
-- prime using only digits 2 and 3. Witnesses are certified by recursive
-- Pratt/Lucas certificates: the modular exponentiation and Lucas lemma are
-- adapted from @ehsanmok's proof of OeisA231577.conjecture.R1.H1.R1.H1.

namespace OMA.Step_a036937_H1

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

end OMA.Step_a036937_H1

open OMA.Step_a036937_H1

theorem pr2 : Nat.Prime 2 :=
  pratt 2 3 [] (by decide +kernel) (by norm_num)
    (by simp)

theorem pr23 : Nat.Prime 23 :=
  pratt 23 5 [(2, 1), (11, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr223 : Nat.Prime 223 :=
  pratt 223 3 [(2, 1), (3, 1), (37, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2333 : Nat.Prime 2333 :=
  pratt 2333 2 [(2, 2), (11, 1), (53, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr23333 : Nat.Prime 23333 :=
  pratt 23333 2 [(2, 2), (19, 1), (307, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr222323 : Nat.Prime 222323 :=
  pratt 222323 2 [(2, 1), (89, 1), (1249, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2222333 : Nat.Prime 2222333 :=
  pratt 2222333 2 [(2, 2), (7, 1), (139, 1), (571, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr22222223 : Nat.Prime 22222223 :=
  pratt 22222223 5 [(2, 1), (11, 1), (73, 1), (101, 1), (137, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr222323333 : Nat.Prime 222323333 :=
  pratt 222323333 2 [(2, 2), (7, 1), (11, 1), (19, 1), (37991, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2222232323 : Nat.Prime 2222232323 :=
  pratt 2222232323 2 [(2, 1), (157, 1), (829, 1), (8537, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr22222222223 : Nat.Prime 22222222223 :=
  pratt 22222222223 5 [(2, 1), (21649, 1), (513239, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr100010051 : Nat.Prime 100010051 :=
  pratt 100010051 2 [(2, 1), (5, 2), (7, 1), (79, 1), (3617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr222222333323 : Nat.Prime 222222333323 :=
  pratt 222222333323 2 [(2, 1), (11, 1), (101, 1), (100010051, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr100010051 | norm_num)

theorem pr2222222222323 : Nat.Prime 2222222222323 :=
  pratt 2222222222323 2 [(2, 1), (3, 2), (2549, 1), (3359, 1), (14419, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr336700336717 : Nat.Prime 336700336717 :=
  pratt 336700336717 2 [(2, 2), (3, 2), (58679, 1), (159389, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr22222222223323 : Nat.Prime 22222222223323 :=
  pratt 22222222223323 2 [(2, 1), (3, 1), (11, 1), (336700336717, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr336700336717 | norm_num)

theorem pr222222222332233 : Nat.Prime 222222222332233 :=
  pratt 222222222332233 5 [(2, 3), (3, 1), (229, 1), (701, 1), (3119, 1), (18493, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr112016089 : Nat.Prime 112016089 :=
  pratt 112016089 7 [(2, 3), (3, 3), (503, 1), (1031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1120160891 : Nat.Prime 1120160891 :=
  pratt 1120160891 2 [(2, 1), (5, 1), (112016089, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr112016089 | norm_num)

theorem pr2222222222323223 : Nat.Prime 2222222222323223 :=
  pratt 2222222222323223 5 [(2, 1), (7, 1), (23, 1), (61, 1), (101, 1), (1120160891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1120160891 | norm_num)

theorem pr22931389939 : Nat.Prime 22931389939 :=
  pratt 22931389939 3 [(2, 1), (3, 1), (42209, 1), (90547, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7154593660969 : Nat.Prime 7154593660969 :=
  pratt 7154593660969 7 [(2, 3), (3, 1), (13, 1), (22931389939, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr22931389939 | norm_num)

theorem pr429275619658141 : Nat.Prime 429275619658141 :=
  pratt 429275619658141 2 [(2, 2), (3, 1), (5, 1), (7154593660969, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr7154593660969 | norm_num)

theorem pr22322332222223333 : Nat.Prime 22322332222223333 :=
  pratt 22322332222223333 3 [(2, 2), (13, 1), (429275619658141, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr429275619658141 | norm_num)

theorem pr142319530057 : Nat.Prime 142319530057 :=
  pratt 142319530057 7 [(2, 3), (3, 1), (11, 1), (53, 1), (229, 1), (44417, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr322222232333332333 : Nat.Prime 322222232333332333 :=
  pratt 322222232333332333 5 [(2, 2), (3, 2), (61, 1), (1031, 1), (142319530057, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr142319530057 | norm_num)

theorem pr199305653 : Nat.Prime 199305653 :=
  pratt 199305653 2 [(2, 2), (7, 1), (13, 1), (53, 1), (10331, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr154441153287089 : Nat.Prime 154441153287089 :=
  pratt 154441153287089 6 [(2, 4), (19, 1), (2549, 1), (199305653, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr199305653 | norm_num)

theorem pr57452109022797109 : Nat.Prime 57452109022797109 :=
  pratt 57452109022797109 2 [(2, 2), (3, 1), (31, 1), (154441153287089, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr154441153287089 | norm_num)

theorem pr3332222323322232323 : Nat.Prime 3332222323322232323 :=
  pratt 3332222323322232323 2 [(2, 1), (29, 1), (57452109022797109, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr57452109022797109 | norm_num)

theorem pr705034481 : Nat.Prime 705034481 :=
  pratt 705034481 3 [(2, 4), (5, 1), (191, 1), (46141, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2779029152790402779 : Nat.Prime 2779029152790402779 :=
  pratt 2779029152790402779 2 [(2, 1), (7, 1), (19, 1), (3167, 1), (4679, 1), (705034481, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr705034481 | norm_num)

theorem pr22232233222323222233 : Nat.Prime 22232233222323222233 :=
  pratt 22232233222323222233 3 [(2, 3), (2779029152790402779, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2779029152790402779 | norm_num)

theorem pr32507353 : Nat.Prime 32507353 :=
  pratt 32507353 5 [(2, 3), (3, 3), (150497, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr520117649 : Nat.Prime 520117649 :=
  pratt 520117649 3 [(2, 4), (32507353, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr32507353 | norm_num)

theorem pr51804340781 : Nat.Prime 51804340781 :=
  pratt 51804340781 10 [(2, 2), (5, 1), (8731, 1), (296669, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr103608681563 : Nat.Prime 103608681563 :=
  pratt 103608681563 2 [(2, 1), (51804340781, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr51804340781 | norm_num)

theorem pr323332223223223232323 : Nat.Prime 323332223223223232323 :=
  pratt 323332223223223232323 2 [(2, 1), (3, 1), (520117649, 1), (103608681563, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr520117649 | exact pr103608681563 | norm_num)

theorem pr2178419 : Nat.Prime 2178419 :=
  pratt 2178419 2 [(2, 1), (11, 1), (83, 1), (1193, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1712571497827 : Nat.Prime 1712571497827 :=
  pratt 1712571497827 3 [(2, 1), (3, 1), (7, 1), (83561, 1), (487973, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3223323322322223323233 : Nat.Prime 3223323322322223323233 :=
  pratt 3223323322322223323233 5 [(2, 5), (3, 3), (2178419, 1), (1712571497827, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2178419 | exact pr1712571497827 | norm_num)

theorem pr223471521389 : Nat.Prime 223471521389 :=
  pratt 223471521389 2 [(2, 2), (229, 1), (331, 1), (737053, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr32323323323233323332333 : Nat.Prime 32323323323233323332333 :=
  pratt 32323323323233323332333 2 [(2, 2), (23, 1), (31, 1), (983, 1), (51593, 1), (223471521389, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr223471521389 | norm_num)

theorem pr435534782269 : Nat.Prime 435534782269 :=
  pratt 435534782269 2 [(2, 2), (3, 1), (71, 1), (13457, 1), (37987, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr500002640740457381 : Nat.Prime 500002640740457381 :=
  pratt 500002640740457381 2 [(2, 2), (5, 1), (61, 1), (941, 1), (435534782269, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr435534782269 | norm_num)

theorem pr233332232333223322332223 : Nat.Prime 233332232333223322332223 :=
  pratt 233332232333223322332223 3 [(2, 1), (3, 1), (7, 1), (41, 1), (271, 1), (500002640740457381, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr500002640740457381 | norm_num)

theorem pr8548849 : Nat.Prime 8548849 :=
  pratt 8548849 29 [(2, 4), (3, 3), (7, 1), (11, 1), (257, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8682249172266541 : Nat.Prime 8682249172266541 :=
  pratt 8682249172266541 6 [(2, 2), (3, 3), (5, 1), (13, 1), (199, 1), (727, 1), (8548849, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr8548849 | norm_num)

theorem pr2223222322223223232333333 : Nat.Prime 2223222322223223232333333 :=
  pratt 2223222322223223232333333 2 [(2, 2), (3, 1), (691, 1), (30881, 1), (8682249172266541, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8682249172266541 | norm_num)

theorem pr2797937688055535341 : Nat.Prime 2797937688055535341 :=
  pratt 2797937688055535341 14 [(2, 2), (3, 1), (5, 1), (7, 1), (97, 1), (389, 1), (179957, 1), (981067, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr44487209240083011921901 : Nat.Prime 44487209240083011921901 :=
  pratt 44487209240083011921901 2 [(2, 2), (3, 1), (5, 2), (53, 1), (2797937688055535341, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2797937688055535341 | norm_num)

theorem pr23222323223323332223232323 : Nat.Prime 23222323223323332223232323 :=
  pratt 23222323223323332223232323 2 [(2, 1), (3, 2), (29, 1), (44487209240083011921901, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr44487209240083011921901 | norm_num)

theorem pr5829662921 : Nat.Prime 5829662921 :=
  pratt 5829662921 3 [(2, 3), (5, 1), (53, 1), (389, 1), (7069, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1435733219 : Nat.Prime 1435733219 :=
  pratt 1435733219 2 [(2, 1), (29, 1), (53, 1), (67, 1), (6971, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2871466439 : Nat.Prime 2871466439 :=
  pratt 2871466439 7 [(2, 1), (1435733219, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr1435733219 | norm_num)

theorem pr5742932879 : Nat.Prime 5742932879 :=
  pratt 5742932879 13 [(2, 1), (2871466439, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2871466439 | norm_num)

theorem pr3176760751347641 : Nat.Prime 3176760751347641 :=
  pratt 3176760751347641 3 [(2, 3), (5, 1), (13829, 1), (5742932879, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr5742932879 | norm_num)

theorem pr222233332332233322222232333 : Nat.Prime 222233332332233322222232333 :=
  pratt 222233332332233322222232333 7 [(2, 2), (3, 1), (5829662921, 1), (3176760751347641, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr5829662921 | exact pr3176760751347641 | norm_num)

theorem pr118722977 : Nat.Prime 118722977 :=
  pratt 118722977 3 [(2, 5), (1009, 1), (3677, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr323808371713157 : Nat.Prime 323808371713157 :=
  pratt 323808371713157 2 [(2, 2), (11, 1), (61987, 1), (118722977, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr118722977 | norm_num)

theorem pr23246774203255243038949 : Nat.Prime 23246774203255243038949 :=
  pratt 23246774203255243038949 6 [(2, 2), (3, 1), (11, 1), (543877, 1), (323808371713157, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr323808371713157 | norm_num)

theorem pr2333232233232322233333233233 : Nat.Prime 2333232233232322233333233233 :=
  pratt 2333232233232322233333233233 5 [(2, 4), (3, 2), (17, 1), (41, 1), (23246774203255243038949, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr23246774203255243038949 | norm_num)

theorem pr38195827 : Nat.Prime 38195827 :=
  pratt 38195827 3 [(2, 1), (3, 1), (229, 1), (27799, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7257207131 : Nat.Prime 7257207131 :=
  pratt 7257207131 2 [(2, 1), (5, 1), (19, 1), (38195827, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr38195827 | norm_num)

theorem pr74212204711 : Nat.Prime 74212204711 :=
  pratt 74212204711 3 [(2, 1), (3, 1), (5, 1), (7, 2), (211, 1), (239263, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr23222233333223323332223333333 : Nat.Prime 23222233333223323332223333333 :=
  pratt 23222233333223323332223333333 5 [(2, 2), (3, 1), (17, 1), (97, 1), (2179, 1), (7257207131, 1), (74212204711, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr7257207131 | exact pr74212204711 | norm_num)

theorem pr3386311 : Nat.Prime 3386311 :=
  pratt 3386311 3 [(2, 1), (3, 1), (5, 1), (112877, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7661671 : Nat.Prime 7661671 :=
  pratt 7661671 6 [(2, 1), (3, 1), (5, 1), (41, 1), (6229, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr327054323 : Nat.Prime 327054323 :=
  pratt 327054323 2 [(2, 1), (7, 2), (37, 1), (90197, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr222333332322223233333323232223 : Nat.Prime 222333332322223233333323232223 :=
  pratt 222333332322223233333323232223 3 [(2, 1), (3, 1), (7, 1), (13, 1), (37, 1), (1297, 1), (3386311, 1), (7661671, 1), (327054323, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3386311 | exact pr7661671 | exact pr327054323 | norm_num)

theorem pr67446312953 : Nat.Prime 67446312953 :=
  pratt 67446312953 3 [(2, 3), (42281, 1), (199399, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr5665490288053 : Nat.Prime 5665490288053 :=
  pratt 5665490288053 14 [(2, 2), (3, 1), (7, 1), (67446312953, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr67446312953 | norm_num)

theorem pr2980047891515879 : Nat.Prime 2980047891515879 :=
  pratt 2980047891515879 7 [(2, 1), (263, 1), (5665490288053, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr5665490288053 | norm_num)

theorem pr2223233323222322222232232332223 : Nat.Prime 2223233323222322222232232332223 :=
  pratt 2223233323222322222232232332223 3 [(2, 1), (3, 3), (13, 1), (662491, 1), (1604149, 1), (2980047891515879, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2980047891515879 | norm_num)

theorem pr6859667 : Nat.Prime 6859667 :=
  pratt 6859667 2 [(2, 1), (11, 1), (311803, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr96035339 : Nat.Prime 96035339 :=
  pratt 96035339 2 [(2, 1), (7, 1), (6859667, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr6859667 | norm_num)

theorem pr192070679 : Nat.Prime 192070679 :=
  pratt 192070679 11 [(2, 1), (96035339, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr96035339 | norm_num)

theorem pr1108631959189 : Nat.Prime 1108631959189 :=
  pratt 1108631959189 10 [(2, 2), (3, 1), (13, 1), (37, 1), (192070679, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr192070679 | norm_num)

theorem pr6976360073597227256947 : Nat.Prime 6976360073597227256947 :=
  pratt 6976360073597227256947 2 [(2, 1), (3, 1), (37, 1), (271, 1), (104597, 1), (1108631959189, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1108631959189 | norm_num)

theorem pr32222222332322233323333323322223 : Nat.Prime 32222222332322233323333323322223 :=
  pratt 32222222332322233323333323322223 3 [(2, 1), (3, 1), (37, 1), (4481, 1), (4643, 1), (6976360073597227256947, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr6976360073597227256947 | norm_num)

theorem pr203156279 : Nat.Prime 203156279 :=
  pratt 203156279 7 [(2, 1), (13, 1), (47, 1), (83, 1), (2003, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3579139 : Nat.Prime 3579139 :=
  pratt 3579139 2 [(2, 1), (3, 2), (198841, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr5450525711233302377 : Nat.Prime 5450525711233302377 :=
  pratt 5450525711233302377 3 [(2, 3), (937, 1), (3579139, 1), (203156279, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3579139 | exact pr203156279 | norm_num)

theorem pr322233333333323322223323223232323 : Nat.Prime 322233333333323322223323223232323 :=
  pratt 322233333333323322223323223232323 3 [(2, 1), (3, 1), (53, 1), (273349, 1), (680123, 1), (5450525711233302377, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5450525711233302377 | norm_num)

theorem pr5007828817 : Nat.Prime 5007828817 :=
  pratt 5007828817 7 [(2, 4), (3, 2), (269, 1), (129281, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr45184767997 : Nat.Prime 45184767997 :=
  pratt 45184767997 2 [(2, 2), (3, 1), (19, 1), (251, 1), (789557, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr440822596578733 : Nat.Prime 440822596578733 :=
  pratt 440822596578733 2 [(2, 2), (3, 2), (271, 1), (45184767997, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr45184767997 | norm_num)

theorem pr3332322233332332323323323223322233 : Nat.Prime 3332322233332332323323323223322233 :=
  pratt 3332322233332332323323323223322233 5 [(2, 3), (3, 1), (113, 1), (556601, 1), (5007828817, 1), (440822596578733, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5007828817 | exact pr440822596578733 | norm_num)

theorem pr7266289 : Nat.Prime 7266289 :=
  pratt 7266289 11 [(2, 4), (3, 1), (151381, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr73037621 : Nat.Prime 73037621 :=
  pratt 73037621 2 [(2, 2), (5, 1), (1601, 1), (2281, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4451917447429346779 : Nat.Prime 4451917447429346779 :=
  pratt 4451917447429346779 10 [(2, 1), (3, 1), (13, 2), (17, 1), (1087, 1), (3253, 1), (73037621, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr73037621 | norm_num)

theorem pr23232222332233332232332222233223223 : Nat.Prime 23232222332233332232332222233223223 :=
  pratt 23232222332233332232332222233223223 5 [(2, 1), (3, 1), (11, 1), (431, 1), (25247, 1), (7266289, 1), (4451917447429346779, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr7266289 | exact pr4451917447429346779 | norm_num)

theorem pr7686391 : Nat.Prime 7686391 :=
  pratt 7686391 3 [(2, 1), (3, 1), (5, 1), (173, 1), (1481, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr345978040457434271 : Nat.Prime 345978040457434271 :=
  pratt 345978040457434271 17 [(2, 1), (5, 1), (409, 1), (1087, 1), (1669, 1), (4919, 1), (9479, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr323232333232333233333322322233232333 : Nat.Prime 323232333232333233333322322233232333 :=
  pratt 323232333232333233333322322233232333 2 [(2, 2), (23, 1), (29399, 1), (44939, 1), (7686391, 1), (345978040457434271, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr7686391 | exact pr345978040457434271 | norm_num)

theorem pr10777255933 : Nat.Prime 10777255933 :=
  pratt 10777255933 2 [(2, 2), (3, 1), (1933, 1), (464617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3346111 : Nat.Prime 3346111 :=
  pratt 3346111 15 [(2, 1), (3, 9), (5, 1), (17, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr74156511983 : Nat.Prime 74156511983 :=
  pratt 74156511983 5 [(2, 1), (7, 1), (1583, 1), (3346111, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3346111 | norm_num)

theorem pr12259851187077493 : Nat.Prime 12259851187077493 :=
  pratt 12259851187077493 5 [(2, 2), (3, 1), (23, 1), (599, 1), (74156511983, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr74156511983 | norm_num)

theorem pr3323323322323333222233233333332222223 : Nat.Prime 3323323322323333222233233333332222223 :=
  pratt 3323323322323333222233233333332222223 5 [(2, 1), (107, 1), (1019, 1), (115343, 1), (10777255933, 1), (12259851187077493, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr10777255933 | exact pr12259851187077493 | norm_num)

theorem pr132642193 : Nat.Prime 132642193 :=
  pratt 132642193 7 [(2, 4), (3, 1), (19, 1), (145441, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3967231 : Nat.Prime 3967231 :=
  pratt 3967231 11 [(2, 1), (3, 1), (5, 1), (132241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr23803387 : Nat.Prime 23803387 :=
  pratt 23803387 3 [(2, 1), (3, 1), (3967231, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3967231 | norm_num)

theorem pr36133541467 : Nat.Prime 36133541467 :=
  pratt 36133541467 3 [(2, 1), (3, 1), (11, 1), (23, 1), (23803387, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr23803387 | norm_num)

theorem pr91017644806221509 : Nat.Prime 91017644806221509 :=
  pratt 91017644806221509 2 [(2, 2), (17, 2), (2179, 1), (36133541467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr36133541467 | norm_num)

theorem pr728141158449772073 : Nat.Prime 728141158449772073 :=
  pratt 728141158449772073 3 [(2, 3), (91017644806221509, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr91017644806221509 | norm_num)

theorem pr13988742945043305295697441440181249 : Nat.Prime 13988742945043305295697441440181249 :=
  pratt 13988742945043305295697441440181249 3 [(2, 10), (141443, 1), (132642193, 1), (728141158449772073, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr132642193 | exact pr728141158449772073 | norm_num)

theorem pr23333223232332233233223332322222323333 : Nat.Prime 23333223232332233233223332322222323333 :=
  pratt 23333223232332233233223332322222323333 2 [(2, 2), (3, 1), (139, 1), (13988742945043305295697441440181249, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr13988742945043305295697441440181249 | norm_num)

theorem pr1417026216311 : Nat.Prime 1417026216311 :=
  pratt 1417026216311 17 [(2, 1), (5, 1), (163, 1), (2963, 1), (293399, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr68860861 : Nat.Prime 68860861 :=
  pratt 68860861 6 [(2, 2), (3, 1), (5, 1), (293, 1), (3917, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr242762377674649853 : Nat.Prime 242762377674649853 :=
  pratt 242762377674649853 2 [(2, 2), (181, 1), (401, 1), (12143, 1), (68860861, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr68860861 | norm_num)

theorem pr322233222323323232333333223322332333233 : Nat.Prime 322233222323323232333333223322332333233 :=
  pratt 322233222323323232333333223322332333233 3 [(2, 4), (59, 1), (137, 1), (7243, 1), (1417026216311, 1), (242762377674649853, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1417026216311 | exact pr242762377674649853 | norm_num)

theorem pr10178617 : Nat.Prime 10178617 :=
  pratt 10178617 5 [(2, 3), (3, 1), (7, 1), (43, 1), (1409, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4071446801 : Nat.Prime 4071446801 :=
  pratt 4071446801 3 [(2, 4), (5, 2), (10178617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr10178617 | norm_num)

theorem pr14445962897 : Nat.Prime 14445962897 :=
  pratt 14445962897 3 [(2, 4), (521, 1), (1732961, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr3675230083841 : Nat.Prime 3675230083841 :=
  pratt 3675230083841 3 [(2, 8), (5, 1), (7, 1), (1607, 1), (255247, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2232332323222222323232322232232233232333 : Nat.Prime 2232332323222222323232322232232233232333 :=
  pratt 2232332323222222323232322232232233232333 5 [(2, 2), (3, 1), (860593, 1), (4071446801, 1), (14445962897, 1), (3675230083841, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4071446801 | exact pr14445962897 | exact pr3675230083841 | norm_num)

theorem pr7741633 : Nat.Prime 7741633 :=
  pratt 7741633 23 [(2, 6), (3, 1), (61, 1), (661, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3388573 : Nat.Prime 3388573 :=
  pratt 3388573 5 [(2, 2), (3, 2), (11, 1), (43, 1), (199, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1667177917 : Nat.Prime 1667177917 :=
  pratt 1667177917 6 [(2, 2), (3, 1), (41, 1), (3388573, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3388573 | norm_num)

theorem pr4358003075039 : Nat.Prime 4358003075039 :=
  pratt 4358003075039 11 [(2, 1), (1307, 1), (1667177917, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1667177917 | norm_num)

theorem pr233057288446935643 : Nat.Prime 233057288446935643 :=
  pratt 233057288446935643 3 [(2, 1), (3, 2), (2971, 1), (4358003075039, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4358003075039 | norm_num)

theorem pr7216975980525262890900077 : Nat.Prime 7216975980525262890900077 :=
  pratt 7216975980525262890900077 2 [(2, 2), (7741633, 1), (233057288446935643, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr7741633 | exact pr233057288446935643 | norm_num)

theorem pr1688772379442911516470618019 : Nat.Prime 1688772379442911516470618019 :=
  pratt 1688772379442911516470618019 3 [(2, 1), (3, 2), (13, 1), (7216975980525262890900077, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr7216975980525262890900077 | norm_num)

theorem pr33222223233323232332322233332333223322233 : Nat.Prime 33222223233323232332322233332333223322233 :=
  pratt 33222223233323232332322233332333223322233 3 [(2, 3), (1291, 1), (25169, 1), (75679, 1), (1688772379442911516470618019, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1688772379442911516470618019 | norm_num)

theorem pr8067471787 : Nat.Prime 8067471787 :=
  pratt 8067471787 7 [(2, 1), (3, 2), (11, 1), (37, 1), (1101211, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr359616074155732073 : Nat.Prime 359616074155732073 :=
  pratt 359616074155732073 3 [(2, 3), (7, 1), (796001, 1), (8067471787, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr8067471787 | norm_num)

theorem pr115077143729834263361 : Nat.Prime 115077143729834263361 :=
  pratt 115077143729834263361 3 [(2, 6), (5, 1), (359616074155732073, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr359616074155732073 | norm_num)

theorem pr323323232332332223323222223233323232323333 : Nat.Prime 323323232332332223323222223233323232323333 :=
  pratt 323323232332332223323222223233323232323333 3 [(2, 2), (7, 2), (13, 1), (17, 1), (487, 1), (2767, 1), (75217, 1), (639949, 1), (115077143729834263361, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr115077143729834263361 | norm_num)

theorem pr570707262725419 : Nat.Prime 570707262725419 :=
  pratt 570707262725419 2 [(2, 1), (3, 2), (7, 1), (13, 1), (907, 1), (10639, 1), (36107, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr26225112077 : Nat.Prime 26225112077 :=
  pratt 26225112077 2 [(2, 2), (47, 1), (79, 1), (607, 1), (2909, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr193924161314360047 : Nat.Prime 193924161314360047 :=
  pratt 193924161314360047 6 [(2, 1), (3, 3), (37, 1), (3701, 1), (26225112077, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr26225112077 | norm_num)

theorem pr2323323232322322222333332333333322332232323 : Nat.Prime 2323323232322322222333332333333322332232323 :=
  pratt 2323323232322322222333332333333322332232323 2 [(2, 1), (7, 1), (13, 1), (4951, 1), (23297, 1), (570707262725419, 1), (193924161314360047, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr570707262725419 | exact pr193924161314360047 | norm_num)

theorem pr26247563 : Nat.Prime 26247563 :=
  pratt 26247563 5 [(2, 1), (11, 2), (108461, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr52495127 : Nat.Prime 52495127 :=
  pratt 52495127 5 [(2, 1), (26247563, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr26247563 | norm_num)

theorem pr87124757 : Nat.Prime 87124757 :=
  pratt 87124757 2 [(2, 2), (31, 1), (709, 1), (991, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1545055977928339 : Nat.Prime 1545055977928339 :=
  pratt 1545055977928339 7 [(2, 1), (3, 2), (985213, 1), (87124757, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr87124757 | norm_num)

theorem pr516418897963 : Nat.Prime 516418897963 :=
  pratt 516418897963 2 [(2, 1), (3, 1), (11, 1), (19, 1), (383, 1), (1075241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11361215755187 : Nat.Prime 11361215755187 :=
  pratt 11361215755187 2 [(2, 1), (11, 1), (516418897963, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr516418897963 | norm_num)

theorem pr53179539248527135488531233652014077 : Nat.Prime 53179539248527135488531233652014077 :=
  pratt 53179539248527135488531233652014077 2 [(2, 2), (3, 1), (11, 1), (59, 1), (389, 1), (11361215755187, 1), (1545055977928339, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr11361215755187 | exact pr1545055977928339 | norm_num)

theorem pr22333333333223332323333233232233222223222233 : Nat.Prime 22333333333223332323333233232233222223222233 :=
  pratt 22333333333223332323333233232233222223222233 3 [(2, 3), (52495127, 1), (53179539248527135488531233652014077, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr52495127 | exact pr53179539248527135488531233652014077 | norm_num)

theorem pr24558197 : Nat.Prime 24558197 :=
  pratt 24558197 2 [(2, 2), (13, 1), (472273, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1788029567 : Nat.Prime 1788029567 :=
  pratt 1788029567 5 [(2, 1), (2309, 1), (387187, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr76183687 : Nat.Prime 76183687 :=
  pratt 76183687 5 [(2, 1), (3, 3), (1410809, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr14710403 : Nat.Prime 14710403 :=
  pratt 14710403 2 [(2, 1), (7, 1), (1050743, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr529574509 : Nat.Prime 529574509 :=
  pratt 529574509 2 [(2, 2), (3, 2), (14710403, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr14710403 | norm_num)

theorem pr30778427477145716636407 : Nat.Prime 30778427477145716636407 :=
  pratt 30778427477145716636407 5 [(2, 1), (3, 1), (53, 1), (2399, 1), (76183687, 1), (529574509, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr76183687 | exact pr529574509 | norm_num)

theorem pr332232323322332222223333233223233333333223233 : Nat.Prime 332232323322332222223333233223233333333223233 :=
  pratt 332232323322332222223333233223233333333223233 3 [(2, 6), (23, 1), (167, 1), (24558197, 1), (1788029567, 1), (30778427477145716636407, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr24558197 | exact pr1788029567 | exact pr30778427477145716636407 | norm_num)

theorem pr32953749011 : Nat.Prime 32953749011 :=
  pratt 32953749011 2 [(2, 1), (5, 1), (7, 4), (13, 1), (71, 1), (1487, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5811657268081939 : Nat.Prime 5811657268081939 :=
  pratt 5811657268081939 3 [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (19, 1), (32953749011, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr32953749011 | norm_num)

theorem pr14235372803 : Nat.Prime 14235372803 :=
  pratt 14235372803 2 [(2, 1), (7, 1), (563, 1), (1806061, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5514149 : Nat.Prime 5514149 :=
  pratt 5514149 2 [(2, 2), (43, 1), (32059, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr14436042083 : Nat.Prime 14436042083 :=
  pratt 14436042083 5 [(2, 1), (7, 1), (11, 1), (17, 1), (5514149, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5514149 | norm_num)

theorem pr2322332333232323222232333223332223332332333323 : Nat.Prime 2322332333232323222232333223332223332332333323 :=
  pratt 2322332333232323222232333223332223332332333323 3 [(2, 1), (3, 4), (17, 1), (29, 1), (97, 1), (251, 1), (14235372803, 1), (14436042083, 1), (5811657268081939, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr14235372803 | exact pr14436042083 | exact pr5811657268081939 | norm_num)

theorem pr3107899 : Nat.Prime 3107899 :=
  pratt 3107899 7 [(2, 1), (3, 2), (23, 1), (7507, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1025606671 : Nat.Prime 1025606671 :=
  pratt 1025606671 12 [(2, 1), (3, 1), (5, 1), (11, 1), (3107899, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3107899 | norm_num)

theorem pr6836521 : Nat.Prime 6836521 :=
  pratt 6836521 7 [(2, 3), (3, 1), (5, 1), (23, 1), (2477, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr943439899 : Nat.Prime 943439899 :=
  pratt 943439899 3 [(2, 1), (3, 1), (23, 1), (6836521, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6836521 | norm_num)

theorem pr1069860845467 : Nat.Prime 1069860845467 :=
  pratt 1069860845467 7 [(2, 1), (3, 4), (7, 1), (943439899, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr943439899 | norm_num)

theorem pr163449060527066393 : Nat.Prime 163449060527066393 :=
  pratt 163449060527066393 3 [(2, 3), (13, 2), (113, 1), (1069860845467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1069860845467 | norm_num)

theorem pr14423755305261819540942853004436776615595583 : Nat.Prime 14423755305261819540942853004436776615595583 :=
  pratt 14423755305261819540942853004436776615595583 3 [(2, 1), (3, 2), (239, 1), (1723, 1), (11519, 1), (1007731, 1), (1025606671, 1), (163449060527066393, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1025606671 | exact pr163449060527066393 | norm_num)

theorem pr33232332223323232222332333322222333322332223233 : Nat.Prime 33232332223323232222332333322222333322332223233 :=
  pratt 33232332223323232222332333322222333322332223233 5 [(2, 8), (3, 2), (14423755305261819540942853004436776615595583, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr14423755305261819540942853004436776615595583 | norm_num)

theorem pr16294339 : Nat.Prime 16294339 :=
  pratt 16294339 2 [(2, 1), (3, 3), (301747, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr456241493 : Nat.Prime 456241493 :=
  pratt 456241493 2 [(2, 2), (7, 1), (16294339, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr16294339 | norm_num)

theorem pr11436413 : Nat.Prime 11436413 :=
  pratt 11436413 2 [(2, 2), (13, 1), (219931, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1320516863459 : Nat.Prime 1320516863459 :=
  pratt 1320516863459 2 [(2, 1), (13, 1), (4441, 1), (11436413, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr11436413 | norm_num)

theorem pr2210281 : Nat.Prime 2210281 :=
  pratt 2210281 7 [(2, 3), (3, 1), (5, 1), (113, 1), (163, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr106093489 : Nat.Prime 106093489 :=
  pratt 106093489 7 [(2, 4), (3, 1), (2210281, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2210281 | norm_num)

theorem pr23380246544887 : Nat.Prime 23380246544887 :=
  pratt 23380246544887 3 [(2, 1), (3, 3), (7, 1), (11, 1), (53, 1), (106093489, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr106093489 | norm_num)

theorem pr701407396346611 : Nat.Prime 701407396346611 :=
  pratt 701407396346611 3 [(2, 1), (3, 1), (5, 1), (23380246544887, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr23380246544887 | norm_num)

theorem pr260868138853813117037779 : Nat.Prime 260868138853813117037779 :=
  pratt 260868138853813117037779 2 [(2, 1), (3, 1), (29, 1), (313, 1), (6829, 1), (701407396346611, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr701407396346611 | norm_num)

theorem pr222233323222322323333333222222332232333333222223 : Nat.Prime 222233323222322323333333222222332232333333222223 :=
  pratt 222233323222322323333333222222332232333333222223 5 [(2, 1), (7, 1), (101, 1), (456241493, 1), (1320516863459, 1), (260868138853813117037779, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr456241493 | exact pr1320516863459 | exact pr260868138853813117037779 | norm_num)

theorem pr3133137511799 : Nat.Prime 3133137511799 :=
  pratt 3133137511799 7 [(2, 1), (7, 1), (281, 1), (2293, 1), (347329, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2536414249 : Nat.Prime 2536414249 :=
  pratt 2536414249 7 [(2, 3), (3, 1), (59, 1), (179, 1), (10007, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2323999 : Nat.Prime 2323999 :=
  pratt 2323999 3 [(2, 1), (3, 3), (43037, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr257688034966699 : Nat.Prime 257688034966699 :=
  pratt 257688034966699 2 [(2, 1), (3, 1), (7, 1), (19, 1), (41, 1), (3389, 1), (2323999, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2323999 | norm_num)

theorem pr2221492765146091452351056112739 : Nat.Prime 2221492765146091452351056112739 :=
  pratt 2221492765146091452351056112739 3 [(2, 1), (3, 1), (109, 1), (5197, 1), (2536414249, 1), (257688034966699, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2536414249 | exact pr257688034966699 | norm_num)

theorem pr2232233233222222223333322332233222332323323232233 : Nat.Prime 2232233233222222223333322332233222332323323232233 :=
  pratt 2232233233222222223333322332233222332323323232233 10 [(2, 3), (3, 1), (7, 1), (23, 1), (83, 1), (3133137511799, 1), (2221492765146091452351056112739, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3133137511799 | exact pr2221492765146091452351056112739 | norm_num)

theorem pr37733848267 : Nat.Prime 37733848267 :=
  pratt 37733848267 3 [(2, 1), (3, 1), (19, 1), (7237, 1), (45737, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2015921 : Nat.Prime 2015921 :=
  pratt 2015921 3 [(2, 4), (5, 1), (113, 1), (223, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr142319990759 : Nat.Prime 142319990759 :=
  pratt 142319990759 7 [(2, 1), (11, 1), (3209, 1), (2015921, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2015921 | norm_num)

theorem pr7025484023827277 : Nat.Prime 7025484023827277 :=
  pratt 7025484023827277 2 [(2, 2), (7, 1), (41, 1), (43, 1), (142319990759, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr142319990759 | norm_num)

theorem pr4327859 : Nat.Prime 4327859 :=
  pratt 4327859 2 [(2, 1), (19, 1), (113891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr164458643 : Nat.Prime 164458643 :=
  pratt 164458643 2 [(2, 1), (19, 1), (4327859, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4327859 | norm_num)

theorem pr328917287 : Nat.Prime 328917287 :=
  pratt 328917287 5 [(2, 1), (164458643, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr164458643 | norm_num)

theorem pr2137304530927 : Nat.Prime 2137304530927 :=
  pratt 2137304530927 5 [(2, 1), (3, 2), (19, 2), (328917287, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr328917287 | norm_num)

theorem pr21787682388269839 : Nat.Prime 21787682388269839 :=
  pratt 21787682388269839 3 [(2, 1), (3, 1), (1699, 1), (2137304530927, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2137304530927 | norm_num)

theorem pr637507586680775489141 : Nat.Prime 637507586680775489141 :=
  pratt 637507586680775489141 2 [(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (21787682388269839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr21787682388269839 | norm_num)

theorem pr23322322322233332333323222322223322333222232222223 : Nat.Prime 23322322322233332333323222322223322333222232222223 :=
  pratt 23322322322233332333323222322223322333222232222223 3 [(2, 1), (3, 1), (23, 1), (37733848267, 1), (7025484023827277, 1), (637507586680775489141, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr37733848267 | exact pr7025484023827277 | exact pr637507586680775489141 | norm_num)

theorem pr140703209 : Nat.Prime 140703209 :=
  pratt 140703209 3 [(2, 3), (19, 1), (925679, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr124944449593 : Nat.Prime 124944449593 :=
  pratt 124944449593 5 [(2, 3), (3, 1), (37, 1), (140703209, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr140703209 | norm_num)

theorem pr2304727 : Nat.Prime 2304727 :=
  pratt 2304727 6 [(2, 1), (3, 1), (31, 1), (12391, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr15120419 : Nat.Prime 15120419 :=
  pratt 15120419 2 [(2, 1), (199, 1), (37991, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1419837584939 : Nat.Prime 1419837584939 :=
  pratt 1419837584939 2 [(2, 1), (29, 1), (1619, 1), (15120419, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr15120419 | norm_num)

theorem pr139144083324023 : Nat.Prime 139144083324023 :=
  pratt 139144083324023 5 [(2, 1), (7, 2), (1419837584939, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1419837584939 | norm_num)

theorem pr12481862151551180918694763 : Nat.Prime 12481862151551180918694763 :=
  pratt 12481862151551180918694763 2 [(2, 1), (3, 1), (13, 1), (499, 1), (2304727, 1), (139144083324023, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2304727 | exact pr139144083324023 | norm_num)

theorem pr232332333323233232233232323232233332333323332322233 : Nat.Prime 232332333323233232233232323232233332333323332322233 :=
  pratt 232332333323233232233232323232233332333323332322233 5 [(2, 3), (3, 1), (13, 1), (649897, 1), (734707, 1), (124944449593, 1), (12481862151551180918694763, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr124944449593 | exact pr12481862151551180918694763 | norm_num)

theorem pr473661823 : Nat.Prime 473661823 :=
  pratt 473661823 6 [(2, 1), (3, 1), (107, 1), (641, 1), (1151, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3460550771 : Nat.Prime 3460550771 :=
  pratt 3460550771 2 [(2, 1), (5, 1), (17, 1), (31, 1), (656651, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr92155853 : Nat.Prime 92155853 :=
  pratt 92155853 2 [(2, 2), (19, 1), (29, 1), (41813, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1105870237 : Nat.Prime 1105870237 :=
  pratt 1105870237 2 [(2, 2), (3, 1), (92155853, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr92155853 | norm_num)

theorem pr4423480949 : Nat.Prime 4423480949 :=
  pratt 4423480949 2 [(2, 2), (1105870237, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr1105870237 | norm_num)

theorem pr24877656857177 : Nat.Prime 24877656857177 :=
  pratt 24877656857177 3 [(2, 3), (19, 1), (37, 1), (4423480949, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4423480949 | norm_num)

theorem pr1712664796812723017512483066874323 : Nat.Prime 1712664796812723017512483066874323 :=
  pratt 1712664796812723017512483066874323 3 [(2, 1), (3, 1), (7, 1), (473661823, 1), (3460550771, 1), (24877656857177, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr473661823 | exact pr3460550771 | exact pr24877656857177 | norm_num)

theorem pr232922412366530330381697697094907929 : Nat.Prime 232922412366530330381697697094907929 :=
  pratt 232922412366530330381697697094907929 3 [(2, 3), (17, 1), (1712664796812723017512483066874323, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1712664796812723017512483066874323 | norm_num)

theorem pr6011621080526747661753822329230379490191587831 : Nat.Prime 6011621080526747661753822329230379490191587831 :=
  pratt 6011621080526747661753822329230379490191587831 12 [(2, 1), (3, 3), (5, 1), (7, 1), (103, 1), (197, 1), (673, 1), (232922412366530330381697697094907929, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr232922412366530330381697697094907929 | norm_num)

theorem pr2323323222233333222333323223222323222333323332222233 : Nat.Prime 2323323222233333222333323223222323222333323332222233 :=
  pratt 2323323222233333222333323223222323222333323332222233 5 [(2, 3), (3, 1), (16103, 1), (6011621080526747661753822329230379490191587831, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6011621080526747661753822329230379490191587831 | norm_num)

theorem pr256707173 : Nat.Prime 256707173 :=
  pratt 256707173 2 [(2, 2), (6779, 1), (9467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr46646201841682380473 : Nat.Prime 46646201841682380473 :=
  pratt 46646201841682380473 3 [(2, 3), (31, 1), (43, 1), (761, 1), (22391, 1), (256707173, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr256707173 | norm_num)

theorem pr9023299 : Nat.Prime 9023299 :=
  pratt 9023299 2 [(2, 1), (3, 1), (1503883, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr48437069033 : Nat.Prime 48437069033 :=
  pratt 48437069033 3 [(2, 3), (11, 1), (61, 1), (9023299, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr9023299 | norm_num)

theorem pr2878123 : Nat.Prime 2878123 :=
  pratt 2878123 2 [(2, 1), (3, 1), (13, 1), (36899, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4361477 : Nat.Prime 4361477 :=
  pratt 4361477 2 [(2, 2), (7, 1), (53, 1), (2939, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1908035824685993 : Nat.Prime 1908035824685993 :=
  pratt 1908035824685993 3 [(2, 3), (19, 1), (2878123, 1), (4361477, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2878123 | exact pr4361477 | norm_num)

theorem pr559323800220318302416364661989 : Nat.Prime 559323800220318302416364661989 :=
  pratt 559323800220318302416364661989 2 [(2, 2), (17, 1), (89, 1), (48437069033, 1), (1908035824685993, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr48437069033 | exact pr1908035824685993 | norm_num)

theorem pr22333323233223332323323322333322332333223333333322233 : Nat.Prime 22333323233223332323323322333322332333223333333322233 :=
  pratt 22333323233223332323323322333322332333223333333322233 3 [(2, 3), (107, 1), (46646201841682380473, 1), (559323800220318302416364661989, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr46646201841682380473 | exact pr559323800220318302416364661989 | norm_num)

theorem pr32983711 : Nat.Prime 32983711 :=
  pratt 32983711 6 [(2, 1), (3, 1), (5, 1), (197, 1), (5581, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr38206798447 : Nat.Prime 38206798447 :=
  pratt 38206798447 3 [(2, 1), (3, 1), (10939, 1), (582119, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr14824237797437 : Nat.Prime 14824237797437 :=
  pratt 14824237797437 2 [(2, 2), (97, 1), (38206798447, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr38206798447 | norm_num)

theorem pr1630666157718071 : Nat.Prime 1630666157718071 :=
  pratt 1630666157718071 17 [(2, 1), (5, 1), (11, 1), (14824237797437, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr14824237797437 | norm_num)

theorem pr3275497 : Nat.Prime 3275497 :=
  pratt 3275497 10 [(2, 3), (3, 2), (7, 1), (67, 1), (97, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr303382117 : Nat.Prime 303382117 :=
  pratt 303382117 2 [(2, 2), (3, 2), (137, 2), (449, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4141855028315237033 : Nat.Prime 4141855028315237033 :=
  pratt 4141855028315237033 3 [(2, 3), (521, 1), (3275497, 1), (303382117, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3275497 | exact pr303382117 | norm_num)

theorem pr232323232223322333323222333333223223232323332323322223 : Nat.Prime 232323232223322333323222333333223223232323332323322223 :=
  pratt 232323232223322333323222333333223223232323332323322223 6 [(2, 1), (3, 3), (13, 2), (59, 1), (1936871, 1), (32983711, 1), (1630666157718071, 1), (4141855028315237033, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr32983711 | exact pr1630666157718071 | exact pr4141855028315237033 | norm_num)

theorem pr8136512957 : Nat.Prime 8136512957 :=
  pratt 8136512957 3 [(2, 2), (11, 1), (13, 1), (19, 1), (401, 1), (1867, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12354101 : Nat.Prime 12354101 :=
  pratt 12354101 2 [(2, 2), (5, 2), (11, 2), (1021, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13045930657 : Nat.Prime 13045930657 :=
  pratt 13045930657 5 [(2, 5), (3, 1), (11, 1), (12354101, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr12354101 | norm_num)

theorem pr62672650876229 : Nat.Prime 62672650876229 :=
  pratt 62672650876229 2 [(2, 2), (1201, 1), (13045930657, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr13045930657 | norm_num)

theorem pr56377464907 : Nat.Prime 56377464907 :=
  pratt 56377464907 2 [(2, 1), (3, 1), (7, 1), (29, 1), (3037, 1), (15241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4397442262747 : Nat.Prime 4397442262747 :=
  pratt 4397442262747 2 [(2, 1), (3, 1), (13, 1), (56377464907, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr56377464907 | norm_num)

theorem pr172837070695008089 : Nat.Prime 172837070695008089 :=
  pratt 172837070695008089 3 [(2, 3), (17, 3), (4397442262747, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4397442262747 | norm_num)

theorem pr17236147492757663524149871 : Nat.Prime 17236147492757663524149871 :=
  pratt 17236147492757663524149871 6 [(2, 1), (3, 1), (5, 1), (31, 1), (157, 1), (683, 1), (172837070695008089, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr172837070695008089 | norm_num)

theorem pr310250654869637943434697679 : Nat.Prime 310250654869637943434697679 :=
  pratt 310250654869637943434697679 6 [(2, 1), (3, 2), (17236147492757663524149871, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr17236147492757663524149871 | norm_num)

theorem pr3323322232332232222322333223322322233323323323223222323 : Nat.Prime 3323322232332232222322333223322322233323323323223222323 :=
  pratt 3323322232332232222322333223322322233323323323223222323 2 [(2, 1), (3, 3), (389, 1), (8136512957, 1), (62672650876229, 1), (310250654869637943434697679, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr8136512957 | exact pr62672650876229 | exact pr310250654869637943434697679 | norm_num)

theorem pr2960267 : Nat.Prime 2960267 :=
  pratt 2960267 2 [(2, 1), (59, 1), (25087, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr428080901 : Nat.Prime 428080901 :=
  pratt 428080901 2 [(2, 2), (5, 2), (13, 1), (329293, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3424647209 : Nat.Prime 3424647209 :=
  pratt 3424647209 3 [(2, 3), (428080901, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr428080901 | norm_num)

theorem pr15383363327 : Nat.Prime 15383363327 :=
  pratt 15383363327 5 [(2, 1), (103, 1), (8081, 1), (9241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr250140983 : Nat.Prime 250140983 :=
  pratt 250140983 5 [(2, 1), (7, 4), (13, 1), (4007, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr48027068737 : Nat.Prime 48027068737 :=
  pratt 48027068737 5 [(2, 6), (3, 1), (250140983, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr250140983 | norm_num)

theorem pr1938084331812899 : Nat.Prime 1938084331812899 :=
  pratt 1938084331812899 2 [(2, 1), (20177, 1), (48027068737, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr48027068737 | norm_num)

theorem pr119853306847268276606662991461 : Nat.Prime 119853306847268276606662991461 :=
  pratt 119853306847268276606662991461 6 [(2, 2), (3, 1), (5, 1), (67, 1), (15383363327, 1), (1938084331812899, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr15383363327 | exact pr1938084331812899 | norm_num)

theorem pr483113548311354831137680918094202659200700702896135507 : Nat.Prime 483113548311354831137680918094202659200700702896135507 :=
  pratt 483113548311354831137680918094202659200700702896135507 2 [(2, 1), (3, 2), (11, 1), (199, 1), (10091, 1), (2960267, 1), (3424647209, 1), (119853306847268276606662991461, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2960267 | exact pr3424647209 | exact pr119853306847268276606662991461 | norm_num)

theorem pr22223223222322322232333322232333322323232232333222233323 : Nat.Prime 22223223222322322232333322232333322323232232333222233323 :=
  pratt 22223223222322322232333322232333322323232232333222233323 2 [(2, 1), (23, 1), (483113548311354831137680918094202659200700702896135507, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr483113548311354831137680918094202659200700702896135507 | norm_num)

theorem pr6822187 : Nat.Prime 6822187 :=
  pratt 6822187 5 [(2, 1), (3, 1), (7, 1), (127, 1), (1279, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr18066317 : Nat.Prime 18066317 :=
  pratt 18066317 2 [(2, 2), (23, 1), (359, 1), (547, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2796528680785457560227839 : Nat.Prime 2796528680785457560227839 :=
  pratt 2796528680785457560227839 7 [(2, 1), (7, 2), (73, 1), (1433, 1), (99241, 1), (152147, 1), (18066317, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr18066317 | norm_num)

theorem pr94073689827663223542636788444555218975733 : Nat.Prime 94073689827663223542636788444555218975733 :=
  pratt 94073689827663223542636788444555218975733 2 [(2, 2), (1187, 1), (3347, 1), (7643, 1), (276961, 1), (2796528680785457560227839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2796528680785457560227839 | norm_num)

theorem pr104986237847672157473582655904123624376918029 : Nat.Prime 104986237847672157473582655904123624376918029 :=
  pratt 104986237847672157473582655904123624376918029 2 [(2, 2), (3, 2), (31, 1), (94073689827663223542636788444555218975733, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr94073689827663223542636788444555218975733 | norm_num)

theorem pr223332333222322322332233322333223223333322323233323223323 : Nat.Prime 223332333222322322332233322333223223333322323233323223323 :=
  pratt 223332333222322322332233322333223223333322323233323223323 2 [(2, 1), (3, 2), (17, 1), (1019, 1), (6822187, 1), (104986237847672157473582655904123624376918029, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr6822187 | exact pr104986237847672157473582655904123624376918029 | norm_num)

theorem pr4957624481 : Nat.Prime 4957624481 :=
  pratt 4957624481 6 [(2, 5), (5, 1), (137, 1), (226169, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr327606161 : Nat.Prime 327606161 :=
  pratt 327606161 6 [(2, 4), (5, 1), (7, 3), (11939, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2620849289 : Nat.Prime 2620849289 :=
  pratt 2620849289 3 [(2, 3), (327606161, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr327606161 | norm_num)

theorem pr26998673708934923 : Nat.Prime 26998673708934923 :=
  pratt 26998673708934923 2 [(2, 1), (389, 1), (13241, 1), (2620849289, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2620849289 | norm_num)

theorem pr111397895491 : Nat.Prime 111397895491 :=
  pratt 111397895491 11 [(2, 1), (3, 1), (5, 1), (7, 1), (311, 1), (1705679, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr220092928780032847125017 : Nat.Prime 220092928780032847125017 :=
  pratt 220092928780032847125017 3 [(2, 3), (797, 1), (1789, 1), (173209, 1), (111397895491, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr111397895491 | norm_num)

theorem pr244082512465717303644239309159166542084751517 : Nat.Prime 244082512465717303644239309159166542084751517 :=
  pratt 244082512465717303644239309159166542084751517 6 [(2, 2), (3, 2), (7, 1), (163, 1), (26998673708934923, 1), (220092928780032847125017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr26998673708934923 | exact pr220092928780032847125017 | norm_num)

theorem pr14644950747943038218654358549549992525085091021 : Nat.Prime 14644950747943038218654358549549992525085091021 :=
  pratt 14644950747943038218654358549549992525085091021 10 [(2, 2), (3, 1), (5, 1), (244082512465717303644239309159166542084751517, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr244082512465717303644239309159166542084751517 | norm_num)

theorem pr2323333323233333333322223322323222223223323323322332323233 : Nat.Prime 2323333323233333333322223322323222223223323323322332323233 :=
  pratt 2323333323233333333322223322323222223223323323322332323233 3 [(2, 5), (4957624481, 1), (14644950747943038218654358549549992525085091021, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4957624481 | exact pr14644950747943038218654358549549992525085091021 | norm_num)

theorem pr28406641 : Nat.Prime 28406641 :=
  pratt 28406641 11 [(2, 4), (3, 1), (5, 1), (118361, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1363518769 : Nat.Prime 1363518769 :=
  pratt 1363518769 11 [(2, 4), (3, 1), (28406641, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr28406641 | norm_num)

theorem pr81811126141 : Nat.Prime 81811126141 :=
  pratt 81811126141 10 [(2, 2), (3, 1), (5, 1), (1363518769, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1363518769 | norm_num)

theorem pr41994469159436711 : Nat.Prime 41994469159436711 :=
  pratt 41994469159436711 11 [(2, 1), (5, 1), (7, 1), (7333, 1), (81811126141, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr81811126141 | norm_num)

theorem pr327160837 : Nat.Prime 327160837 :=
  pratt 327160837 6 [(2, 2), (3, 3), (653, 1), (4639, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr96185286079 : Nat.Prime 96185286079 :=
  pratt 96185286079 3 [(2, 1), (3, 1), (7, 2), (327160837, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr327160837 | norm_num)

theorem pr1154223432949 : Nat.Prime 1154223432949 :=
  pratt 1154223432949 2 [(2, 2), (3, 1), (96185286079, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr96185286079 | norm_num)

theorem pr9962857782872681639359090098269 : Nat.Prime 9962857782872681639359090098269 :=
  pratt 9962857782872681639359090098269 2 [(2, 2), (7, 1), (19, 1), (83, 1), (743, 1), (384061, 1), (685039, 1), (1154223432949, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1154223432949 | norm_num)

theorem pr32233323333222332232223323333332222333322233222223322323323 : Nat.Prime 32233323333222332232223323333332222333322233222223322323323 :=
  pratt 32233323333222332232223323333332222333322233222223322323323 2 [(2, 1), (107, 1), (18541, 1), (19417, 1), (41994469159436711, 1), (9962857782872681639359090098269, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr41994469159436711 | exact pr9962857782872681639359090098269 | norm_num)

theorem pr50982773 : Nat.Prime 50982773 :=
  pratt 50982773 2 [(2, 2), (709, 1), (17977, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr328329058121 : Nat.Prime 328329058121 :=
  pratt 328329058121 3 [(2, 3), (5, 1), (7, 1), (23, 1), (50982773, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr50982773 | norm_num)

theorem pr3821516466239057849 : Nat.Prime 3821516466239057849 :=
  pratt 3821516466239057849 3 [(2, 3), (17, 1), (23, 1), (61, 2), (328329058121, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr328329058121 | norm_num)

theorem pr227319821 : Nat.Prime 227319821 :=
  pratt 227319821 3 [(2, 2), (5, 1), (7, 3), (13, 1), (2549, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr23386177 : Nat.Prime 23386177 :=
  pratt 23386177 5 [(2, 6), (3, 2), (11, 1), (3691, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr536104721549 : Nat.Prime 536104721549 :=
  pratt 536104721549 2 [(2, 2), (11, 1), (521, 1), (23386177, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr23386177 | norm_num)

theorem pr1072209443099 : Nat.Prime 1072209443099 :=
  pratt 1072209443099 2 [(2, 1), (536104721549, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr536104721549 | norm_num)

theorem pr6366119626126402745975541252337 : Nat.Prime 6366119626126402745975541252337 :=
  pratt 6366119626126402745975541252337 5 [(2, 4), (3, 1), (11, 1), (1289, 1), (38377, 1), (227319821, 1), (1072209443099, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr227319821 | exact pr1072209443099 | norm_num)

theorem pr38196717756758416475853247514023 : Nat.Prime 38196717756758416475853247514023 :=
  pratt 38196717756758416475853247514023 3 [(2, 1), (3, 1), (6366119626126402745975541252337, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr6366119626126402745975541252337 | norm_num)

theorem pr428566116895935051418978569551422624294897371263723273 : Nat.Prime 428566116895935051418978569551422624294897371263723273 :=
  pratt 428566116895935051418978569551422624294897371263723273 3 [(2, 3), (367, 1), (3821516466239057849, 1), (38196717756758416475853247514023, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3821516466239057849 | exact pr38196717756758416475853247514023 | norm_num)

theorem pr223233233233222233323323233222223222233223322333333233333333 : Nat.Prime 223233233233222233323323233222223222233223322333333233333333 :=
  pratt 223233233233222233323323233222223222233223322333333233333333 5 [(2, 2), (3, 3), (7, 1), (13, 1), (53, 1), (428566116895935051418978569551422624294897371263723273, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr428566116895935051418978569551422624294897371263723273 | norm_num)

theorem pr162561911 : Nat.Prime 162561911 :=
  pratt 162561911 13 [(2, 1), (5, 1), (7, 2), (19, 2), (919, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr123392261 : Nat.Prime 123392261 :=
  pratt 123392261 2 [(2, 2), (5, 1), (547, 1), (11279, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr673228176017 : Nat.Prime 673228176017 :=
  pratt 673228176017 3 [(2, 4), (11, 1), (31, 1), (123392261, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr123392261 | norm_num)

theorem pr109409303 : Nat.Prime 109409303 :=
  pratt 109409303 5 [(2, 1), (89, 1), (614659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2231293325383 : Nat.Prime 2231293325383 :=
  pratt 2231293325383 6 [(2, 1), (3, 2), (11, 1), (103, 1), (109409303, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr109409303 | norm_num)

theorem pr2728452253798236997 : Nat.Prime 2728452253798236997 :=
  pratt 2728452253798236997 2 [(2, 2), (3, 2), (33967, 1), (2231293325383, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2231293325383 | norm_num)

theorem pr3314975314566176096577878794777386200811037701847567 : Nat.Prime 3314975314566176096577878794777386200811037701847567 :=
  pratt 3314975314566176096577878794777386200811037701847567 7 [(2, 1), (3, 4), (13, 1), (311, 1), (997, 1), (1901, 1), (37997, 1), (38261, 1), (673228176017, 1), (2728452253798236997, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr673228176017 | exact pr2728452253798236997 | norm_num)

theorem pr3233332332322222333333323223232332322333232232232332333323223 : Nat.Prime 3233332332322222333333323223232332322333232232232332333323223 :=
  pratt 3233332332322222333333323223232332322333232232232332333323223 5 [(2, 1), (3, 1), (162561911, 1), (3314975314566176096577878794777386200811037701847567, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr162561911 | exact pr3314975314566176096577878794777386200811037701847567 | norm_num)

theorem pr815978549677 : Nat.Prime 815978549677 :=
  pratt 815978549677 2 [(2, 2), (3, 1), (53, 1), (34757, 1), (36913, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3263914198709 : Nat.Prime 3263914198709 :=
  pratt 3263914198709 2 [(2, 2), (815978549677, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr815978549677 | norm_num)

theorem pr38329651 : Nat.Prime 38329651 :=
  pratt 38329651 2 [(2, 1), (3, 2), (5, 2), (19, 1), (4483, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr665425583 : Nat.Prime 665425583 :=
  pratt 665425583 5 [(2, 1), (241, 1), (1380551, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1330851167 : Nat.Prime 1330851167 :=
  pratt 1330851167 5 [(2, 1), (665425583, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr665425583 | norm_num)

theorem pr119776605031 : Nat.Prime 119776605031 :=
  pratt 119776605031 12 [(2, 1), (3, 2), (5, 1), (1330851167, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1330851167 | norm_num)

theorem pr1132090049 : Nat.Prime 1132090049 :=
  pratt 1132090049 3 [(2, 6), (113, 1), (156539, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr12480160700177 : Nat.Prime 12480160700177 :=
  pratt 12480160700177 3 [(2, 4), (13, 1), (53, 1), (1132090049, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1132090049 | norm_num)

theorem pr3651526013516780568276896348017 : Nat.Prime 3651526013516780568276896348017 :=
  pratt 3651526013516780568276896348017 5 [(2, 4), (3, 1), (50891, 1), (119776605031, 1), (12480160700177, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr119776605031 | exact pr12480160700177 | norm_num)

theorem pr3421096720473931892049569726511993078138556529929 : Nat.Prime 3421096720473931892049569726511993078138556529929 :=
  pratt 3421096720473931892049569726511993078138556529929 11 [(2, 3), (3, 3), (83, 1), (1363403, 1), (38329651, 1), (3651526013516780568276896348017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr38329651 | exact pr3651526013516780568276896348017 | norm_num)

theorem pr22332332322223322332323223323233232322222322323322223223323323 : Nat.Prime 22332332322223322332323223323233232322222322323322223223323323 :=
  pratt 22332332322223322332323223323233232322222322323322223223323323 2 [(2, 1), (3263914198709, 1), (3421096720473931892049569726511993078138556529929, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3263914198709 | exact pr3421096720473931892049569726511993078138556529929 | norm_num)

theorem pr6105877 : Nat.Prime 6105877 :=
  pratt 6105877 5 [(2, 2), (3, 1), (7, 1), (72689, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr59199037 : Nat.Prime 59199037 :=
  pratt 59199037 2 [(2, 2), (3, 1), (13, 1), (61, 1), (6221, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr440440835281 : Nat.Prime 440440835281 :=
  pratt 440440835281 7 [(2, 4), (3, 1), (5, 1), (31, 1), (59199037, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr59199037 | norm_num)

theorem pr8272553 : Nat.Prime 8272553 :=
  pratt 8272553 3 [(2, 3), (1034069, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr16545107 : Nat.Prime 16545107 :=
  pratt 16545107 2 [(2, 1), (8272553, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr8272553 | norm_num)

theorem pr76835476909 : Nat.Prime 76835476909 :=
  pratt 76835476909 10 [(2, 2), (3, 3), (43, 1), (16545107, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr16545107 | norm_num)

theorem pr2034114557 : Nat.Prime 2034114557 :=
  pratt 2034114557 2 [(2, 2), (461, 1), (541, 1), (2039, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr60712853 : Nat.Prime 60712853 :=
  pratt 60712853 2 [(2, 2), (3613, 1), (4201, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr29414480811979401918485837 : Nat.Prime 29414480811979401918485837 :=
  pratt 29414480811979401918485837 2 [(2, 2), (13, 1), (199, 1), (23017, 1), (60712853, 1), (2034114557, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr60712853 | exact pr2034114557 | norm_num)

theorem pr8005187992037934983501111752520028004487 : Nat.Prime 8005187992037934983501111752520028004487 :=
  pratt 8005187992037934983501111752520028004487 10 [(2, 1), (7, 1), (11, 1), (23, 1), (76835476909, 1), (29414480811979401918485837, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr76835476909 | exact pr29414480811979401918485837 | norm_num)

theorem pr233322333323333333222233323222223223232333222223333222322232323 : Nat.Prime 233322333323333333222233323222223223232333222223333222322232323 :=
  pratt 233322333323333333222233323222223223232333222223333222322232323 2 [(2, 1), (5419, 1), (6105877, 1), (440440835281, 1), (8005187992037934983501111752520028004487, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6105877 | exact pr440440835281 | exact pr8005187992037934983501111752520028004487 | norm_num)

theorem pr2353022117 : Nat.Prime 2353022117 :=
  pratt 2353022117 2 [(2, 2), (569, 1), (1033841, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr112945061617 : Nat.Prime 112945061617 :=
  pratt 112945061617 5 [(2, 4), (3, 1), (2353022117, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2353022117 | norm_num)

theorem pr3300853 : Nat.Prime 3300853 :=
  pratt 3300853 2 [(2, 2), (3, 1), (43, 1), (6397, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr161325889523 : Nat.Prime 161325889523 :=
  pratt 161325889523 2 [(2, 1), (7, 1), (3491, 1), (3300853, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3300853 | norm_num)

theorem pr71206649 : Nat.Prime 71206649 :=
  pratt 71206649 3 [(2, 3), (37, 1), (109, 1), (2207, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr198666550711 : Nat.Prime 198666550711 :=
  pratt 198666550711 3 [(2, 1), (3, 2), (5, 1), (31, 1), (71206649, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr71206649 | norm_num)

theorem pr22554613502219831 : Nat.Prime 22554613502219831 :=
  pratt 22554613502219831 7 [(2, 1), (5, 1), (11353, 1), (198666550711, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr198666550711 | norm_num)

theorem pr64633747 : Nat.Prime 64633747 :=
  pratt 64633747 2 [(2, 1), (3, 1), (37, 1), (291143, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr37239589619769170173 : Nat.Prime 37239589619769170173 :=
  pratt 37239589619769170173 13 [(2, 2), (3, 1), (7, 1), (11, 1), (23, 1), (881, 1), (30773, 1), (64633747, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr64633747 | norm_num)

theorem pr3333323332332222232233232223232322222222333333332233222332232333 : Nat.Prime 3333323332332222232233232223232322222222333333332233222332232333 :=
  pratt 3333323332332222232233232223232322222222333333332233222332232333 2 [(2, 2), (17, 1), (3203, 1), (112945061617, 1), (161325889523, 1), (22554613502219831, 1), (37239589619769170173, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr112945061617 | exact pr161325889523 | exact pr22554613502219831 | exact pr37239589619769170173 | norm_num)

theorem pr6823285913 : Nat.Prime 6823285913 :=
  pratt 6823285913 3 [(2, 3), (47, 1), (83, 1), (131, 1), (1669, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1855349439533 : Nat.Prime 1855349439533 :=
  pratt 1855349439533 2 [(2, 2), (347, 1), (21191, 1), (63079, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr23939771 : Nat.Prime 23939771 :=
  pratt 23939771 2 [(2, 1), (5, 1), (67, 1), (35731, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4536934647163018003 : Nat.Prime 4536934647163018003 :=
  pratt 4536934647163018003 5 [(2, 1), (3, 2), (7, 2), (29, 1), (31, 1), (59, 1), (4051, 1), (23939771, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr23939771 | norm_num)

theorem pr32409591782641004019844886296389096583 : Nat.Prime 32409591782641004019844886296389096583 :=
  pratt 32409591782641004019844886296389096583 3 [(2, 1), (3, 2), (213901, 1), (1855349439533, 1), (4536934647163018003, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1855349439533 | exact pr4536934647163018003 | norm_num)

theorem pr910774348275777494965680994701126392175467 : Nat.Prime 910774348275777494965680994701126392175467 :=
  pratt 910774348275777494965680994701126392175467 2 [(2, 1), (14051, 1), (32409591782641004019844886296389096583, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr32409591782641004019844886296389096583 | norm_num)

theorem pr9832719863985293835649492018793360529926341733 : Nat.Prime 9832719863985293835649492018793360529926341733 :=
  pratt 9832719863985293835649492018793360529926341733 2 [(2, 2), (2699, 1), (910774348275777494965680994701126392175467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr910774348275777494965680994701126392175467 | norm_num)

theorem pr32322223322223333233323333233223332332332233333322232232332322233 : Nat.Prime 32322223322223333233323333233223332332332233333322232232332322233 :=
  pratt 32322223322223333233323333233223332332332233333322232232332322233 3 [(2, 3), (1367, 1), (44053, 1), (6823285913, 1), (9832719863985293835649492018793360529926341733, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6823285913 | exact pr9832719863985293835649492018793360529926341733 | norm_num)

theorem pr29007437 : Nat.Prime 29007437 :=
  pratt 29007437 2 [(2, 2), (211, 1), (34369, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr453707459 : Nat.Prime 453707459 :=
  pratt 453707459 2 [(2, 1), (17, 2), (784961, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr96809705791 : Nat.Prime 96809705791 :=
  pratt 96809705791 7 [(2, 1), (3, 1), (5, 1), (7, 1), (929, 1), (496231, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1161716469493 : Nat.Prime 1161716469493 :=
  pratt 1161716469493 2 [(2, 2), (3, 1), (96809705791, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr96809705791 | norm_num)

theorem pr19879003 : Nat.Prime 19879003 :=
  pratt 19879003 2 [(2, 1), (3, 2), (11, 1), (13, 1), (7723, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr43588570604083 : Nat.Prime 43588570604083 :=
  pratt 43588570604083 3 [(2, 1), (3, 1), (7, 1), (17, 1), (37, 1), (83, 1), (19879003, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr19879003 | norm_num)

theorem pr12722646292256079861251783787637543467112311521 : Nat.Prime 12722646292256079861251783787637543467112311521 :=
  pratt 12722646292256079861251783787637543467112311521 3 [(2, 5), (5, 1), (14551, 1), (237857, 1), (453707459, 1), (1161716469493, 1), (43588570604083, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr453707459 | exact pr1161716469493 | exact pr43588570604083 | norm_num)

theorem pr323222322333233322222222323323333332233222223332322323323222323323 : Nat.Prime 323222322333233322222222323323333332233222223332322323323222323323 :=
  pratt 323222322333233322222222323323333332233222223332322323323222323323 2 [(2, 1), (83, 1), (37447, 1), (140893, 1), (29007437, 1), (12722646292256079861251783787637543467112311521, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr29007437 | exact pr12722646292256079861251783787637543467112311521 | norm_num)

theorem pr36907511 : Nat.Prime 36907511 :=
  pratt 36907511 11 [(2, 1), (5, 1), (17, 1), (107, 1), (2029, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr73815023 : Nat.Prime 73815023 :=
  pratt 73815023 5 [(2, 1), (36907511, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr36907511 | norm_num)

theorem pr147630047 : Nat.Prime 147630047 :=
  pratt 147630047 5 [(2, 1), (73815023, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr73815023 | norm_num)

theorem pr1854823910509 : Nat.Prime 1854823910509 :=
  pratt 1854823910509 2 [(2, 2), (3, 2), (349, 1), (147630047, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr147630047 | norm_num)

theorem pr28037627 : Nat.Prime 28037627 :=
  pratt 28037627 2 [(2, 1), (59, 1), (237607, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr6392578957 : Nat.Prime 6392578957 :=
  pratt 6392578957 2 [(2, 2), (3, 1), (19, 1), (28037627, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr28037627 | norm_num)

theorem pr36808469634407 : Nat.Prime 36808469634407 :=
  pratt 36808469634407 5 [(2, 1), (2879, 1), (6392578957, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr6392578957 | norm_num)

theorem pr2698697 : Nat.Prime 2698697 :=
  pratt 2698697 5 [(2, 3), (7, 1), (11, 1), (13, 1), (337, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr27300697 : Nat.Prime 27300697 :=
  pratt 27300697 13 [(2, 3), (3, 1), (1137529, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr982825093 : Nat.Prime 982825093 :=
  pratt 982825093 5 [(2, 2), (3, 2), (27300697, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr27300697 | norm_num)

theorem pr528718876894961678141 : Nat.Prime 528718876894961678141 :=
  pratt 528718876894961678141 2 [(2, 2), (5, 1), (9967, 1), (2698697, 1), (982825093, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2698697 | exact pr982825093 | norm_num)

theorem pr21012868015519857330327549182734520281189 : Nat.Prime 21012868015519857330327549182734520281189 :=
  pratt 21012868015519857330327549182734520281189 2 [(2, 2), (3, 1), (89977, 1), (36808469634407, 1), (528718876894961678141, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr36808469634407 | exact pr528718876894961678141 | norm_num)

theorem pr6303860404655957199098264754820356084356701 : Nat.Prime 6303860404655957199098264754820356084356701 :=
  pratt 6303860404655957199098264754820356084356701 2 [(2, 2), (3, 1), (5, 2), (21012868015519857330327549182734520281189, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr21012868015519857330327549182734520281189 | norm_num)

theorem pr3222222223223223332233222333233322333222332323323333232223333332323 : Nat.Prime 3222222223223223332233222333233322333222332323323333232223333332323 :=
  pratt 3222222223223223332233222333233322333222332323323333232223333332323 3 [(2, 1), (3, 1), (11, 2), (31, 1), (1699, 1), (7207, 1), (1854823910509, 1), (6303860404655957199098264754820356084356701, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1854823910509 | exact pr6303860404655957199098264754820356084356701 | norm_num)

theorem pr4949460569 : Nat.Prime 4949460569 :=
  pratt 4949460569 15 [(2, 3), (13, 1), (113, 1), (421159, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1476132991 : Nat.Prime 1476132991 :=
  pratt 1476132991 6 [(2, 1), (3, 1), (5, 1), (19, 1), (379, 1), (6833, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13198187927 : Nat.Prime 13198187927 :=
  pratt 13198187927 7 [(2, 1), (7, 3), (11, 1), (1749031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2243691947591 : Nat.Prime 2243691947591 :=
  pratt 2243691947591 19 [(2, 1), (5, 1), (17, 1), (13198187927, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr13198187927 | norm_num)

theorem pr150838434261499 : Nat.Prime 150838434261499 :=
  pratt 150838434261499 2 [(2, 1), (3, 1), (29, 1), (3491, 1), (5417, 1), (45841, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1249283815956487991991457 : Nat.Prime 1249283815956487991991457 :=
  pratt 1249283815956487991991457 7 [(2, 5), (3, 2), (17, 1), (31, 1), (197, 1), (277, 1), (150838434261499, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr150838434261499 | norm_num)

theorem pr1602480824674103181493794538275592183920304724043233 : Nat.Prime 1602480824674103181493794538275592183920304724043233 :=
  pratt 1602480824674103181493794538275592183920304724043233 3 [(2, 5), (7, 2), (13, 1), (19, 1), (1476132991, 1), (2243691947591, 1), (1249283815956487991991457, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1476132991 | exact pr2243691947591 | exact pr1249283815956487991991457 | norm_num)

theorem pr22233233322323222322322322222332322333222233323333333233222323332323 : Nat.Prime 22233233322323222322322322222332322333222233323333333233222323332323 :=
  pratt 22233233322323222322322322222332322333222233323333333233222323332323 2 [(2, 1), (107, 1), (13099, 1), (4949460569, 1), (1602480824674103181493794538275592183920304724043233, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4949460569 | exact pr1602480824674103181493794538275592183920304724043233 | norm_num)

theorem pr4126093 : Nat.Prime 4126093 :=
  pratt 4126093 6 [(2, 2), (3, 1), (37, 1), (9293, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr19054523 : Nat.Prime 19054523 :=
  pratt 19054523 2 [(2, 1), (31, 1), (59, 1), (5209, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2058341 : Nat.Prime 2058341 :=
  pratt 2058341 2 [(2, 2), (5, 1), (97, 1), (1061, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr595329283 : Nat.Prime 595329283 :=
  pratt 595329283 2 [(2, 1), (3, 2), (167, 1), (198047, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr50728905863 : Nat.Prime 50728905863 :=
  pratt 50728905863 5 [(2, 1), (17, 1), (647, 1), (1193, 1), (1933, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr155903908639 : Nat.Prime 155903908639 :=
  pratt 155903908639 3 [(2, 1), (3, 1), (769, 1), (1637, 1), (20641, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr474530082301295007027421 : Nat.Prime 474530082301295007027421 :=
  pratt 474530082301295007027421 2 [(2, 2), (3, 1), (5, 1), (50728905863, 1), (155903908639, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr50728905863 | exact pr155903908639 | norm_num)

theorem pr81624868516810356748800741053 : Nat.Prime 81624868516810356748800741053 :=
  pratt 81624868516810356748800741053 2 [(2, 2), (43003, 1), (474530082301295007027421, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr474530082301295007027421 | norm_num)

theorem pr11202503475430160122686991912121999509161225809 : Nat.Prime 11202503475430160122686991912121999509161225809 :=
  pratt 11202503475430160122686991912121999509161225809 3 [(2, 4), (7, 1), (2058341, 1), (595329283, 1), (81624868516810356748800741053, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2058341 | exact pr595329283 | exact pr81624868516810356748800741053 | norm_num)

theorem pr333232222232323332322332223323223233332233232333333233233223233332333 : Nat.Prime 333232222232323332322332223323223233332233232333333233233223233332333 :=
  pratt 333232222232323332322332223323223233332233232333333233233223233332333 2 [(2, 2), (149, 1), (634817, 1), (4126093, 1), (19054523, 1), (11202503475430160122686991912121999509161225809, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4126093 | exact pr19054523 | exact pr11202503475430160122686991912121999509161225809 | norm_num)

theorem pr379644523 : Nat.Prime 379644523 :=
  pratt 379644523 2 [(2, 1), (3, 1), (3041, 1), (20807, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12486508361471 : Nat.Prime 12486508361471 :=
  pratt 12486508361471 7 [(2, 1), (5, 1), (11, 1), (13, 1), (23, 1), (379644523, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr379644523 | norm_num)

theorem pr107333201 : Nat.Prime 107333201 :=
  pratt 107333201 3 [(2, 4), (5, 2), (13, 1), (20641, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10726505639 : Nat.Prime 10726505639 :=
  pratt 10726505639 11 [(2, 1), (12347, 1), (434377, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr341467123 : Nat.Prime 341467123 :=
  pratt 341467123 2 [(2, 1), (3, 1), (139, 1), (409433, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr298442265503 : Nat.Prime 298442265503 :=
  pratt 298442265503 5 [(2, 1), (19, 1), (23, 1), (341467123, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr341467123 | norm_num)

theorem pr9580211 : Nat.Prime 9580211 :=
  pratt 9580211 2 [(2, 1), (5, 1), (958021, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr357203956018940742787 : Nat.Prime 357203956018940742787 :=
  pratt 357203956018940742787 3 [(2, 1), (3, 1), (43, 1), (269, 1), (10847, 1), (49529, 1), (9580211, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr9580211 | norm_num)

theorem pr2945643446418076549765286581872422460063484110287497 : Nat.Prime 2945643446418076549765286581872422460063484110287497 :=
  pratt 2945643446418076549765286581872422460063484110287497 5 [(2, 3), (3, 1), (107333201, 1), (10726505639, 1), (298442265503, 1), (357203956018940742787, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr107333201 | exact pr10726505639 | exact pr298442265503 | exact pr357203956018940742787 | norm_num)

theorem pr3223322322323223233332323332233323232222333223323332223233333222232333 : Nat.Prime 3223322322323223233332323332233323232222333223323332223233333222232333 :=
  pratt 3223322322323223233332323332233323232222333223323332223233333222232333 2 [(2, 2), (3, 1), (67, 1), (109, 1), (12486508361471, 1), (2945643446418076549765286581872422460063484110287497, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr12486508361471 | exact pr2945643446418076549765286581872422460063484110287497 | norm_num)

theorem pr230604574289 : Nat.Prime 230604574289 :=
  pratt 230604574289 3 [(2, 4), (11, 2), (29, 1), (47, 1), (281, 1), (311, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21714247 : Nat.Prime 21714247 :=
  pratt 21714247 5 [(2, 1), (3, 2), (1206347, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1786376237 : Nat.Prime 1786376237 :=
  pratt 1786376237 2 [(2, 2), (23, 1), (53, 1), (443, 1), (827, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr22202004775395440819 : Nat.Prime 22202004775395440819 :=
  pratt 22202004775395440819 2 [(2, 1), (3793, 1), (1638349, 1), (1786376237, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1786376237 | norm_num)

theorem pr453302942495273016192293140339066220891 : Nat.Prime 453302942495273016192293140339066220891 :=
  pratt 453302942495273016192293140339066220891 2 [(2, 1), (5, 1), (87881, 1), (1069933, 1), (21714247, 1), (22202004775395440819, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr21714247 | exact pr22202004775395440819 | norm_num)

theorem pr1718251687084524765630558264563487391483647444737050883707 : Nat.Prime 1718251687084524765630558264563487391483647444737050883707 :=
  pratt 1718251687084524765630558264563487391483647444737050883707 2 [(2, 1), (3, 2), (913183, 1), (230604574289, 1), (453302942495273016192293140339066220891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr230604574289 | exact pr453302942495273016192293140339066220891 | norm_num)

theorem pr23333322332323322323333232233232323323323322223222333222333333222233323 : Nat.Prime 23333322332323322323333232233232323323323322223222333222333333222233323 :=
  pratt 23333322332323322323333232233232323323323322223222333222333333222233323 2 [(2, 1), (149, 1), (38303, 1), (1189709, 1), (1718251687084524765630558264563487391483647444737050883707, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1718251687084524765630558264563487391483647444737050883707 | norm_num)

theorem pr24058711 : Nat.Prime 24058711 :=
  pratt 24058711 3 [(2, 1), (3, 2), (5, 1), (13, 1), (20563, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr118670672801 : Nat.Prime 118670672801 :=
  pratt 118670672801 3 [(2, 5), (5, 2), (4549, 1), (32609, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3454325351 : Nat.Prime 3454325351 :=
  pratt 3454325351 7 [(2, 1), (5, 2), (7, 1), (31, 1), (53, 1), (6007, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2711388821 : Nat.Prime 2711388821 :=
  pratt 2711388821 2 [(2, 2), (5, 1), (7, 1), (17, 1), (1139239, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr31062481652401 : Nat.Prime 31062481652401 :=
  pratt 31062481652401 14 [(2, 4), (3, 1), (5, 2), (11, 2), (3407, 1), (62791, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr63166849128628259406915751 : Nat.Prime 63166849128628259406915751 :=
  pratt 63166849128628259406915751 15 [(2, 1), (3, 1), (5, 3), (2711388821, 1), (31062481652401, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2711388821 | exact pr31062481652401 | norm_num)

theorem pr1389670680829821706952146523 : Nat.Prime 1389670680829821706952146523 :=
  pratt 1389670680829821706952146523 2 [(2, 1), (11, 1), (63166849128628259406915751, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr63166849128628259406915751 | norm_num)

theorem pr64361923878013490636532849713088463961113817698489 : Nat.Prime 64361923878013490636532849713088463961113817698489 :=
  pratt 64361923878013490636532849713088463961113817698489 17 [(2, 3), (3, 1), (3011, 1), (3187, 1), (58217, 1), (3454325351, 1), (1389670680829821706952146523, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3454325351 | exact pr1389670680829821706952146523 | norm_num)

theorem pr332233333232333233333322322232233322223333333332323333233332233333333233 : Nat.Prime 332233333232333233333322322232233322223333333332323333233332233333333233 :=
  pratt 332233333232333233333322322232233322223333333332323333233332233333333233 3 [(2, 4), (113, 1), (24058711, 1), (118670672801, 1), (64361923878013490636532849713088463961113817698489, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr24058711 | exact pr118670672801 | exact pr64361923878013490636532849713088463961113817698489 | norm_num)

theorem pr55809869 : Nat.Prime 55809869 :=
  pratt 55809869 2 [(2, 2), (23, 1), (47, 1), (12907, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr669718429 : Nat.Prime 669718429 :=
  pratt 669718429 6 [(2, 2), (3, 1), (55809869, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr55809869 | norm_num)

theorem pr31156640753939 : Nat.Prime 31156640753939 :=
  pratt 31156640753939 2 [(2, 1), (7, 1), (3323, 1), (669718429, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr669718429 | norm_num)

theorem pr62313281507879 : Nat.Prime 62313281507879 :=
  pratt 62313281507879 17 [(2, 1), (31156640753939, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr31156640753939 | norm_num)

theorem pr7080869 : Nat.Prime 7080869 :=
  pratt 7080869 2 [(2, 2), (1770217, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr1062130351 : Nat.Prime 1062130351 :=
  pratt 1062130351 6 [(2, 1), (3, 1), (5, 2), (7080869, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr7080869 | norm_num)

theorem pr97581437 : Nat.Prime 97581437 :=
  pratt 97581437 2 [(2, 2), (73, 1), (334183, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr3184744361 : Nat.Prime 3184744361 :=
  pratt 3184744361 3 [(2, 3), (5, 1), (7, 1), (337, 1), (33751, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr31439274033716797 : Nat.Prime 31439274033716797 :=
  pratt 31439274033716797 2 [(2, 2), (3, 1), (13, 1), (63281, 1), (3184744361, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3184744361 | norm_num)

theorem pr28233768347773170165290327 : Nat.Prime 28233768347773170165290327 :=
  pratt 28233768347773170165290327 5 [(2, 1), (2503, 1), (179393, 1), (31439274033716797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr31439274033716797 | norm_num)

theorem pr1670770251929837300362134984082368550571 : Nat.Prime 1670770251929837300362134984082368550571 :=
  pratt 1670770251929837300362134984082368550571 2 [(2, 1), (5, 1), (11, 1), (37, 1), (149, 1), (97581437, 1), (28233768347773170165290327, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr97581437 | exact pr28233768347773170165290327 | norm_num)

theorem pr3549151588245193038413053715505571043058674960843 : Nat.Prime 3549151588245193038413053715505571043058674960843 :=
  pratt 3549151588245193038413053715505571043058674960843 2 [(2, 1), (1062130351, 1), (1670770251929837300362134984082368550571, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1062130351 | exact pr1670770251929837300362134984082368550571 | norm_num)

theorem pr3322233332223233232222322332333323232233232233232223323223232232222222323 : Nat.Prime 3322233332223233232222322332333323232233232233232223323223232232222222323 :=
  pratt 3322233332223233232222322332333323232233232233232223323223232232222222323 2 [(2, 1), (11, 1), (877, 1), (778579, 1), (62313281507879, 1), (3549151588245193038413053715505571043058674960843, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr62313281507879 | exact pr3549151588245193038413053715505571043058674960843 | norm_num)

theorem pr130328540291377 : Nat.Prime 130328540291377 :=
  pratt 130328540291377 5 [(2, 4), (3, 2), (7, 1), (37, 1), (257, 1), (313, 1), (43441, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr521314161165509 : Nat.Prime 521314161165509 :=
  pratt 521314161165509 2 [(2, 2), (130328540291377, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr130328540291377 | norm_num)

theorem pr5372987 : Nat.Prime 5372987 :=
  pratt 5372987 2 [(2, 1), (17, 1), (158029, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr952712878763765789 : Nat.Prime 952712878763765789 :=
  pratt 952712878763765789 2 [(2, 2), (41, 1), (17021, 1), (63521, 1), (5372987, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5372987 | norm_num)

theorem pr3488167 : Nat.Prime 3488167 :=
  pratt 3488167 5 [(2, 1), (3, 2), (11, 1), (79, 1), (223, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr119248193 : Nat.Prime 119248193 :=
  pratt 119248193 3 [(2, 6), (7, 1), (23, 1), (71, 1), (163, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr238496387 : Nat.Prime 238496387 :=
  pratt 238496387 2 [(2, 1), (119248193, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr119248193 | norm_num)

theorem pr1907971097 : Nat.Prime 1907971097 :=
  pratt 1907971097 3 [(2, 3), (238496387, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr238496387 | norm_num)

theorem pr567712261677169693099 : Nat.Prime 567712261677169693099 :=
  pratt 567712261677169693099 2 [(2, 1), (3, 2), (7, 1), (677, 1), (3488167, 1), (1907971097, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3488167 | exact pr1907971097 | norm_num)

theorem pr34169109082525156225675345829 : Nat.Prime 34169109082525156225675345829 :=
  pratt 34169109082525156225675345829 2 [(2, 2), (7, 1), (643, 1), (3343, 1), (567712261677169693099, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr567712261677169693099 | norm_num)

theorem pr39337671140448918138539215029792079792037551087786168047815566823 : Nat.Prime 39337671140448918138539215029792079792037551087786168047815566823 :=
  pratt 39337671140448918138539215029792079792037551087786168047815566823 5 [(2, 1), (19, 1), (61, 1), (521314161165509, 1), (952712878763765789, 1), (34169109082525156225675345829, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr521314161165509 | exact pr952712878763765789 | exact pr34169109082525156225675345829 | norm_num)

theorem pr32232222232323333323322332322233333233322322232223222322232332322323232223 : Nat.Prime 32232222232323333323322332322233333233322322232223222322232332322323232223 :=
  pratt 32232222232323333323322332322233333233322322232223222322232332322323232223 5 [(2, 1), (223, 1), (1837159, 1), (39337671140448918138539215029792079792037551087786168047815566823, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr39337671140448918138539215029792079792037551087786168047815566823 | norm_num)

theorem pr1423819937 : Nat.Prime 1423819937 :=
  pratt 1423819937 3 [(2, 5), (7, 1), (11, 1), (577849, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1888617412514029 : Nat.Prime 1888617412514029 :=
  pratt 1888617412514029 2 [(2, 2), (3, 1), (7, 1), (15791, 1), (1423819937, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1423819937 | norm_num)

theorem pr10876919 : Nat.Prime 10876919 :=
  pratt 10876919 11 [(2, 1), (13, 1), (418343, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr20002321 : Nat.Prime 20002321 :=
  pratt 20002321 14 [(2, 4), (3, 2), (5, 1), (13, 1), (2137, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21191089460571847 : Nat.Prime 21191089460571847 :=
  pratt 21191089460571847 3 [(2, 1), (3, 2), (19, 1), (691, 1), (4483, 1), (20002321, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr20002321 | norm_num)

theorem pr339057431369149553 : Nat.Prime 339057431369149553 :=
  pratt 339057431369149553 3 [(2, 4), (21191089460571847, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr21191089460571847 | norm_num)

theorem pr31187131 : Nat.Prime 31187131 :=
  pratt 31187131 21 [(2, 1), (3, 1), (5, 1), (13, 1), (79967, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11227367161 : Nat.Prime 11227367161 :=
  pratt 11227367161 7 [(2, 3), (3, 2), (5, 1), (31187131, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr31187131 | norm_num)

theorem pr11405514959197 : Nat.Prime 11405514959197 :=
  pratt 11405514959197 2 [(2, 2), (3, 1), (1181, 1), (4597, 1), (175069, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8456679827238342386270510681 : Nat.Prime 8456679827238342386270510681 :=
  pratt 8456679827238342386270510681 3 [(2, 3), (5, 1), (13, 1), (127, 1), (11227367161, 1), (11405514959197, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr11227367161 | exact pr11405514959197 | norm_num)

theorem pr2806865223564075307330795845719715172973234161992417031 : Nat.Prime 2806865223564075307330795845719715172973234161992417031 :=
  pratt 2806865223564075307330795845719715172973234161992417031 6 [(2, 1), (3, 2), (5, 1), (10876919, 1), (339057431369149553, 1), (8456679827238342386270510681, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr10876919 | exact pr339057431369149553 | exact pr8456679827238342386270510681 | norm_num)

theorem pr333322222222233323323232323222322222232223232332332333333333323323222233323 : Nat.Prime 333322222222233323323232323222322222232223232332332333333333323323222233323 :=
  pratt 333322222222233323323232323222322222232223232332332333333333323323222233323 2 [(2, 1), (149, 1), (211, 1), (1888617412514029, 1), (2806865223564075307330795845719715172973234161992417031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1888617412514029 | exact pr2806865223564075307330795845719715172973234161992417031 | norm_num)

theorem pr9334140779 : Nat.Prime 9334140779 :=
  pratt 9334140779 2 [(2, 1), (67, 1), (103, 1), (676289, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2769617 : Nat.Prime 2769617 :=
  pratt 2769617 3 [(2, 4), (29, 1), (47, 1), (127, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr45578355180471031505831 : Nat.Prime 45578355180471031505831 :=
  pratt 45578355180471031505831 19 [(2, 1), (5, 1), (137, 1), (2609, 1), (2819, 1), (1633237, 1), (2769617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2769617 | norm_num)

theorem pr2325061 : Nat.Prime 2325061 :=
  pratt 2325061 2 [(2, 2), (3, 2), (5, 1), (12917, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5292823 : Nat.Prime 5292823 :=
  pratt 5292823 6 [(2, 1), (3, 1), (109, 1), (8093, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr306960883609 : Nat.Prime 306960883609 :=
  pratt 306960883609 19 [(2, 3), (3, 1), (1033, 1), (1493, 1), (8293, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr600349128090170026732811830224964049 : Nat.Prime 600349128090170026732811830224964049 :=
  pratt 600349128090170026732811830224964049 3 [(2, 4), (7, 1), (293, 1), (977, 1), (4957, 1), (2325061, 1), (5292823, 1), (306960883609, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2325061 | exact pr5292823 | exact pr306960883609 | norm_num)

theorem pr3233233232233333232223322232222322232222232332233333222323333332223323323223 : Nat.Prime 3233233232233333232223322232222322232222232332233333222323333332223323323223 :=
  pratt 3233233232233333232223322232222322232222232332233333222323333332223323323223 3 [(2, 1), (3, 2), (29, 1), (24251, 1), (9334140779, 1), (45578355180471031505831, 1), (600349128090170026732811830224964049, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr9334140779 | exact pr45578355180471031505831 | exact pr600349128090170026732811830224964049 | norm_num)

theorem pr79921601 : Nat.Prime 79921601 :=
  pratt 79921601 6 [(2, 6), (5, 2), (11, 1), (19, 1), (239, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21215893 : Nat.Prime 21215893 :=
  pratt 21215893 2 [(2, 2), (3, 1), (857, 1), (2063, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr84863573 : Nat.Prime 84863573 :=
  pratt 84863573 2 [(2, 2), (21215893, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr21215893 | norm_num)

theorem pr4867543 : Nat.Prime 4867543 :=
  pratt 4867543 3 [(2, 1), (3, 2), (17, 1), (15907, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr99918672886685057 : Nat.Prime 99918672886685057 :=
  pratt 99918672886685057 3 [(2, 7), (139, 1), (1153751, 1), (4867543, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4867543 | norm_num)

theorem pr108014219 : Nat.Prime 108014219 :=
  pratt 108014219 2 [(2, 1), (13, 1), (1439, 1), (2887, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21680609 : Nat.Prime 21680609 :=
  pratt 21680609 3 [(2, 5), (167, 1), (4057, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr611651100769586552341 : Nat.Prime 611651100769586552341 :=
  pratt 611651100769586552341 6 [(2, 2), (3, 2), (5, 1), (617, 1), (3739, 1), (67939, 1), (21680609, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr21680609 | norm_num)

theorem pr53291901343906829764352829740328487 : Nat.Prime 53291901343906829764352829740328487 :=
  pratt 53291901343906829764352829740328487 3 [(2, 1), (3, 2), (41, 1), (1093, 1), (108014219, 1), (611651100769586552341, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr108014219 | exact pr611651100769586552341 | norm_num)

theorem pr33322232222333222333222322323232323333223322232222233323332222223223332322223 : Nat.Prime 33322232222333222333222322323232323333223322232222233323332222223223332322223 :=
  pratt 33322232222333222333222322323232323333223322232222233323332222223223332322223 5 [(2, 1), (7, 2), (229, 1), (41113, 1), (79921601, 1), (84863573, 1), (99918672886685057, 1), (53291901343906829764352829740328487, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr79921601 | exact pr84863573 | exact pr99918672886685057 | exact pr53291901343906829764352829740328487 | norm_num)

theorem pr5948069 : Nat.Prime 5948069 :=
  pratt 5948069 2 [(2, 2), (7, 1), (79, 1), (2689, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr17558124556339 : Nat.Prime 17558124556339 :=
  pratt 17558124556339 2 [(2, 1), (3, 3), (1193, 1), (7079, 1), (38501, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13164757 : Nat.Prime 13164757 :=
  pratt 13164757 13 [(2, 2), (3, 1), (11, 1), (99733, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2290667719 : Nat.Prime 2290667719 :=
  pratt 2290667719 3 [(2, 1), (3, 1), (29, 1), (13164757, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr13164757 | norm_num)

theorem pr26940804179278967 : Nat.Prime 26940804179278967 :=
  pratt 26940804179278967 5 [(2, 1), (19, 1), (309503, 1), (2290667719, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2290667719 | norm_num)

theorem pr9304243319977 : Nat.Prime 9304243319977 :=
  pratt 9304243319977 10 [(2, 3), (3, 1), (11, 1), (61, 1), (4409, 1), (131041, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr55825459919863 : Nat.Prime 55825459919863 :=
  pratt 55825459919863 3 [(2, 1), (3, 1), (9304243319977, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr9304243319977 | norm_num)

theorem pr12762258392279880431 : Nat.Prime 12762258392279880431 :=
  pratt 12762258392279880431 19 [(2, 1), (5, 1), (22861, 1), (55825459919863, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr55825459919863 | norm_num)

theorem pr76573550353679282587 : Nat.Prime 76573550353679282587 :=
  pratt 76573550353679282587 2 [(2, 1), (3, 1), (12762258392279880431, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr12762258392279880431 | norm_num)

theorem pr1038870416580765556943098664430586171666368466585785791632778362268617 : Nat.Prime 1038870416580765556943098664430586171666368466585785791632778362268617 :=
  pratt 1038870416580765556943098664430586171666368466585785791632778362268617 5 [(2, 3), (3, 1), (13, 1), (103, 1), (2029, 1), (73951, 1), (5948069, 1), (17558124556339, 1), (26940804179278967, 1), (76573550353679282587, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5948069 | exact pr17558124556339 | exact pr26940804179278967 | exact pr76573550353679282587 | norm_num)

theorem pr232222232222233233223322223223233333223222322323233223332223332233222222233333 : Nat.Prime 232222232222233233223322223223233333223222322323233223332223332233222222233333 :=
  pratt 232222232222233233223322223223233333223222322323233223332223332233222222233333 2 [(2, 2), (3, 2), (97, 1), (64013, 1), (1038870416580765556943098664430586171666368466585785791632778362268617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1038870416580765556943098664430586171666368466585785791632778362268617 | norm_num)

theorem pr12363311 : Nat.Prime 12363311 :=
  pratt 12363311 7 [(2, 1), (5, 1), (53, 1), (23327, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr216976108051 : Nat.Prime 216976108051 :=
  pratt 216976108051 2 [(2, 1), (3, 3), (5, 2), (13, 1), (12363311, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr12363311 | norm_num)

theorem pr218605024302277 : Nat.Prime 218605024302277 :=
  pratt 218605024302277 11 [(2, 2), (3, 1), (23, 1), (241, 1), (13679, 1), (240259, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7187771 : Nat.Prime 7187771 :=
  pratt 7187771 2 [(2, 1), (5, 1), (17, 1), (42281, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr140364223627 : Nat.Prime 140364223627 :=
  pratt 140364223627 3 [(2, 1), (3, 1), (11, 2), (1801, 1), (107351, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr84427568788952037211 : Nat.Prime 84427568788952037211 :=
  pratt 84427568788952037211 2 [(2, 1), (3, 1), (5, 1), (821, 1), (24421, 1), (140364223627, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr140364223627 | norm_num)

theorem pr1168862204042498660481773317 : Nat.Prime 1168862204042498660481773317 :=
  pratt 1168862204042498660481773317 2 [(2, 2), (3, 2), (11, 1), (34961, 1), (84427568788952037211, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr84427568788952037211 | norm_num)

theorem pr3526713058725502302910375286734599013 : Nat.Prime 3526713058725502302910375286734599013 :=
  pratt 3526713058725502302910375286734599013 11 [(2, 2), (3, 1), (2393, 1), (105071, 1), (1168862204042498660481773317, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1168862204042498660481773317 | norm_num)

theorem pr1267460292441423120664620554255381774113501151 : Nat.Prime 1267460292441423120664620554255381774113501151 :=
  pratt 1267460292441423120664620554255381774113501151 7 [(2, 1), (5, 2), (7187771, 1), (3526713058725502302910375286734599013, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr7187771 | exact pr3526713058725502302910375286734599013 | norm_num)

theorem pr3233233233323332332333232233323222323332232333223322222232232233232332233323233 : Nat.Prime 3233233233323332332333232233323222323332232333223322222232232233232332233323233 :=
  pratt 3233233233323332332333232233323222323332232333223322222232232233232332233323233 5 [(2, 5), (3, 1), (560221, 1), (216976108051, 1), (218605024302277, 1), (1267460292441423120664620554255381774113501151, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr216976108051 | exact pr218605024302277 | exact pr1267460292441423120664620554255381774113501151 | norm_num)

theorem pr25807553 : Nat.Prime 25807553 :=
  pratt 25807553 3 [(2, 6), (403243, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr114505129 : Nat.Prime 114505129 :=
  pratt 114505129 11 [(2, 3), (3, 2), (41, 1), (79, 1), (491, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2892313661830449877 : Nat.Prime 2892313661830449877 :=
  pratt 2892313661830449877 5 [(2, 2), (3, 3), (89, 1), (271, 1), (9697, 1), (114505129, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr114505129 | norm_num)

theorem pr293621711 : Nat.Prime 293621711 :=
  pratt 293621711 11 [(2, 1), (5, 1), (823, 1), (35677, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr18071728477249 : Nat.Prime 18071728477249 :=
  pratt 18071728477249 7 [(2, 6), (3, 1), (127, 1), (859, 1), (862783, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr961808378335223 : Nat.Prime 961808378335223 :=
  pratt 961808378335223 5 [(2, 1), (11, 1), (6079, 1), (22709, 1), (316691, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr80791903780158733 : Nat.Prime 80791903780158733 :=
  pratt 80791903780158733 2 [(2, 2), (3, 1), (7, 1), (961808378335223, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr961808378335223 | norm_num)

theorem pr807919037801587331 : Nat.Prime 807919037801587331 :=
  pratt 807919037801587331 6 [(2, 1), (5, 1), (80791903780158733, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr80791903780158733 | norm_num)

theorem pr57127955162950240175011 : Nat.Prime 57127955162950240175011 :=
  pratt 57127955162950240175011 2 [(2, 1), (3, 1), (5, 1), (2357, 1), (807919037801587331, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr807919037801587331 | norm_num)

theorem pr140645693020483233524280197507258719322435791803131 : Nat.Prime 140645693020483233524280197507258719322435791803131 :=
  pratt 140645693020483233524280197507258719322435791803131 2 [(2, 1), (5, 1), (13, 1), (43, 1), (83, 1), (293621711, 1), (18071728477249, 1), (57127955162950240175011, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr293621711 | exact pr18071728477249 | exact pr57127955162950240175011 | norm_num)

theorem pr23222222232332332232232323222223232223223222322332222322232232223322223233222333 : Nat.Prime 23222222232332332232232323222223232223223222322332222322232232223322223233222333 :=
  pratt 23222222232332332232232323222223232223223222322332222322232232223322223233222333 3 [(2, 2), (7, 1), (79, 1), (25807553, 1), (2892313661830449877, 1), (140645693020483233524280197507258719322435791803131, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr25807553 | exact pr2892313661830449877 | exact pr140645693020483233524280197507258719322435791803131 | norm_num)

theorem pr4000189 : Nat.Prime 4000189 :=
  pratt 4000189 2 [(2, 2), (3, 1), (333349, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr38500017389 : Nat.Prime 38500017389 :=
  pratt 38500017389 2 [(2, 2), (7, 1), (1187, 1), (1158383, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr177543634473529 : Nat.Prime 177543634473529 :=
  pratt 177543634473529 23 [(2, 3), (3, 1), (83, 1), (126943, 1), (702113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr55801121 : Nat.Prime 55801121 :=
  pratt 55801121 6 [(2, 5), (5, 1), (348757, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr446408969 : Nat.Prime 446408969 :=
  pratt 446408969 3 [(2, 3), (55801121, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr55801121 | norm_num)

theorem pr3983773 : Nat.Prime 3983773 :=
  pratt 3983773 2 [(2, 2), (3, 1), (13, 1), (25537, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr15935093 : Nat.Prime 15935093 :=
  pratt 15935093 2 [(2, 2), (3983773, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr3983773 | norm_num)

theorem pr9784147103 : Nat.Prime 9784147103 :=
  pratt 9784147103 5 [(2, 1), (307, 1), (15935093, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr15935093 | norm_num)

theorem pr58704882619 : Nat.Prime 58704882619 :=
  pratt 58704882619 2 [(2, 1), (3, 1), (9784147103, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr9784147103 | norm_num)

theorem pr1173998939 : Nat.Prime 1173998939 :=
  pratt 1173998939 2 [(2, 1), (7, 2), (29, 1), (413089, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2347997879 : Nat.Prime 2347997879 :=
  pratt 2347997879 13 [(2, 1), (1173998939, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr1173998939 | norm_num)

theorem pr5168733279213592524049940832997 : Nat.Prime 5168733279213592524049940832997 :=
  pratt 5168733279213592524049940832997 2 [(2, 2), (3, 1), (7, 1), (446408969, 1), (2347997879, 1), (58704882619, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr446408969 | exact pr2347997879 | exact pr58704882619 | norm_num)

theorem pr233233333323332222222223223333332332323333332223322223322332233332333323332223323 : Nat.Prime 233233333323332222222223223333332332323333332223322223322332233332333323332223323 :=
  pratt 233233333323332222222223223333332332323333332223322223322332233332333323332223323 2 [(2, 1), (7, 1), (11, 1), (1439, 1), (2039, 1), (4177, 1), (874373, 1), (4000189, 1), (38500017389, 1), (177543634473529, 1), (5168733279213592524049940832997, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4000189 | exact pr38500017389 | exact pr177543634473529 | exact pr5168733279213592524049940832997 | norm_num)

theorem pr5089229 : Nat.Prime 5089229 :=
  pratt 5089229 2 [(2, 2), (83, 1), (15329, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr10178459 : Nat.Prime 10178459 :=
  pratt 10178459 2 [(2, 1), (5089229, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr5089229 | norm_num)

theorem pr4243893971591 : Nat.Prime 4243893971591 :=
  pratt 4243893971591 14 [(2, 1), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (151, 1), (43933, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr288584790068189 : Nat.Prime 288584790068189 :=
  pratt 288584790068189 2 [(2, 2), (17, 1), (4243893971591, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4243893971591 | norm_num)

theorem pr45144241 : Nat.Prime 45144241 :=
  pratt 45144241 11 [(2, 4), (3, 1), (5, 1), (137, 1), (1373, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4488103 : Nat.Prime 4488103 :=
  pratt 4488103 5 [(2, 1), (3, 3), (17, 1), (4889, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9694302481 : Nat.Prime 9694302481 :=
  pratt 9694302481 11 [(2, 4), (3, 3), (5, 1), (4488103, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4488103 | norm_num)

theorem pr75776761 : Nat.Prime 75776761 :=
  pratt 75776761 13 [(2, 3), (3, 2), (5, 1), (210491, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5304373271 : Nat.Prime 5304373271 :=
  pratt 5304373271 13 [(2, 1), (5, 1), (7, 1), (75776761, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr75776761 | norm_num)

theorem pr32295314533 : Nat.Prime 32295314533 :=
  pratt 32295314533 2 [(2, 2), (3, 1), (13, 1), (163, 1), (727, 1), (1747, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr381924389667259 : Nat.Prime 381924389667259 :=
  pratt 381924389667259 3 [(2, 1), (3, 4), (73, 1), (32295314533, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr32295314533 | norm_num)

theorem pr31317799952715239 : Nat.Prime 31317799952715239 :=
  pratt 31317799952715239 13 [(2, 1), (41, 1), (381924389667259, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr381924389667259 | norm_num)

theorem pr835196513414247255838324258509733161637227404513 : Nat.Prime 835196513414247255838324258509733161637227404513 :=
  pratt 835196513414247255838324258509733161637227404513 3 [(2, 5), (359, 1), (45144241, 1), (5304373271, 1), (9694302481, 1), (31317799952715239, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr45144241 | exact pr5304373271 | exact pr9694302481 | exact pr31317799952715239 | norm_num)

theorem pr82164396275468167367178878385424431369011034313967100356607601449309395284441 : Nat.Prime 82164396275468167367178878385424431369011034313967100356607601449309395284441 :=
  pratt 82164396275468167367178878385424431369011034313967100356607601449309395284441 7 [(2, 3), (3, 4), (5, 1), (10337, 1), (10178459, 1), (288584790068189, 1), (835196513414247255838324258509733161637227404513, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr10178459 | exact pr288584790068189 | exact pr835196513414247255838324258509733161637227404513 | norm_num)

theorem pr3233333322232223322233223222223222223233322222323233333233222332233223323233322233 : Nat.Prime 3233333322232223322233223222223222223233322222323233333233222332233223323233322233 :=
  pratt 3233333322232223322233223222223222223233322222323233333233222332233223323233322233 3 [(2, 3), (4919, 1), (82164396275468167367178878385424431369011034313967100356607601449309395284441, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr82164396275468167367178878385424431369011034313967100356607601449309395284441 | norm_num)

theorem pr24991669771 : Nat.Prime 24991669771 :=
  pratt 24991669771 10 [(2, 1), (3, 1), (5, 1), (157, 1), (977, 1), (5431, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5858429 : Nat.Prime 5858429 :=
  pratt 5858429 2 [(2, 2), (787, 1), (1861, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr3479906827 : Nat.Prime 3479906827 :=
  pratt 3479906827 2 [(2, 1), (3, 3), (11, 1), (5858429, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr5858429 | norm_num)

theorem pr6708959 : Nat.Prime 6708959 :=
  pratt 6708959 11 [(2, 1), (31, 1), (241, 1), (449, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13417919 : Nat.Prime 13417919 :=
  pratt 13417919 7 [(2, 1), (6708959, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr6708959 | norm_num)

theorem pr28663213 : Nat.Prime 28663213 :=
  pratt 28663213 2 [(2, 2), (3, 1), (167, 1), (14303, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12497160869 : Nat.Prime 12497160869 :=
  pratt 12497160869 2 [(2, 2), (109, 1), (28663213, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr28663213 | norm_num)

theorem pr10597592416913 : Nat.Prime 10597592416913 :=
  pratt 10597592416913 3 [(2, 4), (53, 1), (12497160869, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr12497160869 | norm_num)

theorem pr271885864889 : Nat.Prime 271885864889 :=
  pratt 271885864889 3 [(2, 3), (11, 1), (8599, 1), (359299, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr831033284098202729 : Nat.Prime 831033284098202729 :=
  pratt 831033284098202729 3 [(2, 3), (382069, 1), (271885864889, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr271885864889 | norm_num)

theorem pr3481190116754530249753711 : Nat.Prime 3481190116754530249753711 :=
  pratt 3481190116754530249753711 6 [(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (467, 1), (831033284098202729, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr831033284098202729 | norm_num)

theorem pr74536848186152948802368088936025162049032343 : Nat.Prime 74536848186152948802368088936025162049032343 :=
  pratt 74536848186152948802368088936025162049032343 5 [(2, 1), (31, 1), (32587, 1), (10597592416913, 1), (3481190116754530249753711, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr10597592416913 | exact pr3481190116754530249753711 | norm_num)

theorem pr8519102156601913852846781013450756226368259277532420407 : Nat.Prime 8519102156601913852846781013450756226368259277532420407 :=
  pratt 8519102156601913852846781013450756226368259277532420407 5 [(2, 1), (4259, 1), (13417919, 1), (74536848186152948802368088936025162049032343, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr13417919 | exact pr74536848186152948802368088936025162049032343 | norm_num)

theorem pr33323333232233323233323322322222323332232332233223333223322233332323322323232222233 : Nat.Prime 33323333232233323233323322322222323332232332233223333223322233332323322323232222233 :=
  pratt 33323333232233323233323322322222323332232332233223333223322233332323322323232222233 15 [(2, 3), (3, 1), (7, 1), (267721, 1), (3479906827, 1), (24991669771, 1), (8519102156601913852846781013450756226368259277532420407, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3479906827 | exact pr24991669771 | exact pr8519102156601913852846781013450756226368259277532420407 | norm_num)

theorem pr34842779 : Nat.Prime 34842779 :=
  pratt 34842779 2 [(2, 1), (101, 1), (172489, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr16336733789731 : Nat.Prime 16336733789731 :=
  pratt 16336733789731 3 [(2, 1), (3, 1), (5, 1), (15629, 1), (34842779, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr34842779 | norm_num)

theorem pr4195879 : Nat.Prime 4195879 :=
  pratt 4195879 3 [(2, 1), (3, 1), (47, 1), (14879, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr415073745493611511 : Nat.Prime 415073745493611511 :=
  pratt 415073745493611511 3 [(2, 1), (3, 1), (5, 1), (10837, 1), (304279, 1), (4195879, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4195879 | norm_num)

theorem pr2358331 : Nat.Prime 2358331 :=
  pratt 2358331 2 [(2, 1), (3, 1), (5, 1), (13, 1), (6047, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4141229237 : Nat.Prime 4141229237 :=
  pratt 4141229237 2 [(2, 2), (439, 1), (2358331, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2358331 | norm_num)

theorem pr842700253247617 : Nat.Prime 842700253247617 :=
  pratt 842700253247617 10 [(2, 7), (3, 1), (4139, 1), (7019, 1), (75539, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr207304262298913783 : Nat.Prime 207304262298913783 :=
  pratt 207304262298913783 3 [(2, 1), (3, 1), (41, 1), (842700253247617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr842700253247617 | norm_num)

theorem pr37314767213804480941 : Nat.Prime 37314767213804480941 :=
  pratt 37314767213804480941 2 [(2, 2), (3, 2), (5, 1), (207304262298913783, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr207304262298913783 | norm_num)

theorem pr3382330860513177734033384795508097 : Nat.Prime 3382330860513177734033384795508097 :=
  pratt 3382330860513177734033384795508097 15 [(2, 7), (3, 2), (19, 1), (4141229237, 1), (37314767213804480941, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4141229237 | exact pr37314767213804480941 | norm_num)

theorem pr2178275191464254671561244342463942597553 : Nat.Prime 2178275191464254671561244342463942597553 :=
  pratt 2178275191464254671561244342463942597553 5 [(2, 4), (3, 1), (13417, 1), (3382330860513177734033384795508097, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3382330860513177734033384795508097 | norm_num)

theorem pr1113394600445486593041995906815546354514370037574833207600478437871 : Nat.Prime 1113394600445486593041995906815546354514370037574833207600478437871 :=
  pratt 1113394600445486593041995906815546354514370037574833207600478437871 7 [(2, 1), (5, 1), (19, 1), (199, 1), (32569, 1), (415073745493611511, 1), (2178275191464254671561244342463942597553, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr415073745493611511 | exact pr2178275191464254671561244342463942597553 | norm_num)

theorem pr233222322323332222332333333323333223232232232233223222333323332223332233223223232223 : Nat.Prime 233222322323332222332333333323333223232232232233223222333323332223332233223223232223 :=
  pratt 233222322323332222332333333323333223232232232233223222333323332223332233223223232223 3 [(2, 1), (3, 1), (2137, 1), (16336733789731, 1), (1113394600445486593041995906815546354514370037574833207600478437871, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr16336733789731 | exact pr1113394600445486593041995906815546354514370037574833207600478437871 | norm_num)

theorem pr1265126309 : Nat.Prime 1265126309 :=
  pratt 1265126309 2 [(2, 2), (337, 1), (563, 1), (1667, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2530252619 : Nat.Prime 2530252619 :=
  pratt 2530252619 2 [(2, 1), (1265126309, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr1265126309 | norm_num)

theorem pr362413867 : Nat.Prime 362413867 :=
  pratt 362413867 5 [(2, 1), (3, 1), (19, 1), (139, 1), (22871, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr55811735519 : Nat.Prime 55811735519 :=
  pratt 55811735519 7 [(2, 1), (7, 1), (11, 1), (362413867, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr362413867 | norm_num)

theorem pr31477818832717 : Nat.Prime 31477818832717 :=
  pratt 31477818832717 2 [(2, 2), (3, 1), (47, 1), (55811735519, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr55811735519 | norm_num)

theorem pr102932467582984591 : Nat.Prime 102932467582984591 :=
  pratt 102932467582984591 13 [(2, 1), (3, 1), (5, 1), (109, 1), (31477818832717, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr31477818832717 | norm_num)

theorem pr3825649 : Nat.Prime 3825649 :=
  pratt 3825649 17 [(2, 4), (3, 2), (31, 1), (857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2881103913199 : Nat.Prime 2881103913199 :=
  pratt 2881103913199 6 [(2, 1), (3, 2), (7, 1), (43, 1), (139, 1), (3825649, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3825649 | norm_num)

theorem pr189430087256845419667 : Nat.Prime 189430087256845419667 :=
  pratt 189430087256845419667 5 [(2, 1), (3, 1), (11, 1), (23, 1), (43313, 1), (2881103913199, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2881103913199 | norm_num)

theorem pr19220213 : Nat.Prime 19220213 :=
  pratt 19220213 2 [(2, 2), (11, 1), (103, 1), (4241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2841153697 : Nat.Prime 2841153697 :=
  pratt 2841153697 10 [(2, 5), (3, 2), (17, 1), (580301, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1848058091974740915441721 : Nat.Prime 1848058091974740915441721 :=
  pratt 1848058091974740915441721 7 [(2, 3), (3, 2), (5, 1), (94007, 1), (19220213, 1), (2841153697, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr19220213 | exact pr2841153697 | norm_num)

theorem pr3222333323222333323222233233322233233233322223323232332233222323333332323232232233223 : Nat.Prime 3222333323222333323222233233322233233233322223323232332233222323333332323232232233223 :=
  pratt 3222333323222333323222233233322233233233322223323232332233222323333332323232232233223 5 [(2, 1), (7, 1), (37, 1), (146299, 1), (466357, 1), (2530252619, 1), (102932467582984591, 1), (189430087256845419667, 1), (1848058091974740915441721, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2530252619 | exact pr102932467582984591 | exact pr189430087256845419667 | exact pr1848058091974740915441721 | norm_num)

theorem pr5062403 : Nat.Prime 5062403 :=
  pratt 5062403 2 [(2, 1), (1439, 1), (1759, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr21434767 : Nat.Prime 21434767 :=
  pratt 21434767 3 [(2, 1), (3, 1), (37, 1), (96553, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr744898362558917431 : Nat.Prime 744898362558917431 :=
  pratt 744898362558917431 13 [(2, 1), (3, 1), (5, 1), (53, 1), (61, 1), (293, 1), (359, 1), (593, 1), (123127, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr30559957 : Nat.Prime 30559957 :=
  pratt 30559957 2 [(2, 2), (3, 1), (7, 1), (363809, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4583993551 : Nat.Prime 4583993551 :=
  pratt 4583993551 6 [(2, 1), (3, 1), (5, 2), (30559957, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr30559957 | norm_num)

theorem pr24611366797 : Nat.Prime 24611366797 :=
  pratt 24611366797 5 [(2, 2), (3, 1), (479, 1), (683, 1), (6269, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8958537514109 : Nat.Prime 8958537514109 :=
  pratt 8958537514109 2 [(2, 2), (7, 1), (13, 1), (24611366797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr24611366797 | norm_num)

theorem pr49725036367368759973783709447399 : Nat.Prime 49725036367368759973783709447399 :=
  pratt 49725036367368759973783709447399 11 [(2, 1), (647, 1), (33721, 1), (205607, 1), (618679, 1), (8958537514109, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr8958537514109 | norm_num)

theorem pr11243013046550415017197882686077660912152121280797 : Nat.Prime 11243013046550415017197882686077660912152121280797 :=
  pratt 11243013046550415017197882686077660912152121280797 2 [(2, 2), (7, 1), (23, 1), (191, 1), (401, 1), (4583993551, 1), (49725036367368759973783709447399, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4583993551 | exact pr49725036367368759973783709447399 | norm_num)

theorem pr1909477657961700569313102891676151439937361856811247346930867462931597 : Nat.Prime 1909477657961700569313102891676151439937361856811247346930867462931597 :=
  pratt 1909477657961700569313102891676151439937361856811247346930867462931597 2 [(2, 2), (3, 1), (19, 1), (744898362558917431, 1), (11243013046550415017197882686077660912152121280797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr744898362558917431 | exact pr11243013046550415017197882686077660912152121280797 | norm_num)

theorem pr32323223222232222332322323222322323323323223323322333333232232322233332233323232222333 : Nat.Prime 32323223222232222332322323222322323323323223323322333333232232322233332233323232222333 :=
  pratt 32323223222232222332322323222322323323323223323322333333232232322233332233323232222333 5 [(2, 2), (3, 1), (13, 1), (5062403, 1), (21434767, 1), (1909477657961700569313102891676151439937361856811247346930867462931597, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5062403 | exact pr21434767 | exact pr1909477657961700569313102891676151439937361856811247346930867462931597 | norm_num)

theorem pr44529177285829 : Nat.Prime 44529177285829 :=
  pratt 44529177285829 2 [(2, 2), (3, 3), (71, 1), (26987, 1), (215183, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6145026465444403 : Nat.Prime 6145026465444403 :=
  pratt 6145026465444403 14 [(2, 1), (3, 1), (23, 1), (44529177285829, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr44529177285829 | norm_num)

theorem pr12486693777783026897 : Nat.Prime 12486693777783026897 :=
  pratt 12486693777783026897 3 [(2, 4), (127, 1), (6145026465444403, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr6145026465444403 | norm_num)

theorem pr5268937 : Nat.Prime 5268937 :=
  pratt 5268937 5 [(2, 3), (3, 1), (59, 1), (61, 2)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21075749 : Nat.Prime 21075749 :=
  pratt 21075749 2 [(2, 2), (5268937, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr5268937 | norm_num)

theorem pr2814624127453 : Nat.Prime 2814624127453 :=
  pratt 2814624127453 2 [(2, 2), (3, 1), (31, 1), (359, 1), (21075749, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr21075749 | norm_num)

theorem pr10962769 : Nat.Prime 10962769 :=
  pratt 10962769 7 [(2, 4), (3, 1), (353, 1), (647, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1030500287 : Nat.Prime 1030500287 :=
  pratt 1030500287 5 [(2, 1), (47, 1), (10962769, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr10962769 | norm_num)

theorem pr138087038459 : Nat.Prime 138087038459 :=
  pratt 138087038459 2 [(2, 1), (67, 1), (1030500287, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1030500287 | norm_num)

theorem pr5770103 : Nat.Prime 5770103 :=
  pratt 5770103 5 [(2, 1), (13, 1), (23, 1), (9649, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2866151 : Nat.Prime 2866151 :=
  pratt 2866151 7 [(2, 1), (5, 2), (7, 1), (19, 1), (431, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1640705210743 : Nat.Prime 1640705210743 :=
  pratt 1640705210743 3 [(2, 1), (3, 1), (13, 1), (41, 1), (179, 1), (2866151, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2866151 | norm_num)

theorem pr31845008761209049728234809891 : Nat.Prime 31845008761209049728234809891 :=
  pratt 31845008761209049728234809891 2 [(2, 1), (5, 1), (7, 1), (373, 1), (128831, 1), (5770103, 1), (1640705210743, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5770103 | exact pr1640705210743 | norm_num)

theorem pr254760070089672397825878479129 : Nat.Prime 254760070089672397825878479129 :=
  pratt 254760070089672397825878479129 3 [(2, 3), (31845008761209049728234809891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr31845008761209049728234809891 | norm_num)

theorem pr25812835700402090661748551192203437191227346742949251036603 : Nat.Prime 25812835700402090661748551192203437191227346742949251036603 :=
  pratt 25812835700402090661748551192203437191227346742949251036603 7 [(2, 1), (3, 2), (7, 1), (2069, 1), (138087038459, 1), (2814624127453, 1), (254760070089672397825878479129, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr138087038459 | exact pr2814624127453 | exact pr254760070089672397825878479129 | norm_num)

theorem pr322232222323223223222322333222222323233232323232332222332332322232332223223323222233333 : Nat.Prime 322232222323223223222322333222222323233232323232332222332332322232332223223323222233333 :=
  pratt 322232222323223223222322333222222323233232323232332222332332322232332223223323222233333 2 [(2, 2), (3, 1), (61, 1), (1365761, 1), (12486693777783026897, 1), (25812835700402090661748551192203437191227346742949251036603, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr12486693777783026897 | exact pr25812835700402090661748551192203437191227346742949251036603 | norm_num)

theorem pr4789987 : Nat.Prime 4789987 :=
  pratt 4789987 2 [(2, 1), (3, 1), (798331, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4914526663 : Nat.Prime 4914526663 :=
  pratt 4914526663 3 [(2, 1), (3, 3), (19, 1), (4789987, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4789987 | norm_num)

theorem pr7981227391 : Nat.Prime 7981227391 :=
  pratt 7981227391 3 [(2, 1), (3, 1), (5, 1), (1999, 1), (133087, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6065732817161 : Nat.Prime 6065732817161 :=
  pratt 6065732817161 6 [(2, 3), (5, 1), (19, 1), (7981227391, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr7981227391 | norm_num)

theorem pr31335575733453727 : Nat.Prime 31335575733453727 :=
  pratt 31335575733453727 3 [(2, 1), (3, 2), (7, 1), (41, 1), (6065732817161, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6065732817161 | norm_num)

theorem pr86100589 : Nat.Prime 86100589 :=
  pratt 86100589 2 [(2, 2), (3, 2), (7, 1), (59, 1), (5791, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1671040231313 : Nat.Prime 1671040231313 :=
  pratt 1671040231313 3 [(2, 4), (1213, 1), (86100589, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr86100589 | norm_num)

theorem pr90236172490903 : Nat.Prime 90236172490903 :=
  pratt 90236172490903 3 [(2, 1), (3, 3), (1671040231313, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1671040231313 | norm_num)

theorem pr6316532074363211 : Nat.Prime 6316532074363211 :=
  pratt 6316532074363211 2 [(2, 1), (5, 1), (7, 1), (90236172490903, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr90236172490903 | norm_num)

theorem pr4218113 : Nat.Prime 4218113 :=
  pratt 4218113 3 [(2, 8), (16477, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr66532996555759 : Nat.Prime 66532996555759 :=
  pratt 66532996555759 3 [(2, 1), (3, 2), (876287, 1), (4218113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4218113 | norm_num)

theorem pr15568721194047607 : Nat.Prime 15568721194047607 :=
  pratt 15568721194047607 3 [(2, 1), (3, 2), (13, 1), (66532996555759, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr66532996555759 | norm_num)

theorem pr155687211940476071 : Nat.Prime 155687211940476071 :=
  pratt 155687211940476071 7 [(2, 1), (5, 1), (15568721194047607, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr15568721194047607 | norm_num)

theorem pr29030470904506062511557458951 : Nat.Prime 29030470904506062511557458951 :=
  pratt 29030470904506062511557458951 19 [(2, 1), (5, 2), (19, 1), (29, 1), (37, 1), (182927, 1), (155687211940476071, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr155687211940476071 | norm_num)

theorem pr142777319977398110797800878101664897676987418276678644845661630964538766017 : Nat.Prime 142777319977398110797800878101664897676987418276678644845661630964538766017 :=
  pratt 142777319977398110797800878101664897676987418276678644845661630964538766017 3 [(2, 6), (79, 1), (4914526663, 1), (6316532074363211, 1), (31335575733453727, 1), (29030470904506062511557458951, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4914526663 | exact pr6316532074363211 | exact pr31335575733453727 | exact pr29030470904506062511557458951 | norm_num)

theorem pr133227801708029815555200764170713142660759791792661270363804398439106555190718973 : Nat.Prime 133227801708029815555200764170713142660759791792661270363804398439106555190718973 :=
  pratt 133227801708029815555200764170713142660759791792661270363804398439106555190718973 2 [(2, 2), (233279, 1), (142777319977398110797800878101664897676987418276678644845661630964538766017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr142777319977398110797800878101664897676987418276678644845661630964538766017 | norm_num)

theorem pr2322322322322233233323233333223233322332233333333322233223332323333332332332233232223223 : Nat.Prime 2322322322322233233323233333223233322332233333333322233223332323333332332332233232223223 :=
  pratt 2322322322322233233323233333223233322332233333333322233223332323333332332332233232223223 5 [(2, 1), (509, 1), (17123, 1), (133227801708029815555200764170713142660759791792661270363804398439106555190718973, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr133227801708029815555200764170713142660759791792661270363804398439106555190718973 | norm_num)

theorem pr15798397 : Nat.Prime 15798397 :=
  pratt 15798397 5 [(2, 2), (3, 1), (1316533, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr20199059 : Nat.Prime 20199059 :=
  pratt 20199059 2 [(2, 1), (11, 1), (918139, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr9437411 : Nat.Prime 9437411 :=
  pratt 9437411 6 [(2, 1), (5, 1), (943741, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1717608803 : Nat.Prime 1717608803 :=
  pratt 1717608803 2 [(2, 1), (7, 1), (13, 1), (9437411, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr9437411 | norm_num)

theorem pr20340473 : Nat.Prime 20340473 :=
  pratt 20340473 3 [(2, 3), (47, 2), (1151, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr5407873064822369 : Nat.Prime 5407873064822369 :=
  pratt 5407873064822369 3 [(2, 5), (7, 1), (41, 1), (28949, 1), (20340473, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr20340473 | norm_num)

theorem pr48311367827 : Nat.Prime 48311367827 :=
  pratt 48311367827 2 [(2, 1), (43, 1), (53, 1), (1301, 1), (8147, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr18358319774261 : Nat.Prime 18358319774261 :=
  pratt 18358319774261 2 [(2, 2), (5, 1), (19, 1), (48311367827, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr48311367827 | norm_num)

theorem pr69678121503858460973 : Nat.Prime 69678121503858460973 :=
  pratt 69678121503858460973 2 [(2, 2), (41, 1), (23143, 1), (18358319774261, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr18358319774261 | norm_num)

theorem pr418068729023150765839 : Nat.Prime 418068729023150765839 :=
  pratt 418068729023150765839 3 [(2, 1), (3, 1), (69678121503858460973, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr69678121503858460973 | norm_num)

theorem pr847320796547670814664193251 : Nat.Prime 847320796547670814664193251 :=
  pratt 847320796547670814664193251 2 [(2, 1), (5, 3), (11, 2), (67, 1), (418068729023150765839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr418068729023150765839 | norm_num)

theorem pr219945759019871210241481842602787312174317713 : Nat.Prime 219945759019871210241481842602787312174317713 :=
  pratt 219945759019871210241481842602787312174317713 5 [(2, 4), (3, 1), (5407873064822369, 1), (847320796547670814664193251, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr5407873064822369 | exact pr847320796547670814664193251 | norm_num)

theorem pr77631453262026768121205679517168470148574235263647556357917094955017500037 : Nat.Prime 77631453262026768121205679517168470148574235263647556357917094955017500037 :=
  pratt 77631453262026768121205679517168470148574235263647556357917094955017500037 2 [(2, 2), (1433, 1), (9491, 1), (187003, 1), (20199059, 1), (1717608803, 1), (219945759019871210241481842602787312174317713, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr20199059 | exact pr1717608803 | exact pr219945759019871210241481842602787312174317713 | norm_num)

theorem pr32333333223332322223222232223323223232332222322323333333222233323233232332322233232232323 : Nat.Prime 32333333223332322223222232223323223232332222322323333333222233323233232332322233232232323 :=
  pratt 32333333223332322223222232223323223232332222322323333333222233323233232332322233232232323 5 [(2, 1), (3, 1), (13, 1), (19, 1), (17789, 1), (15798397, 1), (77631453262026768121205679517168470148574235263647556357917094955017500037, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr15798397 | exact pr77631453262026768121205679517168470148574235263647556357917094955017500037 | norm_num)

theorem pr3506417951 : Nat.Prime 3506417951 :=
  pratt 3506417951 7 [(2, 1), (5, 2), (7, 2), (1431191, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6398485349 : Nat.Prime 6398485349 :=
  pratt 6398485349 2 [(2, 2), (1423, 1), (1124119, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr32452584217 : Nat.Prime 32452584217 :=
  pratt 32452584217 5 [(2, 3), (3, 1), (13, 1), (173, 1), (601241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr152940267216982411 : Nat.Prime 152940267216982411 :=
  pratt 152940267216982411 3 [(2, 1), (3, 1), (5, 1), (11, 1), (14281, 1), (32452584217, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr32452584217 | norm_num)

theorem pr50654501 : Nat.Prime 50654501 :=
  pratt 50654501 2 [(2, 2), (5, 3), (13, 1), (7793, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr101309003 : Nat.Prime 101309003 :=
  pratt 101309003 2 [(2, 1), (50654501, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr50654501 | norm_num)

theorem pr14584017641 : Nat.Prime 14584017641 :=
  pratt 14584017641 3 [(2, 3), (5, 1), (29, 1), (173, 1), (72673, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr502347377561001453821 : Nat.Prime 502347377561001453821 :=
  pratt 502347377561001453821 2 [(2, 2), (5, 1), (17, 1), (101309003, 1), (14584017641, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr101309003 | exact pr14584017641 | norm_num)

theorem pr1004694755122002907643 : Nat.Prime 1004694755122002907643 :=
  pratt 1004694755122002907643 2 [(2, 1), (502347377561001453821, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr502347377561001453821 | norm_num)

theorem pr121914354840664346473856358004922858258682203926349 : Nat.Prime 121914354840664346473856358004922858258682203926349 :=
  pratt 121914354840664346473856358004922858258682203926349 2 [(2, 2), (31, 1), (6398485349, 1), (152940267216982411, 1), (1004694755122002907643, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6398485349 | exact pr152940267216982411 | exact pr1004694755122002907643 | norm_num)

theorem pr1330053304495272663340614679794262511064475727087155923220397 : Nat.Prime 1330053304495272663340614679794262511064475727087155923220397 :=
  pratt 1330053304495272663340614679794262511064475727087155923220397 2 [(2, 2), (7, 1), (4241, 1), (91873, 1), (121914354840664346473856358004922858258682203926349, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr121914354840664346473856358004922858258682203926349 | norm_num)

theorem pr222222232222323322223323333223222323332333233223232323323223233323322222232332223332322233 : Nat.Prime 222222232222323322223323333223222323332333233223232323323223233323322222232332223332322233 :=
  pratt 222222232222323322223323333223222323332333233223232323323223233323322222232332223332322233 3 [(2, 3), (83, 1), (1153, 1), (1879, 1), (35363, 1), (936659, 1), (3506417951, 1), (1330053304495272663340614679794262511064475727087155923220397, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3506417951 | exact pr1330053304495272663340614679794262511064475727087155923220397 | norm_num)

theorem pr266291798323 : Nat.Prime 266291798323 :=
  pratt 266291798323 2 [(2, 1), (3, 1), (11, 1), (12007, 1), (336031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr25746156229060933 : Nat.Prime 25746156229060933 :=
  pratt 25746156229060933 2 [(2, 2), (3, 1), (7, 1), (1151, 1), (266291798323, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr266291798323 | norm_num)

theorem pr76678859 : Nat.Prime 76678859 :=
  pratt 76678859 2 [(2, 1), (1051, 1), (36479, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr153357719 : Nat.Prime 153357719 :=
  pratt 153357719 7 [(2, 1), (76678859, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr76678859 | norm_num)

theorem pr306715439 : Nat.Prime 306715439 :=
  pratt 306715439 7 [(2, 1), (153357719, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr153357719 | norm_num)

theorem pr3680585269 : Nat.Prime 3680585269 :=
  pratt 3680585269 2 [(2, 2), (3, 1), (306715439, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr306715439 | norm_num)

theorem pr986396852093 : Nat.Prime 986396852093 :=
  pratt 986396852093 2 [(2, 2), (67, 1), (3680585269, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3680585269 | norm_num)

theorem pr136335577591 : Nat.Prime 136335577591 :=
  pratt 136335577591 15 [(2, 1), (3, 2), (5, 1), (41, 1), (47, 1), (761, 1), (1033, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr62397943 : Nat.Prime 62397943 :=
  pratt 62397943 3 [(2, 1), (3, 1), (23, 1), (452159, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1214062051036453 : Nat.Prime 1214062051036453 :=
  pratt 1214062051036453 2 [(2, 2), (3, 1), (1621397, 1), (62397943, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr62397943 | norm_num)

theorem pr937155881 : Nat.Prime 937155881 :=
  pratt 937155881 3 [(2, 3), (5, 1), (29, 1), (227, 1), (3559, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1874311763 : Nat.Prime 1874311763 :=
  pratt 1874311763 2 [(2, 1), (937155881, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr937155881 | norm_num)

theorem pr479576429 : Nat.Prime 479576429 :=
  pratt 479576429 2 [(2, 2), (269, 1), (445703, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr67140700061 : Nat.Prime 67140700061 :=
  pratt 67140700061 2 [(2, 2), (5, 1), (7, 1), (479576429, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr479576429 | norm_num)

theorem pr33327118467089561827565155923312857950953144942401 : Nat.Prime 33327118467089561827565155923312857950953144942401 :=
  pratt 33327118467089561827565155923312857950953144942401 3 [(2, 6), (5, 2), (1874311763, 1), (67140700061, 1), (136335577591, 1), (1214062051036453, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1874311763 | exact pr67140700061 | exact pr136335577591 | exact pr1214062051036453 | norm_num)

theorem pr525980235924282102499343454041736255916983173761963363220724689 : Nat.Prime 525980235924282102499343454041736255916983173761963363220724689 :=
  pratt 525980235924282102499343454041736255916983173761963363220724689 3 [(2, 4), (986396852093, 1), (33327118467089561827565155923312857950953144942401, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr986396852093 | exact pr33327118467089561827565155923312857950953144942401 | norm_num)

theorem pr3233232233333323322322332232232332232222333333323223222323322323233232332322223232232232333 : Nat.Prime 3233232233333323322322332232232332232222333333323223222323322323233232332322223232232232333 :=
  pratt 3233232233333323322322332232232332232222333333323223222323322323233232332322223232232232333 2 [(2, 2), (3, 1), (11, 1), (101, 1), (283, 1), (63281, 1), (25746156229060933, 1), (525980235924282102499343454041736255916983173761963363220724689, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr25746156229060933 | exact pr525980235924282102499343454041736255916983173761963363220724689 | norm_num)

theorem pr5188451047145497 : Nat.Prime 5188451047145497 :=
  pratt 5188451047145497 7 [(2, 3), (3, 2), (13, 1), (37, 1), (89317, 1), (1677359, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr14437021 : Nat.Prime 14437021 :=
  pratt 14437021 6 [(2, 2), (3, 1), (5, 1), (13, 1), (83, 1), (223, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr746122367586907 : Nat.Prime 746122367586907 :=
  pratt 746122367586907 2 [(2, 1), (3, 3), (957059, 1), (14437021, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr14437021 | norm_num)

theorem pr43429717 : Nat.Prime 43429717 :=
  pratt 43429717 5 [(2, 2), (3, 3), (11, 1), (139, 1), (263, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr130465529969928977519 : Nat.Prime 130465529969928977519 :=
  pratt 130465529969928977519 11 [(2, 1), (12553, 1), (21139, 1), (158129, 1), (1554613, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr84443373628671146656488447083091377 : Nat.Prime 84443373628671146656488447083091377 :=
  pratt 84443373628671146656488447083091377 3 [(2, 4), (31, 1), (30047, 1), (43429717, 1), (130465529969928977519, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr43429717 | exact pr130465529969928977519 | norm_num)

theorem pr1258602437714521171814458696537927982982129859 : Nat.Prime 1258602437714521171814458696537927982982129859 :=
  pratt 1258602437714521171814458696537927982982129859 2 [(2, 1), (3, 1), (17, 1), (5113, 1), (28579, 1), (84443373628671146656488447083091377, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr84443373628671146656488447083091377 | norm_num)

theorem pr32332333233232233322232323322322332233322322222232333223333222233332322333333223222323322233 : Nat.Prime 32332333233232233322232323322322332233322322222232333223333222233332322333333223222323322233 :=
  pratt 32332333233232233322232323322322332233322322222232333223333222233332322333333223222323322233 5 [(2, 3), (3, 1), (109, 1), (3433, 1), (8297, 1), (89057, 1), (746122367586907, 1), (5188451047145497, 1), (1258602437714521171814458696537927982982129859, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr746122367586907 | exact pr5188451047145497 | exact pr1258602437714521171814458696537927982982129859 | norm_num)

theorem pr2780352577 : Nat.Prime 2780352577 :=
  pratt 2780352577 5 [(2, 6), (3, 2), (643, 1), (7507, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2930491616159 : Nat.Prime 2930491616159 :=
  pratt 2930491616159 7 [(2, 1), (17, 1), (31, 1), (2780352577, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2780352577 | norm_num)

theorem pr3862069788859 : Nat.Prime 3862069788859 :=
  pratt 3862069788859 7 [(2, 1), (3, 1), (521, 1), (5297, 1), (233239, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9956825611 : Nat.Prime 9956825611 :=
  pratt 9956825611 2 [(2, 1), (3, 1), (5, 1), (193, 1), (1719659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2981401 : Nat.Prime 2981401 :=
  pratt 2981401 7 [(2, 3), (3, 1), (5, 2), (4969, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr495685943 : Nat.Prime 495685943 :=
  pratt 495685943 5 [(2, 1), (467, 1), (530713, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2974115659 : Nat.Prime 2974115659 :=
  pratt 2974115659 3 [(2, 1), (3, 1), (495685943, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr495685943 | norm_num)

theorem pr2714407517 : Nat.Prime 2714407517 :=
  pratt 2714407517 2 [(2, 2), (16231, 1), (41809, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr96875542814604104437 : Nat.Prime 96875542814604104437 :=
  pratt 96875542814604104437 2 [(2, 2), (3, 1), (2714407517, 1), (2974115659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2714407517 | exact pr2974115659 | norm_num)

theorem pr39002674790416500070962823 : Nat.Prime 39002674790416500070962823 :=
  pratt 39002674790416500070962823 13 [(2, 1), (3, 2), (22367, 1), (96875542814604104437, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr96875542814604104437 | norm_num)

theorem pr186409998515373265898891762155945994923991 : Nat.Prime 186409998515373265898891762155945994923991 :=
  pratt 186409998515373265898891762155945994923991 11 [(2, 1), (5, 1), (131, 1), (1223723, 1), (2981401, 1), (39002674790416500070962823, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2981401 | exact pr39002674790416500070962823 | norm_num)

theorem pr2357510239470387399108206708441171708465532552813707114770777 : Nat.Prime 2357510239470387399108206708441171708465532552813707114770777 :=
  pratt 2357510239470387399108206708441171708465532552813707114770777 10 [(2, 3), (3, 1), (13, 1), (19, 1), (37, 1), (5791, 1), (9956825611, 1), (186409998515373265898891762155945994923991, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr9956825611 | exact pr186409998515373265898891762155945994923991 | norm_num)

theorem pr232332233222332232223333233222223222332332232232333333323332333322333322322332232233222233233 : Nat.Prime 232332233222332232223333233222223222332332232232333333323332333322333322322332232233222233233 :=
  pratt 232332233222332232223333233222223222332332232232333333323332333322333322322332232233222233233 5 [(2, 4), (3, 2), (17, 1), (3557, 1), (2930491616159, 1), (3862069788859, 1), (2357510239470387399108206708441171708465532552813707114770777, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2930491616159 | exact pr3862069788859 | exact pr2357510239470387399108206708441171708465532552813707114770777 | norm_num)

theorem pr16855769747 : Nat.Prime 16855769747 :=
  pratt 16855769747 2 [(2, 1), (79, 1), (2161, 1), (49367, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr59047697 : Nat.Prime 59047697 :=
  pratt 59047697 3 [(2, 4), (743, 1), (4967, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr71823492913709 : Nat.Prime 71823492913709 :=
  pratt 71823492913709 2 [(2, 2), (304091, 1), (59047697, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr59047697 | norm_num)

theorem pr34467841 : Nat.Prime 34467841 :=
  pratt 34467841 13 [(2, 12), (3, 2), (5, 1), (11, 1), (17, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr206807047 : Nat.Prime 206807047 :=
  pratt 206807047 3 [(2, 1), (3, 1), (34467841, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr34467841 | norm_num)

theorem pr1240842283 : Nat.Prime 1240842283 :=
  pratt 1240842283 2 [(2, 1), (3, 1), (206807047, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr206807047 | norm_num)

theorem pr2029243 : Nat.Prime 2029243 :=
  pratt 2029243 5 [(2, 1), (3, 1), (338207, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr32467889 : Nat.Prime 32467889 :=
  pratt 32467889 3 [(2, 4), (2029243, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2029243 | norm_num)

theorem pr4565569615403 : Nat.Prime 4565569615403 :=
  pratt 4565569615403 2 [(2, 1), (70309, 1), (32467889, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr32467889 | norm_num)

theorem pr1771641895839441733 : Nat.Prime 1771641895839441733 :=
  pratt 1771641895839441733 2 [(2, 2), (3, 3), (3593, 1), (4565569615403, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4565569615403 | norm_num)

theorem pr827854040747 : Nat.Prime 827854040747 :=
  pratt 827854040747 2 [(2, 1), (511033, 1), (809981, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr55788911 : Nat.Prime 55788911 :=
  pratt 55788911 17 [(2, 1), (5, 1), (761, 1), (7331, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr40961199783144491 : Nat.Prime 40961199783144491 :=
  pratt 40961199783144491 2 [(2, 1), (5, 1), (17, 1), (271, 1), (15937, 1), (55788911, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr55788911 | norm_num)

theorem pr1310758393060623713 : Nat.Prime 1310758393060623713 :=
  pratt 1310758393060623713 3 [(2, 5), (40961199783144491, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr40961199783144491 | norm_num)

theorem pr36140230413467517014837 : Nat.Prime 36140230413467517014837 :=
  pratt 36140230413467517014837 2 [(2, 2), (61, 1), (113, 1), (1310758393060623713, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1310758393060623713 | norm_num)

theorem pr119675343125266825953447142406252957 : Nat.Prime 119675343125266825953447142406252957 :=
  pratt 119675343125266825953447142406252957 2 [(2, 2), (827854040747, 1), (36140230413467517014837, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr827854040747 | exact pr36140230413467517014837 | norm_num)

theorem pr526171357216379974150234237099024685563772692291412307643240247 : Nat.Prime 526171357216379974150234237099024685563772692291412307643240247 :=
  pratt 526171357216379974150234237099024685563772692291412307643240247 5 [(2, 1), (1240842283, 1), (1771641895839441733, 1), (119675343125266825953447142406252957, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1240842283 | exact pr1771641895839441733 | exact pr119675343125266825953447142406252957 | norm_num)

theorem pr3323233222232223332222223222323323223233233322233222323223323232322332233322222323233222232333 : Nat.Prime 3323233222232223332222223222323323223233233322233222323223323232322332233322222323233222232333 :=
  pratt 3323233222232223332222223222323323223233233322233222323223323232322332233322222323233222232333 2 [(2, 2), (1304243, 1), (16855769747, 1), (71823492913709, 1), (526171357216379974150234237099024685563772692291412307643240247, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr16855769747 | exact pr71823492913709 | exact pr526171357216379974150234237099024685563772692291412307643240247 | norm_num)

theorem pr11434142833 : Nat.Prime 11434142833 :=
  pratt 11434142833 5 [(2, 4), (3, 1), (7, 1), (53, 1), (642079, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr992437861333069 : Nat.Prime 992437861333069 :=
  pratt 992437861333069 11 [(2, 2), (3, 2), (2411, 1), (11434142833, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr11434142833 | norm_num)

theorem pr209279491 : Nat.Prime 209279491 :=
  pratt 209279491 3 [(2, 1), (3, 1), (5, 1), (7, 2), (19, 1), (59, 1), (127, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5859825749 : Nat.Prime 5859825749 :=
  pratt 5859825749 2 [(2, 2), (7, 1), (209279491, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr209279491 | norm_num)

theorem pr222673378463 : Nat.Prime 222673378463 :=
  pratt 222673378463 5 [(2, 1), (19, 1), (5859825749, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr5859825749 | norm_num)

theorem pr7789596476141 : Nat.Prime 7789596476141 :=
  pratt 7789596476141 2 [(2, 2), (5, 1), (17, 1), (1291, 1), (1579, 1), (11239, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13080751 : Nat.Prime 13080751 :=
  pratt 13080751 3 [(2, 1), (3, 1), (5, 3), (107, 1), (163, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr24218002604635451 : Nat.Prime 24218002604635451 :=
  pratt 24218002604635451 2 [(2, 1), (5, 2), (13, 1), (23, 1), (59, 1), (2099, 1), (13080751, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr13080751 | norm_num)

theorem pr90222371 : Nat.Prime 90222371 :=
  pratt 90222371 2 [(2, 1), (5, 1), (7, 1), (1288891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2976224567 : Nat.Prime 2976224567 :=
  pratt 2976224567 5 [(2, 1), (7, 1), (659, 1), (322591, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr17262134091545325503357 : Nat.Prime 17262134091545325503357 :=
  pratt 17262134091545325503357 2 [(2, 2), (11, 1), (17, 1), (23, 1), (47, 1), (1613, 1), (4447, 1), (2976224567, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2976224567 | norm_num)

theorem pr345242681830906510067141 : Nat.Prime 345242681830906510067141 :=
  pratt 345242681830906510067141 2 [(2, 2), (5, 1), (17262134091545325503357, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr17262134091545325503357 | norm_num)

theorem pr20714560909854390604028461 : Nat.Prime 20714560909854390604028461 :=
  pratt 20714560909854390604028461 6 [(2, 2), (3, 1), (5, 1), (345242681830906510067141, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr345242681830906510067141 | norm_num)

theorem pr29614855605050995181590560681369737227 : Nat.Prime 29614855605050995181590560681369737227 :=
  pratt 29614855605050995181590560681369737227 5 [(2, 1), (3, 1), (19, 1), (139, 1), (90222371, 1), (20714560909854390604028461, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr90222371 | exact pr20714560909854390604028461 | norm_num)

theorem pr22223222233322233333232323322333323223323323233322332322233333322332232232222332232223232222223 : Nat.Prime 22223222233322233333232323322333323223323323233322332322233333322332232232222332232223232222223 :=
  pratt 22223222233322233333232323322333323223323323233322332322233333322332232232222332232223232222223 3 [(2, 1), (3, 2), (222673378463, 1), (7789596476141, 1), (992437861333069, 1), (24218002604635451, 1), (29614855605050995181590560681369737227, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr222673378463 | exact pr7789596476141 | exact pr992437861333069 | exact pr24218002604635451 | exact pr29614855605050995181590560681369737227 | norm_num)

theorem pr2090954713 : Nat.Prime 2090954713 :=
  pratt 2090954713 5 [(2, 3), (3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (31, 1), (113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr15587359 : Nat.Prime 15587359 :=
  pratt 15587359 3 [(2, 1), (3, 1), (31, 1), (181, 1), (463, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr210242298193 : Nat.Prime 210242298193 :=
  pratt 210242298193 13 [(2, 4), (3, 1), (281, 1), (15587359, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr15587359 | norm_num)

theorem pr840969192773 : Nat.Prime 840969192773 :=
  pratt 840969192773 2 [(2, 2), (210242298193, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr210242298193 | norm_num)

theorem pr1394231732197883237 : Nat.Prime 1394231732197883237 :=
  pratt 1394231732197883237 2 [(2, 2), (7, 2), (157, 1), (1097, 1), (28433, 1), (1452613, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7539117119213 : Nat.Prime 7539117119213 :=
  pratt 7539117119213 2 [(2, 2), (7, 1), (2459, 1), (8807, 1), (12433, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr18649921 : Nat.Prime 18649921 :=
  pratt 18649921 28 [(2, 6), (3, 1), (5, 1), (19427, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr72287093797 : Nat.Prime 72287093797 :=
  pratt 72287093797 2 [(2, 2), (3, 1), (17, 1), (19, 1), (18649921, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr18649921 | norm_num)

theorem pr780599121927909013 : Nat.Prime 780599121927909013 :=
  pratt 780599121927909013 2 [(2, 2), (3, 4), (33329, 1), (72287093797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr72287093797 | norm_num)

theorem pr1671348009756891065237948039362397 : Nat.Prime 1671348009756891065237948039362397 :=
  pratt 1671348009756891065237948039362397 2 [(2, 2), (71, 1), (7539117119213, 1), (780599121927909013, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr7539117119213 | exact pr780599121927909013 | norm_num)

theorem pr31044992363715904088571399331207207314042768684565964771359 : Nat.Prime 31044992363715904088571399331207207314042768684565964771359 :=
  pratt 31044992363715904088571399331207207314042768684565964771359 6 [(2, 1), (3, 1), (31, 1), (41, 1), (1747, 1), (1394231732197883237, 1), (1671348009756891065237948039362397, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1394231732197883237 | exact pr1671348009756891065237948039362397 | norm_num)

theorem pr350709069734425825307773383964781579585278349275804790829088351201 : Nat.Prime 350709069734425825307773383964781579585278349275804790829088351201 :=
  pratt 350709069734425825307773383964781579585278349275804790829088351201 7 [(2, 5), (3, 3), (5, 2), (523, 1), (31044992363715904088571399331207207314042768684565964771359, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr31044992363715904088571399331207207314042768684565964771359 | norm_num)

theorem pr1769919880340336367137727014164215251430895714093364669381255300263848808735446833221513631 : Nat.Prime 1769919880340336367137727014164215251430895714093364669381255300263848808735446833221513631 :=
  pratt 1769919880340336367137727014164215251430895714093364669381255300263848808735446833221513631 7 [(2, 1), (5, 1), (7, 1), (41, 1), (2090954713, 1), (840969192773, 1), (350709069734425825307773383964781579585278349275804790829088351201, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2090954713 | exact pr840969192773 | exact pr350709069734425825307773383964781579585278349275804790829088351201 | norm_num)

theorem pr232323223333233232223232323333223222333322233223323233232322333223233322332232222222322322232323 : Nat.Prime 232323223333233232223232323333223222333322233223323233232322333223233322332232222222322322232323 :=
  pratt 232323223333233232223232323333223222333322233223323233232322333223233322332232222222322322232323 3 [(2, 1), (3, 1), (131, 1), (167, 1), (1769919880340336367137727014164215251430895714093364669381255300263848808735446833221513631, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1769919880340336367137727014164215251430895714093364669381255300263848808735446833221513631 | norm_num)

theorem pr10234753 : Nat.Prime 10234753 :=
  pratt 10234753 5 [(2, 7), (3, 1), (11, 1), (2423, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr27554562397 : Nat.Prime 27554562397 :=
  pratt 27554562397 6 [(2, 2), (3, 3), (23, 1), (29, 1), (382511, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr178994437330913 : Nat.Prime 178994437330913 :=
  pratt 178994437330913 3 [(2, 5), (7, 1), (29, 1), (27554562397, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr27554562397 | norm_num)

theorem pr5782043 : Nat.Prime 5782043 :=
  pratt 5782043 2 [(2, 1), (7, 1), (19, 1), (21737, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr40157916943 : Nat.Prime 40157916943 :=
  pratt 40157916943 7 [(2, 1), (3, 1), (11, 1), (13, 1), (317, 1), (147647, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr354467647 : Nat.Prime 354467647 :=
  pratt 354467647 6 [(2, 1), (3, 2), (13, 1), (17, 1), (89107, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr105396257 : Nat.Prime 105396257 :=
  pratt 105396257 3 [(2, 5), (7, 2), (67217, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr993583919 : Nat.Prime 993583919 :=
  pratt 993583919 11 [(2, 1), (419, 1), (1185661, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1256640312935894197 : Nat.Prime 1256640312935894197 :=
  pratt 1256640312935894197 2 [(2, 2), (3, 1), (105396257, 1), (993583919, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr105396257 | exact pr993583919 | norm_num)

theorem pr2093327 : Nat.Prime 2093327 :=
  pratt 2093327 5 [(2, 1), (43, 1), (101, 1), (241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr132118240279 : Nat.Prime 132118240279 :=
  pratt 132118240279 3 [(2, 1), (3, 1), (67, 1), (157, 1), (2093327, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2093327 | norm_num)

theorem pr528472961117 : Nat.Prime 528472961117 :=
  pratt 528472961117 2 [(2, 2), (132118240279, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr132118240279 | norm_num)

theorem pr9512513300107 : Nat.Prime 9512513300107 :=
  pratt 9512513300107 5 [(2, 1), (3, 2), (528472961117, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr528472961117 | norm_num)

theorem pr38050053200429 : Nat.Prime 38050053200429 :=
  pratt 38050053200429 2 [(2, 2), (9512513300107, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr9512513300107 | norm_num)

theorem pr62236552987408368068429963694925687201329193 : Nat.Prime 62236552987408368068429963694925687201329193 :=
  pratt 62236552987408368068429963694925687201329193 7 [(2, 3), (3, 3), (17, 1), (354467647, 1), (38050053200429, 1), (1256640312935894197, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr354467647 | exact pr38050053200429 | exact pr1256640312935894197 | norm_num)

theorem pr9282862622653869672603040761419913028043671880939393307266808410177 : Nat.Prime 9282862622653869672603040761419913028043671880939393307266808410177 :=
  pratt 9282862622653869672603040761419913028043671880939393307266808410177 3 [(2, 6), (10037, 1), (5782043, 1), (40157916943, 1), (62236552987408368068429963694925687201329193, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5782043 | exact pr40157916943 | exact pr62236552987408368068429963694925687201329193 | norm_num)

theorem pr3223332232323233222322232223223222333232222332222323232232222222223222332333332232323332332332233 : Nat.Prime 3223332232323233222322232223223222333232222332222323232232222222223222332333332232323332332332233 :=
  pratt 3223332232323233222322232223223222333232222332222323232232222222223222332333332232323332332332233 3 [(2, 3), (41, 1), (577873, 1), (10234753, 1), (178994437330913, 1), (9282862622653869672603040761419913028043671880939393307266808410177, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr10234753 | exact pr178994437330913 | exact pr9282862622653869672603040761419913028043671880939393307266808410177 | norm_num)

theorem pr1046791171075987 : Nat.Prime 1046791171075987 :=
  pratt 1046791171075987 2 [(2, 1), (3, 2), (7, 1), (19, 1), (279751, 1), (1563019, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr67817412809328893783 : Nat.Prime 67817412809328893783 :=
  pratt 67817412809328893783 5 [(2, 1), (29, 1), (1117, 1), (1046791171075987, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1046791171075987 | norm_num)

theorem pr17418281 : Nat.Prime 17418281 :=
  pratt 17418281 3 [(2, 3), (5, 1), (11, 1), (31, 1), (1277, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr267309761 : Nat.Prime 267309761 :=
  pratt 267309761 6 [(2, 6), (5, 1), (293, 1), (2851, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr57739442995523 : Nat.Prime 57739442995523 :=
  pratt 57739442995523 2 [(2, 1), (17, 1), (6353, 1), (267309761, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr267309761 | norm_num)

theorem pr16145659 : Nat.Prime 16145659 :=
  pratt 16145659 2 [(2, 1), (3, 2), (83, 1), (101, 1), (107, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr453091253 : Nat.Prime 453091253 :=
  pratt 453091253 2 [(2, 2), (19, 1), (67, 1), (101, 1), (881, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr142270653443 : Nat.Prime 142270653443 :=
  pratt 142270653443 2 [(2, 1), (157, 1), (453091253, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr453091253 | norm_num)

theorem pr776797767798781 : Nat.Prime 776797767798781 :=
  pratt 776797767798781 10 [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (142270653443, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr142270653443 | norm_num)

theorem pr31501590751442959348609693 : Nat.Prime 31501590751442959348609693 :=
  pratt 31501590751442959348609693 2 [(2, 2), (3, 2), (1511, 1), (745517, 1), (776797767798781, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr776797767798781 | norm_num)

theorem pr39743299943140233580259716685864034890923 : Nat.Prime 39743299943140233580259716685864034890923 :=
  pratt 39743299943140233580259716685864034890923 2 [(2, 1), (3, 1), (499, 1), (26099, 1), (16145659, 1), (31501590751442959348609693, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr16145659 | exact pr31501590751442959348609693 | norm_num)

theorem pr40935598941434440587667508186439955937650691 : Nat.Prime 40935598941434440587667508186439955937650691 :=
  pratt 40935598941434440587667508186439955937650691 2 [(2, 1), (5, 1), (103, 1), (39743299943140233580259716685864034890923, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr39743299943140233580259716685864034890923 | norm_num)

theorem pr25936990384256034606317130044901196998032067648021304026060669872791 : Nat.Prime 25936990384256034606317130044901196998032067648021304026060669872791 :=
  pratt 25936990384256034606317130044901196998032067648021304026060669872791 3 [(2, 1), (3, 2), (5, 1), (7, 1), (17418281, 1), (57739442995523, 1), (40935598941434440587667508186439955937650691, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr17418281 | exact pr57739442995523 | exact pr40935598941434440587667508186439955937650691 | norm_num)

theorem pr32232222223332233323223323233333223323332232333322332323232223233323323322223332332332322323223223 : Nat.Prime 32232222223332233323223323233333223323332232333322332323232223233323323322223332332332322323223223 :=
  pratt 32232222223332233323223323233333223323332232333322332323232223233323323322223332332332322323223223 5 [(2, 1), (29, 1), (223, 1), (829, 1), (1709, 1), (67817412809328893783, 1), (25936990384256034606317130044901196998032067648021304026060669872791, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr67817412809328893783 | exact pr25936990384256034606317130044901196998032067648021304026060669872791 | norm_num)

theorem pr266536247 : Nat.Prime 266536247 :=
  pratt 266536247 5 [(2, 1), (3539, 1), (37657, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr13326812351 : Nat.Prime 13326812351 :=
  pratt 13326812351 13 [(2, 1), (5, 2), (266536247, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr266536247 | norm_num)

theorem pr37035767340953 : Nat.Prime 37035767340953 :=
  pratt 37035767340953 3 [(2, 3), (101, 1), (55441, 1), (826759, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6184393 : Nat.Prime 6184393 :=
  pratt 6184393 5 [(2, 3), (3, 1), (127, 1), (2029, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr581332943 : Nat.Prime 581332943 :=
  pratt 581332943 5 [(2, 1), (47, 1), (6184393, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr6184393 | norm_num)

theorem pr3873829 : Nat.Prime 3873829 :=
  pratt 3873829 2 [(2, 2), (3, 1), (7, 1), (107, 1), (431, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr15837821 : Nat.Prime 15837821 :=
  pratt 15837821 3 [(2, 2), (5, 1), (791891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr31675643 : Nat.Prime 31675643 :=
  pratt 31675643 2 [(2, 1), (15837821, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr15837821 | norm_num)

theorem pr190053859 : Nat.Prime 190053859 :=
  pratt 190053859 3 [(2, 1), (3, 1), (31675643, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr31675643 | norm_num)

theorem pr4576841 : Nat.Prime 4576841 :=
  pratt 4576841 7 [(2, 3), (5, 1), (31, 1), (3691, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5272520833 : Nat.Prime 5272520833 :=
  pratt 5272520833 17 [(2, 7), (3, 2), (4576841, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4576841 | norm_num)

theorem pr442891749973 : Nat.Prime 442891749973 :=
  pratt 442891749973 5 [(2, 2), (3, 1), (7, 1), (5272520833, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr5272520833 | norm_num)

theorem pr331031608440084490844827 : Nat.Prime 331031608440084490844827 :=
  pratt 331031608440084490844827 2 [(2, 1), (3, 2), (307, 1), (971, 1), (139297, 1), (442891749973, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr442891749973 | norm_num)

theorem pr72176004059080168737541601439013075870090560874875805081 : Nat.Prime 72176004059080168737541601439013075870090560874875805081 :=
  pratt 72176004059080168737541601439013075870090560874875805081 17 [(2, 3), (3, 2), (5, 1), (7, 1), (29, 1), (137, 1), (229, 1), (6449, 1), (20029, 1), (3873829, 1), (190053859, 1), (331031608440084490844827, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3873829 | exact pr190053859 | exact pr331031608440084490844827 | norm_num)

theorem pr232323333232333232322223332333222232223222222323323232333222222332232233333332222332232223333332333 : Nat.Prime 232323333232333232322223332333222232223222222323323232333222222332232233333332222332232223333332333 :=
  pratt 232323333232333232322223332333222232223222222323323232333222222332232233333332222332232223333332333 2 [(2, 2), (37, 1), (47, 1), (457, 1), (3529, 1), (581332943, 1), (13326812351, 1), (37035767340953, 1), (72176004059080168737541601439013075870090560874875805081, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr581332943 | exact pr13326812351 | exact pr37035767340953 | exact pr72176004059080168737541601439013075870090560874875805081 | norm_num)

theorem pr102420781 : Nat.Prime 102420781 :=
  pratt 102420781 2 [(2, 2), (3, 1), (5, 1), (7, 2), (11, 1), (3167, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr14237221 : Nat.Prime 14237221 :=
  pratt 14237221 2 [(2, 2), (3, 1), (5, 1), (237287, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr108765728179103 : Nat.Prime 108765728179103 :=
  pratt 108765728179103 5 [(2, 1), (733, 1), (71741, 1), (1034167, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1700590063 : Nat.Prime 1700590063 :=
  pratt 1700590063 3 [(2, 1), (3, 1), (5237, 1), (54121, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr203768863226529440783 : Nat.Prime 203768863226529440783 :=
  pratt 203768863226529440783 5 [(2, 1), (37, 1), (97, 1), (3217, 1), (5189, 1), (1700590063, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1700590063 | norm_num)

theorem pr657765602572501783 : Nat.Prime 657765602572501783 :=
  pratt 657765602572501783 3 [(2, 1), (3, 2), (43, 1), (89, 1), (239, 1), (293, 1), (4021, 1), (33911, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr37426121 : Nat.Prime 37426121 :=
  pratt 37426121 6 [(2, 3), (5, 1), (935653, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr299408969 : Nat.Prime 299408969 :=
  pratt 299408969 3 [(2, 3), (37426121, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr37426121 | norm_num)

theorem pr3303679455585909683 : Nat.Prime 3303679455585909683 :=
  pratt 3303679455585909683 2 [(2, 1), (8699, 1), (634211, 1), (299408969, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr299408969 | norm_num)

theorem pr23655990727608675792672157524967247972744167 : Nat.Prime 23655990727608675792672157524967247972744167 :=
  pratt 23655990727608675792672157524967247972744167 3 [(2, 1), (3, 2), (53, 1), (11411, 1), (657765602572501783, 1), (3303679455585909683, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr657765602572501783 | exact pr3303679455585909683 | norm_num)

theorem pr2222233222222322233233333232223233322322322233233223232232333323332332222223332333222233223323332323 : Nat.Prime 2222233222222322233233333232223233322322322233233223232232333323332332222223332333222233223323332323 :=
  pratt 2222233222222322233233333232223233322322322233233223232232333323332332222223332333222233223323332323 2 [(2, 1), (19, 1), (76493, 1), (14237221, 1), (102420781, 1), (108765728179103, 1), (203768863226529440783, 1), (23655990727608675792672157524967247972744167, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr14237221 | exact pr102420781 | exact pr108765728179103 | exact pr203768863226529440783 | exact pr23655990727608675792672157524967247972744167 | norm_num)

theorem OMA.solution : OMA.R_oeis_a036937_R1.H1 := by
  intro n _ hn
  interval_cases n
  · exact ⟨2, pr2, by decide +kernel⟩
  · exact ⟨23, pr23, by decide +kernel⟩
  · exact ⟨223, pr223, by decide +kernel⟩
  · exact ⟨2333, pr2333, by decide +kernel⟩
  · exact ⟨23333, pr23333, by decide +kernel⟩
  · exact ⟨222323, pr222323, by decide +kernel⟩
  · exact ⟨2222333, pr2222333, by decide +kernel⟩
  · exact ⟨22222223, pr22222223, by decide +kernel⟩
  · exact ⟨222323333, pr222323333, by decide +kernel⟩
  · exact ⟨2222232323, pr2222232323, by decide +kernel⟩
  · exact ⟨22222222223, pr22222222223, by decide +kernel⟩
  · exact ⟨222222333323, pr222222333323, by decide +kernel⟩
  · exact ⟨2222222222323, pr2222222222323, by decide +kernel⟩
  · exact ⟨22222222223323, pr22222222223323, by decide +kernel⟩
  · exact ⟨222222222332233, pr222222222332233, by decide +kernel⟩
  · exact ⟨2222222222323223, pr2222222222323223, by decide +kernel⟩
  · exact ⟨22322332222223333, pr22322332222223333, by decide +kernel⟩
  · exact ⟨322222232333332333, pr322222232333332333, by decide +kernel⟩
  · exact ⟨3332222323322232323, pr3332222323322232323, by decide +kernel⟩
  · exact ⟨22232233222323222233, pr22232233222323222233, by decide +kernel⟩
  · exact ⟨323332223223223232323, pr323332223223223232323, by decide +kernel⟩
  · exact ⟨3223323322322223323233, pr3223323322322223323233, by decide +kernel⟩
  · exact ⟨32323323323233323332333, pr32323323323233323332333, by decide +kernel⟩
  · exact ⟨233332232333223322332223, pr233332232333223322332223, by decide +kernel⟩
  · exact ⟨2223222322223223232333333, pr2223222322223223232333333, by decide +kernel⟩
  · exact ⟨23222323223323332223232323, pr23222323223323332223232323, by decide +kernel⟩
  · exact ⟨222233332332233322222232333, pr222233332332233322222232333, by decide +kernel⟩
  · exact ⟨2333232233232322233333233233, pr2333232233232322233333233233, by decide +kernel⟩
  · exact ⟨23222233333223323332223333333, pr23222233333223323332223333333, by decide +kernel⟩
  · exact ⟨222333332322223233333323232223, pr222333332322223233333323232223, by decide +kernel⟩
  · exact ⟨2223233323222322222232232332223, pr2223233323222322222232232332223, by decide +kernel⟩
  · exact ⟨32222222332322233323333323322223, pr32222222332322233323333323322223, by decide +kernel⟩
  · exact ⟨322233333333323322223323223232323, pr322233333333323322223323223232323, by decide +kernel⟩
  · exact ⟨3332322233332332323323323223322233, pr3332322233332332323323323223322233, by decide +kernel⟩
  · exact ⟨23232222332233332232332222233223223, pr23232222332233332232332222233223223, by decide +kernel⟩
  · exact ⟨323232333232333233333322322233232333, pr323232333232333233333322322233232333, by decide +kernel⟩
  · exact ⟨3323323322323333222233233333332222223, pr3323323322323333222233233333332222223, by decide +kernel⟩
  · exact ⟨23333223232332233233223332322222323333, pr23333223232332233233223332322222323333, by decide +kernel⟩
  · exact ⟨322233222323323232333333223322332333233, pr322233222323323232333333223322332333233, by decide +kernel⟩
  · exact ⟨2232332323222222323232322232232233232333, pr2232332323222222323232322232232233232333, by decide +kernel⟩
  · exact ⟨33222223233323232332322233332333223322233, pr33222223233323232332322233332333223322233, by decide +kernel⟩
  · exact ⟨323323232332332223323222223233323232323333, pr323323232332332223323222223233323232323333, by decide +kernel⟩
  · exact ⟨2323323232322322222333332333333322332232323, pr2323323232322322222333332333333322332232323, by decide +kernel⟩
  · exact ⟨22333333333223332323333233232233222223222233, pr22333333333223332323333233232233222223222233, by decide +kernel⟩
  · exact ⟨332232323322332222223333233223233333333223233, pr332232323322332222223333233223233333333223233, by decide +kernel⟩
  · exact ⟨2322332333232323222232333223332223332332333323, pr2322332333232323222232333223332223332332333323, by decide +kernel⟩
  · exact ⟨33232332223323232222332333322222333322332223233, pr33232332223323232222332333322222333322332223233, by decide +kernel⟩
  · exact ⟨222233323222322323333333222222332232333333222223, pr222233323222322323333333222222332232333333222223, by decide +kernel⟩
  · exact ⟨2232233233222222223333322332233222332323323232233, pr2232233233222222223333322332233222332323323232233, by decide +kernel⟩
  · exact ⟨23322322322233332333323222322223322333222232222223, pr23322322322233332333323222322223322333222232222223, by decide +kernel⟩
  · exact ⟨232332333323233232233232323232233332333323332322233, pr232332333323233232233232323232233332333323332322233, by decide +kernel⟩
  · exact ⟨2323323222233333222333323223222323222333323332222233, pr2323323222233333222333323223222323222333323332222233, by decide +kernel⟩
  · exact ⟨22333323233223332323323322333322332333223333333322233, pr22333323233223332323323322333322332333223333333322233, by decide +kernel⟩
  · exact ⟨232323232223322333323222333333223223232323332323322223, pr232323232223322333323222333333223223232323332323322223, by decide +kernel⟩
  · exact ⟨3323322232332232222322333223322322233323323323223222323, pr3323322232332232222322333223322322233323323323223222323, by decide +kernel⟩
  · exact ⟨22223223222322322232333322232333322323232232333222233323, pr22223223222322322232333322232333322323232232333222233323, by decide +kernel⟩
  · exact ⟨223332333222322322332233322333223223333322323233323223323, pr223332333222322322332233322333223223333322323233323223323, by decide +kernel⟩
  · exact ⟨2323333323233333333322223322323222223223323323322332323233, pr2323333323233333333322223322323222223223323323322332323233, by decide +kernel⟩
  · exact ⟨32233323333222332232223323333332222333322233222223322323323, pr32233323333222332232223323333332222333322233222223322323323, by decide +kernel⟩
  · exact ⟨223233233233222233323323233222223222233223322333333233333333, pr223233233233222233323323233222223222233223322333333233333333, by decide +kernel⟩
  · exact ⟨3233332332322222333333323223232332322333232232232332333323223, pr3233332332322222333333323223232332322333232232232332333323223, by decide +kernel⟩
  · exact ⟨22332332322223322332323223323233232322222322323322223223323323, pr22332332322223322332323223323233232322222322323322223223323323, by decide +kernel⟩
  · exact ⟨233322333323333333222233323222223223232333222223333222322232323, pr233322333323333333222233323222223223232333222223333222322232323, by decide +kernel⟩
  · exact ⟨3333323332332222232233232223232322222222333333332233222332232333, pr3333323332332222232233232223232322222222333333332233222332232333, by decide +kernel⟩
  · exact ⟨32322223322223333233323333233223332332332233333322232232332322233, pr32322223322223333233323333233223332332332233333322232232332322233, by decide +kernel⟩
  · exact ⟨323222322333233322222222323323333332233222223332322323323222323323, pr323222322333233322222222323323333332233222223332322323323222323323, by decide +kernel⟩
  · exact ⟨3222222223223223332233222333233322333222332323323333232223333332323, pr3222222223223223332233222333233322333222332323323333232223333332323, by decide +kernel⟩
  · exact ⟨22233233322323222322322322222332322333222233323333333233222323332323, pr22233233322323222322322322222332322333222233323333333233222323332323, by decide +kernel⟩
  · exact ⟨333232222232323332322332223323223233332233232333333233233223233332333, pr333232222232323332322332223323223233332233232333333233233223233332333, by decide +kernel⟩
  · exact ⟨3223322322323223233332323332233323232222333223323332223233333222232333, pr3223322322323223233332323332233323232222333223323332223233333222232333, by decide +kernel⟩
  · exact ⟨23333322332323322323333232233232323323323322223222333222333333222233323, pr23333322332323322323333232233232323323323322223222333222333333222233323, by decide +kernel⟩
  · exact ⟨332233333232333233333322322232233322223333333332323333233332233333333233, pr332233333232333233333322322232233322223333333332323333233332233333333233, by decide +kernel⟩
  · exact ⟨3322233332223233232222322332333323232233232233232223323223232232222222323, pr3322233332223233232222322332333323232233232233232223323223232232222222323, by decide +kernel⟩
  · exact ⟨32232222232323333323322332322233333233322322232223222322232332322323232223, pr32232222232323333323322332322233333233322322232223222322232332322323232223, by decide +kernel⟩
  · exact ⟨333322222222233323323232323222322222232223232332332333333333323323222233323, pr333322222222233323323232323222322222232223232332332333333333323323222233323, by decide +kernel⟩
  · exact ⟨3233233232233333232223322232222322232222232332233333222323333332223323323223, pr3233233232233333232223322232222322232222232332233333222323333332223323323223, by decide +kernel⟩
  · exact ⟨33322232222333222333222322323232323333223322232222233323332222223223332322223, pr33322232222333222333222322323232323333223322232222233323332222223223332322223, by decide +kernel⟩
  · exact ⟨232222232222233233223322223223233333223222322323233223332223332233222222233333, pr232222232222233233223322223223233333223222322323233223332223332233222222233333, by decide +kernel⟩
  · exact ⟨3233233233323332332333232233323222323332232333223322222232232233232332233323233, pr3233233233323332332333232233323222323332232333223322222232232233232332233323233, by decide +kernel⟩
  · exact ⟨23222222232332332232232323222223232223223222322332222322232232223322223233222333, pr23222222232332332232232323222223232223223222322332222322232232223322223233222333, by decide +kernel⟩
  · exact ⟨233233333323332222222223223333332332323333332223322223322332233332333323332223323, pr233233333323332222222223223333332332323333332223322223322332233332333323332223323, by decide +kernel⟩
  · exact ⟨3233333322232223322233223222223222223233322222323233333233222332233223323233322233, pr3233333322232223322233223222223222223233322222323233333233222332233223323233322233, by decide +kernel⟩
  · exact ⟨33323333232233323233323322322222323332232332233223333223322233332323322323232222233, pr33323333232233323233323322322222323332232332233223333223322233332323322323232222233, by decide +kernel⟩
  · exact ⟨233222322323332222332333333323333223232232232233223222333323332223332233223223232223, pr233222322323332222332333333323333223232232232233223222333323332223332233223223232223, by decide +kernel⟩
  · exact ⟨3222333323222333323222233233322233233233322223323232332233222323333332323232232233223, pr3222333323222333323222233233322233233233322223323232332233222323333332323232232233223, by decide +kernel⟩
  · exact ⟨32323223222232222332322323222322323323323223323322333333232232322233332233323232222333, pr32323223222232222332322323222322323323323223323322333333232232322233332233323232222333, by decide +kernel⟩
  · exact ⟨322232222323223223222322333222222323233232323232332222332332322232332223223323222233333, pr322232222323223223222322333222222323233232323232332222332332322232332223223323222233333, by decide +kernel⟩
  · exact ⟨2322322322322233233323233333223233322332233333333322233223332323333332332332233232223223, pr2322322322322233233323233333223233322332233333333322233223332323333332332332233232223223, by decide +kernel⟩
  · exact ⟨32333333223332322223222232223323223232332222322323333333222233323233232332322233232232323, pr32333333223332322223222232223323223232332222322323333333222233323233232332322233232232323, by decide +kernel⟩
  · exact ⟨222222232222323322223323333223222323332333233223232323323223233323322222232332223332322233, pr222222232222323322223323333223222323332333233223232323323223233323322222232332223332322233, by decide +kernel⟩
  · exact ⟨3233232233333323322322332232232332232222333333323223222323322323233232332322223232232232333, pr3233232233333323322322332232232332232222333333323223222323322323233232332322223232232232333, by decide +kernel⟩
  · exact ⟨32332333233232233322232323322322332233322322222232333223333222233332322333333223222323322233, pr32332333233232233322232323322322332233322322222232333223333222233332322333333223222323322233, by decide +kernel⟩
  · exact ⟨232332233222332232223333233222223222332332232232333333323332333322333322322332232233222233233, pr232332233222332232223333233222223222332332232232333333323332333322333322322332232233222233233, by decide +kernel⟩
  · exact ⟨3323233222232223332222223222323323223233233322233222323223323232322332233322222323233222232333, pr3323233222232223332222223222323323223233233322233222323223323232322332233322222323233222232333, by decide +kernel⟩
  · exact ⟨22223222233322233333232323322333323223323323233322332322233333322332232232222332232223232222223, pr22223222233322233333232323322333323223323323233322332322233333322332232232222332232223232222223, by decide +kernel⟩
  · exact ⟨232323223333233232223232323333223222333322233223323233232322333223233322332232222222322322232323, pr232323223333233232223232323333223222333322233223323233232322333223233322332232222222322322232323, by decide +kernel⟩
  · exact ⟨3223332232323233222322232223223222333232222332222323232232222222223222332333332232323332332332233, pr3223332232323233222322232223223222333232222332222323232232222222223222332333332232323332332332233, by decide +kernel⟩
  · exact ⟨32232222223332233323223323233333223323332232333322332323232223233323323322223332332332322323223223, pr32232222223332233323223323233333223323332232333322332323232223233323323322223332332332322323223223, by decide +kernel⟩
  · exact ⟨232323333232333232322223332333222232223222222323323232333222222332232233333332222332232223333332333, pr232323333232333232322223332333222232223222222323323232333222222332232233333332222332232223333332333, by decide +kernel⟩
  · exact ⟨2222233222222322233233333232223233322322322233233223232232333323332332222223332333222233223323332323, pr2222233222222322233233333232223233322322322233233223232232333323332332222223332333222233223323332323, by decide +kernel⟩
