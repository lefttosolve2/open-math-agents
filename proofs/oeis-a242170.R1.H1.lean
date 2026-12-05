import OMAReductions.R_oeis_a242170_R1

/-!
# Primitive prime divisors of central trinomial coefficients through index 100

Credit: @Lootheo

The witnesses come from https://oeis.org/A242170/b242170.txt. Every value,
primality certificate, divisibility, and exclusion of earlier positive indices
is checked by the Lean kernel. This proves only the finite step, not the
infinite conjecture. The Lucas verifier follows our earlier Fortunate-number
certificate (https://github.com/lefttosolve2/open-math-agents/pull/193067).
-/

namespace TrinomialCertificate


def modpow (a n p : ℕ) : ℕ :=
  if h : n = 0 then 1 % p else
    let b := modpow a (n / 2) p
    if n % 2 = 0 then (b * b) % p else (b * b * a) % p
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem modpow_spec (a n p : ℕ) : (modpow a n p : ZMod p) = (a : ZMod p)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [modpow]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, dite_false]
      have hi := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      split_ifs with he
      · simp only [ZMod.natCast_mod, Nat.cast_mul, hi, ← pow_add]
        congr 1
        omega
      · simp only [ZMod.natCast_mod, Nat.cast_mul, hi, ← pow_add]
        rw [← pow_succ]
        congr 1
        omega

theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ r ∈ L, r.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => simpa using hq.not_dvd_one hd
  | cons r L ih =>
    simp only [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have he := (hp r (by simp)).eq_one_or_self_of_dvd q hd
      have : q = r := he.resolve_left hq.ne_one
      simp [this]
    · exact List.mem_cons_of_mem r (ih (fun t ht => hp t (by simp [ht])) hd)

theorem prime_certificate (p a : ℕ) (L : List ℕ) (hp : 1 < p)
    (hL : ∀ r ∈ L, r.Prime) (hprod : L.prod = p - 1)
    (ha : modpow a (p - 1) p = 1)
    (ht : ∀ q ∈ L, modpow a ((p - 1) / q) p % p ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← modpow_spec, ha, Nat.cast_one]
  · intro q hq hd he
    have hm := prime_mem_of_dvd_prod hq L hL (hprod ▸ hd)
    apply ht q hm
    rw [← modpow_spec] at he
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hp] using hv

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

private theorem prime_89 : Nat.Prime 89 := by decide +kernel

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

private theorem prime_101 : Nat.Prime 101 := by decide +kernel

private theorem prime_107 : Nat.Prime 107 := by decide +kernel

private theorem prime_109 : Nat.Prime 109 := by decide +kernel

private theorem prime_113 : Nat.Prime 113 := by decide +kernel

private theorem prime_127 : Nat.Prime 127 := by decide +kernel

private theorem prime_131 : Nat.Prime 131 := by decide +kernel

private theorem prime_137 : Nat.Prime 137 := by decide +kernel

private theorem prime_139 : Nat.Prime 139 := by decide +kernel

private theorem prime_149 : Nat.Prime 149 := by decide +kernel

private theorem prime_151 : Nat.Prime 151 := by decide +kernel

private theorem prime_157 : Nat.Prime 157 := by decide +kernel

private theorem prime_163 : Nat.Prime 163 := by decide +kernel

private theorem prime_173 : Nat.Prime 173 := by decide +kernel

private theorem prime_179 : Nat.Prime 179 := by decide +kernel

private theorem prime_181 : Nat.Prime 181 := by decide +kernel

private theorem prime_191 : Nat.Prime 191 := by decide +kernel

private theorem prime_193 : Nat.Prime 193 := by decide +kernel

private theorem prime_199 : Nat.Prime 199 := by decide +kernel

private theorem prime_229 : Nat.Prime 229 := by decide +kernel

private theorem prime_233 : Nat.Prime 233 := by decide +kernel

private theorem prime_251 : Nat.Prime 251 := by decide +kernel

private theorem prime_257 : Nat.Prime 257 := by decide +kernel

private theorem prime_263 : Nat.Prime 263 := by decide +kernel

private theorem prime_269 : Nat.Prime 269 := by decide +kernel

private theorem prime_271 : Nat.Prime 271 := by decide +kernel

private theorem prime_277 : Nat.Prime 277 := by decide +kernel

private theorem prime_281 : Nat.Prime 281 := by decide +kernel

private theorem prime_283 : Nat.Prime 283 := by decide +kernel

private theorem prime_293 : Nat.Prime 293 := by decide +kernel

private theorem prime_307 : Nat.Prime 307 := by decide +kernel

private theorem prime_331 : Nat.Prime 331 := by decide +kernel

private theorem prime_347 : Nat.Prime 347 := by decide +kernel

private theorem prime_383 : Nat.Prime 383 := by decide +kernel

private theorem prime_397 : Nat.Prime 397 := by decide +kernel

private theorem prime_401 : Nat.Prime 401 := by decide +kernel

private theorem prime_409 : Nat.Prime 409 := by decide +kernel

private theorem prime_419 : Nat.Prime 419 := by decide +kernel

private theorem prime_443 : Nat.Prime 443 := by decide +kernel

private theorem prime_457 : Nat.Prime 457 := by decide +kernel

private theorem prime_467 : Nat.Prime 467 := by decide +kernel

private theorem prime_487 : Nat.Prime 487 := by decide +kernel

private theorem prime_503 : Nat.Prime 503 := by decide +kernel

private theorem prime_509 : Nat.Prime 509 := by decide +kernel

private theorem prime_521 : Nat.Prime 521 := by decide +kernel

private theorem prime_541 : Nat.Prime 541 := by decide +kernel

private theorem prime_563 : Nat.Prime 563 := by decide +kernel

private theorem prime_569 : Nat.Prime 569 := by decide +kernel

private theorem prime_607 : Nat.Prime 607 := by decide +kernel

private theorem prime_613 : Nat.Prime 613 := by decide +kernel

private theorem prime_673 : Nat.Prime 673 := by decide +kernel

private theorem prime_691 : Nat.Prime 691 := by decide +kernel

private theorem prime_701 : Nat.Prime 701 := by decide +kernel

private theorem prime_709 : Nat.Prime 709 := by decide +kernel

private theorem prime_719 : Nat.Prime 719 := by decide +kernel

private theorem prime_739 : Nat.Prime 739 := by decide +kernel

private theorem prime_761 : Nat.Prime 761 := by decide +kernel

private theorem prime_811 : Nat.Prime 811 := by decide +kernel

private theorem prime_829 : Nat.Prime 829 := by decide +kernel

private theorem prime_853 : Nat.Prime 853 := by decide +kernel

private theorem prime_857 : Nat.Prime 857 := by decide +kernel

private theorem prime_907 : Nat.Prime 907 := by decide +kernel

private theorem prime_919 : Nat.Prime 919 := by decide +kernel

private theorem prime_937 : Nat.Prime 937 := by decide +kernel

private theorem prime_947 : Nat.Prime 947 := by decide +kernel

private theorem prime_953 : Nat.Prime 953 := by decide +kernel

private theorem prime_967 : Nat.Prime 967 := by decide +kernel

private theorem prime_983 : Nat.Prime 983 := by decide +kernel

private theorem prime_1117 : Nat.Prime 1117 := by
  apply prime_certificate 1117 2 [2, 2, 3, 3, 31] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1229 : Nat.Prime 1229 := by
  apply prime_certificate 1229 2 [2, 2, 307] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_307
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1279 : Nat.Prime 1279 := by
  apply prime_certificate 1279 3 [2, 3, 3, 71] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_71
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1451 : Nat.Prime 1451 := by
  apply prime_certificate 1451 2 [2, 5, 5, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1483 : Nat.Prime 1483 := by
  apply prime_certificate 1483 2 [2, 3, 13, 19] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_19
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1523 : Nat.Prime 1523 := by
  apply prime_certificate 1523 2 [2, 761] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_761
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_1559 : Nat.Prime 1559 := by
  apply prime_certificate 1559 19 [2, 19, 41] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_41
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1693 : Nat.Prime 1693 := by
  apply prime_certificate 1693 2 [2, 2, 3, 3, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1861 : Nat.Prime 1861 := by
  apply prime_certificate 1861 2 [2, 2, 3, 5, 31] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_31
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1907 : Nat.Prime 1907 := by
  apply prime_certificate 1907 2 [2, 953] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_953
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2113 : Nat.Prime 2113 := by
  apply prime_certificate 2113 5 [2, 2, 2, 2, 2, 2, 3, 11] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2347 : Nat.Prime 2347 := by
  apply prime_certificate 2347 3 [2, 3, 17, 23] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_23
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2383 : Nat.Prime 2383 := by
  apply prime_certificate 2383 5 [2, 3, 397] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_397
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2423 : Nat.Prime 2423 := by
  apply prime_certificate 2423 5 [2, 7, 173] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_173
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2459 : Nat.Prime 2459 := by
  apply prime_certificate 2459 2 [2, 1229] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1229
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2531 : Nat.Prime 2531 := by
  apply prime_certificate 2531 2 [2, 5, 11, 23] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_23
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2621 : Nat.Prime 2621 := by
  apply prime_certificate 2621 2 [2, 2, 5, 131] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_131
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2659 : Nat.Prime 2659 := by
  apply prime_certificate 2659 2 [2, 3, 443] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_443
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2749 : Nat.Prime 2749 := by
  apply prime_certificate 2749 6 [2, 2, 3, 229] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_229
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2837 : Nat.Prime 2837 := by
  apply prime_certificate 2837 2 [2, 2, 709] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_709
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2917 : Nat.Prime 2917 := by
  apply prime_certificate 2917 5 [2, 2, 3, 3, 3, 3, 3, 3] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3119 : Nat.Prime 3119 := by
  apply prime_certificate 3119 7 [2, 1559] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1559
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_3251 : Nat.Prime 3251 := by
  apply prime_certificate 3251 6 [2, 5, 5, 5, 13] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3299 : Nat.Prime 3299 := by
  apply prime_certificate 3299 2 [2, 17, 97] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_97
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_3331 : Nat.Prime 3331 := by
  apply prime_certificate 3331 3 [2, 3, 3, 5, 37] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_37
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3389 : Nat.Prime 3389 := by
  apply prime_certificate 3389 3 [2, 2, 7, 11, 11] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_11
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3769 : Nat.Prime 3769 := by
  apply prime_certificate 3769 7 [2, 2, 2, 3, 157] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_157
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3823 : Nat.Prime 3823 := by
  apply prime_certificate 3823 3 [2, 3, 7, 7, 13] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4003 : Nat.Prime 4003 := by
  apply prime_certificate 4003 2 [2, 3, 23, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4871 : Nat.Prime 4871 := by
  apply prime_certificate 4871 11 [2, 5, 487] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_487
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4919 : Nat.Prime 4919 := by
  apply prime_certificate 4919 13 [2, 2459] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_2459
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_5003 : Nat.Prime 5003 := by
  apply prime_certificate 5003 2 [2, 41, 61] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_61
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_5167 : Nat.Prime 5167 := by
  apply prime_certificate 5167 6 [2, 3, 3, 7, 41] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_41
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5437 : Nat.Prime 5437 := by
  apply prime_certificate 5437 5 [2, 2, 3, 3, 151] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_151
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5501 : Nat.Prime 5501 := by
  apply prime_certificate 5501 2 [2, 2, 5, 5, 5, 11] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5801 : Nat.Prime 5801 := by
  apply prime_certificate 5801 3 [2, 2, 2, 5, 5, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6131 : Nat.Prime 6131 := by
  apply prime_certificate 6131 2 [2, 5, 613] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_613
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_6301 : Nat.Prime 6301 := by
  apply prime_certificate 6301 10 [2, 2, 3, 3, 5, 5, 7] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6673 : Nat.Prime 6673 := by
  apply prime_certificate 6673 5 [2, 2, 2, 2, 3, 139] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_139
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6997 : Nat.Prime 6997 := by
  apply prime_certificate 6997 5 [2, 2, 3, 11, 53] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_53
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_8431 : Nat.Prime 8431 := by
  apply prime_certificate 8431 3 [2, 3, 5, 281] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_281
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9103 : Nat.Prime 9103 := by
  apply prime_certificate 9103 6 [2, 3, 37, 41] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_41
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9539 : Nat.Prime 9539 := by
  apply prime_certificate 9539 2 [2, 19, 251] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_251
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_9689 : Nat.Prime 9689 := by
  apply prime_certificate 9689 3 [2, 2, 2, 7, 173] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_173
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9739 : Nat.Prime 9739 := by
  apply prime_certificate 9739 3 [2, 3, 3, 541] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_541
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9743 : Nat.Prime 9743 := by
  apply prime_certificate 9743 5 [2, 4871] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_4871
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_10061 : Nat.Prime 10061 := by
  apply prime_certificate 10061 3 [2, 2, 5, 503] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_503
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11071 : Nat.Prime 11071 := by
  apply prime_certificate 11071 3 [2, 3, 3, 3, 5, 41] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_41
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11311 : Nat.Prime 11311 := by
  apply prime_certificate 11311 3 [2, 3, 5, 13, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11443 : Nat.Prime 11443 := by
  apply prime_certificate 11443 2 [2, 3, 1907] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1907
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_11677 : Nat.Prime 11677 := by
  apply prime_certificate 11677 2 [2, 2, 3, 7, 139] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_139
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_12041 : Nat.Prime 12041 := by
  apply prime_certificate 12041 3 [2, 2, 2, 5, 7, 43] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_43
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14083 : Nat.Prime 14083 := by
  apply prime_certificate 14083 3 [2, 3, 2347] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2347
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_15427 : Nat.Prime 15427 := by
  apply prime_certificate 15427 2 [2, 3, 3, 857] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_857
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_15901 : Nat.Prime 15901 := by
  apply prime_certificate 15901 10 [2, 2, 3, 5, 5, 53] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_53
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_16921 : Nat.Prime 16921 := by
  apply prime_certificate 16921 17 [2, 2, 2, 3, 3, 5, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_18757 : Nat.Prime 18757 := by
  apply prime_certificate 18757 2 [2, 2, 3, 3, 521] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_521
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20123 : Nat.Prime 20123 := by
  apply prime_certificate 20123 2 [2, 10061] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_10061
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_20161 : Nat.Prime 20161 := by
  apply prime_certificate 20161 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20249 : Nat.Prime 20249 := by
  apply prime_certificate 20249 3 [2, 2, 2, 2531] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2531
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21701 : Nat.Prime 21701 := by
  apply prime_certificate 21701 2 [2, 2, 5, 5, 7, 31] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21839 : Nat.Prime 21839 := by
  apply prime_certificate 21839 11 [2, 61, 179] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_179
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_22699 : Nat.Prime 22699 := by
  apply prime_certificate 22699 12 [2, 3, 3, 13, 97] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_97
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_23209 : Nat.Prime 23209 := by
  apply prime_certificate 23209 31 [2, 2, 2, 3, 967] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_967
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_24113 : Nat.Prime 24113 := by
  apply prime_certificate 24113 3 [2, 2, 2, 2, 11, 137] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_137
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_25033 : Nat.Prime 25033 := by
  apply prime_certificate 25033 5 [2, 2, 2, 3, 7, 149] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_149
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_26393 : Nat.Prime 26393 := by
  apply prime_certificate 26393 3 [2, 2, 2, 3299] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3299
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_26693 : Nat.Prime 26693 := by
  apply prime_certificate 26693 2 [2, 2, 6673] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_6673
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_28409 : Nat.Prime 28409 := by
  apply prime_certificate 28409 3 [2, 2, 2, 53, 67] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_53
    · exact prime_67
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_31277 : Nat.Prime 31277 := by
  apply prime_certificate 31277 2 [2, 2, 7, 1117] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1117
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_36191 : Nat.Prime 36191 := by
  apply prime_certificate 36191 7 [2, 5, 7, 11, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_37649 : Nat.Prime 37649 := by
  apply prime_certificate 37649 3 [2, 2, 2, 2, 13, 181] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_181
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39719 : Nat.Prime 39719 := by
  apply prime_certificate 39719 7 [2, 7, 2837] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_2837
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_44987 : Nat.Prime 44987 := by
  apply prime_certificate 44987 2 [2, 83, 271] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_271
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_49277 : Nat.Prime 49277 := by
  apply prime_certificate 49277 2 [2, 2, 97, 127] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_97
    · exact prime_127
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_50587 : Nat.Prime 50587 := by
  apply prime_certificate 50587 14 [2, 3, 8431] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_8431
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_52361 : Nat.Prime 52361 := by
  apply prime_certificate 52361 6 [2, 2, 2, 5, 7, 11, 17] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_56401 : Nat.Prime 56401 := by
  apply prime_certificate 56401 13 [2, 2, 2, 2, 3, 5, 5, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_64661 : Nat.Prime 64661 := by
  apply prime_certificate 64661 2 [2, 2, 5, 53, 61] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_53
    · exact prime_61
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_72383 : Nat.Prime 72383 := by
  apply prime_certificate 72383 5 [2, 36191] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_36191
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_78163 : Nat.Prime 78163 := by
  apply prime_certificate 78163 3 [2, 3, 7, 1861] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1861
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_99991 : Nat.Prime 99991 := by
  apply prime_certificate 99991 6 [2, 3, 3, 5, 11, 101] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_101
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_102409 : Nat.Prime 102409 := by
  apply prime_certificate 102409 7 [2, 2, 2, 3, 17, 251] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_251
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_119101 : Nat.Prime 119101 := by
  apply prime_certificate 119101 10 [2, 2, 3, 5, 5, 397] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_397
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_122839 : Nat.Prime 122839 := by
  apply prime_certificate 122839 3 [2, 3, 59, 347] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_347
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_131861 : Nat.Prime 131861 := by
  apply prime_certificate 131861 2 [2, 2, 5, 19, 347] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_347
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_136403 : Nat.Prime 136403 := by
  apply prime_certificate 136403 2 [2, 7, 9743] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_9743
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_169097 : Nat.Prime 169097 := by
  apply prime_certificate 169097 3 [2, 2, 2, 23, 919] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_919
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_198623 : Nat.Prime 198623 := by
  apply prime_certificate 198623 5 [2, 47, 2113] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_2113
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_201611 : Nat.Prime 201611 := by
  apply prime_certificate 201611 2 [2, 5, 20161] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_20161
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_262069 : Nat.Prime 262069 := by
  apply prime_certificate 262069 6 [2, 2, 3, 21839] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_21839
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_272807 : Nat.Prime 272807 := by
  apply prime_certificate 272807 5 [2, 136403] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_136403
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_295663 : Nat.Prime 295663 := by
  apply prime_certificate 295663 3 [2, 3, 49277] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_49277
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_300397 : Nat.Prime 300397 := by
  apply prime_certificate 300397 2 [2, 2, 3, 25033] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_25033
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_320741 : Nat.Prime 320741 := by
  apply prime_certificate 320741 2 [2, 2, 5, 7, 29, 79] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_29
    · exact prime_79
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_477031 : Nat.Prime 477031 := by
  apply prime_certificate 477031 15 [2, 3, 5, 15901] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_15901
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_507631 : Nat.Prime 507631 := by
  apply prime_certificate 507631 3 [2, 3, 5, 16921] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_16921
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_781631 : Nat.Prime 781631 := by
  apply prime_certificate 781631 7 [2, 5, 78163] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_78163
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_996311 : Nat.Prime 996311 := by
  apply prime_certificate 996311 7 [2, 5, 7, 43, 331] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_43
    · exact prime_331
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1024091 : Nat.Prime 1024091 := by
  apply prime_certificate 1024091 6 [2, 5, 102409] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_102409
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1196267 : Nat.Prime 1196267 := by
  apply prime_certificate 1196267 2 [2, 251, 2383] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_251
    · exact prime_2383
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1296973 : Nat.Prime 1296973 := by
  apply prime_certificate 1296973 7 [2, 2, 3, 3, 3, 3, 4003] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_4003
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1992623 : Nat.Prime 1992623 := by
  apply prime_certificate 1992623 5 [2, 996311] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_996311
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2165393 : Nat.Prime 2165393 := by
  apply prime_certificate 2165393 3 [2, 2, 2, 2, 17, 19, 419] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_19
    · exact prime_419
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2199803 : Nat.Prime 2199803 := by
  apply prime_certificate 2199803 2 [2, 11, 99991] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_99991
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2741119 : Nat.Prime 2741119 := by
  apply prime_certificate 2741119 3 [2, 3, 409, 1117] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_409
    · exact prime_1117
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4055461 : Nat.Prime 4055461 := by
  apply prime_certificate 4055461 6 [2, 2, 3, 5, 257, 263] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_257
    · exact prime_263
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4249807 : Nat.Prime 4249807 := by
  apply prime_certificate 4249807 3 [2, 3, 11, 19, 3389] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19
    · exact prime_3389
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4542977 : Nat.Prime 4542977 := by
  apply prime_certificate 4542977 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 467] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_467
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4645169 : Nat.Prime 4645169 := by
  apply prime_certificate 4645169 3 [2, 2, 2, 2, 11, 26393] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_26393
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7804681 : Nat.Prime 7804681 := by
  apply prime_certificate 7804681 21 [2, 2, 2, 3, 5, 13, 5003] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_5003
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7932517 : Nat.Prime 7932517 := by
  apply prime_certificate 7932517 2 [2, 2, 3, 23, 41, 701] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_41
    · exact prime_701
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11378501 : Nat.Prime 11378501 := by
  apply prime_certificate 11378501 2 [2, 2, 5, 5, 5, 7, 3251] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_3251
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13640351 : Nat.Prime 13640351 := by
  apply prime_certificate 13640351 7 [2, 5, 5, 272807] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_272807
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14432557 : Nat.Prime 14432557 := by
  apply prime_certificate 14432557 2 [2, 2, 3, 811, 1483] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_811
    · exact prime_1483
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_17626949 : Nat.Prime 17626949 := by
  apply prime_certificate 17626949 2 [2, 2, 37, 119101] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_119101
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_17666801 : Nat.Prime 17666801 := by
  apply prime_certificate 17666801 6 [2, 2, 2, 2, 5, 5, 29, 1523] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_29
    · exact prime_1523
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20696411 : Nat.Prime 20696411 := by
  apply prime_certificate 20696411 6 [2, 5, 7, 295663] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_295663
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_41931041 : Nat.Prime 41931041 := by
  apply prime_certificate 41931041 3 [2, 2, 2, 2, 2, 5, 262069] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_262069
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_42998951 : Nat.Prime 42998951 := by
  apply prime_certificate 42998951 7 [2, 5, 5, 17, 50587] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_50587
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_48732577 : Nat.Prime 48732577 := by
  apply prime_certificate 48732577 5 [2, 2, 2, 2, 2, 3, 507631] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_507631
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_52635749 : Nat.Prime 52635749 := by
  apply prime_certificate 52635749 2 [2, 2, 11, 1196267] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_1196267
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_118994597 : Nat.Prime 118994597 := by
  apply prime_certificate 118994597 2 [2, 2, 7, 4249807] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_4249807
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_130434581 : Nat.Prime 130434581 := by
  apply prime_certificate 130434581 2 [2, 2, 5, 281, 23209] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_281
    · exact prime_23209
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_141334409 : Nat.Prime 141334409 := by
  apply prime_certificate 141334409 3 [2, 2, 2, 17666801] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17666801
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_207178897 : Nat.Prime 207178897 := by
  apply prime_certificate 207178897 15 [2, 2, 2, 2, 3, 179, 24113] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_179
    · exact prime_24113
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_348635249 : Nat.Prime 348635249 := by
  apply prime_certificate 348635249 3 [2, 2, 2, 2, 13, 59, 28409] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_59
    · exact prime_28409
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_493496453 : Nat.Prime 493496453 := by
  apply prime_certificate 493496453 2 [2, 2, 6131, 20123] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_6131
    · exact prime_20123
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_624744053 : Nat.Prime 624744053 := by
  apply prime_certificate 624744053 2 [2, 2, 71, 2199803] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_71
    · exact prime_2199803
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_667293251 : Nat.Prime 667293251 := by
  apply prime_certificate 667293251 2 [2, 5, 5, 5, 13, 23, 79, 113] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_23
    · exact prime_79
    · exact prime_113
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_675602617 : Nat.Prime 675602617 := by
  apply prime_certificate 675602617 5 [2, 2, 2, 3, 13, 2165393] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_2165393
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_933978809 : Nat.Prime 933978809 := by
  apply prime_certificate 933978809 3 [2, 2, 2, 7, 7, 61, 139, 281] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_61
    · exact prime_139
    · exact prime_281
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1304394227 : Nat.Prime 1304394227 := by
  apply prime_certificate 1304394227 2 [2, 37, 17626949] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_17626949
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_6581868023 : Nat.Prime 6581868023 := by
  apply prime_certificate 6581868023 5 [2, 191, 383, 44987] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_191
    · exact prime_383
    · exact prime_44987
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7973036327 : Nat.Prime 7973036327 := by
  apply prime_certificate 7973036327 5 [2, 983, 4055461] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_983
    · exact prime_4055461
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_8649063757 : Nat.Prime 8649063757 := by
  apply prime_certificate 8649063757 2 [2, 2, 3, 3, 11071, 21701] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11071
    · exact prime_21701
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_31551555041 : Nat.Prime 31551555041 := by
  apply prime_certificate 31551555041 7 [2, 2, 2, 2, 2, 5, 19, 907, 11443] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_907
    · exact prime_11443
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_63883006907 : Nat.Prime 63883006907 := by
  apply prime_certificate 63883006907 2 [2, 83, 9689, 39719] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_9689
    · exact prime_39719
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_111622508579 : Nat.Prime 111622508579 := by
  apply prime_certificate 111622508579 2 [2, 7, 7973036327] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7973036327
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_155866867799 : Nat.Prime 155866867799 := by
  apply prime_certificate 155866867799 11 [2, 1693, 3823, 12041] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_1693
    · exact prime_3823
    · exact prime_12041
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_268449141731 : Nat.Prime 268449141731 := by
  apply prime_certificate 268449141731 2 [2, 5, 7, 11, 348635249] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_348635249
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_328668637699 : Nat.Prime 328668637699 := by
  apply prime_certificate 328668637699 2 [2, 3, 3, 37, 493496453] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_37
    · exact prime_493496453
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2062225210273 : Nat.Prime 2062225210273 := by
  apply prime_certificate 2062225210273 13 [2, 2, 2, 2, 2, 3, 23, 933978809] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_933978809
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3648489693619 : Nat.Prime 3648489693619 := by
  apply prime_certificate 3648489693619 2 [2, 3, 7, 11, 43, 67, 2741119] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_43
    · exact prime_67
    · exact prime_2741119
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_15335983944431 : Nat.Prime 15335983944431 := by
  apply prime_certificate 15335983944431 19 [2, 5, 127, 37649, 320741] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_127
    · exact prime_37649
    · exact prime_320741
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_112068998613317 : Nat.Prime 112068998613317 := by
  apply prime_certificate 112068998613317 2 [2, 2, 251, 111622508579] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_251
    · exact prime_111622508579
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1778776160687843 : Nat.Prime 1778776160687843 := by
  apply prime_certificate 1778776160687843 2 [2, 163, 829, 6581868023] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_163
    · exact prime_829
    · exact prime_6581868023
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1951263379834229 : Nat.Prime 1951263379834229 := by
  apply prime_certificate 1951263379834229 2 [2, 2, 56401, 8649063757] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_56401
    · exact prime_8649063757
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3012918405723139 : Nat.Prime 3012918405723139 := by
  apply prime_certificate 3012918405723139 3 [2, 3, 11, 89, 64661, 7932517] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_89
    · exact prime_64661
    · exact prime_7932517
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5073466546857451 : Nat.Prime 5073466546857451 := by
  apply prime_certificate 5073466546857451 3 [2, 3, 5, 5, 7, 31, 155866867799] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_155866867799
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6403924611094793 : Nat.Prime 6403924611094793 := by
  apply prime_certificate 6403924611094793 3 [2, 2, 2, 739, 9103, 118994597] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_739
    · exact prime_9103
    · exact prime_118994597
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_923472380318069459 : Nat.Prime 923472380318069459 := by
  apply prime_certificate 923472380318069459 2 [2, 67, 1559, 31277, 141334409] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_67
    · exact prime_1559
    · exact prime_31277
    · exact prime_141334409
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2110898690160384409 : Nat.Prime 2110898690160384409 := by
  apply prime_certificate 2110898690160384409 7 [2, 2, 2, 3, 5437, 781631, 20696411] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5437
    · exact prime_781631
    · exact prime_20696411
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1830367931934795473989 : Nat.Prime 1830367931934795473989 := by
  apply prime_certificate 1830367931934795473989 2 [2, 2, 3, 3, 3, 4645169, 3648489693619] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_4645169
    · exact prime_3648489693619
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20373341982146953703549 : Nat.Prime 20373341982146953703549 := by
  apply prime_certificate 20373341982146953703549 2 [2, 2, 2423, 18757, 112068998613317] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2423
    · exact prime_18757
    · exact prime_112068998613317
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_823368070115768733505273 : Nat.Prime 823368070115768733505273 := by
  apply prime_certificate 823368070115768733505273 5 [2, 2, 2, 3, 3, 43, 271, 607, 4919, 328668637699] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_43
    · exact prime_271
    · exact prime_607
    · exact prime_4919
    · exact prime_328668637699
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4685868655893799351816271 : Nat.Prime 4685868655893799351816271 := by
  apply prime_certificate 4685868655893799351816271 11 [2, 5, 23, 20373341982146953703549] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_20373341982146953703549
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1817186740124195326154420433013 : Nat.Prime 1817186740124195326154420433013 := by
  apply prime_certificate 1817186740124195326154420433013 2 [2, 2, 3, 41, 61, 97, 207178897, 3012918405723139] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_61
    · exact prime_97
    · exact prime_207178897
    · exact prime_3012918405723139
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1982115882835268242353521749817 : Nat.Prime 1982115882835268242353521749817 := by
  apply prime_certificate 1982115882835268242353521749817 3 [2, 2, 2, 11, 43, 268449141731, 1951263379834229] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_43
    · exact prime_268449141731
    · exact prime_1951263379834229
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7789119605022351480194233615709309 : Nat.Prime 7789119605022351480194233615709309 := by
  apply prime_certificate 7789119605022351480194233615709309 2 [2, 2, 17, 199, 122839, 4685868655893799351816271] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_199
    · exact prime_122839
    · exact prime_4685868655893799351816271
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_8293640281926827468568774856271333 : Nat.Prime 8293640281926827468568774856271333 := by
  apply prime_certificate 8293640281926827468568774856271333 2 [2, 2, 7, 163, 1817186740124195326154420433013] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_163
    · exact prime_1817186740124195326154420433013
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_52015740722339263184737092085706765503 : Nat.Prime 52015740722339263184737092085706765503 := by
  apply prime_certificate 52015740722339263184737092085706765503 5 [2, 3, 3, 7, 53, 7789119605022351480194233615709309] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_53
    · exact prime_7789119605022351480194233615709309
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_253327996016375185402367538710610995381 : Nat.Prime 253327996016375185402367538710610995381 := by
  apply prime_certificate 253327996016375185402367538710610995381 2 [2, 2, 5, 937, 6403924611094793, 2110898690160384409] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_937
    · exact prime_6403924611094793
    · exact prime_2110898690160384409
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def chooseFast (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

private theorem chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k := by
  unfold chooseFast
  split_ifs with h
  · exact (Nat.choose_eq_factorial_div_factorial h).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

private def trinomialFast (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), chooseFast n (2 * k) * chooseFast (2 * k) k

private theorem trinomialFast_eq (n : ℕ) :
    trinomialFast n = OMA.S_oeis_a242170.centralTrinomial n := by
  simp only [trinomialFast, OMA.S_oeis_a242170.centralTrinomial, chooseFast_eq]

private def values : List ℕ :=
  [1,
   1,
   3,
   7,
   19,
   51,
   141,
   393,
   1107,
   3139,
   8953,
   25653,
   73789,
   212941,
   616227,
   1787607,
   5196627,
   15134931,
   44152809,
   128996853,
   377379369,
   1105350729,
   3241135527,
   9513228123,
   27948336381,
   82176836301,
   241813226151,
   712070156203,
   2098240353907,
   6186675630819,
   18252025766941,
   53876592856681,
   159114492071763,
   470139239360787,
   1389754816243449,
   4109922421017093,
   12159131877715993,
   35986168879543609,
   106542797484006471,
   315544068167601787,
   934837217271732457,
   2770417140954208377,
   8212609533895771131,
   24352194654450483759,
   72228808291130603703,
   214285636273290835239,
   635888739568958641449,
   1887427033736750828037,
   5603455843421135356413,
   16639279789182494873661,
   49419934162239477797703,
   146809908211050225267003,
   436205201395400255875959,
   1296299845800770981294871,
   3852976120787983994126457,
   11454090403374820987810053,
   34056162405439687297817523,
   101274272624239554221148579,
   301209398674443711437222121,
   895986831890298248688726117,
   2665608276005367141972445389,
   7931413625195132933485845789,
   23602745006580379641930911907,
   70247397779505431442376687383,
   209099036316263774148543463251,
   622481170130201072339975857491,
   1853323414677693582356103222201,
   5518556505043478489204133557253,
   16434163743104205972001982027817,
   48945883475857185941477025847689,
   145790709970953135458138812465527,
   434297544166681706300109126558507,
   1293860694995118081298599613236441,
   3855042059099936580124938565149609,
   11487117228265155906523774113186123,
   34231997388422588678130382724372607,
   102021486605414091702178117984830807,
   304080296820632548688921809257611271,
   906402684782675643974179816531098249,
   2702025455277317626546252336223588133,
   8055493546032345378034184224717759977,
   24017537903429183163390175566336055657,
   71613946462741668079206163218526740811,
   213549584224047642063409640004525083439,
   636841109936174185432282672882962469003,
   1899301680043216978094529423510129156331,
   5664826399082726983016239686109157154981,
   16896951729798410901266644332902270231553,
   50403252759946746026010242231049855772407,
   150361471855925331736384348076202514751079,
   448581910545737950775083699792561795907509,
   1338361793515147347902350809264047956506049,
   3993294236872374187257913566724892894819097,
   11915562245500751534018955195709488403625833,
   35556800340383329096877686241637440948218711,
   106109724395406959283191874366942653358271803,
   316673390172208104330206131072424140225752573,
   945129535351684210405041681594405600317036349,
   2820940978915214075398705225030454253750164151,
   8420135921613053845582092764846007419010010347,
   25134265191388162956642519120384003897467908119]

private def witnesses : List ℕ :=
  [1,
   1,
   3,
   7,
   19,
   17,
   47,
   131,
   41,
   43,
   1279,
   503,
   113,
   2917,
   569,
   198623,
   14083,
   26693,
   201611,
   42998951,
   41931041,
   52635749,
   1296973,
   169097,
   1451,
   1304394227,
   107,
   233,
   173,
   2062225210273,
   719,
   191,
   31551555041,
   6301,
   563,
   3769,
   967,
   9539,
   5073466546857451,
   4542977,
   9739,
   923472380318069459,
   1778776160687843,
   6997,
   179,
   5167,
   11378501,
   109,
   293,
   853,
   1830367931934795473989,
   193,
   7804681,
   14432557,
   63883006907,
   401,
   11677,
   823368070115768733505273,
   48732577,
   8431,
   2749,
   199,
   22699,
   409,
   11311,
   709,
   52361,
   624744053,
   72383,
   691,
   3331,
   15427,
   300397,
   20249,
   13640351,
   477031,
   1982115882835268242353521749817,
   675602617,
   457,
   1024091,
   1992623,
   667293251,
   3119,
   130434581,
   509,
   8293640281926827468568774856271333,
   2659,
   131861,
   52015740722339263184737092085706765503,
   269,
   277,
   383,
   5801,
   5501,
   947,
   253327996016375185402367538710610995381,
   673,
   15335983944431,
   283,
   2621,
   937]

private theorem values_correct : ∀ n : Fin 101,
    trinomialFast n.val = values.getD n.val 0 := by decide +kernel

private theorem arithmetic_certificate : ∀ n : Fin 101, 1 < n.val →
    witnesses.getD n.val 1 ∣ values.getD n.val 0 ∧
      ∀ k : Fin 101, 0 < k.val → k.val < n.val →
        ¬ witnesses.getD n.val 1 ∣ values.getD k.val 0 := by decide +kernel

private theorem witnesses_prime (n : Fin 101) (h : 1 < n.val) :
    (witnesses.getD n.val 1).Prime := by
  rcases n with ⟨n, hn⟩
  change 1 < n at h
  have hhi : n ≤ 100 := by omega
  interval_cases n
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_17
  · exact prime_47
  · exact prime_131
  · exact prime_41
  · exact prime_43
  · exact prime_1279
  · exact prime_503
  · exact prime_113
  · exact prime_2917
  · exact prime_569
  · exact prime_198623
  · exact prime_14083
  · exact prime_26693
  · exact prime_201611
  · exact prime_42998951
  · exact prime_41931041
  · exact prime_52635749
  · exact prime_1296973
  · exact prime_169097
  · exact prime_1451
  · exact prime_1304394227
  · exact prime_107
  · exact prime_233
  · exact prime_173
  · exact prime_2062225210273
  · exact prime_719
  · exact prime_191
  · exact prime_31551555041
  · exact prime_6301
  · exact prime_563
  · exact prime_3769
  · exact prime_967
  · exact prime_9539
  · exact prime_5073466546857451
  · exact prime_4542977
  · exact prime_9739
  · exact prime_923472380318069459
  · exact prime_1778776160687843
  · exact prime_6997
  · exact prime_179
  · exact prime_5167
  · exact prime_11378501
  · exact prime_109
  · exact prime_293
  · exact prime_853
  · exact prime_1830367931934795473989
  · exact prime_193
  · exact prime_7804681
  · exact prime_14432557
  · exact prime_63883006907
  · exact prime_401
  · exact prime_11677
  · exact prime_823368070115768733505273
  · exact prime_48732577
  · exact prime_8431
  · exact prime_2749
  · exact prime_199
  · exact prime_22699
  · exact prime_409
  · exact prime_11311
  · exact prime_709
  · exact prime_52361
  · exact prime_624744053
  · exact prime_72383
  · exact prime_691
  · exact prime_3331
  · exact prime_15427
  · exact prime_300397
  · exact prime_20249
  · exact prime_13640351
  · exact prime_477031
  · exact prime_1982115882835268242353521749817
  · exact prime_675602617
  · exact prime_457
  · exact prime_1024091
  · exact prime_1992623
  · exact prime_667293251
  · exact prime_3119
  · exact prime_130434581
  · exact prime_509
  · exact prime_8293640281926827468568774856271333
  · exact prime_2659
  · exact prime_131861
  · exact prime_52015740722339263184737092085706765503
  · exact prime_269
  · exact prime_277
  · exact prime_383
  · exact prime_5801
  · exact prime_5501
  · exact prime_947
  · exact prime_253327996016375185402367538710610995381
  · exact prime_673
  · exact prime_15335983944431
  · exact prime_283
  · exact prime_2621
  · exact prime_937

end TrinomialCertificate

theorem OMA.solution : OMA.R_oeis_a242170_R1.H1 := by
  intro n hn h100
  let i : Fin 101 := ⟨n, by omega⟩
  have hv (k : Fin 101) : OMA.S_oeis_a242170.centralTrinomial k.val =
      TrinomialCertificate.values.getD k.val 0 := by
    rw [← TrinomialCertificate.trinomialFast_eq]
    exact TrinomialCertificate.values_correct k
  obtain ⟨hd, he⟩ := TrinomialCertificate.arithmetic_certificate i hn
  refine ⟨TrinomialCertificate.witnesses.getD n 1,
    TrinomialCertificate.witnesses_prime i hn, ?_, ?_⟩
  · rw [hv i]
    exact hd
  · intro k hk hkn
    let j : Fin 101 := ⟨k, by omega⟩
    rw [hv j]
    exact he j hk hkn
