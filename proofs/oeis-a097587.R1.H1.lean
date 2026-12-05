import OMAReductions.R_oeis_a097587_R1

-- Credit: @Lootheo
-- Finite Fortunate-number bound, n = 1,...,50.
-- Lucas certificates are checked by the Lean kernel; no native evaluation is used.

namespace FortunateCertificate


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


private theorem prime_2 : Nat.Prime 2   := by decide +kernel

private theorem prime_3 : Nat.Prime 3   := by decide +kernel

private theorem prime_5 : Nat.Prime 5   := by decide +kernel

private theorem prime_7 : Nat.Prime 7   := by decide +kernel

private theorem prime_11 : Nat.Prime 11   := by decide +kernel

private theorem prime_13 : Nat.Prime 13   := by decide +kernel

private theorem prime_17 : Nat.Prime 17   := by decide +kernel

private theorem prime_19 : Nat.Prime 19   := by decide +kernel

private theorem prime_23 : Nat.Prime 23   := by decide +kernel

private theorem prime_29 : Nat.Prime 29   := by decide +kernel

private theorem prime_31 : Nat.Prime 31   := by decide +kernel

private theorem prime_37 : Nat.Prime 37   := by decide +kernel

private theorem prime_41 : Nat.Prime 41   := by decide +kernel

private theorem prime_43 : Nat.Prime 43   := by decide +kernel

private theorem prime_47 : Nat.Prime 47   := by decide +kernel

private theorem prime_53 : Nat.Prime 53   := by decide +kernel

private theorem prime_59 : Nat.Prime 59   := by decide +kernel

private theorem prime_61 : Nat.Prime 61   := by decide +kernel

private theorem prime_67 : Nat.Prime 67   := by decide +kernel

private theorem prime_71 : Nat.Prime 71   := by decide +kernel

private theorem prime_73 : Nat.Prime 73   := by decide +kernel

private theorem prime_79 : Nat.Prime 79   := by decide +kernel

private theorem prime_83 : Nat.Prime 83   := by decide +kernel

private theorem prime_89 : Nat.Prime 89   := by decide +kernel

private theorem prime_97 : Nat.Prime 97   := by decide +kernel

private theorem prime_101 : Nat.Prime 101   := by decide +kernel

private theorem prime_103 : Nat.Prime 103   := by decide +kernel

private theorem prime_107 : Nat.Prime 107   := by decide +kernel

private theorem prime_109 : Nat.Prime 109   := by decide +kernel

private theorem prime_113 : Nat.Prime 113   := by decide +kernel

private theorem prime_127 : Nat.Prime 127   := by decide +kernel

private theorem prime_131 : Nat.Prime 131   := by decide +kernel

private theorem prime_137 : Nat.Prime 137   := by decide +kernel

private theorem prime_139 : Nat.Prime 139   := by decide +kernel

private theorem prime_149 : Nat.Prime 149   := by decide +kernel

private theorem prime_151 : Nat.Prime 151   := by decide +kernel

private theorem prime_157 : Nat.Prime 157   := by decide +kernel

private theorem prime_163 : Nat.Prime 163   := by decide +kernel

private theorem prime_167 : Nat.Prime 167   := by decide +kernel

private theorem prime_173 : Nat.Prime 173   := by decide +kernel

private theorem prime_179 : Nat.Prime 179   := by decide +kernel

private theorem prime_181 : Nat.Prime 181   := by decide +kernel

private theorem prime_191 : Nat.Prime 191   := by decide +kernel

private theorem prime_193 : Nat.Prime 193   := by decide +kernel

private theorem prime_197 : Nat.Prime 197   := by decide +kernel

private theorem prime_199 : Nat.Prime 199   := by decide +kernel

private theorem prime_211 : Nat.Prime 211   := by decide +kernel

private theorem prime_223 : Nat.Prime 223   := by decide +kernel

private theorem prime_227 : Nat.Prime 227   := by decide +kernel

private theorem prime_229 : Nat.Prime 229   := by decide +kernel

private theorem prime_233 : Nat.Prime 233   := by decide +kernel

private theorem prime_239 : Nat.Prime 239   := by decide +kernel

private theorem prime_241 : Nat.Prime 241   := by decide +kernel

private theorem prime_251 : Nat.Prime 251   := by decide +kernel

private theorem prime_257 : Nat.Prime 257   := by decide +kernel

private theorem prime_263 : Nat.Prime 263   := by decide +kernel

private theorem prime_271 : Nat.Prime 271   := by decide +kernel

private theorem prime_281 : Nat.Prime 281   := by decide +kernel

private theorem prime_283 : Nat.Prime 283   := by decide +kernel

private theorem prime_293 : Nat.Prime 293   := by decide +kernel

private theorem prime_307 : Nat.Prime 307   := by decide +kernel

private theorem prime_311 : Nat.Prime 311   := by decide +kernel

private theorem prime_313 : Nat.Prime 313   := by decide +kernel

private theorem prime_317 : Nat.Prime 317   := by decide +kernel

private theorem prime_331 : Nat.Prime 331   := by decide +kernel

private theorem prime_347 : Nat.Prime 347   := by decide +kernel

private theorem prime_349 : Nat.Prime 349   := by decide +kernel

private theorem prime_359 : Nat.Prime 359   := by decide +kernel

private theorem prime_367 : Nat.Prime 367   := by decide +kernel

private theorem prime_373 : Nat.Prime 373   := by decide +kernel

private theorem prime_379 : Nat.Prime 379   := by decide +kernel

private theorem prime_383 : Nat.Prime 383   := by decide +kernel

private theorem prime_389 : Nat.Prime 389   := by decide +kernel

private theorem prime_401 : Nat.Prime 401   := by decide +kernel

private theorem prime_409 : Nat.Prime 409   := by decide +kernel

private theorem prime_419 : Nat.Prime 419   := by decide +kernel

private theorem prime_421 : Nat.Prime 421   := by decide +kernel

private theorem prime_431 : Nat.Prime 431   := by decide +kernel

private theorem prime_433 : Nat.Prime 433   := by decide +kernel

private theorem prime_439 : Nat.Prime 439   := by decide +kernel

private theorem prime_443 : Nat.Prime 443   := by decide +kernel

private theorem prime_449 : Nat.Prime 449   := by decide +kernel

private theorem prime_457 : Nat.Prime 457   := by decide +kernel

private theorem prime_461 : Nat.Prime 461   := by decide +kernel

private theorem prime_463 : Nat.Prime 463   := by decide +kernel

private theorem prime_487 : Nat.Prime 487   := by decide +kernel

private theorem prime_499 : Nat.Prime 499   := by decide +kernel

private theorem prime_509 : Nat.Prime 509   := by decide +kernel

private theorem prime_523 : Nat.Prime 523   := by decide +kernel

private theorem prime_557 : Nat.Prime 557   := by decide +kernel

private theorem prime_571 : Nat.Prime 571   := by decide +kernel

private theorem prime_587 : Nat.Prime 587   := by decide +kernel

private theorem prime_593 : Nat.Prime 593   := by decide +kernel

private theorem prime_599 : Nat.Prime 599   := by decide +kernel

private theorem prime_601 : Nat.Prime 601   := by decide +kernel

private theorem prime_607 : Nat.Prime 607   := by decide +kernel

private theorem prime_619 : Nat.Prime 619   := by decide +kernel

private theorem prime_631 : Nat.Prime 631   := by decide +kernel

private theorem prime_641 : Nat.Prime 641   := by decide +kernel

private theorem prime_643 : Nat.Prime 643   := by decide +kernel

private theorem prime_647 : Nat.Prime 647   := by decide +kernel

private theorem prime_653 : Nat.Prime 653   := by decide +kernel

private theorem prime_661 : Nat.Prime 661   := by decide +kernel

private theorem prime_677 : Nat.Prime 677   := by decide +kernel

private theorem prime_683 : Nat.Prime 683   := by decide +kernel

private theorem prime_719 : Nat.Prime 719   := by decide +kernel

private theorem prime_727 : Nat.Prime 727   := by decide +kernel

private theorem prime_743 : Nat.Prime 743   := by decide +kernel

private theorem prime_751 : Nat.Prime 751   := by decide +kernel

private theorem prime_757 : Nat.Prime 757   := by decide +kernel

private theorem prime_761 : Nat.Prime 761   := by decide +kernel

private theorem prime_769 : Nat.Prime 769   := by decide +kernel

private theorem prime_773 : Nat.Prime 773   := by decide +kernel

private theorem prime_787 : Nat.Prime 787   := by decide +kernel

private theorem prime_797 : Nat.Prime 797   := by decide +kernel

private theorem prime_809 : Nat.Prime 809   := by decide +kernel

private theorem prime_811 : Nat.Prime 811   := by decide +kernel

private theorem prime_823 : Nat.Prime 823   := by decide +kernel

private theorem prime_839 : Nat.Prime 839   := by decide +kernel

private theorem prime_853 : Nat.Prime 853   := by decide +kernel

private theorem prime_857 : Nat.Prime 857   := by decide +kernel

private theorem prime_863 : Nat.Prime 863   := by decide +kernel

private theorem prime_887 : Nat.Prime 887   := by decide +kernel

private theorem prime_911 : Nat.Prime 911   := by decide +kernel

private theorem prime_937 : Nat.Prime 937   := by decide +kernel

private theorem prime_941 : Nat.Prime 941   := by decide +kernel

private theorem prime_953 : Nat.Prime 953   := by decide +kernel

private theorem prime_971 : Nat.Prime 971   := by decide +kernel

private theorem prime_997 : Nat.Prime 997   := by decide +kernel

private theorem prime_1009 : Nat.Prime 1009 := by
  apply prime_certificate 1009 11 [2, 2, 2, 2, 3, 3, 7] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1013 : Nat.Prime 1013 := by
  apply prime_certificate 1013 3 [2, 2, 11, 23] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_23
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1019 : Nat.Prime 1019 := by
  apply prime_certificate 1019 2 [2, 509] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_509
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_1031 : Nat.Prime 1031 := by
  apply prime_certificate 1031 14 [2, 5, 103] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_103
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1039 : Nat.Prime 1039 := by
  apply prime_certificate 1039 3 [2, 3, 173] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_173
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1051 : Nat.Prime 1051 := by
  apply prime_certificate 1051 7 [2, 3, 5, 5, 7] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1063 : Nat.Prime 1063 := by
  apply prime_certificate 1063 3 [2, 3, 3, 59] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_59
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1087 : Nat.Prime 1087 := by
  apply prime_certificate 1087 3 [2, 3, 181] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_181
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1103 : Nat.Prime 1103 := by
  apply prime_certificate 1103 5 [2, 19, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_1123 : Nat.Prime 1123 := by
  apply prime_certificate 1123 2 [2, 3, 11, 17] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_17
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1151 : Nat.Prime 1151 := by
  apply prime_certificate 1151 17 [2, 5, 5, 23] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_23
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1171 : Nat.Prime 1171 := by
  apply prime_certificate 1171 2 [2, 3, 3, 5, 13] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1187 : Nat.Prime 1187 := by
  apply prime_certificate 1187 2 [2, 593] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_593
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_1223 : Nat.Prime 1223 := by
  apply prime_certificate 1223 5 [2, 13, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_1237 : Nat.Prime 1237 := by
  apply prime_certificate 1237 2 [2, 2, 3, 103] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_103
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1249 : Nat.Prime 1249 := by
  apply prime_certificate 1249 7 [2, 2, 2, 2, 2, 3, 13] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1277 : Nat.Prime 1277 := by
  apply prime_certificate 1277 2 [2, 2, 11, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_1283 : Nat.Prime 1283 := by
  apply prime_certificate 1283 2 [2, 641] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_641
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_1289 : Nat.Prime 1289 := by
  apply prime_certificate 1289 6 [2, 2, 2, 7, 23] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_23
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1327 : Nat.Prime 1327 := by
  apply prime_certificate 1327 3 [2, 3, 13, 17] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_17
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1367 : Nat.Prime 1367 := by
  apply prime_certificate 1367 5 [2, 683] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_683
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_1373 : Nat.Prime 1373 := by
  apply prime_certificate 1373 2 [2, 2, 7, 7, 7] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1399 : Nat.Prime 1399 := by
  apply prime_certificate 1399 13 [2, 3, 233] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_233
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1453 : Nat.Prime 1453 := by
  apply prime_certificate 1453 2 [2, 2, 3, 11, 11] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1499 : Nat.Prime 1499 := by
  apply prime_certificate 1499 2 [2, 7, 107] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_107
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_1531 : Nat.Prime 1531 := by
  apply prime_certificate 1531 2 [2, 3, 3, 5, 17] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1553 : Nat.Prime 1553 := by
  apply prime_certificate 1553 3 [2, 2, 2, 2, 97] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_97
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_1571 : Nat.Prime 1571 := by
  apply prime_certificate 1571 2 [2, 5, 157] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_157
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1583 : Nat.Prime 1583 := by
  apply prime_certificate 1583 5 [2, 7, 113] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_113
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1597 : Nat.Prime 1597 := by
  apply prime_certificate 1597 11 [2, 2, 3, 7, 19] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1609 : Nat.Prime 1609 := by
  apply prime_certificate 1609 7 [2, 2, 2, 3, 67] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_67
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1613 : Nat.Prime 1613 := by
  apply prime_certificate 1613 3 [2, 2, 13, 31] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_31
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1637 : Nat.Prime 1637 := by
  apply prime_certificate 1637 2 [2, 2, 409] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_409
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

private theorem prime_1697 : Nat.Prime 1697 := by
  apply prime_certificate 1697 3 [2, 2, 2, 2, 2, 53] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_53
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1709 : Nat.Prime 1709 := by
  apply prime_certificate 1709 3 [2, 2, 7, 61] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_61
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1747 : Nat.Prime 1747 := by
  apply prime_certificate 1747 2 [2, 3, 3, 97] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_97
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1777 : Nat.Prime 1777 := by
  apply prime_certificate 1777 5 [2, 2, 2, 2, 3, 37] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1801 : Nat.Prime 1801 := by
  apply prime_certificate 1801 11 [2, 2, 2, 3, 3, 5, 5] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_1931 : Nat.Prime 1931 := by
  apply prime_certificate 1931 2 [2, 5, 193] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_193
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1951 : Nat.Prime 1951 := by
  apply prime_certificate 1951 3 [2, 3, 5, 5, 13] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1987 : Nat.Prime 1987 := by
  apply prime_certificate 1987 2 [2, 3, 331] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_331
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2017 : Nat.Prime 2017 := by
  apply prime_certificate 2017 5 [2, 2, 2, 2, 2, 3, 3, 7] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2027 : Nat.Prime 2027 := by
  apply prime_certificate 2027 2 [2, 1013] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1013
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2063 : Nat.Prime 2063 := by
  apply prime_certificate 2063 5 [2, 1031] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1031
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2083 : Nat.Prime 2083 := by
  apply prime_certificate 2083 2 [2, 3, 347] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_347
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2087 : Nat.Prime 2087 := by
  apply prime_certificate 2087 5 [2, 7, 149] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_149
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2131 : Nat.Prime 2131 := by
  apply prime_certificate 2131 2 [2, 3, 5, 71] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_71
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2143 : Nat.Prime 2143 := by
  apply prime_certificate 2143 3 [2, 3, 3, 7, 17] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_17
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2207 : Nat.Prime 2207 := by
  apply prime_certificate 2207 5 [2, 1103] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1103
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2221 : Nat.Prime 2221 := by
  apply prime_certificate 2221 2 [2, 2, 3, 5, 37] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2243 : Nat.Prime 2243 := by
  apply prime_certificate 2243 2 [2, 19, 59] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_59
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2251 : Nat.Prime 2251 := by
  apply prime_certificate 2251 7 [2, 3, 3, 5, 5, 5] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2297 : Nat.Prime 2297 := by
  apply prime_certificate 2297 5 [2, 2, 2, 7, 41] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_41
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2333 : Nat.Prime 2333 := by
  apply prime_certificate 2333 2 [2, 2, 11, 53] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_53
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2399 : Nat.Prime 2399 := by
  apply prime_certificate 2399 11 [2, 11, 109] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_109
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_2647 : Nat.Prime 2647 := by
  apply prime_certificate 2647 3 [2, 3, 3, 3, 7, 7] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_2671 : Nat.Prime 2671 := by
  apply prime_certificate 2671 7 [2, 3, 5, 89] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_89
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2677 : Nat.Prime 2677 := by
  apply prime_certificate 2677 2 [2, 2, 3, 223] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_223
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2767 : Nat.Prime 2767 := by
  apply prime_certificate 2767 3 [2, 3, 461] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_461
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2851 : Nat.Prime 2851 := by
  apply prime_certificate 2851 2 [2, 3, 5, 5, 19] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2927 : Nat.Prime 2927 := by
  apply prime_certificate 2927 5 [2, 7, 11, 19] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_19
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2999 : Nat.Prime 2999 := by
  apply prime_certificate 2999 17 [2, 1499] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1499
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_3319 : Nat.Prime 3319 := by
  apply prime_certificate 3319 6 [2, 3, 7, 79] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_79
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3347 : Nat.Prime 3347 := by
  apply prime_certificate 3347 2 [2, 7, 239] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_239
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_3359 : Nat.Prime 3359 := by
  apply prime_certificate 3359 11 [2, 23, 73] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_73
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_3373 : Nat.Prime 3373 := by
  apply prime_certificate 3373 5 [2, 2, 3, 281] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_281
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3407 : Nat.Prime 3407 := by
  apply prime_certificate 3407 5 [2, 13, 131] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_131
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_3449 : Nat.Prime 3449 := by
  apply prime_certificate 3449 3 [2, 2, 2, 431] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_431
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3527 : Nat.Prime 3527 := by
  apply prime_certificate 3527 5 [2, 41, 43] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_43
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_3613 : Nat.Prime 3613 := by
  apply prime_certificate 3613 2 [2, 2, 3, 7, 43] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3631 : Nat.Prime 3631 := by
  apply prime_certificate 3631 15 [2, 3, 5, 11, 11] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_11
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3643 : Nat.Prime 3643 := by
  apply prime_certificate 3643 2 [2, 3, 607] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_607
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_3761 : Nat.Prime 3761 := by
  apply prime_certificate 3761 3 [2, 2, 2, 2, 5, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3821 : Nat.Prime 3821 := by
  apply prime_certificate 3821 3 [2, 2, 5, 191] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_191
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3881 : Nat.Prime 3881 := by
  apply prime_certificate 3881 13 [2, 2, 2, 5, 97] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_97
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3917 : Nat.Prime 3917 := by
  apply prime_certificate 3917 2 [2, 2, 11, 89] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_89
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3943 : Nat.Prime 3943 := by
  apply prime_certificate 3943 3 [2, 3, 3, 3, 73] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_73
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4073 : Nat.Prime 4073 := by
  apply prime_certificate 4073 3 [2, 2, 2, 509] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_509
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4211 : Nat.Prime 4211 := by
  apply prime_certificate 4211 6 [2, 5, 421] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_421
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4253 : Nat.Prime 4253 := by
  apply prime_certificate 4253 2 [2, 2, 1063] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1063
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4391 : Nat.Prime 4391 := by
  apply prime_certificate 4391 14 [2, 5, 439] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_439
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4483 : Nat.Prime 4483 := by
  apply prime_certificate 4483 2 [2, 3, 3, 3, 83] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_83
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4507 : Nat.Prime 4507 := by
  apply prime_certificate 4507 2 [2, 3, 751] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_751
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4523 : Nat.Prime 4523 := by
  apply prime_certificate 4523 5 [2, 7, 17, 19] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_19
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4663 : Nat.Prime 4663 := by
  apply prime_certificate 4663 3 [2, 3, 3, 7, 37] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_37
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4783 : Nat.Prime 4783 := by
  apply prime_certificate 4783 6 [2, 3, 797] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_797
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4799 : Nat.Prime 4799 := by
  apply prime_certificate 4799 7 [2, 2399] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_2399
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_4967 : Nat.Prime 4967 := by
  apply prime_certificate 4967 5 [2, 13, 191] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_191
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_5171 : Nat.Prime 5171 := by
  apply prime_certificate 5171 2 [2, 5, 11, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5309 : Nat.Prime 5309 := by
  apply prime_certificate 5309 2 [2, 2, 1327] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1327
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_5347 : Nat.Prime 5347 := by
  apply prime_certificate 5347 3 [2, 3, 3, 3, 3, 3, 11] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5441 : Nat.Prime 5441 := by
  apply prime_certificate 5441 3 [2, 2, 2, 2, 2, 2, 5, 17] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5791 : Nat.Prime 5791 := by
  apply prime_certificate 5791 6 [2, 3, 5, 193] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_193
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5843 : Nat.Prime 5843 := by
  apply prime_certificate 5843 2 [2, 23, 127] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_127
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_5903 : Nat.Prime 5903 := by
  apply prime_certificate 5903 5 [2, 13, 227] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_227
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_6011 : Nat.Prime 6011 := by
  apply prime_certificate 6011 2 [2, 5, 601] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_601
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_6029 : Nat.Prime 6029 := by
  apply prime_certificate 6029 2 [2, 2, 11, 137] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_137
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6311 : Nat.Prime 6311 := by
  apply prime_certificate 6311 7 [2, 5, 631] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_631
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_6701 : Nat.Prime 6701 := by
  apply prime_certificate 6701 2 [2, 2, 5, 5, 67] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_67
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6719 : Nat.Prime 6719 := by
  apply prime_certificate 6719 11 [2, 3359] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_3359
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_6871 : Nat.Prime 6871 := by
  apply prime_certificate 6871 3 [2, 3, 5, 229] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_229
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6899 : Nat.Prime 6899 := by
  apply prime_certificate 6899 2 [2, 3449] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_3449
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_6907 : Nat.Prime 6907 := by
  apply prime_certificate 6907 2 [2, 3, 1151] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1151
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_7211 : Nat.Prime 7211 := by
  apply prime_certificate 7211 2 [2, 5, 7, 103] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_103
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7219 : Nat.Prime 7219 := by
  apply prime_certificate 7219 2 [2, 3, 3, 401] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_401
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7487 : Nat.Prime 7487 := by
  apply prime_certificate 7487 5 [2, 19, 197] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_197
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_7879 : Nat.Prime 7879 := by
  apply prime_certificate 7879 3 [2, 3, 13, 101] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_101
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7907 : Nat.Prime 7907 := by
  apply prime_certificate 7907 2 [2, 59, 67] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_67
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_8147 : Nat.Prime 8147 := by
  apply prime_certificate 8147 2 [2, 4073] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_4073
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_8329 : Nat.Prime 8329 := by
  apply prime_certificate 8329 7 [2, 2, 2, 3, 347] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_347
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_8863 : Nat.Prime 8863 := by
  apply prime_certificate 8863 3 [2, 3, 7, 211] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_211
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_8951 : Nat.Prime 8951 := by
  apply prime_certificate 8951 13 [2, 5, 5, 179] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_179
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9029 : Nat.Prime 9029 := by
  apply prime_certificate 9029 2 [2, 2, 37, 61] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_61
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9497 : Nat.Prime 9497 := by
  apply prime_certificate 9497 3 [2, 2, 2, 1187] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1187
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9661 : Nat.Prime 9661 := by
  apply prime_certificate 9661 2 [2, 2, 3, 5, 7, 23] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9871 : Nat.Prime 9871 := by
  apply prime_certificate 9871 3 [2, 3, 5, 7, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9907 : Nat.Prime 9907 := by
  apply prime_certificate 9907 2 [2, 3, 13, 127] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_127
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_10007 : Nat.Prime 10007 := by
  apply prime_certificate 10007 5 [2, 5003] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_5003
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_10159 : Nat.Prime 10159 := by
  apply prime_certificate 10159 3 [2, 3, 1693] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1693
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_10589 : Nat.Prime 10589 := by
  apply prime_certificate 10589 2 [2, 2, 2647] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2647
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_10771 : Nat.Prime 10771 := by
  apply prime_certificate 10771 3 [2, 3, 5, 359] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_359
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_10789 : Nat.Prime 10789 := by
  apply prime_certificate 10789 2 [2, 2, 3, 29, 31] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_31
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_11087 : Nat.Prime 11087 := by
  apply prime_certificate 11087 5 [2, 23, 241] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_241
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_11251 : Nat.Prime 11251 := by
  apply prime_certificate 11251 13 [2, 3, 3, 5, 5, 5, 5] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11369 : Nat.Prime 11369 := by
  apply prime_certificate 11369 3 [2, 2, 2, 7, 7, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11399 : Nat.Prime 11399 := by
  apply prime_certificate 11399 11 [2, 41, 139] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_139
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_11717 : Nat.Prime 11717 := by
  apply prime_certificate 11717 2 [2, 2, 29, 101] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_29
    · exact prime_101
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11807 : Nat.Prime 11807 := by
  apply prime_certificate 11807 5 [2, 5903] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_5903
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_13241 : Nat.Prime 13241 := by
  apply prime_certificate 13241 3 [2, 2, 2, 5, 331] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_331
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13469 : Nat.Prime 13469 := by
  apply prime_certificate 13469 2 [2, 2, 7, 13, 37] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_37
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13627 : Nat.Prime 13627 := by
  apply prime_certificate 13627 2 [2, 3, 3, 757] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_757
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13879 : Nat.Prime 13879 := by
  apply prime_certificate 13879 6 [2, 3, 3, 3, 257] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_257
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14431 : Nat.Prime 14431 := by
  apply prime_certificate 14431 3 [2, 3, 5, 13, 37] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_37
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14479 : Nat.Prime 14479 := by
  apply prime_certificate 14479 3 [2, 3, 19, 127] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_127
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14537 : Nat.Prime 14537 := by
  apply prime_certificate 14537 3 [2, 2, 2, 23, 79] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_79
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14653 : Nat.Prime 14653 := by
  apply prime_certificate 14653 2 [2, 2, 3, 3, 11, 37] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_37
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_15073 : Nat.Prime 15073 := by
  apply prime_certificate 15073 5 [2, 2, 2, 2, 2, 3, 157] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_157
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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

private theorem prime_15773 : Nat.Prime 15773 := by
  apply prime_certificate 15773 2 [2, 2, 3943] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3943
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_15823 : Nat.Prime 15823 := by
  apply prime_certificate 15823 3 [2, 3, 3, 3, 293] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_293
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_15923 : Nat.Prime 15923 := by
  apply prime_certificate 15923 2 [2, 19, 419] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_419
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_16073 : Nat.Prime 16073 := by
  apply prime_certificate 16073 3 [2, 2, 2, 7, 7, 41] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_41
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_17123 : Nat.Prime 17123 := by
  apply prime_certificate 17123 2 [2, 7, 1223] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1223
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_17657 : Nat.Prime 17657 := by
  apply prime_certificate 17657 3 [2, 2, 2, 2207] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2207
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_18047 : Nat.Prime 18047 := by
  apply prime_certificate 18047 5 [2, 7, 1289] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1289
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_18059 : Nat.Prime 18059 := by
  apply prime_certificate 18059 2 [2, 9029] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_9029
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_18097 : Nat.Prime 18097 := by
  apply prime_certificate 18097 5 [2, 2, 2, 2, 3, 13, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_18233 : Nat.Prime 18233 := by
  apply prime_certificate 18233 3 [2, 2, 2, 43, 53] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_53
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_19141 : Nat.Prime 19141 := by
  apply prime_certificate 19141 2 [2, 2, 3, 5, 11, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_19457 : Nat.Prime 19457 := by
  apply prime_certificate 19457 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19] (by decide)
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
    · exact prime_2
    · exact prime_19
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_19867 : Nat.Prime 19867 := by
  apply prime_certificate 19867 2 [2, 3, 7, 11, 43] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_43
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20771 : Nat.Prime 20771 := by
  apply prime_certificate 20771 2 [2, 5, 31, 67] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_67
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20807 : Nat.Prime 20807 := by
  apply prime_certificate 20807 5 [2, 101, 103] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_101
    · exact prime_103
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_20939 : Nat.Prime 20939 := by
  apply prime_certificate 20939 2 [2, 19, 19, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_19
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21149 : Nat.Prime 21149 := by
  apply prime_certificate 21149 3 [2, 2, 17, 311] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_311
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21187 : Nat.Prime 21187 := by
  apply prime_certificate 21187 2 [2, 3, 3, 11, 107] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_107
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21323 : Nat.Prime 21323 := by
  apply prime_certificate 21323 5 [2, 7, 1523] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1523
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_21587 : Nat.Prime 21587 := by
  apply prime_certificate 21587 2 [2, 43, 251] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_251
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_21649 : Nat.Prime 21649 := by
  apply prime_certificate 21649 14 [2, 2, 2, 2, 3, 11, 41] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_41
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_22441 : Nat.Prime 22441 := by
  apply prime_certificate 22441 14 [2, 2, 2, 3, 5, 11, 17] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_17
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_22739 : Nat.Prime 22739 := by
  apply prime_certificate 22739 2 [2, 11369] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_11369
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_22963 : Nat.Prime 22963 := by
  apply prime_certificate 22963 3 [2, 3, 43, 89] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_89
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_23561 : Nat.Prime 23561 := by
  apply prime_certificate 23561 3 [2, 2, 2, 5, 19, 31] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_31
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_23873 : Nat.Prime 23873 := by
  apply prime_certificate 23873 3 [2, 2, 2, 2, 2, 2, 373] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_373
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_25537 : Nat.Prime 25537 := by
  apply prime_certificate 25537 10 [2, 2, 2, 2, 2, 2, 3, 7, 19] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_25763 : Nat.Prime 25763 := by
  apply prime_certificate 25763 5 [2, 11, 1171] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_1171
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_26357 : Nat.Prime 26357 := by
  apply prime_certificate 26357 2 [2, 2, 11, 599] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_599
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_26699 : Nat.Prime 26699 := by
  apply prime_certificate 26699 2 [2, 7, 1907] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1907
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_26777 : Nat.Prime 26777 := by
  apply prime_certificate 26777 3 [2, 2, 2, 3347] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3347
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_27529 : Nat.Prime 27529 := by
  apply prime_certificate 27529 7 [2, 2, 2, 3, 31, 37] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_37
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_30047 : Nat.Prime 30047 := by
  apply prime_certificate 30047 5 [2, 83, 181] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_181
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_30559 : Nat.Prime 30559 := by
  apply prime_certificate 30559 7 [2, 3, 11, 463] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_463
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_31181 : Nat.Prime 31181 := by
  apply prime_certificate 31181 2 [2, 2, 5, 1559] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_1559
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_31337 : Nat.Prime 31337 := by
  apply prime_certificate 31337 3 [2, 2, 2, 3917] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3917
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_31547 : Nat.Prime 31547 := by
  apply prime_certificate 31547 2 [2, 15773] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_15773
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_31847 : Nat.Prime 31847 := by
  apply prime_certificate 31847 5 [2, 15923] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_15923
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_32341 : Nat.Prime 32341 := by
  apply prime_certificate 32341 2 [2, 2, 3, 5, 7, 7, 11] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_32429 : Nat.Prime 32429 := by
  apply prime_certificate 32429 3 [2, 2, 11, 11, 67] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_11
    · exact prime_67
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_34213 : Nat.Prime 34213 := by
  apply prime_certificate 34213 2 [2, 2, 3, 2851] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2851
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_34487 : Nat.Prime 34487 := by
  apply prime_certificate 34487 5 [2, 43, 401] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_401
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_35059 : Nat.Prime 35059 := by
  apply prime_certificate 35059 10 [2, 3, 5843] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5843
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_35221 : Nat.Prime 35221 := by
  apply prime_certificate 35221 6 [2, 2, 3, 5, 587] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_587
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39371 : Nat.Prime 39371 := by
  apply prime_certificate 39371 2 [2, 5, 31, 127] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_127
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_40487 : Nat.Prime 40487 := by
  apply prime_certificate 40487 5 [2, 31, 653] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_653
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_40637 : Nat.Prime 40637 := by
  apply prime_certificate 40637 2 [2, 2, 10159] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_10159
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_41011 : Nat.Prime 41011 := by
  apply prime_certificate 41011 2 [2, 3, 5, 1367] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1367
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_41453 : Nat.Prime 41453 := by
  apply prime_certificate 41453 2 [2, 2, 43, 241] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_241
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_42473 : Nat.Prime 42473 := by
  apply prime_certificate 42473 3 [2, 2, 2, 5309] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5309
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_42899 : Nat.Prime 42899 := by
  apply prime_certificate 42899 2 [2, 89, 241] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_89
    · exact prime_241
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_42923 : Nat.Prime 42923 := by
  apply prime_certificate 42923 2 [2, 11, 1951] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_1951
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_44651 : Nat.Prime 44651 := by
  apply prime_certificate 44651 2 [2, 5, 5, 19, 47] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_47
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_45233 : Nat.Prime 45233 := by
  apply prime_certificate 45233 3 [2, 2, 2, 2, 11, 257] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_257
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_45697 : Nat.Prime 45697 := by
  apply prime_certificate 45697 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 17] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_46229 : Nat.Prime 46229 := by
  apply prime_certificate 46229 2 [2, 2, 7, 13, 127] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_127
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_46723 : Nat.Prime 46723 := by
  apply prime_certificate 46723 2 [2, 3, 13, 599] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_599
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_47147 : Nat.Prime 47147 := by
  apply prime_certificate 47147 2 [2, 11, 2143] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_2143
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_48883 : Nat.Prime 48883 := by
  apply prime_certificate 48883 2 [2, 3, 8147] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_8147
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_50329 : Nat.Prime 50329 := by
  apply prime_certificate 50329 7 [2, 2, 2, 3, 3, 3, 233] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_233
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_52727 : Nat.Prime 52727 := by
  apply prime_certificate 52727 5 [2, 41, 643] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_643
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_56701 : Nat.Prime 56701 := by
  apply prime_certificate 56701 2 [2, 2, 3, 3, 3, 3, 5, 5, 7] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_59453 : Nat.Prime 59453 := by
  apply prime_certificate 59453 2 [2, 2, 89, 167] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_89
    · exact prime_167
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_59999 : Nat.Prime 59999 := by
  apply prime_certificate 59999 7 [2, 131, 229] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_131
    · exact prime_229
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_60041 : Nat.Prime 60041 := by
  apply prime_certificate 60041 3 [2, 2, 2, 5, 19, 79] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_79
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_61043 : Nat.Prime 61043 := by
  apply prime_certificate 61043 2 [2, 23, 1327] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_1327
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_66523 : Nat.Prime 66523 := by
  apply prime_certificate 66523 2 [2, 3, 11087] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11087
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_67187 : Nat.Prime 67187 := by
  apply prime_certificate 67187 2 [2, 7, 4799] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_4799
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_67733 : Nat.Prime 67733 := by
  apply prime_certificate 67733 2 [2, 2, 7, 41, 59] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_41
    · exact prime_59
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_70843 : Nat.Prime 70843 := by
  apply prime_certificate 70843 2 [2, 3, 11807] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11807
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_78049 : Nat.Prime 78049 := by
  apply prime_certificate 78049 7 [2, 2, 2, 2, 2, 3, 3, 271] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_271
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_82633 : Nat.Prime 82633 := by
  apply prime_certificate 82633 5 [2, 2, 2, 3, 11, 313] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_313
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_84221 : Nat.Prime 84221 := by
  apply prime_certificate 84221 2 [2, 2, 5, 4211] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_4211
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_84713 : Nat.Prime 84713 := by
  apply prime_certificate 84713 3 [2, 2, 2, 10589] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_10589
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_85021 : Nat.Prime 85021 := by
  apply prime_certificate 85021 7 [2, 2, 3, 5, 13, 109] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_109
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_106207 : Nat.Prime 106207 := by
  apply prime_certificate 106207 6 [2, 3, 31, 571] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_571
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_116381 : Nat.Prime 116381 := by
  apply prime_certificate 116381 3 [2, 2, 5, 11, 23, 23] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_23
    · exact prime_23
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_118037 : Nat.Prime 118037 := by
  apply prime_certificate 118037 2 [2, 2, 23, 1283] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_1283
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_118907 : Nat.Prime 118907 := by
  apply prime_certificate 118907 2 [2, 59453] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_59453
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_120943 : Nat.Prime 120943 := by
  apply prime_certificate 120943 3 [2, 3, 3, 6719] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_6719
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_124193 : Nat.Prime 124193 := by
  apply prime_certificate 124193 3 [2, 2, 2, 2, 2, 3881] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3881
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_127447 : Nat.Prime 127447 := by
  apply prime_certificate 127447 3 [2, 3, 11, 1931] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1931
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_134161 : Nat.Prime 134161 := by
  apply prime_certificate 134161 7 [2, 2, 2, 2, 3, 5, 13, 43] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_43
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_139901 : Nat.Prime 139901 := by
  apply prime_certificate 139901 2 [2, 2, 5, 5, 1399] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_1399
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_150991 : Nat.Prime 150991 := by
  apply prime_certificate 150991 3 [2, 3, 5, 7, 719] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_719
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_151381 : Nat.Prime 151381 := by
  apply prime_certificate 151381 6 [2, 2, 3, 3, 5, 29, 29] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_29
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_155657 : Nat.Prime 155657 := by
  apply prime_certificate 155657 3 [2, 2, 2, 19457] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19457
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_156421 : Nat.Prime 156421 := by
  apply prime_certificate 156421 7 [2, 2, 3, 3, 5, 11, 79] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_79
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_157229 : Nat.Prime 157229 := by
  apply prime_certificate 157229 2 [2, 2, 23, 1709] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_1709
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_157733 : Nat.Prime 157733 := by
  apply prime_certificate 157733 2 [2, 2, 47, 839] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_47
    · exact prime_839
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_159161 : Nat.Prime 159161 := by
  apply prime_certificate 159161 3 [2, 2, 2, 5, 23, 173] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_173
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_169427 : Nat.Prime 169427 := by
  apply prime_certificate 169427 2 [2, 84713] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_84713
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_180413 : Nat.Prime 180413 := by
  apply prime_certificate 180413 3 [2, 2, 23, 37, 53] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_37
    · exact prime_53
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_185813 : Nat.Prime 185813 := by
  apply prime_certificate 185813 2 [2, 2, 11, 41, 103] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_41
    · exact prime_103
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_192583 : Nat.Prime 192583 := by
  apply prime_certificate 192583 3 [2, 3, 3, 13, 823] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_823
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_213217 : Nat.Prime 213217 := by
  apply prime_certificate 213217 5 [2, 2, 2, 2, 2, 3, 2221] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2221
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_213827 : Nat.Prime 213827 := by
  apply prime_certificate 213827 2 [2, 17, 19, 331] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_19
    · exact prime_331
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_227399 : Nat.Prime 227399 := by
  apply prime_certificate 227399 7 [2, 67, 1697] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_67
    · exact prime_1697
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_229631 : Nat.Prime 229631 := by
  apply prime_certificate 229631 17 [2, 5, 22963] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_22963
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_244411 : Nat.Prime 244411 := by
  apply prime_certificate 244411 2 [2, 3, 5, 8147] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_8147
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_248351 : Nat.Prime 248351 := by
  apply prime_certificate 248351 11 [2, 5, 5, 4967] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_4967
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_255371 : Nat.Prime 255371 := by
  apply prime_certificate 255371 6 [2, 5, 25537] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_25537
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_260137 : Nat.Prime 260137 := by
  apply prime_certificate 260137 5 [2, 2, 2, 3, 3, 3613] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3613
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_272549 : Nat.Prime 272549 := by
  apply prime_certificate 272549 2 [2, 2, 61, 1117] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_61
    · exact prime_1117
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_274123 : Nat.Prime 274123 := by
  apply prime_certificate 274123 2 [2, 3, 3, 97, 157] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_97
    · exact prime_157
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_286477 : Nat.Prime 286477 := by
  apply prime_certificate 286477 5 [2, 2, 3, 23873] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23873
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_289759 : Nat.Prime 289759 := by
  apply prime_certificate 289759 3 [2, 3, 7, 6899] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_6899
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_315467 : Nat.Prime 315467 := by
  apply prime_certificate 315467 2 [2, 157733] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_157733
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_322463 : Nat.Prime 322463 := by
  apply prime_certificate 322463 7 [2, 7, 31, 743] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_743
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_342131 : Nat.Prime 342131 := by
  apply prime_certificate 342131 2 [2, 5, 34213] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_34213
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_369661 : Nat.Prime 369661 := by
  apply prime_certificate 369661 7 [2, 2, 3, 5, 61, 101] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_61
    · exact prime_101
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_409781 : Nat.Prime 409781 := by
  apply prime_certificate 409781 13 [2, 2, 5, 7, 2927] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_2927
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_417869 : Nat.Prime 417869 := by
  apply prime_certificate 417869 2 [2, 2, 11, 9497] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_9497
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_447883 : Nat.Prime 447883 := by
  apply prime_certificate 447883 3 [2, 3, 17, 4391] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_4391
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_454799 : Nat.Prime 454799 := by
  apply prime_certificate 454799 7 [2, 227399] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_227399
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_457267 : Nat.Prime 457267 := by
  apply prime_certificate 457267 2 [2, 3, 17, 4483] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_4483
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_470167 : Nat.Prime 470167 := by
  apply prime_certificate 470167 3 [2, 3, 23, 3407] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_3407
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_471907 : Nat.Prime 471907 := by
  apply prime_certificate 471907 2 [2, 3, 3, 3, 3, 3, 971] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_971
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_475679 : Nat.Prime 475679 := by
  apply prime_certificate 475679 7 [2, 7, 61, 557] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_61
    · exact prime_557
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_496703 : Nat.Prime 496703 := by
  apply prime_certificate 496703 5 [2, 248351] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_248351
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_498791 : Nat.Prime 498791 := by
  apply prime_certificate 498791 13 [2, 5, 31, 1609] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_1609
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_503159 : Nat.Prime 503159 := by
  apply prime_certificate 503159 13 [2, 19, 13241] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_13241
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_510529 : Nat.Prime 510529 := by
  apply prime_certificate 510529 11 [2, 2, 2, 2, 2, 2, 3, 2659] (by decide)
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
    · exact prime_2659
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_518867 : Nat.Prime 518867 := by
  apply prime_certificate 518867 2 [2, 61, 4253] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_4253
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_572321 : Nat.Prime 572321 := by
  apply prime_certificate 572321 3 [2, 2, 2, 2, 2, 5, 7, 7, 73] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_73
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_575693 : Nat.Prime 575693 := by
  apply prime_certificate 575693 2 [2, 2, 13, 11071] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_11071
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_599591 : Nat.Prime 599591 := by
  apply prime_certificate 599591 11 [2, 5, 17, 3527] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_3527
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_621347 : Nat.Prime 621347 := by
  apply prime_certificate 621347 2 [2, 11, 61, 463] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_61
    · exact prime_463
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_644051 : Nat.Prime 644051 := by
  apply prime_certificate 644051 2 [2, 5, 5, 11, 1171] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_1171
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_644101 : Nat.Prime 644101 := by
  apply prime_certificate 644101 2 [2, 2, 3, 5, 5, 19, 113] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_113
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_721129 : Nat.Prime 721129 := by
  apply prime_certificate 721129 7 [2, 2, 2, 3, 30047] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_30047
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_835739 : Nat.Prime 835739 := by
  apply prime_certificate 835739 2 [2, 417869] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_417869
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_847361 : Nat.Prime 847361 := by
  apply prime_certificate 847361 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 331] (by decide)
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
    · exact prime_5
    · exact prime_331
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_946411 : Nat.Prime 946411 := by
  apply prime_certificate 946411 10 [2, 3, 5, 31547] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_31547
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_948263 : Nat.Prime 948263 := by
  apply prime_certificate 948263 7 [2, 7, 67733] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_67733
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1029473 : Nat.Prime 1029473 := by
  apply prime_certificate 1029473 3 [2, 2, 2, 2, 2, 53, 607] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_53
    · exact prime_607
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1167937 : Nat.Prime 1167937 := by
  apply prime_certificate 1167937 5 [2, 2, 2, 2, 2, 2, 3, 7, 11, 79] (by decide)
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
    · exact prime_7
    · exact prime_11
    · exact prime_79
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1304627 : Nat.Prime 1304627 := by
  apply prime_certificate 1304627 2 [2, 47, 13879] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_13879
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1317989 : Nat.Prime 1317989 := by
  apply prime_certificate 1317989 3 [2, 2, 7, 103, 457] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_103
    · exact prime_457
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1318739 : Nat.Prime 1318739 := by
  apply prime_certificate 1318739 2 [2, 773, 853] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_773
    · exact prime_853
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1340723 : Nat.Prime 1340723 := by
  apply prime_certificate 1340723 2 [2, 17, 47, 839] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_47
    · exact prime_839
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1683749 : Nat.Prime 1683749 := by
  apply prime_certificate 1683749 2 [2, 2, 11, 17, 2251] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_2251
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1694723 : Nat.Prime 1694723 := by
  apply prime_certificate 1694723 2 [2, 847361] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_847361
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_1718863 : Nat.Prime 1718863 := by
  apply prime_certificate 1718863 3 [2, 3, 286477] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_286477
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1738703 : Nat.Prime 1738703 := by
  apply prime_certificate 1738703 5 [2, 7, 124193] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_124193
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1858033 : Nat.Prime 1858033 := by
  apply prime_certificate 1858033 20 [2, 2, 2, 2, 3, 3, 3, 11, 17, 23] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_23
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1909231 : Nat.Prime 1909231 := by
  apply prime_certificate 1909231 3 [2, 3, 5, 23, 2767] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_2767
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2330021 : Nat.Prime 2330021 := by
  apply prime_certificate 2330021 13 [2, 2, 5, 7, 11, 17, 89] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_89
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2444111 : Nat.Prime 2444111 := by
  apply prime_certificate 2444111 13 [2, 5, 244411] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_244411
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2527981 : Nat.Prime 2527981 := by
  apply prime_certificate 2527981 2 [2, 2, 3, 5, 7, 13, 463] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_463
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2589623 : Nat.Prime 2589623 := by
  apply prime_certificate 2589623 5 [2, 7, 109, 1697] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_109
    · exact prime_1697
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2681447 : Nat.Prime 2681447 := by
  apply prime_certificate 2681447 5 [2, 1340723] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1340723
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2740831 : Nat.Prime 2740831 := by
  apply prime_certificate 2740831 6 [2, 3, 5, 103, 887] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_103
    · exact prime_887
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2845561 : Nat.Prime 2845561 := by
  apply prime_certificate 2845561 7 [2, 2, 2, 3, 5, 23, 1031] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_1031
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3007853 : Nat.Prime 3007853 := by
  apply prime_certificate 3007853 2 [2, 2, 19, 19, 2083] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_19
    · exact prime_2083
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3127141 : Nat.Prime 3127141 := by
  apply prime_certificate 3127141 2 [2, 2, 3, 3, 3, 5, 5791] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5791
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3482779 : Nat.Prime 3482779 := by
  apply prime_certificate 3482779 10 [2, 3, 13, 44651] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_44651
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3870793 : Nat.Prime 3870793 := by
  apply prime_certificate 3870793 7 [2, 2, 2, 3, 3, 37, 1453] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_37
    · exact prime_1453
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4097869 : Nat.Prime 4097869 := by
  apply prime_certificate 4097869 10 [2, 2, 3, 41, 8329] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_8329
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4435933 : Nat.Prime 4435933 := by
  apply prime_certificate 4435933 2 [2, 2, 3, 369661] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_369661
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4482799 : Nat.Prime 4482799 := by
  apply prime_certificate 4482799 3 [2, 3, 17, 71, 619] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_71
    · exact prime_619
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4744423 : Nat.Prime 4744423 := by
  apply prime_certificate 4744423 3 [2, 3, 3, 229, 1151] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_229
    · exact prime_1151
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4858081 : Nat.Prime 4858081 := by
  apply prime_certificate 4858081 13 [2, 2, 2, 2, 2, 3, 5, 29, 349] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_349
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4885523 : Nat.Prime 4885523 := by
  apply prime_certificate 4885523 2 [2, 23, 106207] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_106207
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4888223 : Nat.Prime 4888223 := by
  apply prime_certificate 4888223 5 [2, 2444111] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_2444111
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_5278423 : Nat.Prime 5278423 := by
  apply prime_certificate 5278423 6 [2, 3, 41, 43, 499] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_43
    · exact prime_499
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5985493 : Nat.Prime 5985493 := by
  apply prime_certificate 5985493 6 [2, 2, 3, 498791] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_498791
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6003871 : Nat.Prime 6003871 := by
  apply prime_certificate 6003871 11 [2, 3, 5, 29, 67, 103] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_67
    · exact prime_103
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6289037 : Nat.Prime 6289037 := by
  apply prime_certificate 6289037 2 [2, 2, 13, 120943] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_120943
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6384467 : Nat.Prime 6384467 := by
  apply prime_certificate 6384467 2 [2, 11, 29, 10007] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_29
    · exact prime_10007
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6783083 : Nat.Prime 6783083 := by
  apply prime_certificate 6783083 2 [2, 163, 20807] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_163
    · exact prime_20807
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_7211291 : Nat.Prime 7211291 := by
  apply prime_certificate 7211291 2 [2, 5, 721129] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_721129
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_7550513 : Nat.Prime 7550513 := by
  apply prime_certificate 7550513 3 [2, 2, 2, 2, 471907] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_471907
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7986071 : Nat.Prime 7986071 := by
  apply prime_certificate 7986071 7 [2, 5, 101, 7907] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_101
    · exact prime_7907
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9299201 : Nat.Prime 9299201 := by
  apply prime_certificate 9299201 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 1453] (by decide)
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
    · exact prime_5
    · exact prime_5
    · exact prime_1453
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9651797 : Nat.Prime 9651797 := by
  apply prime_certificate 9651797 2 [2, 2, 7, 11, 31337] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_31337
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9699713 : Nat.Prime 9699713 := by
  apply prime_certificate 9699713 5 [2, 2, 2, 2, 2, 2, 2, 11, 83, 83] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_83
    · exact prime_83
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_10654799 : Nat.Prime 10654799 := by
  apply prime_certificate 10654799 7 [2, 7, 11, 43, 1609] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_43
    · exact prime_1609
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_10705549 : Nat.Prime 10705549 := by
  apply prime_certificate 10705549 11 [2, 2, 3, 7, 127447] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_127447
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11455387 : Nat.Prime 11455387 := by
  apply prime_certificate 11455387 2 [2, 3, 1909231] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1909231
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_12725093 : Nat.Prime 12725093 := by
  apply prime_certificate 12725093 2 [2, 2, 463, 6871] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_463
    · exact prime_6871
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_12725483 : Nat.Prime 12725483 := by
  apply prime_certificate 12725483 2 [2, 7, 11, 82633] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_82633
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13107911 : Nat.Prime 13107911 := by
  apply prime_certificate 13107911 13 [2, 5, 19, 19, 3631] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_19
    · exact prime_3631
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14592709 : Nat.Prime 14592709 := by
  apply prime_certificate 14592709 7 [2, 2, 3, 3, 13, 31181] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_31181
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14657431 : Nat.Prime 14657431 := by
  apply prime_certificate 14657431 3 [2, 3, 5, 311, 1571] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_311
    · exact prime_1571
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_15101027 : Nat.Prime 15101027 := by
  apply prime_certificate 15101027 2 [2, 7550513] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_7550513
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_15424873 : Nat.Prime 15424873 := by
  apply prime_certificate 15424873 10 [2, 2, 2, 3, 683, 941] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_683
    · exact prime_941
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_16499933 : Nat.Prime 16499933 := by
  apply prime_certificate 16499933 2 [2, 2, 197, 20939] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_197
    · exact prime_20939
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_17931197 : Nat.Prime 17931197 := by
  apply prime_certificate 17931197 2 [2, 2, 4482799] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_4482799
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_19888291 : Nat.Prime 19888291 := by
  apply prime_certificate 19888291 10 [2, 3, 3, 5, 137, 1613] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_137
    · exact prime_1613
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_23488187 : Nat.Prime 23488187 := by
  apply prime_certificate 23488187 2 [2, 17, 17, 40637] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_17
    · exact prime_40637
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_26092541 : Nat.Prime 26092541 := by
  apply prime_certificate 26092541 2 [2, 2, 5, 1304627] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_1304627
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_28616051 : Nat.Prime 28616051 := by
  apply prime_certificate 28616051 2 [2, 5, 5, 572321] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_572321
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_29148487 : Nat.Prime 29148487 := by
  apply prime_certificate 29148487 5 [2, 3, 4858081] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4858081
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_30926333 : Nat.Prime 30926333 := by
  apply prime_certificate 30926333 2 [2, 2, 17, 454799] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_454799
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_33576929 : Nat.Prime 33576929 := by
  apply prime_certificate 33576929 15 [2, 2, 2, 2, 2, 7, 11, 13627] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_13627
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_40427011 : Nat.Prime 40427011 := by
  apply prime_certificate 40427011 2 [2, 3, 3, 5, 13, 109, 317] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_109
    · exact prime_317
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_46449349 : Nat.Prime 46449349 := by
  apply prime_certificate 46449349 2 [2, 2, 3, 11, 47, 7487] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_47
    · exact prime_7487
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_52185083 : Nat.Prime 52185083 := by
  apply prime_certificate 52185083 2 [2, 26092541] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_26092541
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_52408429 : Nat.Prime 52408429 := by
  apply prime_certificate 52408429 2 [2, 2, 3, 37, 118037] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_118037
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_54430423 : Nat.Prime 54430423 := by
  apply prime_certificate 54430423 17 [2, 3, 61, 127, 1171] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_127
    · exact prime_1171
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_61010029 : Nat.Prime 61010029 := by
  apply prime_certificate 61010029 2 [2, 2, 3, 3, 1694723] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1694723
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_68658253 : Nat.Prime 68658253 := by
  apply prime_certificate 68658253 2 [2, 2, 3, 13, 73, 6029] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_73
    · exact prime_6029
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_69553163 : Nat.Prime 69553163 := by
  apply prime_certificate 69553163 2 [2, 7, 71, 167, 419] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_71
    · exact prime_167
    · exact prime_419
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_73751971 : Nat.Prime 73751971 := by
  apply prime_certificate 73751971 2 [2, 3, 5, 1553, 1583] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1553
    · exact prime_1583
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_81332389 : Nat.Prime 81332389 := by
  apply prime_certificate 81332389 6 [2, 2, 3, 3, 19, 118907] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_118907
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_82899077 : Nat.Prime 82899077 := by
  apply prime_certificate 82899077 2 [2, 2, 13, 293, 5441] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_293
    · exact prime_5441
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_86667461 : Nat.Prime 86667461 := by
  apply prime_certificate 86667461 2 [2, 2, 5, 11, 11, 59, 607] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_59
    · exact prime_607
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_89674253 : Nat.Prime 89674253 := by
  apply prime_certificate 89674253 2 [2, 2, 17, 1318739] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_1318739
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_100560007 : Nat.Prime 100560007 := by
  apply prime_certificate 100560007 3 [2, 3, 3, 37, 150991] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_37
    · exact prime_150991
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_139106327 : Nat.Prime 139106327 := by
  apply prime_certificate 139106327 5 [2, 69553163] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_69553163
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_139944617 : Nat.Prime 139944617 := by
  apply prime_certificate 139944617 3 [2, 2, 2, 7, 97, 25763] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_97
    · exact prime_25763
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_140413729 : Nat.Prime 140413729 := by
  apply prime_certificate 140413729 29 [2, 2, 2, 2, 2, 3, 7, 13, 16073] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_16073
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_154107001 : Nat.Prime 154107001 := by
  apply prime_certificate 154107001 7 [2, 2, 2, 3, 3, 5, 5, 5, 17123] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_17123
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_163960837 : Nat.Prime 163960837 := by
  apply prime_certificate 163960837 5 [2, 2, 3, 13, 23, 45697] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_23
    · exact prime_45697
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_171696307 : Nat.Prime 171696307 := by
  apply prime_certificate 171696307 2 [2, 3, 28616051] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_28616051
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_171996647 : Nat.Prime 171996647 := by
  apply prime_certificate 171996647 7 [2, 37, 43, 191, 283] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_43
    · exact prime_191
    · exact prime_283
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_197262911 : Nat.Prime 197262911 := by
  apply prime_certificate 197262911 17 [2, 5, 13, 37, 41011] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_37
    · exact prime_41011
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_223092907 : Nat.Prime 223092907 := by
  apply prime_certificate 223092907 2 [2, 3, 37, 263, 3821] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_263
    · exact prime_3821
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_264022783 : Nat.Prime 264022783 := by
  apply prime_certificate 264022783 3 [2, 3, 47, 257, 3643] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_257
    · exact prime_3643
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_299250793 : Nat.Prime 299250793 := by
  apply prime_certificate 299250793 5 [2, 2, 2, 3, 3, 23, 157, 1151] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_157
    · exact prime_1151
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_305040313 : Nat.Prime 305040313 := by
  apply prime_certificate 305040313 5 [2, 2, 2, 3, 3, 131, 32341] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_131
    · exact prime_32341
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_319583899 : Nat.Prime 319583899 := by
  apply prime_certificate 319583899 2 [2, 3, 3, 31, 463, 1237] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
    · exact prime_463
    · exact prime_1237
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_339176441 : Nat.Prime 339176441 := by
  apply prime_certificate 339176441 3 [2, 2, 2, 5, 47, 180413] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_47
    · exact prime_180413
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_368119597 : Nat.Prime 368119597 := by
  apply prime_certificate 368119597 2 [2, 2, 3, 13, 109, 21649] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_109
    · exact prime_21649
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_370274081 : Nat.Prime 370274081 := by
  apply prime_certificate 370274081 6 [2, 2, 2, 2, 2, 5, 11, 101, 2083] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_101
    · exact prime_2083
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_401538493 : Nat.Prime 401538493 := by
  apply prime_certificate 401538493 5 [2, 2, 3, 3, 3, 719, 5171] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_719
    · exact prime_5171
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_426589699 : Nat.Prime 426589699 := by
  apply prime_certificate 426589699 10 [2, 3, 31, 127, 18059] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_127
    · exact prime_18059
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_501225523 : Nat.Prime 501225523 := by
  apply prime_certificate 501225523 2 [2, 3, 7, 23, 518867] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23
    · exact prime_518867
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_527997857 : Nat.Prime 527997857 := by
  apply prime_certificate 527997857 3 [2, 2, 2, 2, 2, 16499933] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_16499933
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_563260067 : Nat.Prime 563260067 := by
  apply prime_certificate 563260067 2 [2, 599, 470167] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_599
    · exact prime_470167
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_645245437 : Nat.Prime 645245437 := by
  apply prime_certificate 645245437 2 [2, 2, 3, 11, 4888223] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_4888223
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_834637963 : Nat.Prime 834637963 := by
  apply prime_certificate 834637963 2 [2, 3, 139106327] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_139106327
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_973301669 : Nat.Prime 973301669 := by
  apply prime_certificate 973301669 2 [2, 2, 31, 2087, 3761] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_2087
    · exact prime_3761
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1064968871 : Nat.Prime 1064968871 := by
  apply prime_certificate 1064968871 7 [2, 5, 7, 2531, 6011] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_2531
    · exact prime_6011
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1160943613 : Nat.Prime 1160943613 := by
  apply prime_certificate 1160943613 2 [2, 2, 3, 3613, 26777] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3613
    · exact prime_26777
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1265200439 : Nat.Prime 1265200439 := by
  apply prime_certificate 1265200439 29 [2, 43, 43, 342131] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_43
    · exact prime_342131
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1483488961 : Nat.Prime 1483488961 := by
  apply prime_certificate 1483488961 7 [2, 2, 2, 2, 2, 2, 3, 5, 23, 67187] (by decide)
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
    · exact prime_5
    · exact prime_23
    · exact prime_67187
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1599018931 : Nat.Prime 1599018931 := by
  apply prime_certificate 1599018931 2 [2, 3, 3, 5, 113, 157229] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_113
    · exact prime_157229
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1623628723 : Nat.Prime 1623628723 := by
  apply prime_certificate 1623628723 2 [2, 3, 4507, 60041] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4507
    · exact prime_60041
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1635036539 : Nat.Prime 1635036539 := by
  apply prime_certificate 1635036539 2 [2, 53, 15424873] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_15424873
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1659142769 : Nat.Prime 1659142769 := by
  apply prime_certificate 1659142769 3 [2, 2, 2, 2, 71, 487, 2999] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_71
    · exact prime_487
    · exact prime_2999
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1900470809 : Nat.Prime 1900470809 := by
  apply prime_certificate 1900470809 3 [2, 2, 2, 109, 373, 5843] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_109
    · exact prime_373
    · exact prime_5843
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2004902093 : Nat.Prime 2004902093 := by
  apply prime_certificate 2004902093 2 [2, 2, 501225523] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_501225523
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2129937743 : Nat.Prime 2129937743 := by
  apply prime_certificate 2129937743 5 [2, 1064968871] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1064968871
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2724629693 : Nat.Prime 2724629693 := by
  apply prime_certificate 2724629693 2 [2, 2, 29, 23488187] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_29
    · exact prime_23488187
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3187028321 : Nat.Prime 3187028321 := by
  apply prime_certificate 3187028321 15 [2, 2, 2, 2, 2, 5, 7, 2845561] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_2845561
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5143801319 : Nat.Prime 5143801319 := by
  apply prime_certificate 5143801319 13 [2, 67, 677, 56701] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_67
    · exact prime_677
    · exact prime_56701
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5310162397 : Nat.Prime 5310162397 := by
  apply prime_certificate 5310162397 5 [2, 2, 3, 3, 7, 11, 41, 46723] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_41
    · exact prime_46723
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6194174729 : Nat.Prime 6194174729 := by
  apply prime_certificate 6194174729 3 [2, 2, 2, 7, 29, 31, 61, 2017] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_31
    · exact prime_61
    · exact prime_2017
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6325483951 : Nat.Prime 6325483951 := by
  apply prime_certificate 6325483951 6 [2, 3, 3, 5, 5, 83, 163, 1039] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_83
    · exact prime_163
    · exact prime_1039
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6371318651 : Nat.Prime 6371318651 := by
  apply prime_certificate 6371318651 2 [2, 5, 5, 17, 89, 84221] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_89
    · exact prime_84221
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6469693291 : Nat.Prime 6469693291 := by
  apply prime_certificate 6469693291 3 [2, 3, 3, 3, 5, 2677, 8951] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_2677
    · exact prime_8951
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7020117007 : Nat.Prime 7020117007 := by
  apply prime_certificate 7020117007 6 [2, 3, 7, 7, 41, 59, 9871] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_41
    · exact prime_59
    · exact prime_9871
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7372753589 : Nat.Prime 7372753589 := by
  apply prime_certificate 7372753589 2 [2, 2, 307, 6003871] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_307
    · exact prime_6003871
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11270328967 : Nat.Prime 11270328967 := by
  apply prime_certificate 11270328967 5 [2, 3, 3, 13, 359, 134161] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_359
    · exact prime_134161
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_12921089827 : Nat.Prime 12921089827 := by
  apply prime_certificate 12921089827 2 [2, 3, 1279, 1683749] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1279
    · exact prime_1683749
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_16885865063 : Nat.Prime 16885865063 := by
  apply prime_certificate 16885865063 5 [2, 11, 811, 946411] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_811
    · exact prime_946411
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20069444389 : Nat.Prime 20069444389 := by
  apply prime_certificate 20069444389 2 [2, 2, 3, 7, 139, 1718863] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_139
    · exact prime_1718863
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21042597143 : Nat.Prime 21042597143 := by
  apply prime_certificate 21042597143 5 [2, 7, 7, 29, 1637, 4523] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_29
    · exact prime_1637
    · exact prime_4523
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_33906754487 : Nat.Prime 33906754487 := by
  apply prime_certificate 33906754487 5 [2, 11, 59, 167, 156421] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_59
    · exact prime_167
    · exact prime_156421
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_37339151323 : Nat.Prime 37339151323 := by
  apply prime_certificate 37339151323 2 [2, 3, 11, 17, 67, 496703] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_67
    · exact prime_496703
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39174298193 : Nat.Prime 39174298193 := by
  apply prime_certificate 39174298193 3 [2, 2, 2, 2, 19, 37, 3482779] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_37
    · exact prime_3482779
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_50094744649 : Nat.Prime 50094744649 := by
  apply prime_certificate 50094744649 7 [2, 2, 2, 3, 13, 23, 307, 22739] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_23
    · exact prime_307
    · exact prime_22739
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_74127831529 : Nat.Prime 74127831529 := by
  apply prime_certificate 74127831529 7 [2, 2, 2, 3, 139, 2063, 10771] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_139
    · exact prime_2063
    · exact prime_10771
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_82452645943 : Nat.Prime 82452645943 := by
  apply prime_certificate 82452645943 3 [2, 3, 43, 319583899] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_319583899
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_89823578197 : Nat.Prime 89823578197 := by
  apply prime_certificate 89823578197 2 [2, 2, 3, 11, 661, 1029473] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_661
    · exact prime_1029473
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_90018838363 : Nat.Prime 90018838363 := by
  apply prime_certificate 90018838363 2 [2, 3, 17, 19, 46449349] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_19
    · exact prime_46449349
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_109272452999 : Nat.Prime 109272452999 := by
  apply prime_certificate 109272452999 13 [2, 97, 563260067] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_563260067
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_135826010503 : Nat.Prime 135826010503 := by
  apply prime_certificate 135826010503 5 [2, 3, 7, 7, 13, 727, 48883] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_727
    · exact prime_48883
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_150545964367 : Nat.Prime 150545964367 := by
  apply prime_certificate 150545964367 3 [2, 3, 3, 3, 7, 1531, 260137] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_1531
    · exact prime_260137
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_175051697399 : Nat.Prime 175051697399 := by
  apply prime_certificate 175051697399 13 [2, 59, 1483488961] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_1483488961
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_190034825807 : Nat.Prime 190034825807 := by
  apply prime_certificate 190034825807 5 [2, 7, 757, 17931197] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_757
    · exact prime_17931197
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_200560490197 : Nat.Prime 200560490197 := by
  apply prime_certificate 200560490197 2 [2, 2, 3, 11, 311, 4885523] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_311
    · exact prime_4885523
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_251184203311 : Nat.Prime 251184203311 := by
  apply prime_certificate 251184203311 12 [2, 3, 5, 101, 82899077] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_101
    · exact prime_82899077
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_309655650739 : Nat.Prime 309655650739 := by
  apply prime_certificate 309655650739 2 [2, 3, 7, 7372753589] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7372753589
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_350103394799 : Nat.Prime 350103394799 := by
  apply prime_certificate 350103394799 7 [2, 175051697399] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_175051697399
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_443028933647 : Nat.Prime 443028933647 := by
  apply prime_certificate 443028933647 5 [2, 13, 73, 9907, 23561] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_73
    · exact prime_9907
    · exact prime_23561
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_543304042013 : Nat.Prime 543304042013 := by
  apply prime_certificate 543304042013 2 [2, 2, 135826010503] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_135826010503
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_900188383631 : Nat.Prime 900188383631 := by
  apply prime_certificate 900188383631 11 [2, 5, 90018838363] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_90018838363
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1178291901581 : Nat.Prime 1178291901581 := by
  apply prime_certificate 1178291901581 2 [2, 2, 5, 31, 1900470809] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_1900470809
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1204696705339 : Nat.Prime 1204696705339 := by
  apply prime_certificate 1204696705339 2 [2, 3, 3, 3, 7, 3187028321] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_3187028321
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1799772914209 : Nat.Prime 1799772914209 := by
  apply prime_certificate 1799772914209 11 [2, 2, 2, 2, 2, 3, 109, 171996647] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_109
    · exact prime_171996647
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1888786894103 : Nat.Prime 1888786894103 := by
  apply prime_certificate 1888786894103 5 [2, 18097, 52185083] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_18097
    · exact prime_52185083
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1928464858787 : Nat.Prime 1928464858787 := by
  apply prime_certificate 1928464858787 2 [2, 29, 109, 305040313] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_109
    · exact prime_305040313
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2356583803163 : Nat.Prime 2356583803163 := by
  apply prime_certificate 2356583803163 2 [2, 1178291901581] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_1178291901581
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_2644726849987 : Nat.Prime 2644726849987 := by
  apply prime_certificate 2644726849987 2 [2, 3, 13, 33906754487] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_33906754487
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4551121665511 : Nat.Prime 4551121665511 := by
  apply prime_certificate 4551121665511 6 [2, 3, 5, 7, 7, 14479, 213827] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_14479
    · exact prime_213827
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5457964957699 : Nat.Prime 5457964957699 := by
  apply prime_certificate 5457964957699 2 [2, 3, 11, 7219, 11455387] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_7219
    · exact prime_11455387
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7420738134871 : Nat.Prime 7420738134871 := by
  apply prime_certificate 7420738134871 3 [2, 3, 3, 5, 82452645943] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_82452645943
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_8324970835777 : Nat.Prime 8324970835777 := by
  apply prime_certificate 8324970835777 5 [2, 2, 2, 2, 2, 2, 3, 7, 6194174729] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_6194174729
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_8620318765627 : Nat.Prime 8620318765627 := by
  apply prime_certificate 8620318765627 2 [2, 3, 1123, 21323, 59999] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1123
    · exact prime_21323
    · exact prime_59999
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11518752274823 : Nat.Prime 11518752274823 := by
  apply prime_certificate 11518752274823 5 [2, 13, 443028933647] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_443028933647
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_13457716227127 : Nat.Prime 13457716227127 := by
  apply prime_certificate 13457716227127 3 [2, 3, 3, 3, 677, 368119597] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_677
    · exact prime_368119597
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14567273511821 : Nat.Prime 14567273511821 := by
  apply prime_certificate 14567273511821 2 [2, 2, 5, 439, 1659142769] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_439
    · exact prime_1659142769
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_17766064960513 : Nat.Prime 17766064960513 := by
  apply prime_certificate 17766064960513 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 17, 30926333] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_30926333
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21448615567823 : Nat.Prime 21448615567823 := by
  apply prime_certificate 21448615567823 5 [2, 73, 83, 199, 607, 14653] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_73
    · exact prime_83
    · exact prime_199
    · exact prime_607
    · exact prime_14653
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21935757849037 : Nat.Prime 21935757849037 := by
  apply prime_certificate 21935757849037 2 [2, 2, 3, 23, 11717, 6783083] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_11717
    · exact prime_6783083
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_37573374668941 : Nat.Prime 37573374668941 := by
  apply prime_certificate 37573374668941 6 [2, 2, 3, 3, 3, 5, 11, 6325483951] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_6325483951
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39497129034379 : Nat.Prime 39497129034379 := by
  apply prime_certificate 39497129034379 2 [2, 3, 17, 2767, 139944617] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_2767
    · exact prime_139944617
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_40616821831433 : Nat.Prime 40616821831433 := by
  apply prime_certificate 40616821831433 3 [2, 2, 2, 7, 11, 79, 834637963] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_79
    · exact prime_834637963
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_46157228897917 : Nat.Prime 46157228897917 := by
  apply prime_certificate 46157228897917 2 [2, 2, 3, 59, 67, 101, 1087, 8863] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_67
    · exact prime_101
    · exact prime_1087
    · exact prime_8863
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_51180823124051 : Nat.Prime 51180823124051 := by
  apply prime_certificate 51180823124051 2 [2, 5, 5, 199, 5143801319] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_199
    · exact prime_5143801319
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_57958195560649 : Nat.Prime 57958195560649 := by
  apply prime_certificate 57958195560649 7 [2, 2, 2, 3, 257, 32429, 289759] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_257
    · exact prime_32429
    · exact prime_289759
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_59675703581303 : Nat.Prime 59675703581303 := by
  apply prime_certificate 59675703581303 5 [2, 4744423, 6289037] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_4744423
    · exact prime_6289037
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_63232616686579 : Nat.Prime 63232616686579 := by
  apply prime_certificate 63232616686579 3 [2, 3, 107, 15427, 6384467] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_107
    · exact prime_15427
    · exact prime_6384467
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_63406455024013 : Nat.Prime 63406455024013 := by
  apply prime_certificate 63406455024013 2 [2, 2, 3, 17657, 299250793] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17657
    · exact prime_299250793
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_64510503454231 : Nat.Prime 64510503454231 := by
  apply prime_certificate 64510503454231 7 [2, 3, 5, 23, 185813, 503159] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_185813
    · exact prime_503159
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_113225098050191 : Nat.Prime 113225098050191 := by
  apply prime_certificate 113225098050191 7 [2, 5, 7, 67, 719, 33576929] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_67
    · exact prime_719
    · exact prime_33576929
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_304250263527281 : Nat.Prime 304250263527281 := by
  apply prime_certificate 304250263527281 6 [2, 2, 2, 2, 5, 7, 543304042013] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_543304042013
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_455856201132863 : Nat.Prime 455856201132863 := by
  apply prime_certificate 455856201132863 5 [2, 42923, 5310162397] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_42923
    · exact prime_5310162397
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_757317532667077 : Nat.Prime 757317532667077 := by
  apply prime_certificate 757317532667077 5 [2, 2, 3, 3, 3, 179, 39174298193] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_179
    · exact prime_39174298193
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1569352383091963 : Nat.Prime 1569352383091963 := by
  apply prime_certificate 1569352383091963 2 [2, 3, 3, 7, 7, 61043, 29148487] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_61043
    · exact prime_29148487
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1643910574688843 : Nat.Prime 1643910574688843 := by
  apply prime_certificate 1643910574688843 2 [2, 15101027, 54430423] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_15101027
    · exact prime_54430423
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1727218490417111 : Nat.Prime 1727218490417111 := by
  apply prime_certificate 1727218490417111 23 [2, 5, 997, 1009, 171696307] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_997
    · exact prime_1009
    · exact prime_171696307
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3033011334435743 : Nat.Prime 3033011334435743 := by
  apply prime_certificate 3033011334435743 5 [2, 11, 11, 19, 631, 20771, 50329] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_11
    · exact prime_19
    · exact prime_631
    · exact prime_20771
    · exact prime_50329
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4178556641390171 : Nat.Prime 4178556641390171 := by
  apply prime_certificate 4178556641390171 29 [2, 5, 13, 47, 307, 19141, 116381] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_47
    · exact prime_307
    · exact prime_19141
    · exact prime_116381
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4614365654492507 : Nat.Prime 4614365654492507 := by
  apply prime_certificate 4614365654492507 2 [2, 11, 233, 900188383631] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_233
    · exact prime_900188383631
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4790810495543113 : Nat.Prime 4790810495543113 := by
  apply prime_certificate 4790810495543113 5 [2, 2, 2, 3, 3, 3, 3, 3, 53, 109, 426589699] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_53
    · exact prime_109
    · exact prime_426589699
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5815810841137543 : Nat.Prime 5815810841137543 := by
  apply prime_certificate 5815810841137543 6 [2, 3, 3, 7, 46157228897917] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_46157228897917
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7852600712546747 : Nat.Prime 7852600712546747 := by
  apply prime_certificate 7852600712546747 2 [2, 13, 17, 17766064960513] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_17
    · exact prime_17766064960513
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_10416709020617573 : Nat.Prime 10416709020617573 := by
  apply prime_certificate 10416709020617573 2 [2, 2, 23, 113225098050191] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_113225098050191
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11689193122893821 : Nat.Prime 11689193122893821 := by
  apply prime_certificate 11689193122893821 2 [2, 2, 5, 45233, 12921089827] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_45233
    · exact prime_12921089827
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13025494942386799 : Nat.Prime 13025494942386799 := by
  apply prime_certificate 13025494942386799 3 [2, 3, 19867, 109272452999] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19867
    · exact prime_109272452999
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13082761331670077 : Nat.Prime 13082761331670077 := by
  apply prime_certificate 13082761331670077 2 [2, 2, 23, 23, 2297, 34487, 78049] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_23
    · exact prime_2297
    · exact prime_34487
    · exact prime_78049
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_15252817429830887 : Nat.Prime 15252817429830887 := by
  apply prime_certificate 15252817429830887 5 [2, 311, 11251, 46229, 47147] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_311
    · exact prime_11251
    · exact prime_46229
    · exact prime_47147
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_27560481657312133 : Nat.Prime 27560481657312133 := by
  apply prime_certificate 27560481657312133 5 [2, 2, 3, 3, 23, 67, 213217, 2330021] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_67
    · exact prime_213217
    · exact prime_2330021
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39278044287207769 : Nat.Prime 39278044287207769 := by
  apply prime_certificate 39278044287207769 11 [2, 2, 2, 3, 7, 1553, 150545964367] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1553
    · exact prime_150545964367
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39438815024936087 : Nat.Prime 39438815024936087 := by
  apply prime_certificate 39438815024936087 5 [2, 311, 63406455024013] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_311
    · exact prime_63406455024013
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_59755842971954879 : Nat.Prime 59755842971954879 := by
  apply prime_certificate 59755842971954879 7 [2, 7, 199, 21448615567823] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_199
    · exact prime_21448615567823
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_101504616502501061 : Nat.Prime 101504616502501061 := by
  apply prime_certificate 101504616502501061 2 [2, 2, 5, 19, 101, 2644726849987] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_101
    · exact prime_2644726849987
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_485126309823484891 : Nat.Prime 485126309823484891 := by
  apply prime_certificate 485126309823484891 7 [2, 3, 5, 11, 39371, 37339151323] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_39371
    · exact prime_37339151323
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_614889782588491517 : Nat.Prime 614889782588491517 := by
  apply prime_certificate 614889782588491517 2 [2, 2, 89, 1727218490417111] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_89
    · exact prime_1727218490417111
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_942723143684447261 : Nat.Prime 942723143684447261 := by
  apply prime_certificate 942723143684447261 2 [2, 2, 5, 11399, 315467, 13107911] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11399
    · exact prime_315467
    · exact prime_13107911
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5731024160642353637 : Nat.Prime 5731024160642353637 := by
  apply prime_certificate 5731024160642353637 2 [2, 2, 7, 449, 455856201132863] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_449
    · exact prime_455856201132863
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7882563686054313271 : Nat.Prime 7882563686054313271 := by
  apply prime_certificate 7882563686054313271 3 [2, 3, 5, 7, 17, 37, 59675703581303] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_37
    · exact prime_59675703581303
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7922888103304218529 : Nat.Prime 7922888103304218529 := by
  apply prime_certificate 7922888103304218529 43 [2, 2, 2, 2, 2, 3, 3, 3, 11, 11, 11, 17, 31847, 12725483] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_11
    · exact prime_17
    · exact prime_31847
    · exact prime_12725483
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_32433298565759529467 : Nat.Prime 32433298565759529467 := by
  apply prime_certificate 32433298565759529467 5 [2, 7, 199, 1987, 15823, 370274081] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_199
    · exact prime_1987
    · exact prime_15823
    · exact prime_370274081
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_32589158477190044789 : Nat.Prime 32589158477190044789 := by
  apply prime_certificate 32589158477190044789 2 [2, 2, 29, 61, 67, 10789, 6371318651] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_29
    · exact prime_61
    · exact prime_67
    · exact prime_10789
    · exact prime_6371318651
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_34685653277754355109 : Nat.Prime 34685653277754355109 := by
  apply prime_certificate 34685653277754355109 2 [2, 2, 169427, 51180823124051] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_169427
    · exact prime_51180823124051
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_63665527707605893093 : Nat.Prime 63665527707605893093 := by
  apply prime_certificate 63665527707605893093 2 [2, 2, 3, 37, 89674253, 1599018931] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_89674253
    · exact prime_1599018931
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_78825636860543132711 : Nat.Prime 78825636860543132711 := by
  apply prime_certificate 78825636860543132711 7 [2, 5, 7882563686054313271] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7882563686054313271
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_162945319839338818009 : Nat.Prime 162945319839338818009 := by
  apply prime_certificate 162945319839338818009 13 [2, 2, 2, 3, 3, 3, 67, 193, 787, 74127831529] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_67
    · exact prime_193
    · exact prime_787
    · exact prime_74127831529
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_212372265922327639967 : Nat.Prime 212372265922327639967 := by
  apply prime_certificate 212372265922327639967 5 [2, 1777, 59755842971954879] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1777
    · exact prime_59755842971954879
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_261397030391404055173 : Nat.Prime 261397030391404055173 := by
  apply prime_certificate 261397030391404055173 5 [2, 2, 3, 3, 53, 3373, 40616821831433] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_53
    · exact prime_3373
    · exact prime_40616821831433
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_403568031593679712787 : Nat.Prime 403568031593679712787 := by
  apply prime_certificate 403568031593679712787 2 [2, 13, 29, 47, 809, 1249, 11270328967] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_29
    · exact prime_47
    · exact prime_809
    · exact prime_1249
    · exact prime_11270328967
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_711388911358374445901 : Nat.Prime 711388911358374445901 := by
  apply prime_certificate 711388911358374445901 3 [2, 2, 5, 5, 11, 191, 257, 263, 50094744649] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_191
    · exact prime_257
    · exact prime_263
    · exact prime_50094744649
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1922760350154212639131 : Nat.Prime 1922760350154212639131 := by
  apply prime_certificate 1922760350154212639131 2 [2, 3, 3, 5, 1265200439, 16885865063] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_1265200439
    · exact prime_16885865063
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7587124995441457093571 : Nat.Prime 7587124995441457093571 := by
  apply prime_certificate 7587124995441457093571 2 [2, 5, 27529, 27560481657312133] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_27529
    · exact prime_27560481657312133
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20059452898425291889873 : Nat.Prime 20059452898425291889873 := by
  apply prime_certificate 20059452898425291889873 5 [2, 2, 2, 2, 3, 3, 73751971, 1888786894103] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_73751971
    · exact prime_1888786894103
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_36491259098522514325867 : Nat.Prime 36491259098522514325867 := by
  apply prime_certificate 36491259098522514325867 2 [2, 3, 527997857, 11518752274823] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_527997857
    · exact prime_11518752274823
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_43788793622185321890533 : Nat.Prime 43788793622185321890533 := by
  apply prime_certificate 43788793622185321890533 2 [2, 2, 11, 31, 6701, 4790810495543113] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_31
    · exact prime_6701
    · exact prime_4790810495543113
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_117288381359406970983379 : Nat.Prime 117288381359406970983379 := by
  apply prime_certificate 117288381359406970983379 2 [2, 3, 192583, 101504616502501061] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_192583
    · exact prime_101504616502501061
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_147656902597385252770817 : Nat.Prime 147656902597385252770817 := by
  apply prime_certificate 147656902597385252770817 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 19, 19, 149, 197, 257, 743, 322463] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_17
    · exact prime_19
    · exact prime_19
    · exact prime_149
    · exact prime_197
    · exact prime_257
    · exact prime_743
    · exact prime_322463
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_226910142008617256091283 : Nat.Prime 226910142008617256091283 := by
  apply prime_certificate 226910142008617256091283 2 [2, 3, 4783, 18233, 159161, 2724629693] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4783
    · exact prime_18233
    · exact prime_159161
    · exact prime_2724629693
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_248988425706322964324363 : Nat.Prime 248988425706322964324363 := by
  apply prime_certificate 248988425706322964324363 5 [2, 7, 149, 1167937, 2527981, 40427011] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_149
    · exact prime_1167937
    · exact prime_2527981
    · exact prime_40427011
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_343372072055628231090287 : Nat.Prime 343372072055628231090287 := by
  apply prime_certificate 343372072055628231090287 10 [2, 7, 17, 475679, 3033011334435743] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_475679
    · exact prime_3033011334435743
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_519121560279294421749331 : Nat.Prime 519121560279294421749331 := by
  apply prime_certificate 519121560279294421749331 2 [2, 3, 5, 83, 5278423, 39497129034379] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_83
    · exact prime_5278423
    · exact prime_39497129034379
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_996247685497717533307027 : Nat.Prime 996247685497717533307027 := by
  apply prime_certificate 996247685497717533307027 3 [2, 3, 1019, 162945319839338818009] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1019
    · exact prime_162945319839338818009
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1480776456477178384550189 : Nat.Prime 1480776456477178384550189 := by
  apply prime_certificate 1480776456477178384550189 3 [2, 2, 23, 409781, 39278044287207769] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_409781
    · exact prime_39278044287207769
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1700085651370552686195419 : Nat.Prime 1700085651370552686195419 := by
  apply prime_certificate 1700085651370552686195419 2 [2, 127, 811, 1051, 7852600712546747] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_127
    · exact prime_811
    · exact prime_1051
    · exact prime_7852600712546747
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1889608166820939977348093 : Nat.Prime 1889608166820939977348093 := by
  apply prime_certificate 1889608166820939977348093 2 [2, 2, 13, 461, 78825636860543132711] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_461
    · exact prime_78825636860543132711
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2416635343963025112235613 : Nat.Prime 2416635343963025112235613 := by
  apply prime_certificate 2416635343963025112235613 2 [2, 2, 271, 389, 5731024160642353637] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_271
    · exact prime_389
    · exact prime_5731024160642353637
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7858321551080267055879179 : Nat.Prime 7858321551080267055879179 := by
  apply prime_certificate 7858321551080267055879179 2 [2, 11, 644101, 339176441, 1635036539] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_644101
    · exact prime_339176441
    · exact prime_1635036539
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_8246791124322886558159577 : Nat.Prime 8246791124322886558159577 := by
  apply prime_certificate 8246791124322886558159577 5 [2, 2, 2, 7, 155657, 575693, 599591, 2740831] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_155657
    · exact prime_575693
    · exact prime_599591
    · exact prime_2740831
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_12734374870529046650977631 : Nat.Prime 12734374870529046650977631 := by
  apply prime_certificate 12734374870529046650977631 11 [2, 5, 173, 6311, 9661, 457267, 264022783] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_173
    · exact prime_6311
    · exact prime_9661
    · exact prime_457267
    · exact prime_264022783
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14640730144245638059808653 : Nat.Prime 14640730144245638059808653 := by
  apply prime_certificate 14640730144245638059808653 2 [2, 2, 3, 14431, 14537, 5815810841137543] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_14431
    · exact prime_14537
    · exact prime_5815810841137543
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_81959974606747694919073169 : Nat.Prime 81959974606747694919073169 := by
  apply prime_certificate 81959974606747694919073169 3 [2, 2, 2, 2, 35221, 3870793, 37573374668941] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_35221
    · exact prime_3870793
    · exact prime_37573374668941
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_99682835956232008902942269 : Nat.Prime 99682835956232008902942269 := by
  apply prime_certificate 99682835956232008902942269 2 [2, 2, 7, 7, 103, 1747, 1801, 1569352383091963] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_103
    · exact prime_1747
    · exact prime_1801
    · exact prime_1569352383091963
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_168260099772915638810403121 : Nat.Prime 168260099772915638810403121 := by
  apply prime_certificate 168260099772915638810403121 11 [2, 2, 2, 2, 3, 3, 3, 5, 13, 47, 47, 42899, 63232616686579] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_47
    · exact prime_47
    · exact prime_42899
    · exact prime_63232616686579
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_382267147368358876866677063 : Nat.Prime 382267147368358876866677063 := by
  apply prime_certificate 382267147368358876866677063 5 [2, 97, 281, 2131, 163960837, 20069444389] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_281
    · exact prime_2131
    · exact prime_163960837
    · exact prime_20069444389
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_557940830126698960967415493 : Nat.Prime 557940830126698960967415493 := by
  apply prime_certificate 557940830126698960967415493 2 [2, 2, 3, 3, 17, 2243, 1160943613, 350103394799] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_2243
    · exact prime_1160943613
    · exact prime_350103394799
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1564587284668006105393591387 : Nat.Prime 1564587284668006105393591387 := by
  apply prime_certificate 1564587284668006105393591387 11 [2, 3, 11, 29, 41, 21149, 942723143684447261] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_29
    · exact prime_41
    · exact prime_21149
    · exact prime_942723143684447261
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1893278439610576263964957697 : Nat.Prime 1893278439610576263964957697 := by
  apply prime_certificate 1893278439610576263964957697 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 70843, 4435933, 309655650739] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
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
    · exact prime_70843
    · exact prime_4435933
    · exact prime_309655650739
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2416766740794710106159941153 : Nat.Prime 2416766740794710106159941153 := by
  apply prime_certificate 2416766740794710106159941153 3 [2, 2, 2, 2, 2, 3007853, 10654799, 2356583803163] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3007853
    · exact prime_10654799
    · exact prime_2356583803163
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6258349138672024421574365549 : Nat.Prime 6258349138672024421574365549 := by
  apply prime_certificate 6258349138672024421574365549 2 [2, 2, 1564587284668006105393591387] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1564587284668006105393591387
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_17434142409748294981624634279 : Nat.Prime 17434142409748294981624634279 := by
  apply prime_certificate 17434142409748294981624634279 7 [2, 7, 7, 29, 29, 26699, 7922888103304218529] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_29
    · exact prime_29
    · exact prime_26699
    · exact prime_7922888103304218529
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_19402249911470657927940195001 : Nat.Prime 19402249911470657927940195001 := by
  apply prime_certificate 19402249911470657927940195001 22 [2, 2, 2, 3, 3, 5, 5, 5, 5, 7, 81332389, 757317532667077] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_81332389
    · exact prime_757317532667077
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_26813706394505607565825704619 : Nat.Prime 26813706394505607565825704619 := by
  apply prime_certificate 26813706394505607565825704619 2 [2, 3, 257, 66523, 261397030391404055173] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_257
    · exact prime_66523
    · exact prime_261397030391404055173
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_40729680599249024150621323549 : Nat.Prime 40729680599249024150621323549 := by
  apply prime_certificate 40729680599249024150621323549 6 [2, 2, 3, 13, 107, 281, 645245437, 13457716227127] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_107
    · exact prime_281
    · exact prime_645245437
    · exact prime_13457716227127
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_122049815837419282165390090099 : Nat.Prime 122049815837419282165390090099 := by
  apply prime_certificate 122049815837419282165390090099 2 [2, 3, 3, 3, 3, 109, 911, 7587124995441457093571] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_109
    · exact prime_911
    · exact prime_7587124995441457093571
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_234988143064124030408132674801 : Nat.Prime 234988143064124030408132674801 := by
  apply prime_certificate 234988143064124030408132674801 7 [2, 2, 2, 2, 3, 5, 5, 863, 226910142008617256091283] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_863
    · exact prime_226910142008617256091283
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_313814563375469309669243417023 : Nat.Prime 313814563375469309669243417023 := by
  apply prime_certificate 313814563375469309669243417023 3 [2, 3, 3, 17434142409748294981624634279] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17434142409748294981624634279
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_344287035858231868030046020597 : Nat.Prime 344287035858231868030046020597 := by
  apply prime_certificate 344287035858231868030046020597 5 [2, 2, 3, 7, 7, 71, 8246791124322886558159577] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_71
    · exact prime_8246791124322886558159577
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3155631092239667886081817960727 : Nat.Prime 3155631092239667886081817960727 := by
  apply prime_certificate 3155631092239667886081817960727 5 [2, 3319, 14657431, 32433298565759529467] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3319
    · exact prime_14657431
    · exact prime_32433298565759529467
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3217644767340672907899084554281 : Nat.Prime 3217644767340672907899084554281 := by
  apply prime_certificate 3217644767340672907899084554281 13 [2, 2, 2, 3, 5, 26813706394505607565825704619] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_26813706394505607565825704619
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_15238697562692258267413214439433 : Nat.Prime 15238697562692258267413214439433 := by
  apply prime_certificate 15238697562692258267413214439433 10 [2, 2, 2, 3, 11, 151, 382267147368358876866677063] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_151
    · exact prime_382267147368358876866677063
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_115120604753644492364223904082753 : Nat.Prime 115120604753644492364223904082753 := by
  apply prime_certificate 115120604753644492364223904082753 3 [2, 2, 2, 2, 2, 2, 43, 229, 2027, 6907, 68658253, 190034825807] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_229
    · exact prime_2027
    · exact prime_6907
    · exact prime_68658253
    · exact prime_190034825807
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_198036924783266277210734575106201 : Nat.Prime 198036924783266277210734575106201 := by
  apply prime_certificate 198036924783266277210734575106201 15 [2, 2, 2, 5, 5, 523, 1893278439610576263964957697] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_523
    · exact prime_1893278439610576263964957697
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_267064515689275851355624017992987 : Nat.Prime 267064515689275851355624017992987 := by
  apply prime_certificate 267064515689275851355624017992987 2 [2, 7, 89823578197, 212372265922327639967] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_89823578197
    · exact prime_212372265922327639967
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4893796792940919039398864999363563 : Nat.Prime 4893796792940919039398864999363563 := by
  apply prime_certificate 4893796792940919039398864999363563 2 [2, 3, 3, 757, 3127141, 21042597143, 5457964957699] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_757
    · exact prime_3127141
    · exact prime_21042597143
    · exact prime_5457964957699
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_12644620226693809604644790724320521 : Nat.Prime 12644620226693809604644790724320521 := by
  apply prime_certificate 12644620226693809604644790724320521 29 [2, 2, 2, 3, 3, 5, 11, 9299201, 343372072055628231090287] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_9299201
    · exact prime_343372072055628231090287
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_23768741896345550770650537601358411 : Nat.Prime 23768741896345550770650537601358411 := by
  apply prime_certificate 23768741896345550770650537601358411 2 [2, 5, 433, 52408429, 1623628723, 64510503454231] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_433
    · exact prime_52408429
    · exact prime_1623628723
    · exact prime_64510503454231
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_954489311600185127532769550065195451 : Nat.Prime 954489311600185127532769550065195451 := by
  apply prime_certificate 954489311600185127532769550065195451 2 [2, 5, 5, 23, 67, 1277, 13469, 621347, 644051, 1799772914209] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_67
    · exact prime_1277
    · exact prime_13469
    · exact prime_621347
    · exact prime_644051
    · exact prime_1799772914209
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2305567963945518424753102147331756173 : Nat.Prime 2305567963945518424753102147331756173 := by
  apply prime_certificate 2305567963945518424753102147331756173 2 [2, 2, 3, 3, 17, 839, 1858033, 2416635343963025112235613] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_839
    · exact prime_1858033
    · exact prime_2416635343963025112235613
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13409520240317157522303669083950562551 : Nat.Prime 13409520240317157522303669083950562551 := by
  apply prime_certificate 13409520240317157522303669083950562551 3 [2, 3, 5, 5, 7020117007, 12734374870529046650977631] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7020117007
    · exact prime_12734374870529046650977631
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_232862364358497360900063316880507363303 : Nat.Prime 232862364358497360900063316880507363303 := by
  apply prime_certificate 232862364358497360900063316880507363303 5 [2, 29, 30559, 1317989, 99682835956232008902942269] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_30559
    · exact prime_1317989
    · exact prime_99682835956232008902942269
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6024142172048870292270063703230824767147 : Nat.Prime 6024142172048870292270063703230824767147 := by
  apply prime_certificate 6024142172048870292270063703230824767147 2 [2, 3, 29, 100560007, 344287035858231868030046020597] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_100560007
    · exact prime_344287035858231868030046020597
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_19525508521936380499545554075255658818023 : Nat.Prime 19525508521936380499545554075255658818023 := by
  apply prime_certificate 19525508521936380499545554075255658818023 3 [2, 3, 653, 835739, 5985493, 996247685497717533307027] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_653
    · exact prime_835739
    · exact prime_5985493
    · exact prime_996247685497717533307027
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_23291767441666082171603904288009767326937 : Nat.Prime 23291767441666082171603904288009767326937 := by
  apply prime_certificate 23291767441666082171603904288009767326937 3 [2, 2, 2, 1204696705339, 2416766740794710106159941153] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1204696705339
    · exact prime_2416766740794710106159941153
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_23984823528925228172706521638692258396433 : Nat.Prime 23984823528925228172706521638692258396433 := by
  apply prime_certificate 23984823528925228172706521638692258396433 5 [2, 2, 2, 2, 3, 3, 37, 1039, 1373, 3155631092239667886081817960727] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_37
    · exact prime_1039
    · exact prime_1373
    · exact prime_3155631092239667886081817960727
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_46501735551020507864487825988702321130971 : Nat.Prime 46501735551020507864487825988702321130971 := by
  apply prime_certificate 46501735551020507864487825988702321130971 2 [2, 3, 5, 83, 7211291, 7986071, 197262911, 1643910574688843] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_83
    · exact prime_7211291
    · exact prime_7986071
    · exact prime_197262911
    · exact prime_1643910574688843
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_108434559096879665260861146658154845808647 : Nat.Prime 108434559096879665260861146658154845808647 := by
  apply prime_certificate 108434559096879665260861146658154845808647 3 [2, 3, 3, 6024142172048870292270063703230824767147] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_6024142172048870292270063703230824767147
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2566376117594999414479597815340071648394597 : Nat.Prime 2566376117594999414479597815340071648394597 := by
  apply prime_certificate 2566376117594999414479597815340071648394597 5 [2, 2, 3, 7, 2004902093, 15238697562692258267413214439433] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_2004902093
    · exact prime_15238697562692258267413214439433
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_279734996817854936178276161872067809674997453 : Nat.Prime 279734996817854936178276161872067809674997453 := by
  apply prime_certificate 279734996817854936178276161872067809674997453 2 [2, 2, 3, 37, 85021, 10416709020617573, 711388911358374445901] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_85021
    · exact prime_10416709020617573
    · exact prime_711388911358374445901
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2619920452638059486136183388917452955784648939 : Nat.Prime 2619920452638059486136183388917452955784648939 := by
  apply prime_certificate 2619920452638059486136183388917452955784648939 2 [2, 3, 3, 53, 53, 4097869, 12644620226693809604644790724320521] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_53
    · exact prime_53
    · exact prime_4097869
    · exact prime_12644620226693809604644790724320521
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7104444923656897125951172042541960541066554053 : Nat.Prime 7104444923656897125951172042541960541066554053 := by
  apply prime_certificate 7104444923656897125951172042541960541066554053 5 [2, 2, 3, 53, 631, 485126309823484891, 36491259098522514325867] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_631
    · exact prime_485126309823484891
    · exact prime_36491259098522514325867
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_31610054640417607788145206291543662493274687229 : Nat.Prime 31610054640417607788145206291543662493274687229 := by
  apply prime_certificate 31610054640417607788145206291543662493274687229 2 [2, 2, 7, 17, 2681447, 14567273511821, 1700085651370552686195419] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_2681447
    · exact prime_14567273511821
    · exact prime_1700085651370552686195419
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_162629065389900548270227202530454537822770378277 : Nat.Prime 162629065389900548270227202530454537822770378277 := by
  apply prime_certificate 162629065389900548270227202530454537822770378277 2 [2, 2, 10705549, 15252817429830887, 248988425706322964324363] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_10705549
    · exact prime_15252817429830887
    · exact prime_248988425706322964324363
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_303050819770842201498287434573538570680396430323 : Nat.Prime 303050819770842201498287434573538570680396430323 := by
  apply prime_certificate 303050819770842201498287434573538570680396430323 2 [2, 3, 3, 11, 17, 283, 18047, 22441, 40487, 19402249911470657927940195001] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_283
    · exact prime_18047
    · exact prime_22441
    · exact prime_40487
    · exact prime_19402249911470657927940195001
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_4014476939333036189094441199026045136645885247893 : Nat.Prime 4014476939333036189094441199026045136645885247893 := by
  apply prime_certificate 4014476939333036189094441199026045136645885247893 2 [2, 2, 3, 4663, 948263, 1928464858787, 4551121665511, 8620318765627] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_4663
    · exact prime_948263
    · exact prime_1928464858787
    · exact prime_4551121665511
    · exact prime_8620318765627
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_486699616551972575606249619925102944512716667098739 : Nat.Prime 486699616551972575606249619925102944512716667098739 := by
  apply prime_certificate 486699616551972575606249619925102944512716667098739 2 [2, 11, 73, 303050819770842201498287434573538570680396430323] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_73
    · exact prime_303050819770842201498287434573538570680396430323
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_525896479052627740771371797072411912900610967453291 : Nat.Prime 525896479052627740771371797072411912900610967453291 := by
  apply prime_certificate 525896479052627740771371797072411912900610967453291 2 [2, 3, 3, 5, 11, 4614365654492507, 115120604753644492364223904082753] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_4614365654492507
    · exact prime_115120604753644492364223904082753
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_973399233103945151212499239850205889025433334197479 : Nat.Prime 973399233103945151212499239850205889025433334197479 := by
  apply prime_certificate 973399233103945151212499239850205889025433334197479 11 [2, 486699616551972575606249619925102944512716667098739] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_2
    · exact prime_486699616551972575606249619925102944512716667098739
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel

private theorem prime_5234379098639339046625532740645209754363687395223523 : Nat.Prime 5234379098639339046625532740645209754363687395223523 := by
  apply prime_certificate 5234379098639339046625532740645209754363687395223523 2 [2, 7, 11, 11, 19, 162629065389900548270227202530454537822770378277] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_19
    · exact prime_162629065389900548270227202530454537822770378277
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7655034376952863891802215836327225585153509914521839 : Nat.Prime 7655034376952863891802215836327225585153509914521839 := by
  apply prime_certificate 7655034376952863891802215836327225585153509914521839 11 [2, 647, 1229, 39438815024936087, 122049815837419282165390090099] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_647
    · exact prime_1229
    · exact prime_39438815024936087
    · exact prime_122049815837419282165390090099
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_72047817630210000485677936198920432067383702541010957 : Nat.Prime 72047817630210000485677936198920432067383702541010957 := by
  apply prime_certificate 72047817630210000485677936198920432067383702541010957 2 [2, 2, 17, 17, 19, 2671, 52727, 23291767441666082171603904288009767326937] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_17
    · exact prime_19
    · exact prime_2671
    · exact prime_52727
    · exact prime_23291767441666082171603904288009767326937
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_83975247201054844366131278850219232732943701810257253 : Nat.Prime 83975247201054844366131278850219232732943701810257253 := by
  apply prime_certificate 83975247201054844366131278850219232732943701810257253 5 [2, 2, 3, 13, 42473, 272549, 46501735551020507864487825988702321130971] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_42473
    · exact prime_272549
    · exact prime_46501735551020507864487825988702321130971
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_10014646650599190067509233131649940057366334653200433401 : Nat.Prime 10014646650599190067509233131649940057366334653200433401 := by
  apply prime_certificate 10014646650599190067509233131649940057366334653200433401 7 [2, 2, 2, 5, 5, 31, 1738703, 973301669, 954489311600185127532769550065195451] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_31
    · exact prime_1738703
    · exact prime_973301669
    · exact prime_954489311600185127532769550065195451
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1492182350939279320058875736615841068547583863326864530831 : Nat.Prime 1492182350939279320058875736615841068547583863326864530831 := by
  apply prime_certificate 1492182350939279320058875736615841068547583863326864530831 6 [2, 3, 5, 7, 281, 9651797, 2619920452638059486136183388917452955784648939] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_281
    · exact prime_9651797
    · exact prime_2619920452638059486136183388917452955784648939
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_225319534991831177328890236228992001350685163362356544092077 : Nat.Prime 225319534991831177328890236228992001350685163362356544092077 := by
  apply prime_certificate 225319534991831177328890236228992001350685163362356544092077 2 [2, 2, 83, 379, 683, 937, 1480776456477178384550189, 1889608166820939977348093] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_83
    · exact prime_379
    · exact prime_683
    · exact prime_937
    · exact prime_1480776456477178384550189
    · exact prime_1889608166820939977348093
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_35375166993717494840635767087951744212057570647889977422430379 : Nat.Prime 35375166993717494840635767087951744212057570647889977422430379 := by
  apply prime_certificate 35375166993717494840635767087951744212057570647889977422430379 2 [2, 127, 35059, 20059452898425291889873, 198036924783266277210734575106201] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_127
    · exact prime_35059
    · exact prime_20059452898425291889873
    · exact prime_198036924783266277210734575106201
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5766152219975951659023630035336134306565384015606066319856069583 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856069583 := by
  apply prime_certificate 5766152219975951659023630035336134306565384015606066319856069583 5 [2, 147656902597385252770817, 19525508521936380499545554075255658818023] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_2
    · exact prime_147656902597385252770817
    · exact prime_19525508521936380499545554075255658818023
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem prime_38861888267273083229879302456994515264652230672912208870326372511 : Nat.Prime 38861888267273083229879302456994515264652230672912208870326372511 := by
  apply prime_certificate 38861888267273083229879302456994515264652230672912208870326372511 7 [2, 5, 53, 157, 61010029, 7655034376952863891802215836327225585153509914521839] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53
    · exact prime_157
    · exact prime_61010029
    · exact prime_7655034376952863891802215836327225585153509914521839
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_962947420735983927056946215901134429196419130606213075415963491481 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963491481 := by
  apply prime_certificate 962947420735983927056946215901134429196419130606213075415963491481 11 [2, 2, 2, 3, 5, 7, 34685653277754355109, 63665527707605893093, 519121560279294421749331] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_34685653277754355109
    · exact prime_63665527707605893093
    · exact prime_519121560279294421749331
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_25346159839747946261454342212385265478420399668380803509630200472741 : Nat.Prime 25346159839747946261454342212385265478420399668380803509630200472741 := by
  apply prime_certificate 25346159839747946261454342212385265478420399668380803509630200472741 17 [2, 2, 3, 5, 11, 13, 383, 499, 19888291, 57958195560649, 13409520240317157522303669083950562551] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_383
    · exact prime_499
    · exact prime_19888291
    · exact prime_57958195560649
    · exact prime_13409520240317157522303669083950562551
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_166589903787325219380851695350896256250980509594874862046961683990749 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961683990749 := by
  apply prime_certificate 166589903787325219380851695350896256250980509594874862046961683990749 2 [2, 2, 3, 3, 173, 1373, 1597, 447883, 251184203311, 108434559096879665260861146658154845808647] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_173
    · exact prime_1373
    · exact prime_1597
    · exact prime_447883
    · exact prime_251184203311
    · exact prime_108434559096879665260861146658154845808647
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_29819592777931214269172453467810429868925511217482600306406141434158341 : Nat.Prime 29819592777931214269172453467810429868925511217482600306406141434158341 := by
  apply prime_certificate 29819592777931214269172453467810429868925511217482600306406141434158341 2 [2, 2, 5, 359, 139901, 4178556641390171, 7104444923656897125951172042541960541066554053] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_359
    · exact prime_139901
    · exact prime_4178556641390171
    · exact prime_7104444923656897125951172042541960541066554053
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5397346292805549782720214077673687806275517530364350655459511599582615321 : Nat.Prime 5397346292805549782720214077673687806275517530364350655459511599582615321 := by
  apply prime_certificate 5397346292805549782720214077673687806275517530364350655459511599582615321 3 [2, 2, 2, 5, 103, 367, 13025494942386799, 43788793622185321890533, 6258349138672024421574365549] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_103
    · exact prime_367
    · exact prime_13025494942386799
    · exact prime_43788793622185321890533
    · exact prime_6258349138672024421574365549
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1030893141925860008499560888835674370998623848299590975192766715520279329623 : Nat.Prime 1030893141925860008499560888835674370998623848299590975192766715520279329623 := by
  apply prime_certificate 1030893141925860008499560888835674370998623848299590975192766715520279329623 5 [2, 29, 21187, 21587, 38861888267273083229879302456994515264652230672912208870326372511] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_21187
    · exact prime_21587
    · exact prime_38861888267273083229879302456994515264652230672912208870326372511
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_198962376391690981640415251545285153602734402721821058212203976095413910573289 : Nat.Prime 198962376391690981640415251545285153602734402721821058212203976095413910573289 := by
  apply prime_certificate 198962376391690981640415251545285153602734402721821058212203976095413910573289 3 [2, 2, 2, 233, 41453, 151381, 255371, 12725093, 5234379098639339046625532740645209754363687395223523] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_233
    · exact prime_41453
    · exact prime_151381
    · exact prime_255371
    · exact prime_12725093
    · exact prime_5234379098639339046625532740645209754363687395223523
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39195588149163123383161804554421175259738677336198748467804183290796540382738161 : Nat.Prime 39195588149163123383161804554421175259738677336198748467804183290796540382738161 := by
  apply prime_certificate 39195588149163123383161804554421175259738677336198748467804183290796540382738161 3 [2, 2, 2, 2, 5, 97, 26357, 274123, 8324970835777, 83975247201054844366131278850219232732943701810257253] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_97
    · exact prime_26357
    · exact prime_274123
    · exact prime_8324970835777
    · exact prime_83975247201054844366131278850219232732943701810257253
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_7799922041683461553249199106329813876687996789903550945093032474868511536164701673 : Nat.Prime 7799922041683461553249199106329813876687996789903550945093032474868511536164701673 := by
  apply prime_certificate 7799922041683461553249199106329813876687996789903550945093032474868511536164701673 3 [2, 2, 2, 5347, 7879, 229631, 21935757849037, 14640730144245638059808653, 313814563375469309669243417023] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5347
    · exact prime_7879
    · exact prime_229631
    · exact prime_21935757849037
    · exact prime_14640730144245638059808653
    · exact prime_313814563375469309669243417023
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1645783550795210387735581011435590727981167322669649249414629852197255934130751871887 : Nat.Prime 1645783550795210387735581011435590727981167322669649249414629852197255934130751871887 := by
  apply prime_certificate 1645783550795210387735581011435590727981167322669649249414629852197255934130751871887 5 [2, 61, 86667461, 140413729, 11689193122893821, 403568031593679712787, 234988143064124030408132674801] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_86667461
    · exact prime_140413729
    · exact prime_11689193122893821
    · exact prime_403568031593679712787
    · exact prime_234988143064124030408132674801
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 : Nat.Prime 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 := by
  apply prime_certificate 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 2 [2, 3, 3, 13, 154107001, 401538493, 25346159839747946261454342212385265478420399668380803509630200472741] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_154107001
    · exact prime_401538493
    · exact prime_25346159839747946261454342212385265478420399668380803509630200472741
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_83311209124804345037562846379881038241134671040860314654617977748077292641632790457336897 : Nat.Prime 83311209124804345037562846379881038241134671040860314654617977748077292641632790457336897 := by
  apply prime_certificate 83311209124804345037562846379881038241134671040860314654617977748077292641632790457336897 3 [2, 2, 2, 2, 2, 2, 19, 47, 431, 7211, 15073, 2589623, 14592709, 168260099772915638810403121, 4893796792940919039398864999363563] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_47
    · exact prime_431
    · exact prime_7211
    · exact prime_15073
    · exact prime_2589623
    · exact prime_14592709
    · exact prime_168260099772915638810403121
    · exact prime_4893796792940919039398864999363563
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740483 : Nat.Prime 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740483 := by
  apply prime_certificate 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740483 2 [2, 73, 769, 2129937743, 81959974606747694919073169, 973399233103945151212499239850205889025433334197479] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_73
    · exact prime_769
    · exact prime_2129937743
    · exact prime_81959974606747694919073169
    · exact prime_973399233103945151212499239850205889025433334197479
  · decide +kernel
  · decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


private theorem case_1 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (1 - 1) ∧
    (primorial (Nat.nth Nat.Prime (1 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (1 - 1) = 2 := by
    have hc : Nat.count Nat.Prime 2 = 1 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨3, by decide, by decide, ?_⟩
  have hprod : primorial 2 = 2 := by decide +kernel
  rw [hprod]
  exact prime_5

private theorem case_2 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (2 - 1) ∧
    (primorial (Nat.nth Nat.Prime (2 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (2 - 1) = 3 := by
    have hc : Nat.count Nat.Prime 3 = 2 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨5, by decide, by decide, ?_⟩
  have hprod : primorial 3 = 6 := by decide +kernel
  rw [hprod]
  exact prime_11

private theorem case_3 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (3 - 1) ∧
    (primorial (Nat.nth Nat.Prime (3 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (3 - 1) = 5 := by
    have hc : Nat.count Nat.Prime 5 = 3 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨7, by decide, by decide, ?_⟩
  have hprod : primorial 5 = 30 := by decide +kernel
  rw [hprod]
  exact prime_37

private theorem case_4 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (4 - 1) ∧
    (primorial (Nat.nth Nat.Prime (4 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (4 - 1) = 7 := by
    have hc : Nat.count Nat.Prime 7 = 4 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨13, by decide, by decide, ?_⟩
  have hprod : primorial 7 = 210 := by decide +kernel
  rw [hprod]
  exact prime_223

private theorem case_5 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (5 - 1) ∧
    (primorial (Nat.nth Nat.Prime (5 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (5 - 1) = 11 := by
    have hc : Nat.count Nat.Prime 11 = 5 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨23, by decide, by decide, ?_⟩
  have hprod : primorial 11 = 2310 := by decide +kernel
  rw [hprod]
  exact prime_2333

private theorem case_6 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (6 - 1) ∧
    (primorial (Nat.nth Nat.Prime (6 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (6 - 1) = 13 := by
    have hc : Nat.count Nat.Prime 13 = 6 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨17, by decide, by decide, ?_⟩
  have hprod : primorial 13 = 30030 := by decide +kernel
  rw [hprod]
  exact prime_30047

private theorem case_7 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (7 - 1) ∧
    (primorial (Nat.nth Nat.Prime (7 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (7 - 1) = 17 := by
    have hc : Nat.count Nat.Prime 17 = 7 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨19, by decide, by decide, ?_⟩
  have hprod : primorial 17 = 510510 := by decide +kernel
  rw [hprod]
  exact prime_510529

private theorem case_8 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (8 - 1) ∧
    (primorial (Nat.nth Nat.Prime (8 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (8 - 1) = 19 := by
    have hc : Nat.count Nat.Prime 19 = 8 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨23, by decide, by decide, ?_⟩
  have hprod : primorial 19 = 9699690 := by decide +kernel
  rw [hprod]
  exact prime_9699713

private theorem case_9 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (9 - 1) ∧
    (primorial (Nat.nth Nat.Prime (9 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (9 - 1) = 23 := by
    have hc : Nat.count Nat.Prime 23 = 9 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨37, by decide, by decide, ?_⟩
  have hprod : primorial 23 = 223092870 := by decide +kernel
  rw [hprod]
  exact prime_223092907

private theorem case_10 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (10 - 1) ∧
    (primorial (Nat.nth Nat.Prime (10 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (10 - 1) = 29 := by
    have hc : Nat.count Nat.Prime 29 = 10 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨61, by decide, by decide, ?_⟩
  have hprod : primorial 29 = 6469693230 := by decide +kernel
  rw [hprod]
  exact prime_6469693291

private theorem case_11 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (11 - 1) ∧
    (primorial (Nat.nth Nat.Prime (11 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (11 - 1) = 31 := by
    have hc : Nat.count Nat.Prime 31 = 11 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨67, by decide, by decide, ?_⟩
  have hprod : primorial 31 = 200560490130 := by decide +kernel
  rw [hprod]
  exact prime_200560490197

private theorem case_12 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (12 - 1) ∧
    (primorial (Nat.nth Nat.Prime (12 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (12 - 1) = 37 := by
    have hc : Nat.count Nat.Prime 37 = 12 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨61, by decide, by decide, ?_⟩
  have hprod : primorial 37 = 7420738134810 := by decide +kernel
  rw [hprod]
  exact prime_7420738134871

private theorem case_13 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (13 - 1) ∧
    (primorial (Nat.nth Nat.Prime (13 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (13 - 1) = 41 := by
    have hc : Nat.count Nat.Prime 41 = 13 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨71, by decide, by decide, ?_⟩
  have hprod : primorial 41 = 304250263527210 := by decide +kernel
  rw [hprod]
  exact prime_304250263527281

private theorem case_14 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (14 - 1) ∧
    (primorial (Nat.nth Nat.Prime (14 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (14 - 1) = 43 := by
    have hc : Nat.count Nat.Prime 43 = 14 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨47, by decide, by decide, ?_⟩
  have hprod : primorial 43 = 13082761331670030 := by decide +kernel
  rw [hprod]
  exact prime_13082761331670077

private theorem case_15 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (15 - 1) ∧
    (primorial (Nat.nth Nat.Prime (15 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (15 - 1) = 47 := by
    have hc : Nat.count Nat.Prime 47 = 15 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨107, by decide, by decide, ?_⟩
  have hprod : primorial 47 = 614889782588491410 := by decide +kernel
  rw [hprod]
  exact prime_614889782588491517

private theorem case_16 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (16 - 1) ∧
    (primorial (Nat.nth Nat.Prime (16 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (16 - 1) = 53 := by
    have hc : Nat.count Nat.Prime 53 = 16 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨59, by decide, by decide, ?_⟩
  have hprod : primorial 53 = 32589158477190044730 := by decide +kernel
  rw [hprod]
  exact prime_32589158477190044789

private theorem case_17 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (17 - 1) ∧
    (primorial (Nat.nth Nat.Prime (17 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (17 - 1) = 59 := by
    have hc : Nat.count Nat.Prime 59 = 17 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨61, by decide, by decide, ?_⟩
  have hprod : primorial 59 = 1922760350154212639070 := by decide +kernel
  rw [hprod]
  exact prime_1922760350154212639131

private theorem case_18 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (18 - 1) ∧
    (primorial (Nat.nth Nat.Prime (18 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (18 - 1) = 61 := by
    have hc : Nat.count Nat.Prime 61 = 18 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨109, by decide, by decide, ?_⟩
  have hprod : primorial 61 = 117288381359406970983270 := by decide +kernel
  rw [hprod]
  exact prime_117288381359406970983379

private theorem case_19 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (19 - 1) ∧
    (primorial (Nat.nth Nat.Prime (19 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (19 - 1) = 67 := by
    have hc : Nat.count Nat.Prime 67 = 19 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨89, by decide, by decide, ?_⟩
  have hprod : primorial 67 = 7858321551080267055879090 := by decide +kernel
  rw [hprod]
  exact prime_7858321551080267055879179

private theorem case_20 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (20 - 1) ∧
    (primorial (Nat.nth Nat.Prime (20 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (20 - 1) = 71 := by
    have hc : Nat.count Nat.Prime 71 = 20 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨103, by decide, by decide, ?_⟩
  have hprod : primorial 71 = 557940830126698960967415390 := by decide +kernel
  rw [hprod]
  exact prime_557940830126698960967415493

private theorem case_21 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (21 - 1) ∧
    (primorial (Nat.nth Nat.Prime (21 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (21 - 1) = 73 := by
    have hc : Nat.count Nat.Prime 73 = 21 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨79, by decide, by decide, ?_⟩
  have hprod : primorial 73 = 40729680599249024150621323470 := by decide +kernel
  rw [hprod]
  exact prime_40729680599249024150621323549

private theorem case_22 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (22 - 1) ∧
    (primorial (Nat.nth Nat.Prime (22 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (22 - 1) = 79 := by
    have hc : Nat.count Nat.Prime 79 = 22 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨151, by decide, by decide, ?_⟩
  have hprod : primorial 79 = 3217644767340672907899084554130 := by decide +kernel
  rw [hprod]
  exact prime_3217644767340672907899084554281

private theorem case_23 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (23 - 1) ∧
    (primorial (Nat.nth Nat.Prime (23 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (23 - 1) = 83 := by
    have hc : Nat.count Nat.Prime 83 = 23 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨197, by decide, by decide, ?_⟩
  have hprod : primorial 83 = 267064515689275851355624017992790 := by decide +kernel
  rw [hprod]
  exact prime_267064515689275851355624017992987

private theorem case_24 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (24 - 1) ∧
    (primorial (Nat.nth Nat.Prime (24 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (24 - 1) = 89 := by
    have hc : Nat.count Nat.Prime 89 = 24 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨101, by decide, by decide, ?_⟩
  have hprod : primorial 89 = 23768741896345550770650537601358310 := by decide +kernel
  rw [hprod]
  exact prime_23768741896345550770650537601358411

private theorem case_25 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (25 - 1) ∧
    (primorial (Nat.nth Nat.Prime (25 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (25 - 1) = 97 := by
    have hc : Nat.count Nat.Prime 97 = 25 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨103, by decide, by decide, ?_⟩
  have hprod : primorial 97 = 2305567963945518424753102147331756070 := by decide +kernel
  rw [hprod]
  exact prime_2305567963945518424753102147331756173

private theorem case_26 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (26 - 1) ∧
    (primorial (Nat.nth Nat.Prime (26 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (26 - 1) = 101 := by
    have hc : Nat.count Nat.Prime 101 = 26 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨233, by decide, by decide, ?_⟩
  have hprod : primorial 101 = 232862364358497360900063316880507363070 := by decide +kernel
  rw [hprod]
  exact prime_232862364358497360900063316880507363303

private theorem case_27 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (27 - 1) ∧
    (primorial (Nat.nth Nat.Prime (27 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (27 - 1) = 103 := by
    have hc : Nat.count Nat.Prime 103 = 27 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨223, by decide, by decide, ?_⟩
  have hprod : primorial 103 = 23984823528925228172706521638692258396210 := by decide +kernel
  rw [hprod]
  exact prime_23984823528925228172706521638692258396433

private theorem case_28 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (28 - 1) ∧
    (primorial (Nat.nth Nat.Prime (28 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (28 - 1) = 107 := by
    have hc : Nat.count Nat.Prime 107 = 28 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨127, by decide, by decide, ?_⟩
  have hprod : primorial 107 = 2566376117594999414479597815340071648394470 := by decide +kernel
  rw [hprod]
  exact prime_2566376117594999414479597815340071648394597

private theorem case_29 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (29 - 1) ∧
    (primorial (Nat.nth Nat.Prime (29 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (29 - 1) = 109 := by
    have hc : Nat.count Nat.Prime 109 = 29 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨223, by decide, by decide, ?_⟩
  have hprod : primorial 109 = 279734996817854936178276161872067809674997230 := by decide +kernel
  rw [hprod]
  exact prime_279734996817854936178276161872067809674997453

private theorem case_30 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (30 - 1) ∧
    (primorial (Nat.nth Nat.Prime (30 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (30 - 1) = 113 := by
    have hc : Nat.count Nat.Prime 113 = 30 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨239, by decide, by decide, ?_⟩
  have hprod : primorial 113 = 31610054640417607788145206291543662493274686990 := by decide +kernel
  rw [hprod]
  exact prime_31610054640417607788145206291543662493274687229

private theorem case_31 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (31 - 1) ∧
    (primorial (Nat.nth Nat.Prime (31 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (31 - 1) = 127 := by
    have hc : Nat.count Nat.Prime 127 = 31 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨163, by decide, by decide, ?_⟩
  have hprod : primorial 127 = 4014476939333036189094441199026045136645885247730 := by decide +kernel
  rw [hprod]
  exact prime_4014476939333036189094441199026045136645885247893

private theorem case_32 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (32 - 1) ∧
    (primorial (Nat.nth Nat.Prime (32 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (32 - 1) = 131 := by
    have hc : Nat.count Nat.Prime 131 = 32 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨661, by decide, by decide, ?_⟩
  have hprod : primorial 131 = 525896479052627740771371797072411912900610967452630 := by decide +kernel
  rw [hprod]
  exact prime_525896479052627740771371797072411912900610967453291

private theorem case_33 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (33 - 1) ∧
    (primorial (Nat.nth Nat.Prime (33 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (33 - 1) = 137 := by
    have hc : Nat.count Nat.Prime 137 = 33 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨647, by decide, by decide, ?_⟩
  have hprod : primorial 137 = 72047817630210000485677936198920432067383702541010310 := by decide +kernel
  rw [hprod]
  exact prime_72047817630210000485677936198920432067383702541010957

private theorem case_34 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (34 - 1) ∧
    (primorial (Nat.nth Nat.Prime (34 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (34 - 1) = 139 := by
    have hc : Nat.count Nat.Prime 139 = 34 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨311, by decide, by decide, ?_⟩
  have hprod : primorial 139 = 10014646650599190067509233131649940057366334653200433090 := by decide +kernel
  rw [hprod]
  exact prime_10014646650599190067509233131649940057366334653200433401

private theorem case_35 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (35 - 1) ∧
    (primorial (Nat.nth Nat.Prime (35 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (35 - 1) = 149 := by
    have hc : Nat.count Nat.Prime 149 = 35 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨421, by decide, by decide, ?_⟩
  have hprod : primorial 149 = 1492182350939279320058875736615841068547583863326864530410 := by decide +kernel
  rw [hprod]
  exact prime_1492182350939279320058875736615841068547583863326864530831

private theorem case_36 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (36 - 1) ∧
    (primorial (Nat.nth Nat.Prime (36 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (36 - 1) = 151 := by
    have hc : Nat.count Nat.Prime 151 = 36 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨167, by decide, by decide, ?_⟩
  have hprod : primorial 151 = 225319534991831177328890236228992001350685163362356544091910 := by decide +kernel
  rw [hprod]
  exact prime_225319534991831177328890236228992001350685163362356544092077

private theorem case_37 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (37 - 1) ∧
    (primorial (Nat.nth Nat.Prime (37 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (37 - 1) = 157 := by
    have hc : Nat.count Nat.Prime 157 = 37 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨509, by decide, by decide, ?_⟩
  have hprod : primorial 157 = 35375166993717494840635767087951744212057570647889977422429870 := by decide +kernel
  rw [hprod]
  exact prime_35375166993717494840635767087951744212057570647889977422430379

private theorem case_38 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (38 - 1) ∧
    (primorial (Nat.nth Nat.Prime (38 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (38 - 1) = 163 := by
    have hc : Nat.count Nat.Prime 163 = 38 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨773, by decide, by decide, ?_⟩
  have hprod : primorial 163 = 5766152219975951659023630035336134306565384015606066319856068810 := by decide +kernel
  rw [hprod]
  exact prime_5766152219975951659023630035336134306565384015606066319856069583

private theorem case_39 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (39 - 1) ∧
    (primorial (Nat.nth Nat.Prime (39 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (39 - 1) = 167 := by
    have hc : Nat.count Nat.Prime 167 = 39 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨211, by decide, by decide, ?_⟩
  have hprod : primorial 167 = 962947420735983927056946215901134429196419130606213075415963491270 := by decide +kernel
  rw [hprod]
  exact prime_962947420735983927056946215901134429196419130606213075415963491481

private theorem case_40 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (40 - 1) ∧
    (primorial (Nat.nth Nat.Prime (40 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (40 - 1) = 173 := by
    have hc : Nat.count Nat.Prime 173 = 40 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨1039, by decide, by decide, ?_⟩
  have hprod : primorial 173 = 166589903787325219380851695350896256250980509594874862046961683989710 := by decide +kernel
  rw [hprod]
  exact prime_166589903787325219380851695350896256250980509594874862046961683990749

private theorem case_41 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (41 - 1) ∧
    (primorial (Nat.nth Nat.Prime (41 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (41 - 1) = 179 := by
    have hc : Nat.count Nat.Prime 179 = 41 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨251, by decide, by decide, ?_⟩
  have hprod : primorial 179 = 29819592777931214269172453467810429868925511217482600306406141434158090 := by decide +kernel
  rw [hprod]
  exact prime_29819592777931214269172453467810429868925511217482600306406141434158341

private theorem case_42 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (42 - 1) ∧
    (primorial (Nat.nth Nat.Prime (42 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (42 - 1) = 181 := by
    have hc : Nat.count Nat.Prime 181 = 42 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨1031, by decide, by decide, ?_⟩
  have hprod : primorial 181 = 5397346292805549782720214077673687806275517530364350655459511599582614290 := by decide +kernel
  rw [hprod]
  exact prime_5397346292805549782720214077673687806275517530364350655459511599582615321

private theorem case_43 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (43 - 1) ∧
    (primorial (Nat.nth Nat.Prime (43 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (43 - 1) = 191 := by
    have hc : Nat.count Nat.Prime 191 = 43 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨233, by decide, by decide, ?_⟩
  have hprod : primorial 191 = 1030893141925860008499560888835674370998623848299590975192766715520279329390 := by decide +kernel
  rw [hprod]
  exact prime_1030893141925860008499560888835674370998623848299590975192766715520279329623

private theorem case_44 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (44 - 1) ∧
    (primorial (Nat.nth Nat.Prime (44 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (44 - 1) = 193 := by
    have hc : Nat.count Nat.Prime 193 = 44 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨1019, by decide, by decide, ?_⟩
  have hprod : primorial 193 = 198962376391690981640415251545285153602734402721821058212203976095413910572270 := by decide +kernel
  rw [hprod]
  exact prime_198962376391690981640415251545285153602734402721821058212203976095413910573289

private theorem case_45 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (45 - 1) ∧
    (primorial (Nat.nth Nat.Prime (45 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (45 - 1) = 197 := by
    have hc : Nat.count Nat.Prime 197 = 45 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨971, by decide, by decide, ?_⟩
  have hprod : primorial 197 = 39195588149163123383161804554421175259738677336198748467804183290796540382737190 := by decide +kernel
  rw [hprod]
  exact prime_39195588149163123383161804554421175259738677336198748467804183290796540382738161

private theorem case_46 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (46 - 1) ∧
    (primorial (Nat.nth Nat.Prime (46 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (46 - 1) = 199 := by
    have hc : Nat.count Nat.Prime 199 = 46 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨863, by decide, by decide, ?_⟩
  have hprod : primorial 199 = 7799922041683461553249199106329813876687996789903550945093032474868511536164700810 := by decide +kernel
  rw [hprod]
  exact prime_7799922041683461553249199106329813876687996789903550945093032474868511536164701673

private theorem case_47 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (47 - 1) ∧
    (primorial (Nat.nth Nat.Prime (47 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (47 - 1) = 211 := by
    have hc : Nat.count Nat.Prime 211 = 47 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨977, by decide, by decide, ?_⟩
  have hprod : primorial 211 = 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910 := by decide +kernel
  rw [hprod]
  exact prime_1645783550795210387735581011435590727981167322669649249414629852197255934130751871887

private theorem case_48 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (48 - 1) ∧
    (primorial (Nat.nth Nat.Prime (48 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (48 - 1) = 223 := by
    have hc : Nat.count Nat.Prime 223 = 48 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨313, by decide, by decide, ?_⟩
  have hprod : primorial 223 = 367009731827331916465034565550136732339800312955331782619462457039988073311157667212930 := by decide +kernel
  rw [hprod]
  exact prime_367009731827331916465034565550136732339800312955331782619462457039988073311157667213243

private theorem case_49 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (49 - 1) ∧
    (primorial (Nat.nth Nat.Prime (49 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (49 - 1) = 227 := by
    have hc : Nat.count Nat.Prime 227 = 49 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨1787, by decide, by decide, ?_⟩
  have hprod : primorial 227 = 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110 := by decide +kernel
  rw [hprod]
  exact prime_83311209124804345037562846379881038241134671040860314654617977748077292641632790457336897

private theorem case_50 : ∃ m : ℕ, 1 < m ∧
    m < 8 * Nat.nth Nat.Prime (50 - 1) ∧
    (primorial (Nat.nth Nat.Prime (50 - 1)) + m).Prime := by
  have hidx : Nat.nth Nat.Prime (50 - 1) = 229 := by
    have hc : Nat.count Nat.Prime 229 = 50 - 1 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by decide +kernel)
  rw [hidx]
  refine ⟨293, by decide, by decide, ?_⟩
  have hprod : primorial 229 = 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190 := by decide +kernel
  rw [hprod]
  exact prime_19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740483

end FortunateCertificate

theorem OMA.solution : OMA.R_oeis_a097587_R1.H1 := by
  intro n hn h50
  interval_cases n
  · exact FortunateCertificate.case_1
  · exact FortunateCertificate.case_2
  · exact FortunateCertificate.case_3
  · exact FortunateCertificate.case_4
  · exact FortunateCertificate.case_5
  · exact FortunateCertificate.case_6
  · exact FortunateCertificate.case_7
  · exact FortunateCertificate.case_8
  · exact FortunateCertificate.case_9
  · exact FortunateCertificate.case_10
  · exact FortunateCertificate.case_11
  · exact FortunateCertificate.case_12
  · exact FortunateCertificate.case_13
  · exact FortunateCertificate.case_14
  · exact FortunateCertificate.case_15
  · exact FortunateCertificate.case_16
  · exact FortunateCertificate.case_17
  · exact FortunateCertificate.case_18
  · exact FortunateCertificate.case_19
  · exact FortunateCertificate.case_20
  · exact FortunateCertificate.case_21
  · exact FortunateCertificate.case_22
  · exact FortunateCertificate.case_23
  · exact FortunateCertificate.case_24
  · exact FortunateCertificate.case_25
  · exact FortunateCertificate.case_26
  · exact FortunateCertificate.case_27
  · exact FortunateCertificate.case_28
  · exact FortunateCertificate.case_29
  · exact FortunateCertificate.case_30
  · exact FortunateCertificate.case_31
  · exact FortunateCertificate.case_32
  · exact FortunateCertificate.case_33
  · exact FortunateCertificate.case_34
  · exact FortunateCertificate.case_35
  · exact FortunateCertificate.case_36
  · exact FortunateCertificate.case_37
  · exact FortunateCertificate.case_38
  · exact FortunateCertificate.case_39
  · exact FortunateCertificate.case_40
  · exact FortunateCertificate.case_41
  · exact FortunateCertificate.case_42
  · exact FortunateCertificate.case_43
  · exact FortunateCertificate.case_44
  · exact FortunateCertificate.case_45
  · exact FortunateCertificate.case_46
  · exact FortunateCertificate.case_47
  · exact FortunateCertificate.case_48
  · exact FortunateCertificate.case_49
  · exact FortunateCertificate.case_50
