import OMAReductions.R_oeis_a277879_R1
import Mathlib

-- Step oeis-a277879.R1.H1: for 2 <= n <= 200 there are primes r < q with prime(n) * r = q + r + 1.

/-!
`PL` lists the 200 primes below 1224 in ten blocks `L0` to `L9`. Each entry is proved prime, and for each odd
entry p a prime r is given with q = (p - 1) * r - 1 prime, all by `norm_num` (`rep_p`, `blk_i`, `all_PL`).
The list is complete: every p < 1224 is in it, or is at most 1, or has a proper divisor d with 2 <= d <= 31
(`cov`, one kernel check `ccov`), so a prime below 1224 is in the list (`mem_of_prime`). Since the list has no
repeats and stays below 1224 (`cnd`, `clt`), at least 200 primes lie below 1224 (`count_ge`), hence
prime(n) < 1224 for n <= 200, and prime(n) >= 3 for n >= 2.
-/

namespace A277879W

open OMA.S_oeis_a277879

def L0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
def L1 : List ℕ := [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
def L2 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]
def L3 : List ℕ := [283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
def L4 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]
def L5 : List ℕ := [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659]
def L6 : List ℕ := [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809]
def L7 : List ℕ := [811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
def L8 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069]
def L9 : List ℕ := [1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

def PL : List ℕ := L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7 ++ L8 ++ L9

/-- small trial divisors -/
def SD : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- p is at most 1, or in the list, or has a proper divisor in `SD` -/
def cov (p : ℕ) : Bool :=
  Nat.ble p 1 || decide (p ∈ PL) || SD.any (fun d => Nat.blt 1 d && Nat.blt d p && Nat.beq (p % d) 0)

def covAll : ℕ → Bool
  | 0 => true
  | n + 1 => cov n && covAll n

theorem covAll_spec (n : ℕ) (h : covAll n = true) (r : ℕ) (hr : r < n) : cov r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show covAll (n + 1) = (cov n && covAll n) from rfl, Bool.and_eq_true] at h
    by_cases e : r = n
    · rw [e]
      exact h.1
    · exact ih h.2 (by omega)

def ccov : PLift (covAll 1224 = true) := ⟨by decide +kernel⟩

def cnd : PLift (PL.Nodup) := ⟨by decide +kernel⟩

def clt : PLift (∀ p ∈ PL, p < 1224) := ⟨by decide +kernel⟩

def clen : PLift (PL.length = 200) := ⟨by decide +kernel⟩

theorem mem_of_prime (p : ℕ) (hp : p.Prime) (hlt : p < 1224) : p ∈ PL := by
  have h := covAll_spec 1224 ccov.down p hlt
  unfold cov at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · have := Nat.le_of_ble_eq_true h
    have := hp.two_le
    omega
  · exact of_decide_eq_true h
  · exfalso
    obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hd
    obtain ⟨⟨h1, h2⟩, h3⟩ := hd
    have h1' : 1 < d := Nat.le_of_ble_eq_true h1
    have h2' : d < p := Nat.le_of_ble_eq_true h2
    have h3' : p % d = 0 := Nat.eq_of_beq_eq_true h3
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3') with e | e <;> omega

theorem rep_3 : ∃ r q : ℕ, Rep 3 r q := ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_5 : ∃ r q : ℕ, Rep 5 r q := ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_7 : ∃ r q : ℕ, Rep 7 r q := ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_11 : ∃ r q : ℕ, Rep 11 r q := ⟨2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_13 : ∃ r q : ℕ, Rep 13 r q := ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_17 : ∃ r q : ℕ, Rep 17 r q := ⟨2, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_19 : ∃ r q : ℕ, Rep 19 r q := ⟨3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_23 : ∃ r q : ℕ, Rep 23 r q := ⟨2, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_29 : ∃ r q : ℕ, Rep 29 r q := ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_31 : ∃ r q : ℕ, Rep 31 r q := ⟨2, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_37 : ∃ r q : ℕ, Rep 37 r q := ⟨2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_41 : ∃ r q : ℕ, Rep 41 r q := ⟨2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_43 : ∃ r q : ℕ, Rep 43 r q := ⟨2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_47 : ∃ r q : ℕ, Rep 47 r q := ⟨3, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_53 : ∃ r q : ℕ, Rep 53 r q := ⟨2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_59 : ∃ r q : ℕ, Rep 59 r q := ⟨3, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_61 : ∃ r q : ℕ, Rep 61 r q := ⟨3, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_67 : ∃ r q : ℕ, Rep 67 r q := ⟨2, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_71 : ∃ r q : ℕ, Rep 71 r q := ⟨2, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_73 : ∃ r q : ℕ, Rep 73 r q := ⟨5, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_79 : ∃ r q : ℕ, Rep 79 r q := ⟨3, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_83 : ∃ r q : ℕ, Rep 83 r q := ⟨2, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_89 : ∃ r q : ℕ, Rep 89 r q := ⟨3, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_97 : ∃ r q : ℕ, Rep 97 r q := ⟨2, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_101 : ∃ r q : ℕ, Rep 101 r q := ⟨2, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_103 : ∃ r q : ℕ, Rep 103 r q := ⟨5, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_107 : ∃ r q : ℕ, Rep 107 r q := ⟨2, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_109 : ∃ r q : ℕ, Rep 109 r q := ⟨11, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_113 : ∃ r q : ℕ, Rep 113 r q := ⟨2, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_127 : ∃ r q : ℕ, Rep 127 r q := ⟨2, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_131 : ∃ r q : ℕ, Rep 131 r q := ⟨3, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_137 : ∃ r q : ℕ, Rep 137 r q := ⟨2, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_139 : ∃ r q : ℕ, Rep 139 r q := ⟨19, 2621, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_149 : ∃ r q : ℕ, Rep 149 r q := ⟨3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_151 : ∃ r q : ℕ, Rep 151 r q := ⟨3, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_157 : ∃ r q : ℕ, Rep 157 r q := ⟨2, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_163 : ∃ r q : ℕ, Rep 163 r q := ⟨5, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_167 : ∃ r q : ℕ, Rep 167 r q := ⟨2, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_173 : ∃ r q : ℕ, Rep 173 r q := ⟨5, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_179 : ∃ r q : ℕ, Rep 179 r q := ⟨23, 4093, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_181 : ∃ r q : ℕ, Rep 181 r q := ⟨2, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_191 : ∃ r q : ℕ, Rep 191 r q := ⟨2, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_193 : ∃ r q : ℕ, Rep 193 r q := ⟨2, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_197 : ∃ r q : ℕ, Rep 197 r q := ⟨3, 587, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_199 : ∃ r q : ℕ, Rep 199 r q := ⟨3, 593, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_211 : ∃ r q : ℕ, Rep 211 r q := ⟨2, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_223 : ∃ r q : ℕ, Rep 223 r q := ⟨2, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_227 : ∃ r q : ℕ, Rep 227 r q := ⟨3, 677, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_229 : ∃ r q : ℕ, Rep 229 r q := ⟨3, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_233 : ∃ r q : ℕ, Rep 233 r q := ⟨2, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_239 : ∃ r q : ℕ, Rep 239 r q := ⟨11, 2617, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_241 : ∃ r q : ℕ, Rep 241 r q := ⟨2, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_251 : ∃ r q : ℕ, Rep 251 r q := ⟨2, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_257 : ∃ r q : ℕ, Rep 257 r q := ⟨5, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_263 : ∃ r q : ℕ, Rep 263 r q := ⟨2, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_269 : ∃ r q : ℕ, Rep 269 r q := ⟨23, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_271 : ∃ r q : ℕ, Rep 271 r q := ⟨3, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_277 : ∃ r q : ℕ, Rep 277 r q := ⟨3, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_281 : ∃ r q : ℕ, Rep 281 r q := ⟨3, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_283 : ∃ r q : ℕ, Rep 283 r q := ⟨2, 563, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_293 : ∃ r q : ℕ, Rep 293 r q := ⟨5, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_307 : ∃ r q : ℕ, Rep 307 r q := ⟨7, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_311 : ∃ r q : ℕ, Rep 311 r q := ⟨2, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_313 : ∃ r q : ℕ, Rep 313 r q := ⟨5, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_317 : ∃ r q : ℕ, Rep 317 r q := ⟨2, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_331 : ∃ r q : ℕ, Rep 331 r q := ⟨2, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_337 : ∃ r q : ℕ, Rep 337 r q := ⟨7, 2351, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_347 : ∃ r q : ℕ, Rep 347 r q := ⟨2, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_349 : ∃ r q : ℕ, Rep 349 r q := ⟨13, 4523, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_353 : ∃ r q : ℕ, Rep 353 r q := ⟨5, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_359 : ∃ r q : ℕ, Rep 359 r q := ⟨5, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_367 : ∃ r q : ℕ, Rep 367 r q := ⟨3, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_373 : ∃ r q : ℕ, Rep 373 r q := ⟨2, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_379 : ∃ r q : ℕ, Rep 379 r q := ⟨5, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_383 : ∃ r q : ℕ, Rep 383 r q := ⟨11, 4201, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_389 : ∃ r q : ℕ, Rep 389 r q := ⟨3, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_397 : ∃ r q : ℕ, Rep 397 r q := ⟨3, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_401 : ∃ r q : ℕ, Rep 401 r q := ⟨5, 1999, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_409 : ∃ r q : ℕ, Rep 409 r q := ⟨3, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_419 : ∃ r q : ℕ, Rep 419 r q := ⟨5, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_421 : ∃ r q : ℕ, Rep 421 r q := ⟨2, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_431 : ∃ r q : ℕ, Rep 431 r q := ⟨2, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_433 : ∃ r q : ℕ, Rep 433 r q := ⟨2, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_439 : ∃ r q : ℕ, Rep 439 r q := ⟨11, 4817, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_443 : ∃ r q : ℕ, Rep 443 r q := ⟨2, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_449 : ∃ r q : ℕ, Rep 449 r q := ⟨5, 2239, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_457 : ∃ r q : ℕ, Rep 457 r q := ⟨2, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_461 : ∃ r q : ℕ, Rep 461 r q := ⟨2, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_463 : ∃ r q : ℕ, Rep 463 r q := ⟨5, 2309, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_467 : ∃ r q : ℕ, Rep 467 r q := ⟨29, 13513, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_479 : ∃ r q : ℕ, Rep 479 r q := ⟨3, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_487 : ∃ r q : ℕ, Rep 487 r q := ⟨2, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_491 : ∃ r q : ℕ, Rep 491 r q := ⟨17, 8329, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_499 : ∃ r q : ℕ, Rep 499 r q := ⟨3, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_503 : ∃ r q : ℕ, Rep 503 r q := ⟨11, 5521, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_509 : ∃ r q : ℕ, Rep 509 r q := ⟨3, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_521 : ∃ r q : ℕ, Rep 521 r q := ⟨2, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_523 : ∃ r q : ℕ, Rep 523 r q := ⟨5, 2609, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_541 : ∃ r q : ℕ, Rep 541 r q := ⟨3, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_547 : ∃ r q : ℕ, Rep 547 r q := ⟨2, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_557 : ∃ r q : ℕ, Rep 557 r q := ⟨3, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_563 : ∃ r q : ℕ, Rep 563 r q := ⟨2, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_569 : ∃ r q : ℕ, Rep 569 r q := ⟨11, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_571 : ∃ r q : ℕ, Rep 571 r q := ⟨3, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_577 : ∃ r q : ℕ, Rep 577 r q := ⟨2, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_587 : ∃ r q : ℕ, Rep 587 r q := ⟨2, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_593 : ∃ r q : ℕ, Rep 593 r q := ⟨29, 17167, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_599 : ∃ r q : ℕ, Rep 599 r q := ⟨11, 6577, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_601 : ∃ r q : ℕ, Rep 601 r q := ⟨5, 2999, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_607 : ∃ r q : ℕ, Rep 607 r q := ⟨7, 4241, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_613 : ∃ r q : ℕ, Rep 613 r q := ⟨2, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_617 : ∃ r q : ℕ, Rep 617 r q := ⟨2, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_619 : ∃ r q : ℕ, Rep 619 r q := ⟨5, 3089, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_631 : ∃ r q : ℕ, Rep 631 r q := ⟨2, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_641 : ∃ r q : ℕ, Rep 641 r q := ⟨2, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_643 : ∃ r q : ℕ, Rep 643 r q := ⟨2, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_647 : ∃ r q : ℕ, Rep 647 r q := ⟨2, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_653 : ∃ r q : ℕ, Rep 653 r q := ⟨2, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_659 : ∃ r q : ℕ, Rep 659 r q := ⟨3, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_661 : ∃ r q : ℕ, Rep 661 r q := ⟨2, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_673 : ∃ r q : ℕ, Rep 673 r q := ⟨5, 3359, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_677 : ∃ r q : ℕ, Rep 677 r q := ⟨3, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_683 : ∃ r q : ℕ, Rep 683 r q := ⟨17, 11593, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_691 : ∃ r q : ℕ, Rep 691 r q := ⟨3, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_701 : ∃ r q : ℕ, Rep 701 r q := ⟨2, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_709 : ∃ r q : ℕ, Rep 709 r q := ⟨5, 3539, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_719 : ∃ r q : ℕ, Rep 719 r q := ⟨3, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_727 : ∃ r q : ℕ, Rep 727 r q := ⟨2, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_733 : ∃ r q : ℕ, Rep 733 r q := ⟨5, 3659, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_739 : ∃ r q : ℕ, Rep 739 r q := ⟨3, 2213, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_743 : ∃ r q : ℕ, Rep 743 r q := ⟨2, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_751 : ∃ r q : ℕ, Rep 751 r q := ⟨2, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_757 : ∃ r q : ℕ, Rep 757 r q := ⟨2, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_761 : ∃ r q : ℕ, Rep 761 r q := ⟨17, 12919, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_769 : ∃ r q : ℕ, Rep 769 r q := ⟨11, 8447, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_773 : ∃ r q : ℕ, Rep 773 r q := ⟨2, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_787 : ∃ r q : ℕ, Rep 787 r q := ⟨2, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_797 : ∃ r q : ℕ, Rep 797 r q := ⟨23, 18307, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_809 : ∃ r q : ℕ, Rep 809 r q := ⟨3, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_811 : ∃ r q : ℕ, Rep 811 r q := ⟨2, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_821 : ∃ r q : ℕ, Rep 821 r q := ⟨3, 2459, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_823 : ∃ r q : ℕ, Rep 823 r q := ⟨11, 9041, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_827 : ∃ r q : ℕ, Rep 827 r q := ⟨3, 2477, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_829 : ∃ r q : ℕ, Rep 829 r q := ⟨5, 4139, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_839 : ∃ r q : ℕ, Rep 839 r q := ⟨23, 19273, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_853 : ∃ r q : ℕ, Rep 853 r q := ⟨5, 4259, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_857 : ∃ r q : ℕ, Rep 857 r q := ⟨17, 14551, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_859 : ∃ r q : ℕ, Rep 859 r q := ⟨5, 4289, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_863 : ∃ r q : ℕ, Rep 863 r q := ⟨2, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_877 : ∃ r q : ℕ, Rep 877 r q := ⟨7, 6131, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_881 : ∃ r q : ℕ, Rep 881 r q := ⟨2, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_883 : ∃ r q : ℕ, Rep 883 r q := ⟨5, 4409, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_887 : ∃ r q : ℕ, Rep 887 r q := ⟨3, 2657, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_907 : ∃ r q : ℕ, Rep 907 r q := ⟨2, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_911 : ∃ r q : ℕ, Rep 911 r q := ⟨3, 2729, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_919 : ∃ r q : ℕ, Rep 919 r q := ⟨3, 2753, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_929 : ∃ r q : ℕ, Rep 929 r q := ⟨5, 4639, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_937 : ∃ r q : ℕ, Rep 937 r q := ⟨2, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_941 : ∃ r q : ℕ, Rep 941 r q := ⟨2, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_947 : ∃ r q : ℕ, Rep 947 r q := ⟨3, 2837, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_953 : ∃ r q : ℕ, Rep 953 r q := ⟨5, 4759, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_967 : ∃ r q : ℕ, Rep 967 r q := ⟨2, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_971 : ∃ r q : ℕ, Rep 971 r q := ⟨3, 2909, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_977 : ∃ r q : ℕ, Rep 977 r q := ⟨2, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_983 : ∃ r q : ℕ, Rep 983 r q := ⟨5, 4909, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_991 : ∃ r q : ℕ, Rep 991 r q := ⟨2, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_997 : ∃ r q : ℕ, Rep 997 r q := ⟨7, 6971, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1009 : ∃ r q : ℕ, Rep 1009 r q := ⟨3, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1013 : ∃ r q : ℕ, Rep 1013 r q := ⟨5, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1019 : ∃ r q : ℕ, Rep 1019 r q := ⟨11, 11197, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1021 : ∃ r q : ℕ, Rep 1021 r q := ⟨2, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1031 : ∃ r q : ℕ, Rep 1031 r q := ⟨3, 3089, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1033 : ∃ r q : ℕ, Rep 1033 r q := ⟨2, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1039 : ∃ r q : ℕ, Rep 1039 r q := ⟨5, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1049 : ∃ r q : ℕ, Rep 1049 r q := ⟨11, 11527, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1051 : ∃ r q : ℕ, Rep 1051 r q := ⟨2, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1061 : ∃ r q : ℕ, Rep 1061 r q := ⟨23, 24379, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1063 : ∃ r q : ℕ, Rep 1063 r q := ⟨5, 5309, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1069 : ∃ r q : ℕ, Rep 1069 r q := ⟨3, 3203, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1087 : ∃ r q : ℕ, Rep 1087 r q := ⟨3, 3257, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1091 : ∃ r q : ℕ, Rep 1091 r q := ⟨2, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1093 : ∃ r q : ℕ, Rep 1093 r q := ⟨7, 7643, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1097 : ∃ r q : ℕ, Rep 1097 r q := ⟨5, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1103 : ∃ r q : ℕ, Rep 1103 r q := ⟨2, 2203, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1109 : ∃ r q : ℕ, Rep 1109 r q := ⟨3, 3323, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1117 : ∃ r q : ℕ, Rep 1117 r q := ⟨3, 3347, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1123 : ∃ r q : ℕ, Rep 1123 r q := ⟨2, 2243, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1129 : ∃ r q : ℕ, Rep 1129 r q := ⟨5, 5639, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1151 : ∃ r q : ℕ, Rep 1151 r q := ⟨3, 3449, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1153 : ∃ r q : ℕ, Rep 1153 r q := ⟨11, 12671, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1163 : ∃ r q : ℕ, Rep 1163 r q := ⟨11, 12781, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1171 : ∃ r q : ℕ, Rep 1171 r q := ⟨2, 2339, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1181 : ∃ r q : ℕ, Rep 1181 r q := ⟨3, 3539, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1187 : ∃ r q : ℕ, Rep 1187 r q := ⟨2, 2371, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1193 : ∃ r q : ℕ, Rep 1193 r q := ⟨2, 2383, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1201 : ∃ r q : ℕ, Rep 1201 r q := ⟨2, 2399, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1213 : ∃ r q : ℕ, Rep 1213 r q := ⟨2, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1217 : ∃ r q : ℕ, Rep 1217 r q := ⟨5, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem rep_1223 : ∃ r q : ℕ, Rep 1223 r q := ⟨11, 13441, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem blk_0 : ∀ p ∈ L0, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun h => absurd h (by norm_num)⟩
  · exact ⟨by norm_num, fun _ => rep_3⟩
  · exact ⟨by norm_num, fun _ => rep_5⟩
  · exact ⟨by norm_num, fun _ => rep_7⟩
  · exact ⟨by norm_num, fun _ => rep_11⟩
  · exact ⟨by norm_num, fun _ => rep_13⟩
  · exact ⟨by norm_num, fun _ => rep_17⟩
  · exact ⟨by norm_num, fun _ => rep_19⟩
  · exact ⟨by norm_num, fun _ => rep_23⟩
  · exact ⟨by norm_num, fun _ => rep_29⟩
  · exact ⟨by norm_num, fun _ => rep_31⟩
  · exact ⟨by norm_num, fun _ => rep_37⟩
  · exact ⟨by norm_num, fun _ => rep_41⟩
  · exact ⟨by norm_num, fun _ => rep_43⟩
  · exact ⟨by norm_num, fun _ => rep_47⟩
  · exact ⟨by norm_num, fun _ => rep_53⟩
  · exact ⟨by norm_num, fun _ => rep_59⟩
  · exact ⟨by norm_num, fun _ => rep_61⟩
  · exact ⟨by norm_num, fun _ => rep_67⟩
  · exact ⟨by norm_num, fun _ => rep_71⟩

theorem blk_1 : ∀ p ∈ L1, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_73⟩
  · exact ⟨by norm_num, fun _ => rep_79⟩
  · exact ⟨by norm_num, fun _ => rep_83⟩
  · exact ⟨by norm_num, fun _ => rep_89⟩
  · exact ⟨by norm_num, fun _ => rep_97⟩
  · exact ⟨by norm_num, fun _ => rep_101⟩
  · exact ⟨by norm_num, fun _ => rep_103⟩
  · exact ⟨by norm_num, fun _ => rep_107⟩
  · exact ⟨by norm_num, fun _ => rep_109⟩
  · exact ⟨by norm_num, fun _ => rep_113⟩
  · exact ⟨by norm_num, fun _ => rep_127⟩
  · exact ⟨by norm_num, fun _ => rep_131⟩
  · exact ⟨by norm_num, fun _ => rep_137⟩
  · exact ⟨by norm_num, fun _ => rep_139⟩
  · exact ⟨by norm_num, fun _ => rep_149⟩
  · exact ⟨by norm_num, fun _ => rep_151⟩
  · exact ⟨by norm_num, fun _ => rep_157⟩
  · exact ⟨by norm_num, fun _ => rep_163⟩
  · exact ⟨by norm_num, fun _ => rep_167⟩
  · exact ⟨by norm_num, fun _ => rep_173⟩

theorem blk_2 : ∀ p ∈ L2, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_179⟩
  · exact ⟨by norm_num, fun _ => rep_181⟩
  · exact ⟨by norm_num, fun _ => rep_191⟩
  · exact ⟨by norm_num, fun _ => rep_193⟩
  · exact ⟨by norm_num, fun _ => rep_197⟩
  · exact ⟨by norm_num, fun _ => rep_199⟩
  · exact ⟨by norm_num, fun _ => rep_211⟩
  · exact ⟨by norm_num, fun _ => rep_223⟩
  · exact ⟨by norm_num, fun _ => rep_227⟩
  · exact ⟨by norm_num, fun _ => rep_229⟩
  · exact ⟨by norm_num, fun _ => rep_233⟩
  · exact ⟨by norm_num, fun _ => rep_239⟩
  · exact ⟨by norm_num, fun _ => rep_241⟩
  · exact ⟨by norm_num, fun _ => rep_251⟩
  · exact ⟨by norm_num, fun _ => rep_257⟩
  · exact ⟨by norm_num, fun _ => rep_263⟩
  · exact ⟨by norm_num, fun _ => rep_269⟩
  · exact ⟨by norm_num, fun _ => rep_271⟩
  · exact ⟨by norm_num, fun _ => rep_277⟩
  · exact ⟨by norm_num, fun _ => rep_281⟩

theorem blk_3 : ∀ p ∈ L3, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_283⟩
  · exact ⟨by norm_num, fun _ => rep_293⟩
  · exact ⟨by norm_num, fun _ => rep_307⟩
  · exact ⟨by norm_num, fun _ => rep_311⟩
  · exact ⟨by norm_num, fun _ => rep_313⟩
  · exact ⟨by norm_num, fun _ => rep_317⟩
  · exact ⟨by norm_num, fun _ => rep_331⟩
  · exact ⟨by norm_num, fun _ => rep_337⟩
  · exact ⟨by norm_num, fun _ => rep_347⟩
  · exact ⟨by norm_num, fun _ => rep_349⟩
  · exact ⟨by norm_num, fun _ => rep_353⟩
  · exact ⟨by norm_num, fun _ => rep_359⟩
  · exact ⟨by norm_num, fun _ => rep_367⟩
  · exact ⟨by norm_num, fun _ => rep_373⟩
  · exact ⟨by norm_num, fun _ => rep_379⟩
  · exact ⟨by norm_num, fun _ => rep_383⟩
  · exact ⟨by norm_num, fun _ => rep_389⟩
  · exact ⟨by norm_num, fun _ => rep_397⟩
  · exact ⟨by norm_num, fun _ => rep_401⟩
  · exact ⟨by norm_num, fun _ => rep_409⟩

theorem blk_4 : ∀ p ∈ L4, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_419⟩
  · exact ⟨by norm_num, fun _ => rep_421⟩
  · exact ⟨by norm_num, fun _ => rep_431⟩
  · exact ⟨by norm_num, fun _ => rep_433⟩
  · exact ⟨by norm_num, fun _ => rep_439⟩
  · exact ⟨by norm_num, fun _ => rep_443⟩
  · exact ⟨by norm_num, fun _ => rep_449⟩
  · exact ⟨by norm_num, fun _ => rep_457⟩
  · exact ⟨by norm_num, fun _ => rep_461⟩
  · exact ⟨by norm_num, fun _ => rep_463⟩
  · exact ⟨by norm_num, fun _ => rep_467⟩
  · exact ⟨by norm_num, fun _ => rep_479⟩
  · exact ⟨by norm_num, fun _ => rep_487⟩
  · exact ⟨by norm_num, fun _ => rep_491⟩
  · exact ⟨by norm_num, fun _ => rep_499⟩
  · exact ⟨by norm_num, fun _ => rep_503⟩
  · exact ⟨by norm_num, fun _ => rep_509⟩
  · exact ⟨by norm_num, fun _ => rep_521⟩
  · exact ⟨by norm_num, fun _ => rep_523⟩
  · exact ⟨by norm_num, fun _ => rep_541⟩

theorem blk_5 : ∀ p ∈ L5, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_547⟩
  · exact ⟨by norm_num, fun _ => rep_557⟩
  · exact ⟨by norm_num, fun _ => rep_563⟩
  · exact ⟨by norm_num, fun _ => rep_569⟩
  · exact ⟨by norm_num, fun _ => rep_571⟩
  · exact ⟨by norm_num, fun _ => rep_577⟩
  · exact ⟨by norm_num, fun _ => rep_587⟩
  · exact ⟨by norm_num, fun _ => rep_593⟩
  · exact ⟨by norm_num, fun _ => rep_599⟩
  · exact ⟨by norm_num, fun _ => rep_601⟩
  · exact ⟨by norm_num, fun _ => rep_607⟩
  · exact ⟨by norm_num, fun _ => rep_613⟩
  · exact ⟨by norm_num, fun _ => rep_617⟩
  · exact ⟨by norm_num, fun _ => rep_619⟩
  · exact ⟨by norm_num, fun _ => rep_631⟩
  · exact ⟨by norm_num, fun _ => rep_641⟩
  · exact ⟨by norm_num, fun _ => rep_643⟩
  · exact ⟨by norm_num, fun _ => rep_647⟩
  · exact ⟨by norm_num, fun _ => rep_653⟩
  · exact ⟨by norm_num, fun _ => rep_659⟩

theorem blk_6 : ∀ p ∈ L6, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_661⟩
  · exact ⟨by norm_num, fun _ => rep_673⟩
  · exact ⟨by norm_num, fun _ => rep_677⟩
  · exact ⟨by norm_num, fun _ => rep_683⟩
  · exact ⟨by norm_num, fun _ => rep_691⟩
  · exact ⟨by norm_num, fun _ => rep_701⟩
  · exact ⟨by norm_num, fun _ => rep_709⟩
  · exact ⟨by norm_num, fun _ => rep_719⟩
  · exact ⟨by norm_num, fun _ => rep_727⟩
  · exact ⟨by norm_num, fun _ => rep_733⟩
  · exact ⟨by norm_num, fun _ => rep_739⟩
  · exact ⟨by norm_num, fun _ => rep_743⟩
  · exact ⟨by norm_num, fun _ => rep_751⟩
  · exact ⟨by norm_num, fun _ => rep_757⟩
  · exact ⟨by norm_num, fun _ => rep_761⟩
  · exact ⟨by norm_num, fun _ => rep_769⟩
  · exact ⟨by norm_num, fun _ => rep_773⟩
  · exact ⟨by norm_num, fun _ => rep_787⟩
  · exact ⟨by norm_num, fun _ => rep_797⟩
  · exact ⟨by norm_num, fun _ => rep_809⟩

theorem blk_7 : ∀ p ∈ L7, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_811⟩
  · exact ⟨by norm_num, fun _ => rep_821⟩
  · exact ⟨by norm_num, fun _ => rep_823⟩
  · exact ⟨by norm_num, fun _ => rep_827⟩
  · exact ⟨by norm_num, fun _ => rep_829⟩
  · exact ⟨by norm_num, fun _ => rep_839⟩
  · exact ⟨by norm_num, fun _ => rep_853⟩
  · exact ⟨by norm_num, fun _ => rep_857⟩
  · exact ⟨by norm_num, fun _ => rep_859⟩
  · exact ⟨by norm_num, fun _ => rep_863⟩
  · exact ⟨by norm_num, fun _ => rep_877⟩
  · exact ⟨by norm_num, fun _ => rep_881⟩
  · exact ⟨by norm_num, fun _ => rep_883⟩
  · exact ⟨by norm_num, fun _ => rep_887⟩
  · exact ⟨by norm_num, fun _ => rep_907⟩
  · exact ⟨by norm_num, fun _ => rep_911⟩
  · exact ⟨by norm_num, fun _ => rep_919⟩
  · exact ⟨by norm_num, fun _ => rep_929⟩
  · exact ⟨by norm_num, fun _ => rep_937⟩
  · exact ⟨by norm_num, fun _ => rep_941⟩

theorem blk_8 : ∀ p ∈ L8, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_947⟩
  · exact ⟨by norm_num, fun _ => rep_953⟩
  · exact ⟨by norm_num, fun _ => rep_967⟩
  · exact ⟨by norm_num, fun _ => rep_971⟩
  · exact ⟨by norm_num, fun _ => rep_977⟩
  · exact ⟨by norm_num, fun _ => rep_983⟩
  · exact ⟨by norm_num, fun _ => rep_991⟩
  · exact ⟨by norm_num, fun _ => rep_997⟩
  · exact ⟨by norm_num, fun _ => rep_1009⟩
  · exact ⟨by norm_num, fun _ => rep_1013⟩
  · exact ⟨by norm_num, fun _ => rep_1019⟩
  · exact ⟨by norm_num, fun _ => rep_1021⟩
  · exact ⟨by norm_num, fun _ => rep_1031⟩
  · exact ⟨by norm_num, fun _ => rep_1033⟩
  · exact ⟨by norm_num, fun _ => rep_1039⟩
  · exact ⟨by norm_num, fun _ => rep_1049⟩
  · exact ⟨by norm_num, fun _ => rep_1051⟩
  · exact ⟨by norm_num, fun _ => rep_1061⟩
  · exact ⟨by norm_num, fun _ => rep_1063⟩
  · exact ⟨by norm_num, fun _ => rep_1069⟩

theorem blk_9 : ∀ p ∈ L9, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [L9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, fun _ => rep_1087⟩
  · exact ⟨by norm_num, fun _ => rep_1091⟩
  · exact ⟨by norm_num, fun _ => rep_1093⟩
  · exact ⟨by norm_num, fun _ => rep_1097⟩
  · exact ⟨by norm_num, fun _ => rep_1103⟩
  · exact ⟨by norm_num, fun _ => rep_1109⟩
  · exact ⟨by norm_num, fun _ => rep_1117⟩
  · exact ⟨by norm_num, fun _ => rep_1123⟩
  · exact ⟨by norm_num, fun _ => rep_1129⟩
  · exact ⟨by norm_num, fun _ => rep_1151⟩
  · exact ⟨by norm_num, fun _ => rep_1153⟩
  · exact ⟨by norm_num, fun _ => rep_1163⟩
  · exact ⟨by norm_num, fun _ => rep_1171⟩
  · exact ⟨by norm_num, fun _ => rep_1181⟩
  · exact ⟨by norm_num, fun _ => rep_1187⟩
  · exact ⟨by norm_num, fun _ => rep_1193⟩
  · exact ⟨by norm_num, fun _ => rep_1201⟩
  · exact ⟨by norm_num, fun _ => rep_1213⟩
  · exact ⟨by norm_num, fun _ => rep_1217⟩
  · exact ⟨by norm_num, fun _ => rep_1223⟩

theorem all_PL : ∀ p ∈ PL, p.Prime ∧ (3 ≤ p → ∃ r q : ℕ, Rep p r q) := by
  intro p hp
  simp only [PL, List.mem_append, or_assoc] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h
  · exact blk_0 p h
  · exact blk_1 p h
  · exact blk_2 p h
  · exact blk_3 p h
  · exact blk_4 p h
  · exact blk_5 p h
  · exact blk_6 p h
  · exact blk_7 p h
  · exact blk_8 p h
  · exact blk_9 p h

theorem count_ge : 200 ≤ Nat.count Nat.Prime 1224 := by
  rw [Nat.count_eq_card_filter_range, ← clen.down, ← List.toFinset_card_of_nodup cnd.down]
  apply Finset.card_le_card
  intro p hp
  rw [List.mem_toFinset] at hp
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨clt.down p hp, (all_PL p hp).1⟩

theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 200 → ∃ r q : ℕ, Rep (prime n) r q := by
  intro n h2 h200
  have hpr : (prime n).Prime := Nat.prime_nth_prime _
  have hlt : prime n < 1224 := Nat.nth_lt_of_lt_count (lt_of_lt_of_le (by omega) count_ge)
  have h3 : 3 ≤ prime n := by
    have h0 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at h0
    exact h0
  exact (all_PL _ (mem_of_prime _ hpr hlt)).2 h3

end A277879W

theorem OMA.solution : OMA.R_oeis_a277879_R1.H1 := A277879W.main
