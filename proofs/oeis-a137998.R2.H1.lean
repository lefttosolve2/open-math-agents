import OMAReductions.R_oeis_a137998_R2
import Mathlib

-- Step oeis-a137998.R2.H1: for every n < 5^12 other than 4, one of the last 38 decimal digits of 16^n is 1, 2, 4 or 8.

/-!
A verified search over residue classes instead of 244140625 separate cases.

The last j+1 decimal digits of 16^n depend only on n modulo 5^j once 16^(5^j) fixes them, so the
exponents are split by n mod 5, then n mod 25, and so on up to n mod 5^12. For a class
n = r (mod s), s = 5^j, the search keeps v = 16^r mod 10^38 and p = 16^s mod 10^38. If digit j of
v is 1, 2, 4 or 8 and v * p = v modulo 10^(j+1), then 16^n has the same digit j for every n in the
class (induction on (n - r) / s), and the class is closed. Otherwise the class is split into the
five classes modulo 5 s. At depth 12 a class is the single exponent r, and digits 12 to 37 of v
(then digits 0 to 11) are inspected directly; r = 4 is the one exception (16^4 = 65536).

`sound` proves that a successful search gives the statement for every exponent of the class;
the search itself (about 1.8 million classes) is evaluated by the kernel. To keep the kernel's
memory small the tree is cut at depth 4: `t4_r` settles the class r modulo 625 (or a class closed
earlier), and `split5` joins five classes into one.
No number theory is assumed: the congruence that justifies closing a class is checked by the
-/

namespace A137998

def M : ℕ := 100000000000000000000000000000000000000

theorem hM38 : M = 10^38 := by norm_num [M]

/-- The digit `c` is 1, 2, 4 or 8 (278 = 2 + 4 + 16 + 256). -/
def gd (c : ℕ) : Bool := Nat.beq ((278 / Nat.pow 2 c) % 2) 1

/-- One of the lowest `k` decimal digits of `v` is 1, 2, 4 or 8. -/
def hit : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, v => gd (v % 10) || hit k (v / 10)

/-- Search over the residue classes `n ≡ r (mod s)`, `s = 5^j`, with `v = 16^r % M`, `p = 16^s % M`,
`T = 10^j`. A class is closed when digit `j` of `v` is 1, 2, 4 or 8 and `16^s` fixes `v` modulo
`10^(j+1)`; otherwise it is split into five classes modulo `5 s`. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, r, v, _ => Nat.beq r 4 || hit 26 (v / 1000000000000) || hit 12 v
  | d+1, s, p, r, v, T =>
      (gd (v / T % 10) && Nat.beq (v * p % (10*T)) (v % (10*T))) ||
      (chk d (5*s) (Nat.pow p 5 % M) r v (10*T) &&
       chk d (5*s) (Nat.pow p 5 % M) (r+s) (v*p % M) (10*T) &&
       chk d (5*s) (Nat.pow p 5 % M) (r+2*s) (v*Nat.pow p 2 % M) (10*T) &&
       chk d (5*s) (Nat.pow p 5 % M) (r+3*s) (v*Nat.pow p 3 % M) (10*T) &&
       chk d (5*s) (Nat.pow p 5 % M) (r+4*s) (v*Nat.pow p 4 % M) (10*T))

def Good (n : ℕ) : Prop := ∃ j < 38, (16^n % 10^38 / 10^j) % 10 ∈ ([1,2,4,8] : List ℕ)

theorem digit_mod {x i w : ℕ} (h : i < w) : x % 10^w / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨b, rfl⟩ : ∃ b, w = i + (b+1) := ⟨w-i-1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ, Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10^b))]

theorem gd_spec (c : ℕ) (hc : c < 10) (h : gd c = true) : c ∈ ([1,2,4,8] : List ℕ) := by
  have h' : (278 / 2^c) % 2 = 1 := Nat.eq_of_beq_eq_true h
  interval_cases c <;> simp_all

theorem hit_spec : ∀ k v, hit k v = true → ∃ i < k, (v / 10^i) % 10 ∈ ([1,2,4,8] : List ℕ) := by
  intro k
  induction k with
  | zero => intro v h; simp [hit] at h
  | succ k ih =>
    intro v h
    simp only [hit, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [pow_zero, Nat.div_one]
      exact gd_spec _ (Nat.mod_lt _ (by norm_num)) h
    · obtain ⟨i, hi, hm⟩ := ih (v / 10) h
      refine ⟨i+1, by omega, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul]

/-- Every exponent `n < s * 5^d` in the class `n ≡ r (mod s)` is 4 or has a digit 1, 2, 4, 8. -/
def P (d s r : ℕ) : Prop := ∀ n, n < s * 5^d → n % s = r → n = 4 ∨ Good n

theorem split5 (d s r : ℕ) (h0 : P d (5*s) r) (h1 : P d (5*s) (r+s)) (h2 : P d (5*s) (r+2*s))
    (h3 : P d (5*s) (r+3*s)) (h4 : P d (5*s) (r+4*s)) : P (d+1) s r := by
  intro n hn hr
  have hlt : n < 5*s * 5^d := by rw [pow_succ] at hn; linarith
  have hmod : n % (5*s) = r + s * (n / s % 5) := by rw [mul_comm 5 s, Nat.mod_mul, hr]
  have h5 : n / s % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize n / s % 5 = i at hmod h5
  interval_cases i
  · exact h0 n hlt (by simpa using hmod)
  · exact h1 n hlt (by simpa using hmod)
  · exact h2 n hlt (by rw [hmod]; ring)
  · exact h3 n hlt (by rw [hmod]; ring)
  · exact h4 n hlt (by rw [hmod]; ring)

theorem sound : ∀ d s p r v j, 0 < s → p = 16^s % M → v = 16^r % M → j + d ≤ 37 →
    chk d s p r v (10^j) = true → P d s r := by
  intro d
  induction d with
  | zero =>
    intro s p r v j hs hp hv he h n hn hr
    simp only [chk, Bool.or_eq_true] at h
    have hnr : n = r := by
      rw [pow_zero, mul_one] at hn
      rw [← hr, Nat.mod_eq_of_lt hn]
    rcases h with (h | h) | h
    · left; rw [hnr]; exact Nat.eq_of_beq_eq_true h
    · right
      obtain ⟨i, hi, hm⟩ := hit_spec 26 _ h
      refine ⟨12 + i, by omega, ?_⟩
      rw [hnr, pow_add, ← Nat.div_div_eq_div_mul]; rw [hv, hM38] at hm; norm_num at hm ⊢; exact hm
    · right
      obtain ⟨i, hi, hm⟩ := hit_spec 12 v h
      refine ⟨i, by omega, ?_⟩
      rw [hnr]; rw [hv, hM38] at hm; exact hm
  | succ d ih =>
    intro s p r v j hs hp hv he h n hn hr
    have hM : (10:ℕ)^(j+1) ∣ M := by rw [hM38]; exact pow_dvd_pow 10 (by omega)
    have hT : 10 * 10^j = 10^(j+1) := (pow_succ' 10 j).symm
    simp only [chk, Nat.pow_eq, Bool.or_eq_true, Bool.and_eq_true, hT] at h
    rcases h with ⟨h1, h2⟩ | ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩
    · right
      have h2' : v * p % 10^(j+1) = v % 10^(j+1) := Nat.eq_of_beq_eq_true h2
      have hp' : 16^s % 10^(j+1) = p % 10^(j+1) := by rw [hp, Nat.mod_mod_of_dvd _ hM]
      have key : ∀ t, 16^(r + s*t) % 10^(j+1) = v % 10^(j+1) := by
        intro t
        induction t with
        | zero => rw [mul_zero, add_zero, hv, Nat.mod_mod_of_dvd _ hM]
        | succ t iht =>
          have e1 : r + s*(t+1) = (r + s*t) + s := by ring
          calc 16^(r + s*(t+1)) % 10^(j+1)
                = (16^(r+s*t) % 10^(j+1)) * (16^s % 10^(j+1)) % 10^(j+1) := by
                rw [e1, pow_add, Nat.mul_mod]
            _ = (v % 10^(j+1)) * (p % 10^(j+1)) % 10^(j+1) := by rw [iht, hp']
            _ = v * p % 10^(j+1) := (Nat.mul_mod _ _ _).symm
            _ = v % 10^(j+1) := h2'
      have hm := gd_spec _ (Nat.mod_lt _ (by norm_num)) h1
      have hn' : n = r + s * (n / s) := by rw [← hr]; exact (Nat.mod_add_div n s).symm
      refine ⟨j, by omega, ?_⟩
      rw [digit_mod (by omega : j < 38), ← digit_mod (Nat.lt_succ_self j), hn', key,
        digit_mod (Nat.lt_succ_self j)]
      exact hm
    · have hp5 : p^5 % M = 16^(5*s) % M := by rw [hp, ← Nat.pow_mod, ← pow_mul, mul_comm]
      have hlt : n < 5*s * 5^d := by rw [pow_succ] at hn; linarith
      have hmod : n % (5*s) = r + s * (n / s % 5) := by rw [mul_comm 5 s, Nat.mod_mul, hr]
      have hv' : ∀ i, v * p^i % M = 16^(r + i*s) % M := by
        intro i
        rw [hv, hp, pow_add, pow_mul', Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have h5 : n / s % 5 < 5 := Nat.mod_lt _ (by norm_num)
      generalize n / s % 5 = i at hmod h5
      interval_cases i
      · exact ih (5*s) _ r v (j+1) (by omega) hp5 hv (by omega) c0 n hlt (by simpa using hmod)
      · exact ih (5*s) _ (r+s) _ (j+1) (by omega) hp5 (by simpa using hv' 1) (by omega) c1 n hlt
          (by simpa using hmod)
      · exact ih (5*s) _ (r+2*s) _ (j+1) (by omega) hp5 (hv' 2) (by omega) c2 n hlt
          (by rw [hmod]; ring)
      · exact ih (5*s) _ (r+3*s) _ (j+1) (by omega) hp5 (hv' 3) (by omega) c3 n hlt
          (by rw [hmod]; ring)
      · exact ih (5*s) _ (r+4*s) _ (j+1) (by omega) hp5 (hv' 4) (by omega) c4 n hlt
          (by rw [hmod]; ring)

theorem snd (d s r j : ℕ) (hs : 0 < s := by norm_num) (he : j + d ≤ 37 := by norm_num)
    (h : chk d s (16^s % M) r (16^r % M) (10^j) = true := by decide +kernel) : P d s r :=
  sound d s _ r _ j hs rfl rfl he h

theorem t4_0 : P 8 625 0 :=
  snd 8 625 0 4
theorem t4_125 : P 8 625 125 :=
  snd 8 625 125 4
theorem t4_250 : P 8 625 250 :=
  snd 8 625 250 4
theorem t4_375 : P 8 625 375 :=
  snd 8 625 375 4
theorem t4_500 : P 8 625 500 :=
  snd 8 625 500 4
theorem t3_0 : P 9 125 0 :=
  split5 8 125 0 t4_0 t4_125 t4_250 t4_375 t4_500
theorem t4_25 : P 8 625 25 :=
  snd 8 625 25 4
theorem t4_150 : P 8 625 150 :=
  snd 8 625 150 4
theorem t4_275 : P 8 625 275 :=
  snd 8 625 275 4
theorem t4_400 : P 8 625 400 :=
  snd 8 625 400 4
theorem t4_525 : P 8 625 525 :=
  snd 8 625 525 4
theorem t3_25 : P 9 125 25 :=
  split5 8 125 25 t4_25 t4_150 t4_275 t4_400 t4_525
theorem t3_50 : P 9 125 50 :=
  snd 9 125 50 3
theorem t4_75 : P 8 625 75 :=
  snd 8 625 75 4
theorem t4_200 : P 8 625 200 :=
  snd 8 625 200 4
theorem t4_325 : P 8 625 325 :=
  snd 8 625 325 4
theorem t4_450 : P 8 625 450 :=
  snd 8 625 450 4
theorem t4_575 : P 8 625 575 :=
  snd 8 625 575 4
theorem t3_75 : P 9 125 75 :=
  split5 8 125 75 t4_75 t4_200 t4_325 t4_450 t4_575
theorem t4_100 : P 8 625 100 :=
  snd 8 625 100 4
theorem t4_225 : P 8 625 225 :=
  snd 8 625 225 4
theorem t4_350 : P 8 625 350 :=
  snd 8 625 350 4
theorem t4_475 : P 8 625 475 :=
  snd 8 625 475 4
theorem t4_600 : P 8 625 600 :=
  snd 8 625 600 4
theorem t3_100 : P 9 125 100 :=
  split5 8 125 100 t4_100 t4_225 t4_350 t4_475 t4_600
theorem t2_0 : P 10 25 0 :=
  split5 9 25 0 t3_0 t3_25 t3_50 t3_75 t3_100
theorem t3_5 : P 9 125 5 :=
  snd 9 125 5 3
theorem t3_30 : P 9 125 30 :=
  snd 9 125 30 3
theorem t4_55 : P 8 625 55 :=
  snd 8 625 55 4
theorem t4_180 : P 8 625 180 :=
  snd 8 625 180 4
theorem t4_305 : P 8 625 305 :=
  snd 8 625 305 4
theorem t4_430 : P 8 625 430 :=
  snd 8 625 430 4
theorem t4_555 : P 8 625 555 :=
  snd 8 625 555 4
theorem t3_55 : P 9 125 55 :=
  split5 8 125 55 t4_55 t4_180 t4_305 t4_430 t4_555
theorem t4_80 : P 8 625 80 :=
  snd 8 625 80 4
theorem t4_205 : P 8 625 205 :=
  snd 8 625 205 4
theorem t4_330 : P 8 625 330 :=
  snd 8 625 330 4
theorem t4_455 : P 8 625 455 :=
  snd 8 625 455 4
theorem t4_580 : P 8 625 580 :=
  snd 8 625 580 4
theorem t3_80 : P 9 125 80 :=
  split5 8 125 80 t4_80 t4_205 t4_330 t4_455 t4_580
theorem t3_105 : P 9 125 105 :=
  snd 9 125 105 3
theorem t2_5 : P 10 25 5 :=
  split5 9 25 5 t3_5 t3_30 t3_55 t3_80 t3_105
theorem t4_10 : P 8 625 10 :=
  snd 8 625 10 4
theorem t4_135 : P 8 625 135 :=
  snd 8 625 135 4
theorem t4_260 : P 8 625 260 :=
  snd 8 625 260 4
theorem t4_385 : P 8 625 385 :=
  snd 8 625 385 4
theorem t4_510 : P 8 625 510 :=
  snd 8 625 510 4
theorem t3_10 : P 9 125 10 :=
  split5 8 125 10 t4_10 t4_135 t4_260 t4_385 t4_510
theorem t4_35 : P 8 625 35 :=
  snd 8 625 35 4
theorem t4_160 : P 8 625 160 :=
  snd 8 625 160 4
theorem t4_285 : P 8 625 285 :=
  snd 8 625 285 4
theorem t4_410 : P 8 625 410 :=
  snd 8 625 410 4
theorem t4_535 : P 8 625 535 :=
  snd 8 625 535 4
theorem t3_35 : P 9 125 35 :=
  split5 8 125 35 t4_35 t4_160 t4_285 t4_410 t4_535
theorem t4_60 : P 8 625 60 :=
  snd 8 625 60 4
theorem t4_185 : P 8 625 185 :=
  snd 8 625 185 4
theorem t4_310 : P 8 625 310 :=
  snd 8 625 310 4
theorem t4_435 : P 8 625 435 :=
  snd 8 625 435 4
theorem t4_560 : P 8 625 560 :=
  snd 8 625 560 4
theorem t3_60 : P 9 125 60 :=
  split5 8 125 60 t4_60 t4_185 t4_310 t4_435 t4_560
theorem t4_85 : P 8 625 85 :=
  snd 8 625 85 4
theorem t4_210 : P 8 625 210 :=
  snd 8 625 210 4
theorem t4_335 : P 8 625 335 :=
  snd 8 625 335 4
theorem t4_460 : P 8 625 460 :=
  snd 8 625 460 4
theorem t4_585 : P 8 625 585 :=
  snd 8 625 585 4
theorem t3_85 : P 9 125 85 :=
  split5 8 125 85 t4_85 t4_210 t4_335 t4_460 t4_585
theorem t3_110 : P 9 125 110 :=
  snd 9 125 110 3
theorem t2_10 : P 10 25 10 :=
  split5 9 25 10 t3_10 t3_35 t3_60 t3_85 t3_110
theorem t4_15 : P 8 625 15 :=
  snd 8 625 15 4
theorem t4_140 : P 8 625 140 :=
  snd 8 625 140 4
theorem t4_265 : P 8 625 265 :=
  snd 8 625 265 4
theorem t4_390 : P 8 625 390 :=
  snd 8 625 390 4
theorem t4_515 : P 8 625 515 :=
  snd 8 625 515 4
theorem t3_15 : P 9 125 15 :=
  split5 8 125 15 t4_15 t4_140 t4_265 t4_390 t4_515
theorem t3_40 : P 9 125 40 :=
  snd 9 125 40 3
theorem t3_65 : P 9 125 65 :=
  snd 9 125 65 3
theorem t3_90 : P 9 125 90 :=
  snd 9 125 90 3
theorem t4_115 : P 8 625 115 :=
  snd 8 625 115 4
theorem t4_240 : P 8 625 240 :=
  snd 8 625 240 4
theorem t4_365 : P 8 625 365 :=
  snd 8 625 365 4
theorem t4_490 : P 8 625 490 :=
  snd 8 625 490 4
theorem t4_615 : P 8 625 615 :=
  snd 8 625 615 4
theorem t3_115 : P 9 125 115 :=
  split5 8 125 115 t4_115 t4_240 t4_365 t4_490 t4_615
theorem t2_15 : P 10 25 15 :=
  split5 9 25 15 t3_15 t3_40 t3_65 t3_90 t3_115
theorem t2_20 : P 10 25 20 :=
  snd 10 25 20 2
theorem t1_0 : P 11 5 0 :=
  split5 10 5 0 t2_0 t2_5 t2_10 t2_15 t2_20
theorem t1_1 : P 11 5 1 :=
  snd 11 5 1 1
theorem t2_2 : P 10 25 2 :=
  snd 10 25 2 2
theorem t2_7 : P 10 25 7 :=
  snd 10 25 7 2
theorem t4_12 : P 8 625 12 :=
  snd 8 625 12 4
theorem t4_137 : P 8 625 137 :=
  snd 8 625 137 4
theorem t4_262 : P 8 625 262 :=
  snd 8 625 262 4
theorem t4_387 : P 8 625 387 :=
  snd 8 625 387 4
theorem t4_512 : P 8 625 512 :=
  snd 8 625 512 4
theorem t3_12 : P 9 125 12 :=
  split5 8 125 12 t4_12 t4_137 t4_262 t4_387 t4_512
theorem t4_37 : P 8 625 37 :=
  snd 8 625 37 4
theorem t4_162 : P 8 625 162 :=
  snd 8 625 162 4
theorem t4_287 : P 8 625 287 :=
  snd 8 625 287 4
theorem t4_412 : P 8 625 412 :=
  snd 8 625 412 4
theorem t4_537 : P 8 625 537 :=
  snd 8 625 537 4
theorem t3_37 : P 9 125 37 :=
  split5 8 125 37 t4_37 t4_162 t4_287 t4_412 t4_537
theorem t3_62 : P 9 125 62 :=
  snd 9 125 62 3
theorem t3_87 : P 9 125 87 :=
  snd 9 125 87 3
theorem t3_112 : P 9 125 112 :=
  snd 9 125 112 3
theorem t2_12 : P 10 25 12 :=
  split5 9 25 12 t3_12 t3_37 t3_62 t3_87 t3_112
theorem t2_17 : P 10 25 17 :=
  snd 10 25 17 2
theorem t3_22 : P 9 125 22 :=
  snd 9 125 22 3
theorem t4_47 : P 8 625 47 :=
  snd 8 625 47 4
theorem t4_172 : P 8 625 172 :=
  snd 8 625 172 4
theorem t4_297 : P 8 625 297 :=
  snd 8 625 297 4
theorem t4_422 : P 8 625 422 :=
  snd 8 625 422 4
theorem t4_547 : P 8 625 547 :=
  snd 8 625 547 4
theorem t3_47 : P 9 125 47 :=
  split5 8 125 47 t4_47 t4_172 t4_297 t4_422 t4_547
theorem t4_72 : P 8 625 72 :=
  snd 8 625 72 4
theorem t4_197 : P 8 625 197 :=
  snd 8 625 197 4
theorem t4_322 : P 8 625 322 :=
  snd 8 625 322 4
theorem t4_447 : P 8 625 447 :=
  snd 8 625 447 4
theorem t4_572 : P 8 625 572 :=
  snd 8 625 572 4
theorem t3_72 : P 9 125 72 :=
  split5 8 125 72 t4_72 t4_197 t4_322 t4_447 t4_572
theorem t4_97 : P 8 625 97 :=
  snd 8 625 97 4
theorem t4_222 : P 8 625 222 :=
  snd 8 625 222 4
theorem t4_347 : P 8 625 347 :=
  snd 8 625 347 4
theorem t4_472 : P 8 625 472 :=
  snd 8 625 472 4
theorem t4_597 : P 8 625 597 :=
  snd 8 625 597 4
theorem t3_97 : P 9 125 97 :=
  split5 8 125 97 t4_97 t4_222 t4_347 t4_472 t4_597
theorem t4_122 : P 8 625 122 :=
  snd 8 625 122 4
theorem t4_247 : P 8 625 247 :=
  snd 8 625 247 4
theorem t4_372 : P 8 625 372 :=
  snd 8 625 372 4
theorem t4_497 : P 8 625 497 :=
  snd 8 625 497 4
theorem t4_622 : P 8 625 622 :=
  snd 8 625 622 4
theorem t3_122 : P 9 125 122 :=
  split5 8 125 122 t4_122 t4_247 t4_372 t4_497 t4_622
theorem t2_22 : P 10 25 22 :=
  split5 9 25 22 t3_22 t3_47 t3_72 t3_97 t3_122
theorem t1_2 : P 11 5 2 :=
  split5 10 5 2 t2_2 t2_7 t2_12 t2_17 t2_22
theorem t3_3 : P 9 125 3 :=
  snd 9 125 3 3
theorem t4_28 : P 8 625 28 :=
  snd 8 625 28 4
theorem t4_153 : P 8 625 153 :=
  snd 8 625 153 4
theorem t4_278 : P 8 625 278 :=
  snd 8 625 278 4
theorem t4_403 : P 8 625 403 :=
  snd 8 625 403 4
theorem t4_528 : P 8 625 528 :=
  snd 8 625 528 4
theorem t3_28 : P 9 125 28 :=
  split5 8 125 28 t4_28 t4_153 t4_278 t4_403 t4_528
theorem t4_53 : P 8 625 53 :=
  snd 8 625 53 4
theorem t4_178 : P 8 625 178 :=
  snd 8 625 178 4
theorem t4_303 : P 8 625 303 :=
  snd 8 625 303 4
theorem t4_428 : P 8 625 428 :=
  snd 8 625 428 4
theorem t4_553 : P 8 625 553 :=
  snd 8 625 553 4
theorem t3_53 : P 9 125 53 :=
  split5 8 125 53 t4_53 t4_178 t4_303 t4_428 t4_553
theorem t3_78 : P 9 125 78 :=
  snd 9 125 78 3
theorem t3_103 : P 9 125 103 :=
  snd 9 125 103 3
theorem t2_3 : P 10 25 3 :=
  split5 9 25 3 t3_3 t3_28 t3_53 t3_78 t3_103
theorem t2_8 : P 10 25 8 :=
  snd 10 25 8 2
theorem t2_13 : P 10 25 13 :=
  snd 10 25 13 2
theorem t4_18 : P 8 625 18 :=
  snd 8 625 18 4
theorem t4_143 : P 8 625 143 :=
  snd 8 625 143 4
theorem t4_268 : P 8 625 268 :=
  snd 8 625 268 4
theorem t4_393 : P 8 625 393 :=
  snd 8 625 393 4
theorem t4_518 : P 8 625 518 :=
  snd 8 625 518 4
theorem t3_18 : P 9 125 18 :=
  split5 8 125 18 t4_18 t4_143 t4_268 t4_393 t4_518
theorem t4_43 : P 8 625 43 :=
  snd 8 625 43 4
theorem t4_168 : P 8 625 168 :=
  snd 8 625 168 4
theorem t4_293 : P 8 625 293 :=
  snd 8 625 293 4
theorem t4_418 : P 8 625 418 :=
  snd 8 625 418 4
theorem t4_543 : P 8 625 543 :=
  snd 8 625 543 4
theorem t3_43 : P 9 125 43 :=
  split5 8 125 43 t4_43 t4_168 t4_293 t4_418 t4_543
theorem t4_68 : P 8 625 68 :=
  snd 8 625 68 4
theorem t4_193 : P 8 625 193 :=
  snd 8 625 193 4
theorem t4_318 : P 8 625 318 :=
  snd 8 625 318 4
theorem t4_443 : P 8 625 443 :=
  snd 8 625 443 4
theorem t4_568 : P 8 625 568 :=
  snd 8 625 568 4
theorem t3_68 : P 9 125 68 :=
  split5 8 125 68 t4_68 t4_193 t4_318 t4_443 t4_568
theorem t3_93 : P 9 125 93 :=
  snd 9 125 93 3
theorem t4_118 : P 8 625 118 :=
  snd 8 625 118 4
theorem t4_243 : P 8 625 243 :=
  snd 8 625 243 4
theorem t4_368 : P 8 625 368 :=
  snd 8 625 368 4
theorem t4_493 : P 8 625 493 :=
  snd 8 625 493 4
theorem t4_618 : P 8 625 618 :=
  snd 8 625 618 4
theorem t3_118 : P 9 125 118 :=
  split5 8 125 118 t4_118 t4_243 t4_368 t4_493 t4_618
theorem t2_18 : P 10 25 18 :=
  split5 9 25 18 t3_18 t3_43 t3_68 t3_93 t3_118
theorem t2_23 : P 10 25 23 :=
  snd 10 25 23 2
theorem t1_3 : P 11 5 3 :=
  split5 10 5 3 t2_3 t2_8 t2_13 t2_18 t2_23
theorem t4_4 : P 8 625 4 :=
  snd 8 625 4 4
theorem t4_129 : P 8 625 129 :=
  snd 8 625 129 4
theorem t4_254 : P 8 625 254 :=
  snd 8 625 254 4
theorem t4_379 : P 8 625 379 :=
  snd 8 625 379 4
theorem t4_504 : P 8 625 504 :=
  snd 8 625 504 4
theorem t3_4 : P 9 125 4 :=
  split5 8 125 4 t4_4 t4_129 t4_254 t4_379 t4_504
theorem t3_29 : P 9 125 29 :=
  snd 9 125 29 3
theorem t4_54 : P 8 625 54 :=
  snd 8 625 54 4
theorem t4_179 : P 8 625 179 :=
  snd 8 625 179 4
theorem t4_304 : P 8 625 304 :=
  snd 8 625 304 4
theorem t4_429 : P 8 625 429 :=
  snd 8 625 429 4
theorem t4_554 : P 8 625 554 :=
  snd 8 625 554 4
theorem t3_54 : P 9 125 54 :=
  split5 8 125 54 t4_54 t4_179 t4_304 t4_429 t4_554
theorem t4_79 : P 8 625 79 :=
  snd 8 625 79 4
theorem t4_204 : P 8 625 204 :=
  snd 8 625 204 4
theorem t4_329 : P 8 625 329 :=
  snd 8 625 329 4
theorem t4_454 : P 8 625 454 :=
  snd 8 625 454 4
theorem t4_579 : P 8 625 579 :=
  snd 8 625 579 4
theorem t3_79 : P 9 125 79 :=
  split5 8 125 79 t4_79 t4_204 t4_329 t4_454 t4_579
theorem t4_104 : P 8 625 104 :=
  snd 8 625 104 4
theorem t4_229 : P 8 625 229 :=
  snd 8 625 229 4
theorem t4_354 : P 8 625 354 :=
  snd 8 625 354 4
theorem t4_479 : P 8 625 479 :=
  snd 8 625 479 4
theorem t4_604 : P 8 625 604 :=
  snd 8 625 604 4
theorem t3_104 : P 9 125 104 :=
  split5 8 125 104 t4_104 t4_229 t4_354 t4_479 t4_604
theorem t2_4 : P 10 25 4 :=
  split5 9 25 4 t3_4 t3_29 t3_54 t3_79 t3_104
theorem t4_9 : P 8 625 9 :=
  snd 8 625 9 4
theorem t4_134 : P 8 625 134 :=
  snd 8 625 134 4
theorem t4_259 : P 8 625 259 :=
  snd 8 625 259 4
theorem t4_384 : P 8 625 384 :=
  snd 8 625 384 4
theorem t4_509 : P 8 625 509 :=
  snd 8 625 509 4
theorem t3_9 : P 9 125 9 :=
  split5 8 125 9 t4_9 t4_134 t4_259 t4_384 t4_509
theorem t3_34 : P 9 125 34 :=
  snd 9 125 34 3
theorem t3_59 : P 9 125 59 :=
  snd 9 125 59 3
theorem t3_84 : P 9 125 84 :=
  snd 9 125 84 3
theorem t4_109 : P 8 625 109 :=
  snd 8 625 109 4
theorem t4_234 : P 8 625 234 :=
  snd 8 625 234 4
theorem t4_359 : P 8 625 359 :=
  snd 8 625 359 4
theorem t4_484 : P 8 625 484 :=
  snd 8 625 484 4
theorem t4_609 : P 8 625 609 :=
  snd 8 625 609 4
theorem t3_109 : P 9 125 109 :=
  split5 8 125 109 t4_109 t4_234 t4_359 t4_484 t4_609
theorem t2_9 : P 10 25 9 :=
  split5 9 25 9 t3_9 t3_34 t3_59 t3_84 t3_109
theorem t4_14 : P 8 625 14 :=
  snd 8 625 14 4
theorem t4_139 : P 8 625 139 :=
  snd 8 625 139 4
theorem t4_264 : P 8 625 264 :=
  snd 8 625 264 4
theorem t4_389 : P 8 625 389 :=
  snd 8 625 389 4
theorem t4_514 : P 8 625 514 :=
  snd 8 625 514 4
theorem t3_14 : P 9 125 14 :=
  split5 8 125 14 t4_14 t4_139 t4_264 t4_389 t4_514
theorem t4_39 : P 8 625 39 :=
  snd 8 625 39 4
theorem t4_164 : P 8 625 164 :=
  snd 8 625 164 4
theorem t4_289 : P 8 625 289 :=
  snd 8 625 289 4
theorem t4_414 : P 8 625 414 :=
  snd 8 625 414 4
theorem t4_539 : P 8 625 539 :=
  snd 8 625 539 4
theorem t3_39 : P 9 125 39 :=
  split5 8 125 39 t4_39 t4_164 t4_289 t4_414 t4_539
theorem t4_64 : P 8 625 64 :=
  snd 8 625 64 4
theorem t4_189 : P 8 625 189 :=
  snd 8 625 189 4
theorem t4_314 : P 8 625 314 :=
  snd 8 625 314 4
theorem t4_439 : P 8 625 439 :=
  snd 8 625 439 4
theorem t4_564 : P 8 625 564 :=
  snd 8 625 564 4
theorem t3_64 : P 9 125 64 :=
  split5 8 125 64 t4_64 t4_189 t4_314 t4_439 t4_564
theorem t4_89 : P 8 625 89 :=
  snd 8 625 89 4
theorem t4_214 : P 8 625 214 :=
  snd 8 625 214 4
theorem t4_339 : P 8 625 339 :=
  snd 8 625 339 4
theorem t4_464 : P 8 625 464 :=
  snd 8 625 464 4
theorem t4_589 : P 8 625 589 :=
  snd 8 625 589 4
theorem t3_89 : P 9 125 89 :=
  split5 8 125 89 t4_89 t4_214 t4_339 t4_464 t4_589
theorem t3_114 : P 9 125 114 :=
  snd 9 125 114 3
theorem t2_14 : P 10 25 14 :=
  split5 9 25 14 t3_14 t3_39 t3_64 t3_89 t3_114
theorem t2_19 : P 10 25 19 :=
  snd 10 25 19 2
theorem t4_24 : P 8 625 24 :=
  snd 8 625 24 4
theorem t4_149 : P 8 625 149 :=
  snd 8 625 149 4
theorem t4_274 : P 8 625 274 :=
  snd 8 625 274 4
theorem t4_399 : P 8 625 399 :=
  snd 8 625 399 4
theorem t4_524 : P 8 625 524 :=
  snd 8 625 524 4
theorem t3_24 : P 9 125 24 :=
  split5 8 125 24 t4_24 t4_149 t4_274 t4_399 t4_524
theorem t4_49 : P 8 625 49 :=
  snd 8 625 49 4
theorem t4_174 : P 8 625 174 :=
  snd 8 625 174 4
theorem t4_299 : P 8 625 299 :=
  snd 8 625 299 4
theorem t4_424 : P 8 625 424 :=
  snd 8 625 424 4
theorem t4_549 : P 8 625 549 :=
  snd 8 625 549 4
theorem t3_49 : P 9 125 49 :=
  split5 8 125 49 t4_49 t4_174 t4_299 t4_424 t4_549
theorem t3_74 : P 9 125 74 :=
  snd 9 125 74 3
theorem t3_99 : P 9 125 99 :=
  snd 9 125 99 3
theorem t3_124 : P 9 125 124 :=
  snd 9 125 124 3
theorem t2_24 : P 10 25 24 :=
  split5 9 25 24 t3_24 t3_49 t3_74 t3_99 t3_124
theorem t1_4 : P 11 5 4 :=
  split5 10 5 4 t2_4 t2_9 t2_14 t2_19 t2_24
theorem t0_0 : P 12 1 0 :=
  split5 11 1 0 t1_0 t1_1 t1_2 t1_3 t1_4

theorem main : ∀ n < 244140625, n ≠ 4 →
    ∃ j < 38, (16^n % 10^38 / 10^j) % 10 ∈ ([1,2,4,8] : List ℕ) := by
  intro n hn h4
  rcases t0_0 n (by simpa using hn) (Nat.mod_one n) with h | h
  · exact absurd h h4
  · exact h

end A137998

theorem OMA.solution : OMA.R_oeis_a137998_R2.H1 := A137998.main
