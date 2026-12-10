import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R2_H3_R1
import Mathlib

/-!
Proth certificates for the 30 coefficients k of the upper tier: for each k an exponent n with
8192 < n <= 16384 is given (the first one found by a sieve plus Proth search from n = 8193), and
k * 2 ^ n + 1 is proved prime by Proth's theorem with base 3: 3 ^ ((N - 1) / 2) = -1 (mod N)
for N = k * 2 ^ n + 1 with k < 2 ^ n. The certificate lemma follows the merged file
proofs/SierpinskiNumber.prime_sierpinski_problem.R1.H1.R1.H2.R1.H2.lean; here the squaring chain
is a strict variant of it that forces each intermediate residue to a numeral (match on its value).
-/

namespace ProthUpperTier

/-- `squareChain m t x = x ^ (2 ^ t) % m`, evaluated strictly. -/
def squareChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x =>
    match x * x % m with
    | 0 => squareChain m t 0
    | y + 1 => squareChain m t (y + 1)

/-- Binary modular exponentiation. -/
def modularPower (m a : ℕ) : ℕ → ℕ :=
  Nat.binaryRec 1 (fun b _ x => (x * x * (if b then a else 1)) % m)

theorem squareChain_succ (m t x : ℕ) :
    squareChain m (t + 1) x = squareChain m t (x * x % m) := by
  show (match x * x % m with
    | 0 => squareChain m t 0
    | y + 1 => squareChain m t (y + 1)) = squareChain m t (x * x % m)
  generalize x * x % m = z
  cases z <;> rfl

theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

theorem cast_modularPower {d m : ℕ} (hd : d ∣ m) (a k : ℕ) :
    ((modularPower m a k : ℕ) : ZMod d) = (a : ZMod d) ^ k := by
  induction k using Nat.binaryRec with
  | zero => simp [modularPower]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [modularPower]
    · rw [modularPower, Nat.binaryRec_eq b n (Or.inr (by
        intro hn
        cases b <;> simp_all)), cast_mod hd]
      push_cast
      unfold modularPower at ih
      rw [ih]
      cases b <;> simp [Nat.bit, two_mul, pow_add, mul_assoc]

theorem cast_squareChain {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((squareChain m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [squareChain]
  | succ t ih =>
    rw [squareChain_succ, ih, cast_mod hd, Nat.cast_mul, ← pow_two, ← pow_mul,
      pow_succ']

/-- Proth's theorem in certificate form. -/
theorem prime_of_certificate (k n a : ℕ) (hk : 0 < k) (hn : 0 < n) (hsize : k < 2 ^ n)
    (hc : squareChain (k * 2 ^ n + 1) (n - 1) (modularPower (k * 2 ^ n + 1) a k) + 1 =
      k * 2 ^ n + 1) :
    (k * 2 ^ n + 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hc
  set m := k * 2 ^ (t + 1) + 1 with hmdef
  have hm : 0 < m := by omega
  have hm' : 1 < m := by
    have hpos : 0 < k * 2 ^ (t + 1) := by positivity
    omega
  by_contra hn'
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime hm'.ne'
  have hdm : d ∣ m := Nat.minFac_dvd m
  have hmOdd : m % 2 = 1 := by
    rw [hmdef, pow_succ, ← Nat.mul_assoc]
    omega
  have hd2 : 2 < d := by
    refine lt_of_le_of_ne hd.two_le ?_
    intro h
    have h2m : 2 ∣ m := h ▸ hdm
    omega
  have : Fact d.Prime := ⟨hd⟩
  have : Fact (2 < d) := ⟨hd2⟩
  let x : ZMod d := (a : ZMod d) ^ k
  have hneg : x ^ (2 ^ t) = -1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod d)) hc
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [cast_squareChain hdm, cast_modularPower hdm,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : x ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx0 : x ≠ 0 := by
    rintro h
    simp [h] at hx
  have ho : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hx
    intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), hneg]
    exact ZMod.neg_one_ne_one
  have hle : 2 ^ (t + 1) ≤ d - 1 :=
    Nat.le_of_dvd (by omega) (ho ▸ ZMod.orderOf_dvd_card_sub_one hx0)
  have hs := Nat.minFac_sq_le_self hm hn'
  change d ^ 2 ≤ m at hs
  have hstrict : m < d ^ 2 := by
    have hb : (2 ^ (t + 1) : ℕ) + 1 ≤ d := by omega
    have hsquare := Nat.mul_le_mul hb hb
    have hkbound : k * 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_right _ hsize.le
    rw [hmdef]
    nlinarith
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_80839 : (80839 * 2 ^ 15030 + 1).Prime :=
  prime_of_certificate 80839 15030 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_81269 : (81269 * 2 ^ 12979 + 1).Prime :=
  prime_of_certificate 81269 12979 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_93331 : (93331 * 2 ^ 9656 + 1).Prime :=
  prime_of_certificate 93331 9656 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_94069 : (94069 * 2 ^ 9098 + 1).Prime :=
  prime_of_certificate 94069 9098 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_98431 : (98431 * 2 ^ 15880 + 1).Prime :=
  prime_of_certificate 98431 15880 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_101911 : (101911 * 2 ^ 10560 + 1).Prime :=
  prime_of_certificate 101911 10560 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_110941 : (110941 * 2 ^ 12340 + 1).Prime :=
  prime_of_certificate 110941 12340 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_114751 : (114751 * 2 ^ 11064 + 1).Prime :=
  prime_of_certificate 114751 11064 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_123679 : (123679 * 2 ^ 8774 + 1).Prime :=
  prime_of_certificate 123679 8774 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_125719 : (125719 * 2 ^ 8438 + 1).Prime :=
  prime_of_certificate 125719 8438 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_163463 : (163463 * 2 ^ 10069 + 1).Prime :=
  prime_of_certificate 163463 10069 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_169193 : (169193 * 2 ^ 9569 + 1).Prime :=
  prime_of_certificate 169193 9569 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_173633 : (173633 * 2 ^ 16177 + 1).Prime :=
  prime_of_certificate 173633 16177 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_181879 : (181879 * 2 ^ 8322 + 1).Prime :=
  prime_of_certificate 181879 8322 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_182749 : (182749 * 2 ^ 14890 + 1).Prime :=
  prime_of_certificate 182749 14890 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_189773 : (189773 * 2 ^ 8873 + 1).Prime :=
  prime_of_certificate 189773 8873 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_190501 : (190501 * 2 ^ 8876 + 1).Prime :=
  prime_of_certificate 190501 8876 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_196621 : (196621 * 2 ^ 8652 + 1).Prime :=
  prime_of_certificate 196621 8652 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_203749 : (203749 * 2 ^ 13014 + 1).Prime :=
  prime_of_certificate 203749 13014 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_210917 : (210917 * 2 ^ 16251 + 1).Prime :=
  prime_of_certificate 210917 16251 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_224213 : (224213 * 2 ^ 8553 + 1).Prime :=
  prime_of_certificate 224213 8553 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_224777 : (224777 * 2 ^ 8891 + 1).Prime :=
  prime_of_certificate 224777 8891 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_235351 : (235351 * 2 ^ 13048 + 1).Prime :=
  prime_of_certificate 235351 13048 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_240713 : (240713 * 2 ^ 11497 + 1).Prime :=
  prime_of_certificate 240713 11497 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_243353 : (243353 * 2 ^ 9057 + 1).Prime :=
  prime_of_certificate 243353 9057 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_244609 : (244609 * 2 ^ 12050 + 1).Prime :=
  prime_of_certificate 244609 12050 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_256787 : (256787 * 2 ^ 11455 + 1).Prime :=
  prime_of_certificate 256787 11455 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_260251 : (260251 * 2 ^ 14556 + 1).Prime :=
  prime_of_certificate 260251 14556 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_264451 : (264451 * 2 ^ 11940 + 1).Prime :=
  prime_of_certificate 264451 11940 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_269153 : (269153 * 2 ^ 12377 + 1).Prime :=
  prime_of_certificate 269153 12377 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end ProthUpperTier

open ProthUpperTier

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H3_R1.H3 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨15030, by decide, prime_80839⟩
  · exact ⟨12979, by decide, prime_81269⟩
  · exact ⟨9656, by decide, prime_93331⟩
  · exact ⟨9098, by decide, prime_94069⟩
  · exact ⟨15880, by decide, prime_98431⟩
  · exact ⟨10560, by decide, prime_101911⟩
  · exact ⟨12340, by decide, prime_110941⟩
  · exact ⟨11064, by decide, prime_114751⟩
  · exact ⟨8774, by decide, prime_123679⟩
  · exact ⟨8438, by decide, prime_125719⟩
  · exact ⟨10069, by decide, prime_163463⟩
  · exact ⟨9569, by decide, prime_169193⟩
  · exact ⟨16177, by decide, prime_173633⟩
  · exact ⟨8322, by decide, prime_181879⟩
  · exact ⟨14890, by decide, prime_182749⟩
  · exact ⟨8873, by decide, prime_189773⟩
  · exact ⟨8876, by decide, prime_190501⟩
  · exact ⟨8652, by decide, prime_196621⟩
  · exact ⟨13014, by decide, prime_203749⟩
  · exact ⟨16251, by decide, prime_210917⟩
  · exact ⟨8553, by decide, prime_224213⟩
  · exact ⟨8891, by decide, prime_224777⟩
  · exact ⟨13048, by decide, prime_235351⟩
  · exact ⟨11497, by decide, prime_240713⟩
  · exact ⟨9057, by decide, prime_243353⟩
  · exact ⟨12050, by decide, prime_244609⟩
  · exact ⟨11455, by decide, prime_256787⟩
  · exact ⟨14556, by decide, prime_260251⟩
  · exact ⟨11940, by decide, prime_264451⟩
  · exact ⟨12377, by decide, prime_269153⟩
