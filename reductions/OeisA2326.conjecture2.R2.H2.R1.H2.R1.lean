import OMAReductions.R_OeisA2326_conjecture2_R2_H2_R1

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30cb6cf7394e05c361e2359134eb48e4cdd853d8/proofs/OeisA2326.conjecture2.R2.H2.R1.H1.lean (bounded modular test for Wieferich primes)

namespace OMA.R_OeisA2326_conjecture2_R2_H2_R1_H2_R1

private def powMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
    let r := powMod m fuel (e / 2)
    if e % 2 == 0 then r*r % m else 2*(r*r % m) % m

private theorem powMod_eq (m : ℕ) {fuel e : ℕ} (he : e < 2^fuel) :
    powMod m fuel e = 2^e % m := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [powMod, this]
  | succ fuel ih =>
    have hhalf : e/2 < 2^fuel := by rw [pow_succ] at he; omega
    simp only [powMod, ih hhalf, beq_iff_eq]
    split
    · rename_i heven
      have h : e/2 + e/2 = e := by omega
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_add, h]
    · rename_i hodd
      have h : 1 + (e/2 + e/2) = e := by omega
      have hsquare : ((2 ^ (e/2) % m) * (2 ^ (e/2) % m)) % m = 2 ^ (e/2 + e/2) % m := by
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_add]
      have hpow : 2 * 2 ^ (e/2 + e/2) = 2^e := by
        calc
          _ = 2^(1 + (e/2 + e/2)) := by simp only [pow_add, pow_one]
          _ = _ := by rw [h]
      rw [hsquare, Nat.mul_mod_mod, hpow]

private def smallMultiple : ℕ := 8841761993739701954543616000000

private theorem smallMultiple_eq : smallMultiple = Nat.factorial 29 := by decide +kernel

private def check (p : ℕ) : Bool :=
  (p.gcd smallMultiple != 1) || (powMod (p*p) 21 (p-1) != 1) ||
    (powMod (p*p*p) 21 (p-1) != 1)

private theorem mod_eq_one_of_dvd {p m : ℕ} (hm : 1 < m)
    (hd : m ∣ 2^(p-1)-1) : 2^(p-1) % m = 1 := by
  obtain ⟨k, hk⟩ := hd
  have hpos : 1 ≤ 2^(p-1) := Nat.one_le_two_pow
  have h : 2^(p-1) = 1 + m*k := by omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private theorem check_sound {p : ℕ} (hp : p.Prime) (hlo : 10^6 < p) (hhi : p ≤ 1300000)
    (ht : check p = true) (hd : p^2 ∣ 2^(p-1)-1) : ¬ p^3 ∣ 2^(p-1)-1 := by
  intro hcube
  have hs : p.gcd smallMultiple = 1 := by
    rw [smallMultiple_eq]
    exact hp.coprime_factorial_of_lt (by omega)
  have hexp : p-1 < 2^21 := by omega
  have hp2 := hp.two_le
  have hsq : 1 < p*p := by nlinarith
  have hcu : 1 < p*p*p := by nlinarith [Nat.mul_le_mul_right p hsq.le]
  have hmod2 := mod_eq_one_of_dvd hsq (by simpa only [pow_succ, pow_zero, one_mul] using hd)
  have hmod3 := mod_eq_one_of_dvd hcu (by simpa only [pow_succ, pow_zero, one_mul] using hcube)
  simp only [check, hs, powMod_eq _ hexp, hmod2, hmod3, bne_self_eq_false, Bool.or_self] at ht
  cases ht

private def checkOdd (a count : ℕ) : Bool :=
  (List.range' a count).all fun i => check (1000001+2*i)

private theorem checkOdd_sound {a count : ℕ} (h : checkOdd a count = true) :
    ∀ i, a ≤ i → i < a+count → check (1000001+2*i) = true := by
  intro i hlow hhigh
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hlow, hhigh⟩)

private theorem joinIntervals {a b c : ℕ}
    (left : ∀ i, a ≤ i → i < b → check (1000001+2*i) = true)
    (right : ∀ i, b ≤ i → i < c → check (1000001+2*i) = true) :
    ∀ i, a ≤ i → i < c → check (1000001+2*i) = true := by
  intro i hlow hhigh
  by_cases hi : i < b
  · exact left i hlow hi
  · exact right i (by omega) hhigh

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_0 : ∀ i, 0 ≤ i → i < 1024 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 0) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_1024 : ∀ i, 1024 ≤ i → i < 2048 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 1024) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_2048 : ∀ i, 2048 ≤ i → i < 3072 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 2048) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_3072 : ∀ i, 3072 ≤ i → i < 4096 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 3072) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_4096 : ∀ i, 4096 ≤ i → i < 5120 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 4096) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_5120 : ∀ i, 5120 ≤ i → i < 6144 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 5120) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_6144 : ∀ i, 6144 ≤ i → i < 7168 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 6144) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_7168 : ∀ i, 7168 ≤ i → i < 8192 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 7168) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_8192 : ∀ i, 8192 ≤ i → i < 9216 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 8192) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_9216 : ∀ i, 9216 ≤ i → i < 10240 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 9216) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_10240 : ∀ i, 10240 ≤ i → i < 11264 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 10240) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_11264 : ∀ i, 11264 ≤ i → i < 12288 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 11264) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_12288 : ∀ i, 12288 ≤ i → i < 13312 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 12288) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_13312 : ∀ i, 13312 ≤ i → i < 14336 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 13312) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_14336 : ∀ i, 14336 ≤ i → i < 15360 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 14336) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_15360 : ∀ i, 15360 ≤ i → i < 16384 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 15360) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_16384 : ∀ i, 16384 ≤ i → i < 17408 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 16384) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_17408 : ∀ i, 17408 ≤ i → i < 18432 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 17408) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_18432 : ∀ i, 18432 ≤ i → i < 19456 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 18432) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_19456 : ∀ i, 19456 ≤ i → i < 20480 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 19456) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_20480 : ∀ i, 20480 ≤ i → i < 21504 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 20480) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_21504 : ∀ i, 21504 ≤ i → i < 22528 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 21504) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_22528 : ∀ i, 22528 ≤ i → i < 23552 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 22528) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_23552 : ∀ i, 23552 ≤ i → i < 24576 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 23552) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_24576 : ∀ i, 24576 ≤ i → i < 25600 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 24576) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_25600 : ∀ i, 25600 ≤ i → i < 26624 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 25600) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_26624 : ∀ i, 26624 ≤ i → i < 27648 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 26624) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_27648 : ∀ i, 27648 ≤ i → i < 28672 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 27648) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_28672 : ∀ i, 28672 ≤ i → i < 29696 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 28672) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_29696 : ∀ i, 29696 ≤ i → i < 30720 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 29696) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_30720 : ∀ i, 30720 ≤ i → i < 31744 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 30720) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_31744 : ∀ i, 31744 ≤ i → i < 32768 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 31744) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_32768 : ∀ i, 32768 ≤ i → i < 33792 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 32768) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_33792 : ∀ i, 33792 ≤ i → i < 34816 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 33792) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_34816 : ∀ i, 34816 ≤ i → i < 35840 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 34816) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_35840 : ∀ i, 35840 ≤ i → i < 36864 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 35840) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_36864 : ∀ i, 36864 ≤ i → i < 37888 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 36864) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_37888 : ∀ i, 37888 ≤ i → i < 38912 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 37888) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_38912 : ∀ i, 38912 ≤ i → i < 39936 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 38912) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_39936 : ∀ i, 39936 ≤ i → i < 40960 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 39936) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_40960 : ∀ i, 40960 ≤ i → i < 41984 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 40960) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_41984 : ∀ i, 41984 ≤ i → i < 43008 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 41984) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_43008 : ∀ i, 43008 ≤ i → i < 44032 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 43008) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_44032 : ∀ i, 44032 ≤ i → i < 45056 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 44032) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_45056 : ∀ i, 45056 ≤ i → i < 46080 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 45056) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_46080 : ∀ i, 46080 ≤ i → i < 47104 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 46080) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_47104 : ∀ i, 47104 ≤ i → i < 48128 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 47104) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_48128 : ∀ i, 48128 ≤ i → i < 49152 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 48128) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_49152 : ∀ i, 49152 ≤ i → i < 50176 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 49152) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_50176 : ∀ i, 50176 ≤ i → i < 51200 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 50176) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_51200 : ∀ i, 51200 ≤ i → i < 52224 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 51200) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_52224 : ∀ i, 52224 ≤ i → i < 53248 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 52224) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_53248 : ∀ i, 53248 ≤ i → i < 54272 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 53248) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_54272 : ∀ i, 54272 ≤ i → i < 55296 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 54272) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_55296 : ∀ i, 55296 ≤ i → i < 56320 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 55296) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_56320 : ∀ i, 56320 ≤ i → i < 57344 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 56320) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_57344 : ∀ i, 57344 ≤ i → i < 58368 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 57344) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_58368 : ∀ i, 58368 ≤ i → i < 59392 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 58368) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_59392 : ∀ i, 59392 ≤ i → i < 60416 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 59392) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_60416 : ∀ i, 60416 ≤ i → i < 61440 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 60416) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_61440 : ∀ i, 61440 ≤ i → i < 62464 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 61440) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_62464 : ∀ i, 62464 ≤ i → i < 63488 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 62464) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_63488 : ∀ i, 63488 ≤ i → i < 64512 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 63488) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_64512 : ∀ i, 64512 ≤ i → i < 65536 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 64512) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_65536 : ∀ i, 65536 ≤ i → i < 66560 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 65536) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_66560 : ∀ i, 66560 ≤ i → i < 67584 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 66560) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_67584 : ∀ i, 67584 ≤ i → i < 68608 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 67584) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_68608 : ∀ i, 68608 ≤ i → i < 69632 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 68608) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_69632 : ∀ i, 69632 ≤ i → i < 70656 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 69632) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_70656 : ∀ i, 70656 ≤ i → i < 71680 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 70656) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_71680 : ∀ i, 71680 ≤ i → i < 72704 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 71680) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_72704 : ∀ i, 72704 ≤ i → i < 73728 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 72704) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_73728 : ∀ i, 73728 ≤ i → i < 74752 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 73728) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_74752 : ∀ i, 74752 ≤ i → i < 75776 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 74752) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_75776 : ∀ i, 75776 ≤ i → i < 76800 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 75776) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_76800 : ∀ i, 76800 ≤ i → i < 77824 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 76800) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_77824 : ∀ i, 77824 ≤ i → i < 78848 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 77824) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_78848 : ∀ i, 78848 ≤ i → i < 79872 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 78848) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_79872 : ∀ i, 79872 ≤ i → i < 80896 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 79872) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_80896 : ∀ i, 80896 ≤ i → i < 81920 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 80896) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_81920 : ∀ i, 81920 ≤ i → i < 82944 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 81920) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_82944 : ∀ i, 82944 ≤ i → i < 83968 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 82944) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_83968 : ∀ i, 83968 ≤ i → i < 84992 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 83968) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_84992 : ∀ i, 84992 ≤ i → i < 86016 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 84992) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_86016 : ∀ i, 86016 ≤ i → i < 87040 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 86016) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_87040 : ∀ i, 87040 ≤ i → i < 88064 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 87040) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_88064 : ∀ i, 88064 ≤ i → i < 89088 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 88064) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_89088 : ∀ i, 89088 ≤ i → i < 90112 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 89088) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_90112 : ∀ i, 90112 ≤ i → i < 91136 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 90112) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_91136 : ∀ i, 91136 ≤ i → i < 92160 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 91136) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_92160 : ∀ i, 92160 ≤ i → i < 93184 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 92160) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_93184 : ∀ i, 93184 ≤ i → i < 94208 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 93184) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_94208 : ∀ i, 94208 ≤ i → i < 95232 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 94208) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_95232 : ∀ i, 95232 ≤ i → i < 96256 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 95232) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_96256 : ∀ i, 96256 ≤ i → i < 97280 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 96256) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_97280 : ∀ i, 97280 ≤ i → i < 98304 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 97280) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_98304 : ∀ i, 98304 ≤ i → i < 99328 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 98304) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_99328 : ∀ i, 99328 ≤ i → i < 100352 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 99328) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_100352 : ∀ i, 100352 ≤ i → i < 101376 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 100352) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_101376 : ∀ i, 101376 ≤ i → i < 102400 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 101376) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_102400 : ∀ i, 102400 ≤ i → i < 103424 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 102400) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_103424 : ∀ i, 103424 ≤ i → i < 104448 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 103424) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_104448 : ∀ i, 104448 ≤ i → i < 105472 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 104448) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_105472 : ∀ i, 105472 ≤ i → i < 106496 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 105472) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_106496 : ∀ i, 106496 ≤ i → i < 107520 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 106496) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_107520 : ∀ i, 107520 ≤ i → i < 108544 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 107520) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_108544 : ∀ i, 108544 ≤ i → i < 109568 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 108544) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_109568 : ∀ i, 109568 ≤ i → i < 110592 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 109568) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_110592 : ∀ i, 110592 ≤ i → i < 111616 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 110592) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_111616 : ∀ i, 111616 ≤ i → i < 112640 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 111616) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_112640 : ∀ i, 112640 ≤ i → i < 113664 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 112640) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_113664 : ∀ i, 113664 ≤ i → i < 114688 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 113664) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_114688 : ∀ i, 114688 ≤ i → i < 115712 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 114688) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_115712 : ∀ i, 115712 ≤ i → i < 116736 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 115712) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_116736 : ∀ i, 116736 ≤ i → i < 117760 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 116736) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_117760 : ∀ i, 117760 ≤ i → i < 118784 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 117760) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_118784 : ∀ i, 118784 ≤ i → i < 119808 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 118784) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_119808 : ∀ i, 119808 ≤ i → i < 120832 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 119808) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_120832 : ∀ i, 120832 ≤ i → i < 121856 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 120832) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_121856 : ∀ i, 121856 ≤ i → i < 122880 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 121856) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_122880 : ∀ i, 122880 ≤ i → i < 123904 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 122880) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_123904 : ∀ i, 123904 ≤ i → i < 124928 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 123904) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_124928 : ∀ i, 124928 ≤ i → i < 125952 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 124928) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_125952 : ∀ i, 125952 ≤ i → i < 126976 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 125952) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_126976 : ∀ i, 126976 ≤ i → i < 128000 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 126976) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_128000 : ∀ i, 128000 ≤ i → i < 129024 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 128000) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_129024 : ∀ i, 129024 ≤ i → i < 130048 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 129024) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_130048 : ∀ i, 130048 ≤ i → i < 131072 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 130048) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_131072 : ∀ i, 131072 ≤ i → i < 132096 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 131072) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_132096 : ∀ i, 132096 ≤ i → i < 133120 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 132096) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_133120 : ∀ i, 133120 ≤ i → i < 134144 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 133120) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_134144 : ∀ i, 134144 ≤ i → i < 135168 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 134144) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_135168 : ∀ i, 135168 ≤ i → i < 136192 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 135168) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_136192 : ∀ i, 136192 ≤ i → i < 137216 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 136192) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_137216 : ∀ i, 137216 ≤ i → i < 138240 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 137216) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_138240 : ∀ i, 138240 ≤ i → i < 139264 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 138240) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_139264 : ∀ i, 139264 ≤ i → i < 140288 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 139264) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_140288 : ∀ i, 140288 ≤ i → i < 141312 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 140288) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_141312 : ∀ i, 141312 ≤ i → i < 142336 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 141312) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_142336 : ∀ i, 142336 ≤ i → i < 143360 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 142336) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_143360 : ∀ i, 143360 ≤ i → i < 144384 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 143360) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_144384 : ∀ i, 144384 ≤ i → i < 145408 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 144384) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_145408 : ∀ i, 145408 ≤ i → i < 146432 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 145408) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_146432 : ∀ i, 146432 ≤ i → i < 147456 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 146432) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_147456 : ∀ i, 147456 ≤ i → i < 148480 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 147456) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_148480 : ∀ i, 148480 ≤ i → i < 149504 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 148480) (count := 1024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_149504 : ∀ i, 149504 ≤ i → i < 150000 → check (1000001+2*i) = true :=
  checkOdd_sound (a := 149504) (count := 496) (by decide +kernel)

private theorem checkedRange : ∀ i, 0 ≤ i → i < 150000 → check (1000001+2*i) = true :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals checked_0 checked_1024) (joinIntervals checked_2048 checked_3072)) (joinIntervals (joinIntervals checked_4096 checked_5120) (joinIntervals checked_6144 (joinIntervals checked_7168 checked_8192)))) (joinIntervals (joinIntervals (joinIntervals checked_9216 checked_10240) (joinIntervals checked_11264 checked_12288)) (joinIntervals (joinIntervals checked_13312 checked_14336) (joinIntervals checked_15360 (joinIntervals checked_16384 checked_17408))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals checked_18432 checked_19456) (joinIntervals checked_20480 checked_21504)) (joinIntervals (joinIntervals checked_22528 checked_23552) (joinIntervals checked_24576 (joinIntervals checked_25600 checked_26624)))) (joinIntervals (joinIntervals (joinIntervals checked_27648 checked_28672) (joinIntervals checked_29696 checked_30720)) (joinIntervals (joinIntervals checked_31744 checked_32768) (joinIntervals checked_33792 (joinIntervals checked_34816 checked_35840)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals checked_36864 checked_37888) (joinIntervals checked_38912 checked_39936)) (joinIntervals (joinIntervals checked_40960 checked_41984) (joinIntervals checked_43008 (joinIntervals checked_44032 checked_45056)))) (joinIntervals (joinIntervals (joinIntervals checked_46080 checked_47104) (joinIntervals checked_48128 checked_49152)) (joinIntervals (joinIntervals checked_50176 checked_51200) (joinIntervals checked_52224 (joinIntervals checked_53248 checked_54272))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals checked_55296 checked_56320) (joinIntervals checked_57344 checked_58368)) (joinIntervals (joinIntervals checked_59392 checked_60416) (joinIntervals checked_61440 (joinIntervals checked_62464 checked_63488)))) (joinIntervals (joinIntervals (joinIntervals checked_64512 checked_65536) (joinIntervals checked_66560 (joinIntervals checked_67584 checked_68608))) (joinIntervals (joinIntervals checked_69632 checked_70656) (joinIntervals checked_71680 (joinIntervals checked_72704 checked_73728))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals checked_74752 checked_75776) (joinIntervals checked_76800 checked_77824)) (joinIntervals (joinIntervals checked_78848 checked_79872) (joinIntervals checked_80896 (joinIntervals checked_81920 checked_82944)))) (joinIntervals (joinIntervals (joinIntervals checked_83968 checked_84992) (joinIntervals checked_86016 checked_87040)) (joinIntervals (joinIntervals checked_88064 checked_89088) (joinIntervals checked_90112 (joinIntervals checked_91136 checked_92160))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals checked_93184 checked_94208) (joinIntervals checked_95232 checked_96256)) (joinIntervals (joinIntervals checked_97280 checked_98304) (joinIntervals checked_99328 (joinIntervals checked_100352 checked_101376)))) (joinIntervals (joinIntervals (joinIntervals checked_102400 checked_103424) (joinIntervals checked_104448 (joinIntervals checked_105472 checked_106496))) (joinIntervals (joinIntervals checked_107520 checked_108544) (joinIntervals checked_109568 (joinIntervals checked_110592 checked_111616)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals checked_112640 checked_113664) (joinIntervals checked_114688 checked_115712)) (joinIntervals (joinIntervals checked_116736 checked_117760) (joinIntervals checked_118784 (joinIntervals checked_119808 checked_120832)))) (joinIntervals (joinIntervals (joinIntervals checked_121856 checked_122880) (joinIntervals checked_123904 checked_124928)) (joinIntervals (joinIntervals checked_125952 checked_126976) (joinIntervals checked_128000 (joinIntervals checked_129024 checked_130048))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals checked_131072 checked_132096) (joinIntervals checked_133120 checked_134144)) (joinIntervals (joinIntervals checked_135168 checked_136192) (joinIntervals checked_137216 (joinIntervals checked_138240 checked_139264)))) (joinIntervals (joinIntervals (joinIntervals checked_140288 checked_141312) (joinIntervals checked_142336 (joinIntervals checked_143360 checked_144384))) (joinIntervals (joinIntervals checked_145408 checked_146432) (joinIntervals checked_147456 (joinIntervals checked_148480 checked_149504))))))))

/-- Remaining Wieferich primes for which 2 has full order. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 1300000 < p → p^2 ∣ 2^(p-1)-1 →
  IsPrimitiveRoot (2 : ZMod p) (p-1) → ¬ p^3 ∣ 2^(p-1)-1

/-- Remaining Wieferich primes for which 2 has smaller order. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 1300000 < p → p^2 ∣ 2^(p-1)-1 →
  ¬ IsPrimitiveRoot (2 : ZMod p) (p-1) → ¬ p^3 ∣ 2^(p-1)-1

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R2_H2_R1.H2 := by
  classical
  intro h1 h2 p hp hlo hd
  by_cases hhi : p ≤ 1300000
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    let i := (p-1000001)/2
    have he : 1000001+2*i = p := by dsimp [i]; omega
    have checked := checkedRange i (Nat.zero_le _) (by omega)
    rw [he] at checked
    exact check_sound hp hlo hhi checked hd
  · by_cases hgen : IsPrimitiveRoot (2 : ZMod p) (p-1)
    · exact h1 p hp (by omega) hd hgen
    · exact h2 p hp (by omega) hd hgen

end OMA.R_OeisA2326_conjecture2_R2_H2_R1_H2_R1
