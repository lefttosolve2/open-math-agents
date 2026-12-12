import OMAReductions.R_oeis_a000215_R1_H2_R1

-- Published divisors from https://www.fermatsearch.org/factors/faclist.php.
-- Modular squaring certifies the divisors without constructing the Fermat numbers.

namespace OMA.R_oeis_a000215_R1_H2_R1_H1_R1

private def residue (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | n + 1 => let r := residue d n; (r * r) % d

private theorem residue_eq (d n : ℕ) : residue d n = (2 ^ (2 ^ n)) % d := by
  induction n with
  | zero => simp [residue]
  | succ n ih =>
    rw [residue, ih, pow_succ (2 : ℕ) n, pow_mul, pow_two]
    exact (Nat.mul_mod _ _ _).symm

private def smallDivisor : ℕ → ℕ
  | 21 => 4485296422913
  | 22 => 64658705994591851009055774868504577
  | 23 => 167772161
  | 25 => 25991531462657
  | 26 => 76861124116481
  | 27 => 151413703311361
  | 28 => 1766730974551267606529
  | 29 => 2405286912458753
  | 30 => 640126220763137
  | 31 => 46931635677864055013377
  | 32 => 25409026523137
  | 36 => 2748779069441
  | 37 => 701179711390136401921
  | 38 => 6597069766657
  | 39 => 46179488366593
  | 40 => 326895348124320718380574179329
  | 42 => 1529992420282859521
  | 43 => 7482850493766970889994241
  | 48 => 2408911986953445595315961857
  | 52 => 74201307460556292097
  | 55 => 4179340454199820289
  | 58 => 219055085875300925441
  | 61 => 4057181540151185357230047233
  | 62 => 12857380619375557476353
  | 63 => 1328165573307087716353
  | 64 => 2634732075339197803231444993
  | 65 => 357393347081793620781479724788482049
  | 66 => 4457323664018586376077313
  | 71 => 6450752615599935361908737
  | 72 => 1443765874709062348345951911937
  | 73 => 188894659314785808547841
  | 75 => 520961043404985083798310879233
  | 77 => 256896736668108699625062401
  | 81 => 5241902353849032101525979137
  | 83 => 246947940268608417020015902258307792897
  | 86 => 6195449970597928748332522715641578258433
  | 88 => 148481934042154969241780501829489000449
  | 90 => 985016348367230226078056532654006730753
  | 91 => 14072902366596202965053244178433
  | 93 => 7316007754729683197725441917976577
  | 94 => 76459067246115642538831634131564386844673
  | 96 => 8453027931784477309850388309101819121893377
  | 99 => 329244355096077565991935730125897729
  | _ => 0

/-- Indices through 60 without a divisor in the certified table. -/
private def remainingLower : List ℕ :=
  [20, 24, 33, 34, 35, 41, 44, 45, 46, 47, 49, 50, 51, 53, 54, 56, 57, 59, 60]

/-- Indices from 61 through 100 without a divisor in the certified table. -/
private def remainingUpper : List ℕ :=
  [67, 68, 69, 70, 74, 76, 78, 79, 80, 82, 84, 85, 87, 89, 92, 95, 97, 98, 100]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem coverage : ∀ n : Fin 101, 20 ≤ n.val →
    n.val ∈ remainingLower ∨ n.val ∈ remainingUpper ∨
      let d := smallDivisor n.val
      1 < d ∧ d < 2 ^ 160 ∧ (residue d n.val + 1) % d = 0 := by
  decide

private theorem smaller_le_divisor {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hd : 1 < d) (hdiv : d ∣ p * q) : p ≤ d := by
  have hr := Nat.minFac_prime (show d ≠ 1 by omega)
  have hrle := Nat.minFac_le (show 0 < d by omega)
  rcases hr.dvd_mul.mp ((Nat.minFac_dvd d).trans hdiv) with h | h
  · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp h] at hrle
  · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h] at hrle
    exact hpq.trans hrle

private theorem exponent_bound (n : ℕ) (hn : 20 ≤ n) : 160 ≤ (2 ^ n) / 2 - n - 2 := by
  have h : 2 * (n + 162) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      omega
  omega

/-- The original bound at the remaining lower indices. -/
def H1 : Prop :=
  ∀ n ∈ remainingLower, ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

/-- The original bound at the remaining upper indices. -/
def H2 : Prop :=
  ∀ n ∈ remainingUpper, ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

theorem main : H1 → H2 → OMA.R_oeis_a000215_R1_H2_R1.H1 := by
  intro h1 h2 n p q hn hn' hp hq hpq hprod
  rcases coverage ⟨n, by omega⟩ hn with h | h | ⟨hd, hsmall, hres⟩
  · exact h1 n h p q hp hq hpq hprod
  · exact h2 n h p q hp hq hpq hprod
  · have hdiv : smallDivisor n ∣ 2 ^ (2 ^ n) + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
      rwa [residue_eq] at hres
    have hle := smaller_le_divisor hp hq hpq hd (hprod.symm ▸ hdiv)
    apply lt_of_le_of_lt hle
    exact hsmall.trans_le <| (Nat.pow_le_pow_right (by decide) (exponent_bound n hn)).trans
      (by omega)

end OMA.R_oeis_a000215_R1_H2_R1_H1_R1
