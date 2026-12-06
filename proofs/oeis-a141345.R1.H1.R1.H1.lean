import OMAReductions.R_oeis_a141345_R1_H1_R1

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Prime gaps after highly composite numbers through 55440

This proves the finite step of the first conjecture in
https://oeis.org/A141345. QYshen-0521 contributed this proof with OpenAI Codex.

The prime factors of a highly composite integer form an initial segment
of the primes. Replacing a factor p by a missing smaller prime q gives a
smaller integer with at least as many divisors. Therefore all prime factors
in the given range divide 30030. Removing one prime at a time shows that
the integer divides 30030^15.

We check the prime gap on the resulting larger family, with two exceptions.
The powers 512 and 16384 cannot set divisor records because 120 already
has sixteen divisors. For each remaining candidate, scan up to distance
31, stopping at the first prime. Trial division is justified by the
square bound on the least prime factor of a composite number.

The certificate is evaluated by the Lean kernel. The proof needs no table
of highly composite numbers or precomputed primes.
-/

namespace HCPrimeGaps

open OMA.S_oeis_a141345
open scoped Pointwise

private lemma initial {n p q : ℕ} (hn : IsHighlyComposite n) (hp : p.Prime)
    (hpn : p ∣ n) (hq : q.Prime) (hqp : q < p) : q ∣ n := by
  by_contra habs
  obtain ⟨z, rfl⟩ := hpn
  have hz : 0 < z := by
    by_contra! he
    have he' : z = 0 := by omega
    simpa [he'] using hn.1
  have hc : q.Coprime z := hq.coprime_iff_not_dvd.mpr (by
    intro hd
    exact habs (hd.trans (dvd_mul_left z p)))
  have hd := hn.2 (q*z) (Nat.mul_pos hq.pos hz) (Nat.mul_lt_mul_of_pos_right hqp hz)
  rw [hc.card_divisors_mul, Nat.divisors_mul] at hd
  have ha := Finset.card_mul_le (s := p.divisors) (t := z.divisors)
  have eq : p.divisors.card = q.divisors.card := by
    simp [hp.divisors, hq.divisors, Ne.symm hp.ne_one, Ne.symm hq.ne_one]
  rw [eq] at ha
  omega

private lemma smooth {n : ℕ} (hn : IsHighlyComposite n) (hb : n ≤ 55440)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∣ 30030 := by
  by_contra h
  have hl : 13 < p := by
    by_contra! he
    have hh : ∀ i : Fin 14, i.val.Prime → i.val ∣ 30030 := by decide +kernel
    exact h (hh ⟨p, by omega⟩ hp)
  have h2 := initial hn hp hd (q := 2) (by norm_num) (by omega)
  have h3 := initial hn hp hd (q := 3) (by norm_num) (by omega)
  have h5 := initial hn hp hd (q := 5) (by norm_num) (by omega)
  have h7 := initial hn hp hd (q := 7) (by norm_num) (by omega)
  have h11 := initial hn hp hd (q := 11) (by norm_num) (by omega)
  have h13 := initial hn hp hd (q := 13) (by norm_num) (by omega)
  have h6 : 6 ∣ n :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have h30 : 30 ∣ n :=
    (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6 h5
  have h210 : 210 ∣ n :=
    (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd h30 h7
  have h2310 : 2310 ∣ n :=
    (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd h210 h11
  have hall : 30030 ∣ n :=
    (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd h2310 h13
  have hc := (hp.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd hd hall
  have hu := (Nat.le_of_dvd hn.1 hc).trans hb
  clear * - hu hl
  omega

private lemma dvd_large (k : ℕ) (n : ℕ) (hn : 0 < n) (hb : n < 2^(k+1))
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 30030) : n ∣ 30030^k := by
  induction k generalizing n with
  | zero => have : n = 1 := by norm_num at hb; omega
            simp [this]
  | succ k ih =>
    by_cases h1 : n = 1
    · simp [h1]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    have hm := hs p hp hd
    obtain ⟨z, rfl⟩ := hd
    have hz : 0 < z := by
      by_contra! he
      have : z = 0 := by omega
      simp [this] at hn
    have hz' : z < 2^(k+1) := by
      have he := Nat.mul_le_mul_right z hp.two_le
      rw [pow_succ] at hb
      omega
    rw [pow_succ']
    exact Nat.mul_dvd_mul hm (ih z hz hz' (fun q hq hqz =>
      hs q hq (hqz.trans (dvd_mul_left z p))))

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => if n < d*d then true else if d ∣ n then false else trial n k (d+1)

private lemma trial_spec (n k d : ℕ) :
    trial n k d = true ↔ ∀ i : ℕ, d ≤ i → i < d+k → i*i ≤ n → ¬i ∣ n := by
  induction k generalizing d with
  | zero => simp only [trial, true_iff]; omega
  | succ k ih =>
    by_cases h : n < d*d
    · simp only [trial, if_pos h, true_iff]
      intro i hi _ hsq
      have := Nat.mul_le_mul hi hi
      omega
    by_cases e : d ∣ n
    · simp only [trial, if_neg h, if_pos e, Bool.false_eq_true, false_iff]
      exact fun hs => hs d (by omega) (by omega) (by omega) e
    rw [trial, if_neg h, if_neg e, ih]
    constructor
    · intro hs i hil hiu his
      by_cases he : i = d
      · simpa [he] using e
      exact hs _ (by omega) (by omega) his
    · intro hs i hil hiu his
      exact hs _ (by omega) (by omega) his

private def test (n : ℕ) := decide (2 ≤ n) && trial n 236 2

private lemma tested (n : ℕ) (hb : n ≤ 55500) : test n = true ↔ n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨h, ht⟩
    by_contra! hp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    rw [pow_two] at hm
    have he := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    exact ht n.minFac he (by nlinarith) hm (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun i hi _ hs => ?_⟩
    exact (Nat.prime_def_lt'.mp hp).2 i hi (by nlinarith)

private def scan (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, d =>
    if test (n+d) then decide (d = 1) || test d else scan n k (d+1)

private lemma scanned (n k d : ℕ) (hd : 0 < d) (hb : n+d+k ≤ 55500)
    (hs : scan n k d) (hm : d ≤ primeDistance n) :
    primeDistance n = 1 ∨ (primeDistance n).Prime := by
  let H := Nat.exists_infinite_primes (n+1)
  have hd' : primeDistance n = Nat.find H - n := rfl
  induction k generalizing d with
  | zero => simp [scan] at hs
  | succ k ih =>
    by_cases ht : test (n+d) = true
    · have hp : (n+d).Prime := (tested _ (by omega)).mp ht
      have hl := Nat.find_min' H (show n+1 ≤ n+d ∧ (n+d).Prime from ⟨by omega, hp⟩)
      have he : primeDistance n = d := by omega
      rw [he]
      simpa [scan, ht, tested d (by omega)] using hs
    · have hv := Nat.find_spec H
      have hgt : d+1 ≤ primeDistance n := by
        by_contra! hg
        have he : n+d = Nat.find H := by omega
        apply ht
        apply (tested _ (by omega)).mpr
        rw [he]
        exact hv.2
      exact ih (d+1) (by omega) (by omega) (by simpa [scan, ht] using hs) hgt

private def pass (n : ℕ) : Bool :=
  if n ≤ 55440 ∧ n ∣ 30030^15 ∧ (3 ∣ n → 2 ∣ n) ∧ (5 ∣ n → 3 ∣ n) ∧
      (7 ∣ n → 5 ∣ n) ∧ (11 ∣ n → 7 ∣ n) ∧ (13 ∣ n → 11 ∣ n) ∧ n ≠ 512 ∧ n ≠ 16384
  then scan n 31 1 else true

private def checkPoint (n : ℕ) : Bool :=
  if 30030^15 % n == 0 then pass n else true

private def cover : ℕ → ℕ → Bool
  | 0, n => checkPoint n
  | k+1, n => cover k n && cover k (n+2^k)

private lemma covered (k n i : ℕ) (hi : n ≤ i) (hu : i < n+2^k) (hc : cover k n) :
    checkPoint i := by
  induction k generalizing n with
  | zero =>
    have : i=n := by norm_num at hu; omega
    simpa [this, cover] using hc
  | succ k ih =>
    simp only [cover, Bool.and_eq_true] at hc
    rw [pow_succ] at hu
    by_cases h : i < n+2^k
    · exact ih n hi h hc.1
    · exact ih _ (by omega) (by omega) hc.2

private lemma excluded {n : ℕ} (hn : IsHighlyComposite n) :
    n ≠ 512 ∧ n ≠ 16384 := by
  have hc : (120 : ℕ).divisors.card = 16 := by decide +kernel
  have he (k : ℕ) : ((2 : ℕ)^k).divisors.card = k+1 := by
    rw [Nat.divisors_prime_pow (by decide : Nat.Prime 2), Finset.card_map, Finset.card_range]
  constructor
  · rintro rfl
    have h := hn.2 120 (by decide) (by decide)
    change (120 : ℕ).divisors.card < ((2 : ℕ)^9).divisors.card at h
    rw [he, hc] at h
    omega
  · rintro rfl
    have h := hn.2 120 (by decide) (by decide)
    change (120 : ℕ).divisors.card < ((2 : ℕ)^14).divisors.card at h
    rw [he, hc] at h
    omega

private theorem done (n : ℕ) (hn : IsHighlyComposite n) (hb : n ≤ 55440)
    (hc : cover 16 0) : primeDistance n = 1 ∨ (primeDistance n).Prime := by
  have h := covered 16 0 n (by omega) (by norm_num; omega) hc
  have hm : n ∣ 30030^15 := dvd_large 15 n hn.1 (by norm_num; omega) (fun _ => smooth hn hb)
  have he (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : q < p) : p ∣ n → q ∣ n :=
    fun hd => initial hn hp hd hq hl
  have hmod := Nat.mod_eq_zero_of_dvd hm
  simp only [checkPoint, hmod, beq_self_eq_true, ↓reduceIte] at h
  unfold pass at h
  rw [if_pos ⟨hb, hm, he 3 2 (by norm_num) (by norm_num) (by decide),
    he 5 3 (by norm_num) (by norm_num) (by decide),
    he 7 5 (by norm_num) (by norm_num) (by decide),
    he 11 7 (by norm_num) (by norm_num) (by decide),
    he 13 11 (by norm_num) (by norm_num) (by decide), excluded hn⟩] at h
  apply scanned n 31 1 (by omega) (by omega) h
  have he := (Nat.find_spec (Nat.exists_infinite_primes (n+1))).1
  unfold primeDistance
  omega

private lemma block0 : cover 13 0 := by decide +kernel
private lemma block1 : cover 13 8192 := by decide +kernel
private lemma block2 : cover 13 16384 := by decide +kernel
private lemma block3 : cover 13 24576 := by decide +kernel
private lemma block4 : cover 13 32768 := by decide +kernel
private lemma block5 : cover 13 40960 := by decide +kernel
private lemma block6 : cover 13 49152 := by decide +kernel
private lemma block7 : cover 13 57344 := by decide +kernel

private lemma merge {k n : ℕ} (ha : cover k n) (hb : cover k (n+2^k)) :
    cover (k+1) n := by
  simp only [cover, Bool.and_eq_true]
  exact ⟨ha, hb⟩

private theorem checked : cover 16 0 :=
  merge (merge (merge block0 block1) (merge block2 block3))
    (merge (merge block4 block5) (merge block6 block7))

end HCPrimeGaps

theorem OMA.solution : OMA.R_oeis_a141345_R1_H1_R1.H1 :=
  fun n hn hb => HCPrimeGaps.done n hn hb HCPrimeGaps.checked
