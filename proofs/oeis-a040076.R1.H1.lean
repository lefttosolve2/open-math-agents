import OMAReductions.R_oeis_a040076_R1
import Mathlib

/-!
For each 1 ≤ n ≤ 100 an exponent m with n * 2 ^ m + 1 prime is tabulated (the largest is
m = 583 for n = 47). Primality is certified by Lucas certificates: the prime divisors of
n * 2 ^ m are known, and the modular powers are evaluated in the kernel.
-/

namespace A040076Bounded

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this


private def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => (if e % 2 = 1 then a else 1) * pm a m f (e / 2) ^ 2 % m

private theorem pm_eq (a m : ℕ) : ∀ f e, e < 2 ^ f → pm a m f e ≡ a ^ e [MOD m]
  | 0, e, h => by
    obtain rfl : e = 0 := by simpa using h
    rfl
  | f + 1, e, h => by
    have ih := pm_eq a m f (e / 2) (by rw [pow_succ] at h; omega)
    have hx : (if e % 2 = 1 then a else 1) ≡ a ^ (e % 2) [MOD m] := by
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h] <;> rfl
    rw [show a ^ e = a ^ (e % 2) * (a ^ (e / 2)) ^ 2 by
      rw [← pow_mul, ← pow_add]; congr 1; omega]
    exact (Nat.mod_modEq _ _).trans (hx.mul (ih.pow 2))

private def bits : ℕ := 700

/-- Lucas certificate checker: `l` lists the prime divisors of `p - 1` and `a` has order `p - 1`. -/
private def cert (p a : ℕ) (l : List ℕ) : Bool :=
  decide (1 < p ∧ p < 2 ^ bits ∧ l.prod ^ bits % (p - 1) = 0 ∧ pm a p bits (p - 1) = 1) &&
    l.all (fun q => sieve q && decide (pm a p bits ((p - 1) / q) ≠ 1))

private theorem cert_sound (p a : ℕ) (l : List ℕ) (hc : cert p a l = true) : p.Prime := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := hc
  have k (e) (he : e ≤ p - 1) : (a : ZMod p) ^ e = 1 ↔ pm a p bits e = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← pm_eq a p bits e (lt_of_le_of_lt (le_trans he (Nat.sub_le _ _)) h1),
      Nat.one_mod_eq_one.mpr (by omega), show pm a p bits e % p = pm a p bits e from Nat.mod_mod _ _]
  refine lucas_primality p a ((k _ le_rfl).mpr h3) fun q hq hd => ?_
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp
    (hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero h2)))
  have hrp : r.Prime := (sieve_spec r).mp (h4 r hr).1
  rw [(Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr, Ne, k _ (Nat.div_le_self _ _)]
  exact (h4 r hr).2

/-- Exponents `m` with `n * 2 ^ m + 1` prime, for `n = 0, ..., 100` (entry 0 unused). -/
private def ms : List ℕ :=
  [0, 0, 0, 1, 0, 1, 0, 2, 1, 1, 0, 1, 0, 2, 1, 1, 0, 3, 0, 6, 1, 1, 0, 1, 2, 2, 1, 2, 0, 1, 0,
    8, 3, 1, 2, 1, 0, 2, 5, 1, 0, 1, 0, 2, 1, 2, 0, 583, 1, 2, 1, 1, 0, 1, 1, 4, 1, 2, 0, 5, 0,
    4, 7, 1, 2, 1, 0, 2, 1, 1, 0, 3, 0, 2, 1, 1, 4, 3, 0, 2, 3, 1, 0, 1, 2, 4, 1, 2, 0, 1, 1, 8,
    7, 2, 582, 1, 0, 2, 1, 1, 0]

/-- Lucas bases. -/
private def bs : List ℕ :=
  [0, 3, 2, 3, 2, 2, 3, 2, 3, 2, 2, 5, 2, 2, 2, 3, 3, 3, 2, 3, 6, 3, 5, 5, 5, 2, 2, 6, 2, 2, 3,
    3, 3, 2, 3, 7, 2, 2, 3, 3, 6, 2, 3, 2, 3, 2, 5, 3, 5, 2, 2, 5, 2, 2, 6, 3, 3, 6, 2, 3, 2, 3,
    3, 3, 3, 2, 2, 2, 3, 2, 7, 3, 5, 2, 2, 6, 3, 3, 3, 2, 3, 2, 2, 5, 10, 3, 2, 2, 3, 2, 2, 3,
    3, 2, 3, 19, 5, 2, 2, 3, 2]

/-- Prime divisors of `n * 2 ^ m`. -/
private def ls : List (List ℕ) :=
  [[], [], [2], [2, 3], [2], [2, 5], [2, 3], [2, 7], [2], [2, 3], [2, 5], [2, 11], [2, 3], [2,
    13], [2, 7], [2, 3, 5], [2], [2, 17], [2, 3], [2, 19], [2, 5], [2, 3, 7], [2, 11], [2, 23],
    [2, 3], [2, 5], [2, 13], [2, 3], [2, 7], [2, 29], [2, 3, 5], [2, 31], [2], [2, 3, 11], [2,
    17], [2, 5, 7], [2, 3], [2, 37], [2, 19], [2, 3, 13], [2, 5], [2, 41], [2, 3, 7], [2, 43],
    [2, 11], [2, 3, 5], [2, 23], [2, 47], [2, 3], [2, 7], [2, 5], [2, 3, 17], [2, 13], [2, 53],
    [2, 3], [2, 5, 11], [2, 7], [2, 3, 19], [2, 29], [2, 59], [2, 3, 5], [2, 61], [2, 31], [2,
    3, 7], [2], [2, 5, 13], [2, 3, 11], [2, 67], [2, 17], [2, 3, 23], [2, 5, 7], [2, 71], [2,
    3], [2, 73], [2, 37], [2, 3, 5], [2, 19], [2, 7, 11], [2, 3, 13], [2, 79], [2, 5], [2, 3],
    [2, 41], [2, 83], [2, 3, 7], [2, 5, 17], [2, 43], [2, 3, 29], [2, 11], [2, 89], [2, 3, 5],
    [2, 7, 13], [2, 23], [2, 3, 31], [2, 47], [2, 5, 19], [2, 3], [2, 97], [2, 7], [2, 3, 11],
    [2, 5]]

set_option maxRecDepth 100000 in
private theorem table : ∀ n : ℕ, n < 101 → 1 ≤ n →
    cert (n * 2 ^ ms.getD n 0 + 1) (bs.getD n 0) (ls.getD n []) = true := by
  decide +kernel

theorem bounded : OMA.R_oeis_a040076_R1.H1 := by
  intro n h1 h100 _
  have hp := cert_sound _ _ _ (table n (by omega) h1)
  have hex : ∃ m : ℕ, OMA.S_oeis_a040076.IsWitness n m := ⟨ms.getD n 0, hp⟩
  unfold OMA.S_oeis_a040076.a
  rw [dif_pos hex]
  exact Int.natCast_nonneg _

end A040076Bounded

theorem OMA.solution : OMA.R_oeis_a040076_R1.H1 := A040076Bounded.bounded
