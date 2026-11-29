import OMAReductions.R_oeis_a224496_R1
import Mathlib

namespace Chain224496Kit

def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

theorem trial_spec (n d len : ℕ) :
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

def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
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


def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => (if e % 2 = 1 then a else 1) * pm a m f (e / 2) ^ 2 % m

theorem pm_eq (a m : ℕ) : ∀ f e, e < 2 ^ f → pm a m f e ≡ a ^ e [MOD m]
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

def bits : ℕ := 700

/-- Lucas certificate checker: `l` lists the prime divisors of `p - 1` and `a` has order `p - 1`. -/
def cert (p a : ℕ) (l : List ℕ) : Bool :=
  decide (1 < p ∧ p < 2 ^ bits ∧ l.prod ^ bits % (p - 1) = 0 ∧ pm a p bits (p - 1) = 1) &&
    l.all (fun q => sieve q && decide (pm a p bits ((p - 1) / q) ≠ 1))

theorem cert_sound (p a : ℕ) (l : List ℕ) (hc : cert p a l = true) : p.Prime := by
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

/-- Lucas certificate checker where the primality of the listed divisors is supplied separately. -/
def certNS (p a : ℕ) (l : List ℕ) : Bool :=
  decide (1 < p ∧ p < 2 ^ bits ∧ l.prod ^ bits % (p - 1) = 0 ∧ pm a p bits (p - 1) = 1) &&
    l.all (fun q => decide (pm a p bits ((p - 1) / q) ≠ 1))

theorem certNS_sound (p a : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (hc : certNS p a l = true) : p.Prime := by
  simp only [certNS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := hc
  have k (e) (he : e ≤ p - 1) : (a : ZMod p) ^ e = 1 ↔ pm a p bits e = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← pm_eq a p bits e (lt_of_le_of_lt (le_trans he (Nat.sub_le _ _)) h1),
      Nat.one_mod_eq_one.mpr (by omega), show pm a p bits e % p = pm a p bits e from Nat.mod_mod _ _]
  refine lucas_primality p a ((k _ le_rfl).mpr h3) fun q hq hd => ?_
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp
    (hq.prime.dvd_of_dvd_pow (dvd_trans hd (Nat.dvd_of_mod_eq_zero h2)))
  have hrp : r.Prime := hl r hr
  rw [(Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr, Ne, k _ (Nat.div_le_self _ _)]
  exact h4 r hr

end Chain224496Kit

namespace Chain224496
open Chain224496Kit

set_option maxRecDepth 100000 in
theorem c1 : cert 3089 3 [2, 193] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c2 : cert 7366363013 2 [2, 193, 3089] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3 : certNS 41891270718335306266469 2 [2, 193, 7366363013] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4 : certNS 1354766250170373640043369051515803017386037985893 2
    [2, 193, 41891270718335306266469] = true := by decide +kernel

theorem q1 : Nat.Prime 3089 := cert_sound _ _ _ c1
theorem q2 : Nat.Prime 7366363013 := cert_sound _ _ _ c2
theorem q3 : Nat.Prime 41891270718335306266469 := by
  refine certNS_sound _ _ _ ?_ c3
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact Nat.prime_two
  · norm_num
  · exact q2
theorem q4 : Nat.Prime 1354766250170373640043369051515803017386037985893 := by
  refine certNS_sound _ _ _ ?_ c4
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact Nat.prime_two
  · norm_num
  · exact q3

theorem chain : ∃ k : ℕ, 0 < k ∧
    (Nat.Prime (2 * k * 2 ^ 2 + 1) ∧ Nat.Prime (2 * k * (2 * k * 2 ^ 2 + 1) ^ 2 + 1) ∧
     Nat.Prime (2 * k * (2 * k * (2 * k * 2 ^ 2 + 1) ^ 2 + 1) ^ 2 + 1) ∧
     Nat.Prime (2 * k * (2 * k * (2 * k * (2 * k * 2 ^ 2 + 1) ^ 2 + 1) ^ 2 + 1) ^ 2 + 1)) := by
  refine ⟨386, by norm_num, ?_, ?_, ?_, ?_⟩
  · have e : 2 * 386 * 2 ^ 2 + 1 = 3089 := by norm_num
    rw [e]; exact q1
  · have e : 2 * 386 * (2 * 386 * 2 ^ 2 + 1) ^ 2 + 1 = 7366363013 := by norm_num
    rw [e]; exact q2
  · have e : 2 * 386 * (2 * 386 * (2 * 386 * 2 ^ 2 + 1) ^ 2 + 1) ^ 2 + 1 =
        41891270718335306266469 := by norm_num
    rw [e]; exact q3
  · have e : 2 * 386 * (2 * 386 * (2 * 386 * (2 * 386 * 2 ^ 2 + 1) ^ 2 + 1) ^ 2 + 1) ^ 2 + 1 =
        1354766250170373640043369051515803017386037985893 := by norm_num
    rw [e]; exact q4

end Chain224496

theorem OMA.solution : OMA.R_oeis_a224496_R1.H2 := Chain224496.chain
