import OMAReductions.R_oeis_a215199_R1

/-!
# The first 100 exponents of A215199 and a lower bound for larger exponents

Credit: @rongou. The Lucas certificate check uses binary modular exponentiation
adapted from the repository proofs of A018188 and A341541. The candidate pairs
come from the OEIS table or a later member of the same congruence class. Only
an upper witness is needed. Both cofactors and the competing residues are
certified here. A separate modular calculation bounds every admissible pair
from below for exponents 264 through 100000.
-/

namespace OMA.ConsecPowerInitial

/-- Binary modular exponentiation with a bound on the number of digits. -/
private def modPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | t + 1, a, k =>
    let b := modPow p t (a * a % p) (k / 2)
    if k == 0 then 1 % p else if k % 2 == 0 then b else a * b % p

-- adapted from `cast_modPow` in oeis-a341541.lean
private lemma cast_modPow (p t a k : ℕ) (hk : k < 2 ^ t) :
    (modPow p t a k : ZMod p) = (a : ZMod p) ^ k := by
  induction t generalizing a k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, modPow, ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at hk
    by_cases h0 : k = 0
    · simp [h0, modPow, ZMod.natCast_mod]
    have hhalf := ih (a * a % p) (k / 2) (by omega)
    have hpow : k = 2 * (k / 2) + k % 2 := by omega
    have hrec : (modPow p t (a * a % p) (k / 2) : ZMod p) =
        (a : ZMod p) ^ (2 * (k / 2)) := by
      rw [hhalf, pow_mul]
      simp [ZMod.natCast_mod, pow_two]
    conv_rhs => rw [hpow, pow_add]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;>
      simp [modPow, h0, h, hrec, ZMod.natCast_mod, mul_comm]

private def powerIsOne (p a k : ℕ) : Bool :=
  modPow p 256 a k % p == 1 % p

-- adapted from `test_iff` in oeis-a341541.lean
private lemma powerIsOne_iff (p a k : ℕ) (hk : k < 2 ^ 256) :
    powerIsOne p a k = true ↔ (a : ZMod p) ^ k = 1 := by
  rw [← cast_modPow p 256 a k hk]
  simpa only [powerIsOne, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (modPow p 256 a k) 1 p).symm


private def rowOK (p a : ℕ) (f : List ℕ) : Bool :=
  (p < 2^256) && (f.prod == p-1) && powerIsOne p a (p-1) &&
    f.all fun q => !(powerIsOne p a ((p-1)/q))

private theorem certify (p a : ℕ) (f : List ℕ) (hp : ∀ q ∈ f, Nat.Prime q)
    (ok : rowOK p a f = true) : p.Prime := by
  simp only [rowOK,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨lim,prod⟩,full⟩,checks⟩ := ok
  apply lucas_primality p (a : ZMod p) ((powerIsOne_iff _ _ _ (by omega)).mp full)
  intro q hq hd he
  have inside := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun z hz => Nat.prime_iff.mp (hp z hz)) (show q ∣ f.prod by rwa [prod])
  have test := (powerIsOne_iff p a ((p-1)/q) ((Nat.div_le_self _ _).trans_lt (by omega))).mpr he
  rw [checks q inside] at test
  contradiction

private theorem primes_nil : ∀ p ∈ ([] : List ℕ), Nat.Prime p := by simp

private theorem primes_cons {p : ℕ} {l : List ℕ} (h : p.Prime) (hs : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ p::l, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hm
  · exact h
  · exact hs q hm


set_option maxRecDepth 8192 in
private theorem pr5 : Nat.Prime 5 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr11 : Nat.Prime 11 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr17 : Nat.Prime 17 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr31 : Nat.Prime 31 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr37 : Nat.Prime 37 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr41 : Nat.Prime 41 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr157 : Nat.Prime 157 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr281 : Nat.Prime 281 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr419 : Nat.Prime 419 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr467 : Nat.Prime 467 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1297 : Nat.Prime 1297 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1889 : Nat.Prime 1889 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr7159 : Nat.Prime 7159 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr7883 : Nat.Prime 7883 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1553 : Nat.Prime 1553 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2 : Nat.Prime 2 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3 : Nat.Prime 3 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr37273 : Nat.Prime 37273 :=
  certify _ 5 [2, 2, 2, 3, 1553] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr1553 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6451 : Nat.Prime 6451 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr38707 : Nat.Prime 38707 :=
  certify _ 2 [2, 3, 6451] (primes_cons pr2 (primes_cons pr3 (primes_cons pr6451 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr739 : Nat.Prime 739 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr47297 : Nat.Prime 47297 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 739] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr739 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr19 : Nat.Prime 19 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr13 : Nat.Prime 13 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr7 : Nat.Prime 7 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr48413 : Nat.Prime 48413 :=
  certify _ 2 [2, 2, 7, 7, 13, 19] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr7 (primes_cons pr13 (primes_cons pr19 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr601 : Nat.Prime 601 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr168281 : Nat.Prime 168281 :=
  certify _ 6 [2, 2, 2, 5, 7, 601] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr601 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr67 : Nat.Prime 67 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr302171 : Nat.Prime 302171 :=
  certify _ 2 [2, 5, 11, 41, 67] (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 (primes_cons pr41 (primes_cons pr67 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr61 : Nat.Prime 61 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr23 : Nat.Prime 23 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr303049 : Nat.Prime 303049 :=
  certify _ 11 [2, 2, 2, 3, 3, 3, 23, 61] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr23 (primes_cons pr61 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1459 : Nat.Prime 1459 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr128393 : Nat.Prime 128393 :=
  certify _ 3 [2, 2, 2, 11, 1459] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr1459 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr770359 : Nat.Prime 770359 :=
  certify _ 3 [2, 3, 128393] (primes_cons pr2 (primes_cons pr3 (primes_cons pr128393 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1237 : Nat.Prime 1237 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr109 : Nat.Prime 109 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1348331 : Nat.Prime 1348331 :=
  certify _ 2 [2, 5, 109, 1237] (primes_cons pr2 (primes_cons pr5 (primes_cons pr109 (primes_cons pr1237 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4231 : Nat.Prime 4231 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr127 : Nat.Prime 127 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2149349 : Nat.Prime 2149349 :=
  certify _ 2 [2, 2, 127, 4231] (primes_cons pr2 (primes_cons pr2 (primes_cons pr127 (primes_cons pr4231 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr673 : Nat.Prime 673 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr43 : Nat.Prime 43 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr115757 : Nat.Prime 115757 :=
  certify _ 2 [2, 2, 43, 673] (primes_cons pr2 (primes_cons pr2 (primes_cons pr43 (primes_cons pr673 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2315141 : Nat.Prime 2315141 :=
  certify _ 2 [2, 2, 5, 115757] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr115757 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11119 : Nat.Prime 11119 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2468419 : Nat.Prime 2468419 :=
  certify _ 2 [2, 3, 37, 11119] (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 (primes_cons pr11119 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1361 : Nat.Prime 1361 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3348061 : Nat.Prime 3348061 :=
  certify _ 7 [2, 2, 3, 5, 41, 1361] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr41 (primes_cons pr1361 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1009 : Nat.Prime 1009 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2707 : Nat.Prime 2707 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr16388179 : Nat.Prime 16388179 :=
  certify _ 2 [2, 3, 1009, 2707] (primes_cons pr2 (primes_cons pr3 (primes_cons pr1009 (primes_cons pr2707 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr19073 : Nat.Prime 19073 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr53 : Nat.Prime 53 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr24260857 : Nat.Prime 24260857 :=
  certify _ 7 [2, 2, 2, 3, 53, 19073] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr53 (primes_cons pr19073 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr809 : Nat.Prime 809 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr38833 : Nat.Prime 38833 :=
  certify _ 5 [2, 2, 2, 2, 3, 809] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr809 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr155333 : Nat.Prime 155333 :=
  certify _ 2 [2, 2, 38833] (primes_cons pr2 (primes_cons pr2 (primes_cons pr38833 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr31066601 : Nat.Prime 31066601 :=
  certify _ 3 [2, 2, 2, 5, 5, 155333] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr155333 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9521 : Nat.Prime 9521 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1021 : Nat.Prime 1021 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr58325647 : Nat.Prime 58325647 :=
  certify _ 6 [2, 3, 1021, 9521] (primes_cons pr2 (primes_cons pr3 (primes_cons pr1021 (primes_cons pr9521 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1367 : Nat.Prime 1367 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr239 : Nat.Prime 239 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1960279 : Nat.Prime 1960279 :=
  certify _ 3 [2, 3, 239, 1367] (primes_cons pr2 (primes_cons pr3 (primes_cons pr239 (primes_cons pr1367 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr58808371 : Nat.Prime 58808371 :=
  certify _ 10 [2, 3, 5, 1960279] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1960279 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15263 : Nat.Prime 15263 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr79764439 : Nat.Prime 79764439 :=
  certify _ 3 [2, 3, 13, 67, 15263] (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr67 (primes_cons pr15263 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr131 : Nat.Prime 131 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr311 : Nat.Prime 311 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr18740861 : Nat.Prime 18740861 :=
  certify _ 2 [2, 2, 5, 23, 131, 311] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr23 (primes_cons pr131 (primes_cons pr311 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr224890333 : Nat.Prime 224890333 :=
  certify _ 2 [2, 2, 3, 18740861] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr18740861 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3697 : Nat.Prime 3697 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5271923 : Nat.Prime 5271923 :=
  certify _ 2 [2, 23, 31, 3697] (primes_cons pr2 (primes_cons pr23 (primes_cons pr31 (primes_cons pr3697 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr506104609 : Nat.Prime 506104609 :=
  certify _ 7 [2, 2, 2, 2, 2, 3, 5271923] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5271923 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr137 : Nat.Prime 137 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2753 : Nat.Prime 2753 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr367 : Nat.Prime 367 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr553672349 : Nat.Prime 553672349 :=
  certify _ 2 [2, 2, 137, 367, 2753] (primes_cons pr2 (primes_cons pr2 (primes_cons pr137 (primes_cons pr367 (primes_cons pr2753 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr569 : Nat.Prime 569 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr151 : Nat.Prime 151 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr22651 : Nat.Prime 22651 :=
  certify _ 3 [2, 3, 5, 5, 151] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr151 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr679531 : Nat.Prime 679531 :=
  certify _ 2 [2, 3, 5, 22651] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr22651 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr773306279 : Nat.Prime 773306279 :=
  certify _ 7 [2, 569, 679531] (primes_cons pr2 (primes_cons pr569 (primes_cons pr679531 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr73 : Nat.Prime 73 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1931 : Nat.Prime 1931 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr71 : Nat.Prime 71 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr822607 : Nat.Prime 822607 :=
  certify _ 3 [2, 3, 71, 1931] (primes_cons pr2 (primes_cons pr3 (primes_cons pr71 (primes_cons pr1931 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1080905599 : Nat.Prime 1080905599 :=
  certify _ 7 [2, 3, 3, 73, 822607] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr73 (primes_cons pr822607 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr47 : Nat.Prime 47 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1061 : Nat.Prime 1061 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr942169 : Nat.Prime 942169 :=
  certify _ 13 [2, 2, 2, 3, 37, 1061] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 (primes_cons pr1061 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1328458291 : Nat.Prime 1328458291 :=
  certify _ 2 [2, 3, 5, 47, 942169] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr47 (primes_cons pr942169 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr229 : Nat.Prime 229 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr167 : Nat.Prime 167 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr8053 : Nat.Prime 8053 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3695650549 : Nat.Prime 3695650549 :=
  certify _ 7 [2, 2, 3, 167, 229, 8053] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr167 (primes_cons pr229 (primes_cons pr8053 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr269 : Nat.Prime 269 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1913 : Nat.Prime 1913 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr114781 : Nat.Prime 114781 :=
  certify _ 6 [2, 2, 3, 5, 1913] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1913 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11547657287 : Nat.Prime 11547657287 :=
  certify _ 5 [2, 11, 17, 269, 114781] (primes_cons pr2 (primes_cons pr11 (primes_cons pr17 (primes_cons pr269 (primes_cons pr114781 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4211 : Nat.Prime 4211 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr741137 : Nat.Prime 741137 :=
  certify _ 3 [2, 2, 2, 2, 11, 4211] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr4211 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr307 : Nat.Prime 307 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr23207964019 : Nat.Prime 23207964019 :=
  certify _ 3 [2, 3, 17, 307, 741137] (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr307 (primes_cons pr741137 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr769 : Nat.Prime 769 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr270689 : Nat.Prime 270689 :=
  certify _ 3 [2, 2, 2, 2, 2, 11, 769] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr769 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr643 : Nat.Prime 643 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr103 : Nat.Prime 103 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr35854923563 : Nat.Prime 35854923563 :=
  certify _ 2 [2, 103, 643, 270689] (primes_cons pr2 (primes_cons pr103 (primes_cons pr643 (primes_cons pr270689 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9397 : Nat.Prime 9397 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr451057 : Nat.Prime 451057 :=
  certify _ 5 [2, 2, 2, 2, 3, 9397] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr9397 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr839 : Nat.Prime 839 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr36329935009 : Nat.Prime 36329935009 :=
  certify _ 29 [2, 2, 2, 2, 2, 3, 839, 451057] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr839 (primes_cons pr451057 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr107 : Nat.Prime 107 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr46439 : Nat.Prime 46439 :=
  certify _ 7 [2, 7, 31, 107] (primes_cons pr2 (primes_cons pr7 (primes_cons pr31 (primes_cons pr107 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7801753 : Nat.Prime 7801753 :=
  certify _ 15 [2, 2, 2, 3, 7, 46439] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr46439 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr63709114999 : Nat.Prime 63709114999 :=
  certify _ 15 [2, 3, 1361, 7801753] (primes_cons pr2 (primes_cons pr3 (primes_cons pr1361 (primes_cons pr7801753 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr449 : Nat.Prime 449 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr263 : Nat.Prime 263 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr373 : Nat.Prime 373 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr68183906149 : Nat.Prime 68183906149 :=
  certify _ 2 [2, 2, 3, 3, 43, 263, 373, 449] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr43 (primes_cons pr263 (primes_cons pr373 (primes_cons pr449 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2857 : Nat.Prime 2857 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr75963333073 : Nat.Prime 75963333073 :=
  certify _ 7 [2, 2, 2, 2, 3, 11, 37, 1361, 2857] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr37 (primes_cons pr1361 (primes_cons pr2857 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5689 : Nat.Prime 5689 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr181 : Nat.Prime 181 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr296556193 : Nat.Prime 296556193 :=
  certify _ 5 [2, 2, 2, 2, 2, 3, 3, 181, 5689] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr181 (primes_cons pr5689 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr193947750223 : Nat.Prime 193947750223 :=
  certify _ 3 [2, 3, 109, 296556193] (primes_cons pr2 (primes_cons pr3 (primes_cons pr109 (primes_cons pr296556193 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr257 : Nat.Prime 257 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr968377 : Nat.Prime 968377 :=
  certify _ 5 [2, 2, 2, 3, 157, 257] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr157 (primes_cons pr257 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3873509 : Nat.Prime 3873509 :=
  certify _ 2 [2, 2, 968377] (primes_cons pr2 (primes_cons pr2 (primes_cons pr968377 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr347 : Nat.Prime 347 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr596783784613 : Nat.Prime 596783784613 :=
  certify _ 6 [2, 2, 3, 37, 347, 3873509] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 (primes_cons pr347 (primes_cons pr3873509 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr29 : Nat.Prime 29 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1025789 : Nat.Prime 1025789 :=
  certify _ 2 [2, 2, 29, 37, 239] (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 (primes_cons pr37 (primes_cons pr239 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr30773671 : Nat.Prime 30773671 :=
  certify _ 3 [2, 3, 5, 1025789] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1025789 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr204398722783 : Nat.Prime 204398722783 :=
  certify _ 13 [2, 3, 3, 3, 3, 41, 30773671] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr41 (primes_cons pr30773671 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr817594891133 : Nat.Prime 817594891133 :=
  certify _ 2 [2, 2, 204398722783] (primes_cons pr2 (primes_cons pr2 (primes_cons pr204398722783 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8179 : Nat.Prime 8179 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr916049 : Nat.Prime 916049 :=
  certify _ 3 [2, 2, 2, 2, 7, 8179] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr8179 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1832099 : Nat.Prime 1832099 :=
  certify _ 2 [2, 916049] (primes_cons pr2 (primes_cons pr916049 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10358687747 : Nat.Prime 10358687747 :=
  certify _ 2 [2, 11, 257, 1832099] (primes_cons pr2 (primes_cons pr11 (primes_cons pr257 (primes_cons pr1832099 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1325912031617 : Nat.Prime 1325912031617 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 10358687747] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr10358687747 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr751 : Nat.Prime 751 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr6096619 : Nat.Prime 6096619 :=
  certify _ 3 [2, 3, 3, 11, 41, 751] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr41 (primes_cons pr751 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr89 : Nat.Prime 89 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2171481562183 : Nat.Prime 2171481562183 :=
  certify _ 3 [2, 3, 23, 29, 89, 6096619] (primes_cons pr2 (primes_cons pr3 (primes_cons pr23 (primes_cons pr29 (primes_cons pr89 (primes_cons pr6096619 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr101 : Nat.Prime 101 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr8389 : Nat.Prime 8389 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr234893 : Nat.Prime 234893 :=
  certify _ 2 [2, 2, 7, 8389] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr8389 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr179 : Nat.Prime 179 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4815679040299 : Nat.Prime 4815679040299 :=
  certify _ 2 [2, 3, 3, 3, 3, 7, 101, 179, 234893] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr101 (primes_cons pr179 (primes_cons pr234893 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr617 : Nat.Prime 617 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr63799 : Nat.Prime 63799 :=
  certify _ 6 [2, 3, 7, 7, 7, 31] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr7 (primes_cons pr31 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr78727967 : Nat.Prime 78727967 :=
  certify _ 5 [2, 617, 63799] (primes_cons pr2 (primes_cons pr617 (primes_cons pr63799 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr84238924691 : Nat.Prime 84238924691 :=
  certify _ 2 [2, 5, 107, 78727967] (primes_cons pr2 (primes_cons pr5 (primes_cons pr107 (primes_cons pr78727967 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr168477849383 : Nat.Prime 168477849383 :=
  certify _ 5 [2, 84238924691] (primes_cons pr2 (primes_cons pr84238924691 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5054335481491 : Nat.Prime 5054335481491 :=
  certify _ 3 [2, 3, 5, 168477849383] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr168477849383 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11953 : Nat.Prime 11953 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3767 : Nat.Prime 3767 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2599231 : Nat.Prime 2599231 :=
  certify _ 6 [2, 3, 5, 23, 3767] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr23 (primes_cons pr3767 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3106860814301 : Nat.Prime 3106860814301 :=
  certify _ 3 [2, 2, 5, 5, 11953, 2599231] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11953 (primes_cons pr2599231 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6213721628603 : Nat.Prime 6213721628603 :=
  certify _ 2 [2, 3106860814301] (primes_cons pr2 (primes_cons pr3106860814301 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr143617 : Nat.Prime 143617 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 17] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr17 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4882979 : Nat.Prime 4882979 :=
  certify _ 2 [2, 17, 143617] (primes_cons pr2 (primes_cons pr17 (primes_cons pr143617 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr732446851 : Nat.Prime 732446851 :=
  certify _ 12 [2, 3, 5, 5, 4882979] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr4882979 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr727 : Nat.Prime 727 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr8519821770833 : Nat.Prime 8519821770833 :=
  certify _ 3 [2, 2, 2, 2, 727, 732446851] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr727 (primes_cons pr732446851 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr14923 : Nat.Prime 14923 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2566757 : Nat.Prime 2566757 :=
  certify _ 3 [2, 2, 43, 14923] (primes_cons pr2 (primes_cons pr2 (primes_cons pr43 (primes_cons pr14923 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr266942729 : Nat.Prime 266942729 :=
  certify _ 3 [2, 2, 2, 13, 2566757] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr2566757 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12720354922309 : Nat.Prime 12720354922309 :=
  certify _ 2 [2, 2, 3, 11, 19, 19, 266942729] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr19 (primes_cons pr19 (primes_cons pr266942729 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr18433 : Nat.Prime 18433 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr17387 : Nat.Prime 17387 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr104323 : Nat.Prime 104323 :=
  certify _ 5 [2, 3, 17387] (primes_cons pr2 (primes_cons pr3 (primes_cons pr17387 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr19229858591 : Nat.Prime 19229858591 :=
  certify _ 11 [2, 5, 18433, 104323] (primes_cons pr2 (primes_cons pr5 (primes_cons pr18433 (primes_cons pr104323 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr38459717183 : Nat.Prime 38459717183 :=
  certify _ 5 [2, 19229858591] (primes_cons pr2 (primes_cons pr19229858591 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr17845308772913 : Nat.Prime 17845308772913 :=
  certify _ 3 [2, 2, 2, 2, 29, 38459717183] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 (primes_cons pr38459717183 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr59 : Nat.Prime 59 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr193993 : Nat.Prime 193993 :=
  certify _ 5 [2, 2, 2, 3, 59, 137] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr59 (primes_cons pr137 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11639581 : Nat.Prime 11639581 :=
  certify _ 11 [2, 2, 3, 5, 193993] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr193993 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2467 : Nat.Prime 2467 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr24671 : Nat.Prime 24671 :=
  certify _ 11 [2, 5, 2467] (primes_cons pr2 (primes_cons pr5 (primes_cons pr2467 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr29290330490803 : Nat.Prime 29290330490803 :=
  certify _ 2 [2, 3, 17, 24671, 11639581] (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr24671 (primes_cons pr11639581 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr788363 : Nat.Prime 788363 :=
  certify _ 2 [2, 43, 89, 103] (primes_cons pr2 (primes_cons pr43 (primes_cons pr89 (primes_cons pr103 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr353 : Nat.Prime 353 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr173 : Nat.Prime 173 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr732829 : Nat.Prime 732829 :=
  certify _ 2 [2, 2, 3, 173, 353] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr173 (primes_cons pr353 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr31197704522059 : Nat.Prime 31197704522059 :=
  certify _ 3 [2, 3, 3, 3, 732829, 788363] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr732829 (primes_cons pr788363 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr647 : Nat.Prime 647 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr593 : Nat.Prime 593 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3678973 : Nat.Prime 3678973 :=
  certify _ 2 [2, 2, 3, 11, 47, 593] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr47 (primes_cons pr593 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr47991518496023 : Nat.Prime 47991518496023 :=
  certify _ 5 [2, 17, 593, 647, 3678973] (primes_cons pr2 (primes_cons pr17 (primes_cons pr593 (primes_cons pr647 (primes_cons pr3678973 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr523 : Nat.Prime 523 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr233 : Nat.Prime 233 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr99259 : Nat.Prime 99259 :=
  certify _ 2 [2, 3, 71, 233] (primes_cons pr2 (primes_cons pr3 (primes_cons pr71 (primes_cons pr233 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3511 : Nat.Prime 3511 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1393993397 : Nat.Prime 1393993397 :=
  certify _ 2 [2, 2, 3511, 99259] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3511 (primes_cons pr99259 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr93319493968769 : Nat.Prime 93319493968769 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 523, 1393993397] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr523 (primes_cons pr1393993397 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12757 : Nat.Prime 12757 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1964579 : Nat.Prime 1964579 :=
  certify _ 2 [2, 7, 11, 12757] (primes_cons pr2 (primes_cons pr7 (primes_cons pr11 (primes_cons pr12757 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr877 : Nat.Prime 877 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr934883 : Nat.Prime 934883 :=
  certify _ 2 [2, 13, 41, 877] (primes_cons pr2 (primes_cons pr13 (primes_cons pr41 (primes_cons pr877 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr227744787147869 : Nat.Prime 227744787147869 :=
  certify _ 2 [2, 2, 31, 934883, 1964579] (primes_cons pr2 (primes_cons pr2 (primes_cons pr31 (primes_cons pr934883 (primes_cons pr1964579 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr163 : Nat.Prime 163 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr9743 : Nat.Prime 9743 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr887 : Nat.Prime 887 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5634610733 : Nat.Prime 5634610733 :=
  certify _ 2 [2, 2, 163, 887, 9743] (primes_cons pr2 (primes_cons pr2 (primes_cons pr163 (primes_cons pr887 (primes_cons pr9743 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr83 : Nat.Prime 83 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr307728630572063 : Nat.Prime 307728630572063 :=
  certify _ 5 [2, 7, 47, 83, 5634610733] (primes_cons pr2 (primes_cons pr7 (primes_cons pr47 (primes_cons pr83 (primes_cons pr5634610733 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr653 : Nat.Prime 653 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr241 : Nat.Prime 241 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr16529 : Nat.Prime 16529 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr662296195691371 : Nat.Prime 662296195691371 :=
  certify _ 10 [2, 3, 3, 3, 5, 23, 41, 241, 653, 16529] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr23 (primes_cons pr41 (primes_cons pr241 (primes_cons pr653 (primes_cons pr16529 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr193 : Nat.Prime 193 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2543 : Nat.Prime 2543 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr441719101 : Nat.Prime 441719101 :=
  certify _ 7 [2, 2, 3, 3, 5, 5, 193, 2543] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr193 (primes_cons pr2543 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1224993079657241 : Nat.Prime 1224993079657241 :=
  certify _ 3 [2, 2, 2, 5, 19, 41, 89, 441719101] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr19 (primes_cons pr41 (primes_cons pr89 (primes_cons pr441719101 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr907 : Nat.Prime 907 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr79817 : Nat.Prime 79817 :=
  certify _ 3 [2, 2, 2, 11, 907] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr907 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr251 : Nat.Prime 251 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr50987137 : Nat.Prime 50987137 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 23, 23, 251] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr23 (primes_cons pr23 (primes_cons pr251 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8139280627859 : Nat.Prime 8139280627859 :=
  certify _ 2 [2, 79817, 50987137] (primes_cons pr2 (primes_cons pr79817 (primes_cons pr50987137 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1318563461713159 : Nat.Prime 1318563461713159 :=
  certify _ 3 [2, 3, 3, 3, 3, 8139280627859] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr8139280627859 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13649 : Nat.Prime 13649 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr27299 : Nat.Prime 27299 :=
  certify _ 2 [2, 13649] (primes_cons pr2 (primes_cons pr13649 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr14591 : Nat.Prime 14591 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1166280107953 : Nat.Prime 1166280107953 :=
  certify _ 5 [2, 2, 2, 2, 3, 61, 14591, 27299] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr61 (primes_cons pr14591 (primes_cons pr27299 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr227 : Nat.Prime 227 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1588473507031987 : Nat.Prime 1588473507031987 :=
  certify _ 2 [2, 3, 227, 1166280107953] (primes_cons pr2 (primes_cons pr3 (primes_cons pr227 (primes_cons pr1166280107953 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11731 : Nat.Prime 11731 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr891557 : Nat.Prime 891557 :=
  certify _ 2 [2, 2, 19, 11731] (primes_cons pr2 (primes_cons pr2 (primes_cons pr19 (primes_cons pr11731 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3719 : Nat.Prime 3719 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2477 : Nat.Prime 2477 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3860105345303771 : Nat.Prime 3860105345303771 :=
  certify _ 2 [2, 5, 47, 2477, 3719, 891557] (primes_cons pr2 (primes_cons pr5 (primes_cons pr47 (primes_cons pr2477 (primes_cons pr3719 (primes_cons pr891557 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7451 : Nat.Prime 7451 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr89413 : Nat.Prime 89413 :=
  certify _ 2 [2, 2, 3, 7451] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7451 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8059 : Nat.Prime 8059 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr34587809617 : Nat.Prime 34587809617 :=
  certify _ 5 [2, 2, 2, 2, 3, 8059, 89413] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr8059 (primes_cons pr89413 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3389 : Nat.Prime 3389 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5157595818848573 : Nat.Prime 5157595818848573 :=
  certify _ 2 [2, 2, 11, 3389, 34587809617] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr3389 (primes_cons pr34587809617 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1621 : Nat.Prime 1621 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr13921 : Nat.Prime 13921 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1642679 : Nat.Prime 1642679 :=
  certify _ 11 [2, 59, 13921] (primes_cons pr2 (primes_cons pr59 (primes_cons pr13921 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr801627353 : Nat.Prime 801627353 :=
  certify _ 3 [2, 2, 2, 61, 1642679] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr61 (primes_cons pr1642679 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6473799813159167 : Nat.Prime 6473799813159167 :=
  certify _ 10 [2, 47, 53, 1621, 801627353] (primes_cons pr2 (primes_cons pr47 (primes_cons pr53 (primes_cons pr1621 (primes_cons pr801627353 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr57163 : Nat.Prime 57163 :=
  certify _ 2 [2, 3, 7, 1361] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr1361 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6859561 : Nat.Prime 6859561 :=
  certify _ 17 [2, 2, 2, 3, 5, 57163] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr57163 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr123472099 : Nat.Prime 123472099 :=
  certify _ 2 [2, 3, 3, 6859561] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr6859561 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr79 : Nat.Prime 79 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr8716224151137539 : Nat.Prime 8716224151137539 :=
  certify _ 2 [2, 7, 79, 83, 769, 123472099] (primes_cons pr2 (primes_cons pr7 (primes_cons pr79 (primes_cons pr83 (primes_cons pr769 (primes_cons pr123472099 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16057 : Nat.Prime 16057 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1753 : Nat.Prime 1753 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr42073 : Nat.Prime 42073 :=
  certify _ 5 [2, 2, 2, 3, 1753] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr1753 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr199 : Nat.Prime 199 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr33490109 : Nat.Prime 33490109 :=
  certify _ 2 [2, 2, 199, 42073] (primes_cons pr2 (primes_cons pr2 (primes_cons pr199 (primes_cons pr42073 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8853527199026833 : Nat.Prime 8853527199026833 :=
  certify _ 5 [2, 2, 2, 2, 3, 7, 7, 7, 16057, 33490109] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr7 (primes_cons pr16057 (primes_cons pr33490109 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr313 : Nat.Prime 313 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4808933 : Nat.Prime 4808933 :=
  certify _ 2 [2, 2, 23, 167, 313] (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr167 (primes_cons pr313 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr240446651 : Nat.Prime 240446651 :=
  certify _ 2 [2, 5, 5, 4808933] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr4808933 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr88003474267 : Nat.Prime 88003474267 :=
  certify _ 2 [2, 3, 61, 240446651] (primes_cons pr2 (primes_cons pr3 (primes_cons pr61 (primes_cons pr240446651 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12216290283847873 : Nat.Prime 12216290283847873 :=
  certify _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 241, 88003474267] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr241 (primes_cons pr88003474267 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2251 : Nat.Prime 2251 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr113 : Nat.Prime 113 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25301 : Nat.Prime 25301 :=
  certify _ 3 [2, 2, 5, 5, 11, 23] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr23 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2777 : Nat.Prime 2777 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr68663330567300543 : Nat.Prime 68663330567300543 :=
  certify _ 5 [2, 17, 113, 113, 2251, 2777, 25301] (primes_cons pr2 (primes_cons pr17 (primes_cons pr113 (primes_cons pr113 (primes_cons pr2251 (primes_cons pr2777 (primes_cons pr25301 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr224473 : Nat.Prime 224473 :=
  certify _ 10 [2, 2, 2, 3, 47, 199] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr47 (primes_cons pr199 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3591569 : Nat.Prime 3591569 :=
  certify _ 3 [2, 2, 2, 2, 224473] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr224473 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7183139 : Nat.Prime 7183139 :=
  certify _ 2 [2, 3591569] (primes_cons pr2 (primes_cons pr3591569 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1637 : Nat.Prime 1637 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1087 : Nat.Prime 1087 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1354872285721547 : Nat.Prime 1354872285721547 :=
  certify _ 2 [2, 53, 1087, 1637, 7183139] (primes_cons pr2 (primes_cons pr53 (primes_cons pr1087 (primes_cons pr1637 (primes_cons pr7183139 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr132777484000711607 : Nat.Prime 132777484000711607 :=
  certify _ 5 [2, 7, 7, 1354872285721547] (primes_cons pr2 (primes_cons pr7 (primes_cons pr7 (primes_cons pr1354872285721547 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2677 : Nat.Prime 2677 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr31481521 : Nat.Prime 31481521 :=
  certify _ 13 [2, 2, 2, 2, 3, 5, 7, 7, 2677] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr7 (primes_cons pr2677 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2974625956249 : Nat.Prime 2974625956249 :=
  certify _ 7 [2, 2, 2, 3, 31, 127, 31481521] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr31 (primes_cons pr127 (primes_cons pr31481521 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr58790507399305237 : Nat.Prime 58790507399305237 :=
  certify _ 5 [2, 2, 3, 3, 3, 3, 61, 2974625956249] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr61 (primes_cons pr2974625956249 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr235162029597220949 : Nat.Prime 235162029597220949 :=
  certify _ 2 [2, 2, 58790507399305237] (primes_cons pr2 (primes_cons pr2 (primes_cons pr58790507399305237 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr349 : Nat.Prime 349 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr83761 : Nat.Prime 83761 :=
  certify _ 11 [2, 2, 2, 2, 3, 5, 349] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr349 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1907 : Nat.Prime 1907 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr6199 : Nat.Prime 6199 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1980360150347 : Nat.Prime 1980360150347 :=
  certify _ 2 [2, 1907, 6199, 83761] (primes_cons pr2 (primes_cons pr1907 (primes_cons pr6199 (primes_cons pr83761 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7349 : Nat.Prime 7349 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr436610002347003091 : Nat.Prime 436610002347003091 :=
  certify _ 2 [2, 3, 5, 7349, 1980360150347] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7349 (primes_cons pr1980360150347 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr317 : Nat.Prime 317 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4637 : Nat.Prime 4637 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1275898373 : Nat.Prime 1275898373 :=
  certify _ 2 [2, 2, 7, 31, 317, 4637] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr31 (primes_cons pr317 (primes_cons pr4637 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr719606682373 : Nat.Prime 719606682373 :=
  certify _ 2 [2, 2, 3, 47, 1275898373] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr47 (primes_cons pr1275898373 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1223 : Nat.Prime 1223 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr572051332152416351 : Nat.Prime 572051332152416351 :=
  certify _ 11 [2, 5, 5, 13, 1223, 719606682373] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr13 (primes_cons pr1223 (primes_cons pr719606682373 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1319 : Nat.Prime 1319 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr359 : Nat.Prime 359 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr50261 : Nat.Prime 50261 :=
  certify _ 3 [2, 2, 5, 7, 359] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr359 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5701 : Nat.Prime 5701 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr205237 : Nat.Prime 205237 :=
  certify _ 5 [2, 2, 3, 3, 5701] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5701 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1231423 : Nat.Prime 1231423 :=
  certify _ 3 [2, 3, 205237] (primes_cons pr2 (primes_cons pr3 (primes_cons pr205237 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr675948359488611961 : Nat.Prime 675948359488611961 :=
  certify _ 7 [2, 2, 2, 3, 3, 5, 23, 1319, 50261, 1231423] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr23 (primes_cons pr1319 (primes_cons pr50261 (primes_cons pr1231423 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15817 : Nat.Prime 15817 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr659 : Nat.Prime 659 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2137 : Nat.Prime 2137 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1665042212772251 : Nat.Prime 1665042212772251 :=
  certify _ 10 [2, 5, 5, 5, 13, 23, 659, 2137, 15817] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 (primes_cons pr13 (primes_cons pr23 (primes_cons pr659 (primes_cons pr2137 (primes_cons pr15817 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr211 : Nat.Prime 211 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2107943441369669767 : Nat.Prime 2107943441369669767 :=
  certify _ 3 [2, 3, 211, 1665042212772251] (primes_cons pr2 (primes_cons pr3 (primes_cons pr211 (primes_cons pr1665042212772251 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr197 : Nat.Prime 197 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr22853 : Nat.Prime 22853 :=
  certify _ 2 [2, 2, 29, 197] (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 (primes_cons pr197 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1291 : Nat.Prime 1291 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1427 : Nat.Prime 1427 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2303179 : Nat.Prime 2303179 :=
  certify _ 2 [2, 3, 269, 1427] (primes_cons pr2 (primes_cons pr3 (primes_cons pr269 (primes_cons pr1427 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5868500093 : Nat.Prime 5868500093 :=
  certify _ 3 [2, 2, 7, 7, 13, 2303179] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr7 (primes_cons pr13 (primes_cons pr2303179 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3116514004547395303 : Nat.Prime 3116514004547395303 :=
  certify _ 3 [2, 3, 3, 1291, 22853, 5868500093] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr1291 (primes_cons pr22853 (primes_cons pr5868500093 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr18211 : Nat.Prime 18211 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr11447 : Nat.Prime 11447 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr10301 : Nat.Prime 10301 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2369231 : Nat.Prime 2369231 :=
  certify _ 7 [2, 5, 23, 10301] (primes_cons pr2 (primes_cons pr5 (primes_cons pr23 (primes_cons pr10301 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2087 : Nat.Prime 2087 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr113201331210719 : Nat.Prime 113201331210719 :=
  certify _ 11 [2, 2087, 11447, 2369231] (primes_cons pr2 (primes_cons pr2087 (primes_cons pr11447 (primes_cons pr2369231 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4123018885356807419 : Nat.Prime 4123018885356807419 :=
  certify _ 2 [2, 18211, 113201331210719] (primes_cons pr2 (primes_cons pr18211 (primes_cons pr113201331210719 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr18773 : Nat.Prime 18773 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr14455211 : Nat.Prime 14455211 :=
  certify _ 2 [2, 5, 7, 11, 18773] (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr18773 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1052512823333 : Nat.Prime 1052512823333 :=
  certify _ 2 [2, 2, 109, 167, 14455211] (primes_cons pr2 (primes_cons pr2 (primes_cons pr109 (primes_cons pr167 (primes_cons pr14455211 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7359666446796949177 : Nat.Prime 7359666446796949177 :=
  certify _ 5 [2, 2, 2, 3, 47, 6199, 1052512823333] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr47 (primes_cons pr6199 (primes_cons pr1052512823333 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr509 : Nat.Prime 509 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr21379 : Nat.Prime 21379 :=
  certify _ 2 [2, 3, 7, 509] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr509 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr661 : Nat.Prime 661 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr28234774963 : Nat.Prime 28234774963 :=
  certify _ 2 [2, 3, 3, 3, 37, 661, 21379] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr37 (primes_cons pr661 (primes_cons pr21379 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr33013 : Nat.Prime 33013 :=
  certify _ 5 [2, 2, 3, 3, 7, 131] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr131 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr396157 : Nat.Prime 396157 :=
  certify _ 2 [2, 2, 3, 33013] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr33013 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9239143493384199767 : Nat.Prime 9239143493384199767 :=
  certify _ 5 [2, 7, 59, 396157, 28234774963] (primes_cons pr2 (primes_cons pr7 (primes_cons pr59 (primes_cons pr396157 (primes_cons pr28234774963 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8243 : Nat.Prime 8243 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr508593101 : Nat.Prime 508593101 :=
  certify _ 2 [2, 2, 5, 5, 617, 8243] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr617 (primes_cons pr8243 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr421 : Nat.Prime 421 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr428235391043 : Nat.Prime 428235391043 :=
  certify _ 2 [2, 421, 508593101] (primes_cons pr2 (primes_cons pr421 (primes_cons pr508593101 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9431 : Nat.Prime 9431 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1773029 : Nat.Prime 1773029 :=
  certify _ 2 [2, 2, 47, 9431] (primes_cons pr2 (primes_cons pr2 (primes_cons pr47 (primes_cons pr9431 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12148380274329267953 : Nat.Prime 12148380274329267953 :=
  certify _ 3 [2, 2, 2, 2, 1773029, 428235391043] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr1773029 (primes_cons pr428235391043 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1811 : Nat.Prime 1811 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr18128111 : Nat.Prime 18128111 :=
  certify _ 7 [2, 5, 7, 11, 13, 1811] (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr13 (primes_cons pr1811 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr471330887 : Nat.Prime 471330887 :=
  certify _ 5 [2, 13, 18128111] (primes_cons pr2 (primes_cons pr13 (primes_cons pr18128111 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr55949 : Nat.Prime 55949 :=
  certify _ 2 [2, 2, 71, 197] (primes_cons pr2 (primes_cons pr2 (primes_cons pr71 (primes_cons pr197 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2126063 : Nat.Prime 2126063 :=
  certify _ 5 [2, 19, 55949] (primes_cons pr2 (primes_cons pr19 (primes_cons pr55949 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12024949915294573 : Nat.Prime 12024949915294573 :=
  certify _ 5 [2, 2, 3, 2126063, 471330887] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr2126063 (primes_cons pr471330887 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr24891646324659766111 : Nat.Prime 24891646324659766111 :=
  certify _ 3 [2, 3, 3, 5, 23, 12024949915294573] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr23 (primes_cons pr12024949915294573 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr641 : Nat.Prime 641 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2293 : Nat.Prime 2293 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr8818879 : Nat.Prime 8818879 :=
  certify _ 6 [2, 3, 641, 2293] (primes_cons pr2 (primes_cons pr3 (primes_cons pr641 (primes_cons pr2293 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1023501458983 : Nat.Prime 1023501458983 :=
  certify _ 3 [2, 3, 23, 29, 29, 8818879] (primes_cons pr2 (primes_cons pr3 (primes_cons pr23 (primes_cons pr29 (primes_cons pr29 (primes_cons pr8818879 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr45181 : Nat.Prime 45181 :=
  certify _ 2 [2, 2, 3, 3, 5, 251] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr251 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr34312172008386704867 : Nat.Prime 34312172008386704867 :=
  certify _ 2 [2, 7, 53, 45181, 1023501458983] (primes_cons pr2 (primes_cons pr7 (primes_cons pr53 (primes_cons pr45181 (primes_cons pr1023501458983 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr577 : Nat.Prime 577 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr919 : Nat.Prime 919 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr223 : Nat.Prime 223 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2763470927131 : Nat.Prime 2763470927131 :=
  certify _ 2 [2, 3, 5, 19, 41, 223, 577, 919] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr19 (primes_cons pr41 (primes_cons pr223 (primes_cons pr577 (primes_cons pr919 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3526099 : Nat.Prime 3526099 :=
  certify _ 2 [2, 3, 359, 1637] (primes_cons pr2 (primes_cons pr3 (primes_cons pr359 (primes_cons pr1637 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr38977088290742767877 : Nat.Prime 38977088290742767877 :=
  certify _ 2 [2, 2, 3526099, 2763470927131] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3526099 (primes_cons pr2763470927131 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1801 : Nat.Prime 1801 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr6037 : Nat.Prime 6037 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr431 : Nat.Prime 431 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr270602489 : Nat.Prime 270602489 :=
  certify _ 6 [2, 2, 2, 13, 431, 6037] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr431 (primes_cons pr6037 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr38988406615121 : Nat.Prime 38988406615121 :=
  certify _ 3 [2, 2, 2, 2, 5, 1801, 270602489] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr1801 (primes_cons pr270602489 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2521 : Nat.Prime 2521 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr267227 : Nat.Prime 267227 :=
  certify _ 2 [2, 53, 2521] (primes_cons pr2 (primes_cons pr53 (primes_cons pr2521 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr41675019738155757869 : Nat.Prime 41675019738155757869 :=
  certify _ 2 [2, 2, 267227, 38988406615121] (primes_cons pr2 (primes_cons pr2 (primes_cons pr267227 (primes_cons pr38988406615121 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5023 : Nat.Prime 5023 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2063 : Nat.Prime 2063 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr124349389 : Nat.Prime 124349389 :=
  certify _ 2 [2, 2, 3, 2063, 5023] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr2063 (primes_cons pr5023 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr497397557 : Nat.Prime 497397557 :=
  certify _ 2 [2, 2, 124349389] (primes_cons pr2 (primes_cons pr2 (primes_cons pr124349389 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2557 : Nat.Prime 2557 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr602854792240027 : Nat.Prime 602854792240027 :=
  certify _ 2 [2, 3, 79, 2557, 497397557] (primes_cons pr2 (primes_cons pr3 (primes_cons pr79 (primes_cons pr2557 (primes_cons pr497397557 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr541 : Nat.Prime 541 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr54792266357111573977 : Nat.Prime 54792266357111573977 :=
  certify _ 10 [2, 2, 2, 3, 7, 541, 602854792240027] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr541 (primes_cons pr602854792240027 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr821 : Nat.Prime 821 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr193757 : Nat.Prime 193757 :=
  certify _ 2 [2, 2, 59, 821] (primes_cons pr2 (primes_cons pr2 (primes_cons pr59 (primes_cons pr821 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr45339139 : Nat.Prime 45339139 :=
  certify _ 2 [2, 3, 3, 13, 193757] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr13 (primes_cons pr193757 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13421 : Nat.Prime 13421 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr80527 : Nat.Prime 80527 :=
  certify _ 3 [2, 3, 13421] (primes_cons pr2 (primes_cons pr3 (primes_cons pr13421 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr53147821 : Nat.Prime 53147821 :=
  certify _ 2 [2, 2, 3, 5, 11, 80527] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 (primes_cons pr80527 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr256066201579 : Nat.Prime 256066201579 :=
  certify _ 2 [2, 3, 11, 73, 53147821] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr73 (primes_cons pr53147821 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr116098211065923004811 : Nat.Prime 116098211065923004811 :=
  certify _ 2 [2, 5, 45339139, 256066201579] (primes_cons pr2 (primes_cons pr5 (primes_cons pr45339139 (primes_cons pr256066201579 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr70951 : Nat.Prime 70951 :=
  certify _ 6 [2, 3, 5, 5, 11, 43] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr43 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr24974753 : Nat.Prime 24974753 :=
  certify _ 3 [2, 2, 2, 2, 2, 11, 70951] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr70951 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr46441 : Nat.Prime 46441 :=
  certify _ 7 [2, 2, 2, 3, 3, 3, 5, 43] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr43 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3808163 : Nat.Prime 3808163 :=
  certify _ 2 [2, 41, 46441] (primes_cons pr2 (primes_cons pr41 (primes_cons pr46441 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr22961 : Nat.Prime 22961 :=
  certify _ 6 [2, 2, 2, 2, 5, 7, 41] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr41 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr413299 : Nat.Prime 413299 :=
  certify _ 10 [2, 3, 3, 22961] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr22961 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr235848074932029119767 : Nat.Prime 235848074932029119767 :=
  certify _ 5 [2, 3, 413299, 3808163, 24974753] (primes_cons pr2 (primes_cons pr3 (primes_cons pr413299 (primes_cons pr3808163 (primes_cons pr24974753 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr139 : Nat.Prime 139 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2321023 : Nat.Prime 2321023 :=
  certify _ 3 [2, 3, 11, 11, 23, 139] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr11 (primes_cons pr23 (primes_cons pr139 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr149 : Nat.Prime 149 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr338231 : Nat.Prime 338231 :=
  certify _ 22 [2, 5, 149, 227] (primes_cons pr2 (primes_cons pr5 (primes_cons pr149 (primes_cons pr227 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1570083860627 : Nat.Prime 1570083860627 :=
  certify _ 2 [2, 338231, 2321023] (primes_cons pr2 (primes_cons pr338231 (primes_cons pr2321023 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr433 : Nat.Prime 433 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr259801 : Nat.Prime 259801 :=
  certify _ 7 [2, 2, 2, 3, 5, 5, 433] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr433 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr413620088073801800179 : Nat.Prime 413620088073801800179 :=
  certify _ 2 [2, 3, 13, 13, 259801, 1570083860627] (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr13 (primes_cons pr259801 (primes_cons pr1570083860627 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7937 : Nat.Prime 7937 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr47623 : Nat.Prime 47623 :=
  certify _ 3 [2, 3, 7937] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7937 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr571477 : Nat.Prime 571477 :=
  certify _ 2 [2, 2, 3, 47623] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr47623 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr137154481 : Nat.Prime 137154481 :=
  certify _ 11 [2, 2, 2, 2, 3, 5, 571477] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr571477 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4241 : Nat.Prime 4241 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25447 : Nat.Prime 25447 :=
  certify _ 3 [2, 3, 4241] (primes_cons pr2 (primes_cons pr3 (primes_cons pr4241 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6056387 : Nat.Prime 6056387 :=
  certify _ 2 [2, 7, 17, 25447] (primes_cons pr2 (primes_cons pr7 (primes_cons pr17 (primes_cons pr25447 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr448172639 : Nat.Prime 448172639 :=
  certify _ 13 [2, 37, 6056387] (primes_cons pr2 (primes_cons pr37 (primes_cons pr6056387 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr517445079826349032063 : Nat.Prime 517445079826349032063 :=
  certify _ 5 [2, 3, 23, 61, 137154481, 448172639] (primes_cons pr2 (primes_cons pr3 (primes_cons pr23 (primes_cons pr61 (primes_cons pr137154481 (primes_cons pr448172639 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2657 : Nat.Prime 2657 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr21737 : Nat.Prime 21737 :=
  certify _ 6 [2, 2, 2, 11, 13, 19] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr13 (primes_cons pr19 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9173 : Nat.Prime 9173 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr28447 : Nat.Prime 28447 :=
  certify _ 3 [2, 3, 11, 431] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr431 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr922368877494083495159 : Nat.Prime 922368877494083495159 :=
  certify _ 13 [2, 71, 431, 2657, 9173, 21737, 28447] (primes_cons pr2 (primes_cons pr71 (primes_cons pr431 (primes_cons pr2657 (primes_cons pr9173 (primes_cons pr21737 (primes_cons pr28447 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10313 : Nat.Prime 10313 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3637 : Nat.Prime 3637 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr6284737 : Nat.Prime 6284737 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3637] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3637 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr37708423 : Nat.Prime 37708423 :=
  certify _ 3 [2, 3, 6284737] (primes_cons pr2 (primes_cons pr3 (primes_cons pr6284737 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr226250539 : Nat.Prime 226250539 :=
  certify _ 3 [2, 3, 37708423] (primes_cons pr2 (primes_cons pr3 (primes_cons pr37708423 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr674518469415311 : Nat.Prime 674518469415311 :=
  certify _ 11 [2, 5, 13, 17, 19, 71, 226250539] (primes_cons pr2 (primes_cons pr5 (primes_cons pr13 (primes_cons pr17 (primes_cons pr19 (primes_cons pr71 (primes_cons pr226250539 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4047110816491867 : Nat.Prime 4047110816491867 :=
  certify _ 2 [2, 3, 674518469415311] (primes_cons pr2 (primes_cons pr3 (primes_cons pr674518469415311 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1085184200112496233647 : Nat.Prime 1085184200112496233647 :=
  certify _ 5 [2, 13, 10313, 4047110816491867] (primes_cons pr2 (primes_cons pr13 (primes_cons pr10313 (primes_cons pr4047110816491867 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr30874663 : Nat.Prime 30874663 :=
  certify _ 10 [2, 3, 3, 3, 7, 13, 61, 103] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr13 (primes_cons pr61 (primes_cons pr103 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr131211328065379 : Nat.Prime 131211328065379 :=
  certify _ 10 [2, 3, 11, 19, 3389, 30874663] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr19 (primes_cons pr3389 (primes_cons pr30874663 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3673917185830613 : Nat.Prime 3673917185830613 :=
  certify _ 11 [2, 2, 7, 131211328065379] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr131211328065379 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr749479105909445053 : Nat.Prime 749479105909445053 :=
  certify _ 5 [2, 2, 3, 17, 3673917185830613] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr3673917185830613 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr839416598618578459361 : Nat.Prime 839416598618578459361 :=
  certify _ 3 [2, 2, 2, 2, 2, 5, 7, 749479105909445053] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr749479105909445053 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1678833197237156918723 : Nat.Prime 1678833197237156918723 :=
  certify _ 2 [2, 839416598618578459361] (primes_cons pr2 (primes_cons pr839416598618578459361 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4001 : Nat.Prime 4001 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr293 : Nat.Prime 293 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1409 : Nat.Prime 1409 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr599 : Nat.Prime 599 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr571 : Nat.Prime 571 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr22168267607 : Nat.Prime 22168267607 :=
  certify _ 5 [2, 23, 571, 599, 1409] (primes_cons pr2 (primes_cons pr23 (primes_cons pr571 (primes_cons pr599 (primes_cons pr1409 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2584945034754368663269 : Nat.Prime 2584945034754368663269 :=
  certify _ 2 [2, 2, 3, 3, 3, 3, 293, 307, 4001, 22168267607] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr293 (primes_cons pr307 (primes_cons pr4001 (primes_cons pr22168267607 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr31177 : Nat.Prime 31177 :=
  certify _ 7 [2, 2, 2, 3, 3, 433] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr433 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr498833 : Nat.Prime 498833 :=
  certify _ 3 [2, 2, 2, 2, 31177] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr31177 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3457 : Nat.Prime 3457 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr532379 : Nat.Prime 532379 :=
  certify _ 2 [2, 7, 11, 3457] (primes_cons pr2 (primes_cons pr7 (primes_cons pr11 (primes_cons pr3457 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1567 : Nat.Prime 1567 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5005427359 : Nat.Prime 5005427359 :=
  certify _ 3 [2, 3, 1567, 532379] (primes_cons pr2 (primes_cons pr3 (primes_cons pr1567 (primes_cons pr532379 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1593004556602565987 : Nat.Prime 1593004556602565987 :=
  certify _ 2 [2, 11, 29, 498833, 5005427359] (primes_cons pr2 (primes_cons pr11 (primes_cons pr29 (primes_cons pr498833 (primes_cons pr5005427359 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr567109622150513491373 : Nat.Prime 567109622150513491373 :=
  certify _ 2 [2, 2, 89, 1593004556602565987] (primes_cons pr2 (primes_cons pr2 (primes_cons pr89 (primes_cons pr1593004556602565987 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3402657732903080948239 : Nat.Prime 3402657732903080948239 :=
  certify _ 3 [2, 3, 567109622150513491373] (primes_cons pr2 (primes_cons pr3 (primes_cons pr567109622150513491373 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11882719 : Nat.Prime 11882719 :=
  certify _ 3 [2, 3, 3, 59, 67, 167] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr59 (primes_cons pr67 (primes_cons pr167 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr332716133 : Nat.Prime 332716133 :=
  certify _ 2 [2, 2, 7, 11882719] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr11882719 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr31817643798791 : Nat.Prime 31817643798791 :=
  certify _ 11 [2, 5, 73, 131, 332716133] (primes_cons pr2 (primes_cons pr5 (primes_cons pr73 (primes_cons pr131 (primes_cons pr332716133 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr17604065960995084481 : Nat.Prime 17604065960995084481 :=
  certify _ 6 [2, 2, 2, 2, 2, 2, 5, 7, 13, 19, 31817643798791] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr19 (primes_cons pr31817643798791 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13519922658044224881409 : Nat.Prime 13519922658044224881409 :=
  certify _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 17604065960995084481] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17604065960995084481 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr808391 : Nat.Prime 808391 :=
  certify _ 11 [2, 5, 11, 7349] (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 (primes_cons pr7349 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4850347 : Nat.Prime 4850347 :=
  certify _ 2 [2, 3, 808391] (primes_cons pr2 (primes_cons pr3 (primes_cons pr808391 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr29102083 : Nat.Prime 29102083 :=
  certify _ 2 [2, 3, 4850347] (primes_cons pr2 (primes_cons pr3 (primes_cons pr4850347 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr291020831 : Nat.Prime 291020831 :=
  certify _ 17 [2, 5, 29102083] (primes_cons pr2 (primes_cons pr5 (primes_cons pr29102083 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr26191874791 : Nat.Prime 26191874791 :=
  certify _ 3 [2, 3, 3, 5, 291020831] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr291020831 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr59183 : Nat.Prime 59183 :=
  certify _ 5 [2, 127, 233] (primes_cons pr2 (primes_cons pr127 (primes_cons pr233 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5413 : Nat.Prime 5413 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr32479 : Nat.Prime 32479 :=
  certify _ 6 [2, 3, 5413] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5413 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr20037765192130798471427 : Nat.Prime 20037765192130798471427 :=
  certify _ 2 [2, 199, 32479, 59183, 26191874791] (primes_cons pr2 (primes_cons pr199 (primes_cons pr32479 (primes_cons pr59183 (primes_cons pr26191874791 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr576551 : Nat.Prime 576551 :=
  certify _ 29 [2, 5, 5, 13, 887] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr13 (primes_cons pr887 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr14747 : Nat.Prime 14747 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr205332901967551 : Nat.Prime 205332901967551 :=
  certify _ 12 [2, 3, 5, 5, 7, 23, 14747, 576551] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr23 (primes_cons pr14747 (primes_cons pr576551 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7619150009599792762729 : Nat.Prime 7619150009599792762729 :=
  certify _ 13 [2, 2, 2, 3, 7, 7, 139, 227, 205332901967551] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr139 (primes_cons pr227 (primes_cons pr205332901967551 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr30476600038399171050917 : Nat.Prime 30476600038399171050917 :=
  certify _ 2 [2, 2, 7619150009599792762729] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7619150009599792762729 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15139 : Nat.Prime 15139 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5380216085869 : Nat.Prime 5380216085869 :=
  certify _ 2 [2, 2, 3, 13, 23, 37, 2677, 15139] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr23 (primes_cons pr37 (primes_cons pr2677 (primes_cons pr15139 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3733 : Nat.Prime 3733 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr642077 : Nat.Prime 642077 :=
  certify _ 2 [2, 2, 43, 3733] (primes_cons pr2 (primes_cons pr2 (primes_cons pr43 (primes_cons pr3733 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr59279443144633310107081 : Nat.Prime 59279443144633310107081 :=
  certify _ 38 [2, 2, 2, 3, 5, 11, 13, 642077, 5380216085869] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 (primes_cons pr13 (primes_cons pr642077 (primes_cons pr5380216085869 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr97 : Nat.Prime 97 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr22469 : Nat.Prime 22469 :=
  certify _ 2 [2, 2, 41, 137] (primes_cons pr2 (primes_cons pr2 (primes_cons pr41 (primes_cons pr137 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr44939 : Nat.Prime 44939 :=
  certify _ 2 [2, 22469] (primes_cons pr2 (primes_cons pr22469 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr61027163 : Nat.Prime 61027163 :=
  certify _ 2 [2, 7, 97, 44939] (primes_cons pr2 (primes_cons pr7 (primes_cons pr97 (primes_cons pr44939 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1464651913 : Nat.Prime 1464651913 :=
  certify _ 5 [2, 2, 2, 3, 61027163] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr61027163 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8951 : Nat.Prime 8951 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2767 : Nat.Prime 2767 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr94079 : Nat.Prime 94079 :=
  certify _ 13 [2, 17, 2767] (primes_cons pr2 (primes_cons pr17 (primes_cons pr2767 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr64350037 : Nat.Prime 64350037 :=
  certify _ 2 [2, 2, 3, 3, 19, 94079] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr19 (primes_cons pr94079 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr386100223 : Nat.Prime 386100223 :=
  certify _ 5 [2, 3, 64350037] (primes_cons pr2 (primes_cons pr3 (primes_cons pr64350037 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr101236245059179644752981 : Nat.Prime 101236245059179644752981 :=
  certify _ 2 [2, 2, 5, 8951, 386100223, 1464651913] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr8951 (primes_cons pr386100223 (primes_cons pr1464651913 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1721 : Nat.Prime 1721 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr54941 : Nat.Prime 54941 :=
  certify _ 2 [2, 2, 5, 41, 67] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr41 (primes_cons pr67 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2307523 : Nat.Prime 2307523 :=
  certify _ 12 [2, 3, 7, 54941] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr54941 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4801 : Nat.Prime 4801 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr66056421289 : Nat.Prime 66056421289 :=
  certify _ 7 [2, 2, 2, 3, 11, 13, 19, 211, 4801] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr13 (primes_cons pr19 (primes_cons pr211 (primes_cons pr4801 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7398319184369 : Nat.Prime 7398319184369 :=
  certify _ 6 [2, 2, 2, 2, 7, 66056421289] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr66056421289 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr117522213920113321782509 : Nat.Prime 117522213920113321782509 :=
  certify _ 2 [2, 2, 1721, 2307523, 7398319184369] (primes_cons pr2 (primes_cons pr2 (primes_cons pr1721 (primes_cons pr2307523 (primes_cons pr7398319184369 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9203 : Nat.Prime 9203 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr16804679 : Nat.Prime 16804679 :=
  certify _ 11 [2, 11, 83, 9203] (primes_cons pr2 (primes_cons pr11 (primes_cons pr83 (primes_cons pr9203 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr235265507 : Nat.Prime 235265507 :=
  certify _ 2 [2, 7, 16804679] (primes_cons pr2 (primes_cons pr7 (primes_cons pr16804679 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr18413 : Nat.Prime 18413 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr116533 : Nat.Prime 116533 :=
  certify _ 2 [2, 2, 3, 3, 3, 13, 83] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr13 (primes_cons pr83 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12076124142013 : Nat.Prime 12076124142013 :=
  certify _ 2 [2, 2, 3, 7, 67, 18413, 116533] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr67 (primes_cons pr18413 (primes_cons pr116533 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr119326009692356394714823 : Nat.Prime 119326009692356394714823 :=
  certify _ 3 [2, 3, 7, 235265507, 12076124142013] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr235265507 (primes_cons pr12076124142013 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr163883 : Nat.Prime 163883 :=
  certify _ 2 [2, 67, 1223] (primes_cons pr2 (primes_cons pr67 (primes_cons pr1223 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12589 : Nat.Prime 12589 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3221 : Nat.Prime 3221 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2280469 : Nat.Prime 2280469 :=
  certify _ 2 [2, 2, 3, 59, 3221] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr59 (primes_cons pr3221 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr219280472281628107679639 : Nat.Prime 219280472281628107679639 :=
  certify _ 7 [2, 179, 211, 617, 12589, 163883, 2280469] (primes_cons pr2 (primes_cons pr179 (primes_cons pr211 (primes_cons pr617 (primes_cons pr12589 (primes_cons pr163883 (primes_cons pr2280469 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1483 : Nat.Prime 1483 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr21343337 : Nat.Prime 21343337 :=
  certify _ 3 [2, 2, 2, 7, 257, 1483] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr257 (primes_cons pr1483 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2851 : Nat.Prime 2851 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr79829 : Nat.Prime 79829 :=
  certify _ 2 [2, 2, 7, 2851] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr2851 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr638633 : Nat.Prime 638633 :=
  certify _ 3 [2, 2, 2, 79829] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr79829 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1277267 : Nat.Prime 1277267 :=
  certify _ 2 [2, 638633] (primes_cons pr2 (primes_cons pr638633 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1151 : Nat.Prime 1151 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr492629 : Nat.Prime 492629 :=
  certify _ 2 [2, 2, 107, 1151] (primes_cons pr2 (primes_cons pr2 (primes_cons pr107 (primes_cons pr1151 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5262785749983253 : Nat.Prime 5262785749983253 :=
  certify _ 2 [2, 2, 3, 17, 41, 492629, 1277267] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr41 (primes_cons pr492629 (primes_cons pr1277267 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr224650819641380626270523 : Nat.Prime 224650819641380626270523 :=
  certify _ 2 [2, 21343337, 5262785749983253] (primes_cons pr2 (primes_cons pr21343337 (primes_cons pr5262785749983253 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr92233 : Nat.Prime 92233 :=
  certify _ 5 [2, 2, 2, 3, 3, 3, 7, 61] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr61 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr48247 : Nat.Prime 48247 :=
  certify _ 3 [2, 3, 11, 17, 43] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr17 (primes_cons pr43 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr160662511 : Nat.Prime 160662511 :=
  certify _ 7 [2, 3, 3, 5, 37, 48247] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr37 (primes_cons pr48247 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr33739127311 : Nat.Prime 33739127311 :=
  certify _ 6 [2, 3, 5, 7, 160662511] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr160662511 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr281529529255193160781291 : Nat.Prime 281529529255193160781291 :=
  certify _ 3 [2, 3, 5, 11, 19, 47, 307, 92233, 33739127311] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 (primes_cons pr19 (primes_cons pr47 (primes_cons pr307 (primes_cons pr92233 (primes_cons pr33739127311 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr37517 : Nat.Prime 37517 :=
  certify _ 2 [2, 2, 83, 113] (primes_cons pr2 (primes_cons pr2 (primes_cons pr83 (primes_cons pr113 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5563 : Nat.Prime 5563 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr32029 : Nat.Prime 32029 :=
  certify _ 2 [2, 2, 3, 17, 157] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr157 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr159772630847 : Nat.Prime 159772630847 :=
  certify _ 7 [2, 19, 251, 523, 32029] (primes_cons pr2 (primes_cons pr19 (primes_cons pr251 (primes_cons pr523 (primes_cons pr32029 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5751814710493 : Nat.Prime 5751814710493 :=
  certify _ 2 [2, 2, 3, 3, 159772630847] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr159772630847 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr324119988313660888920811 : Nat.Prime 324119988313660888920811 :=
  certify _ 2 [2, 3, 3, 3, 5, 5563, 37517, 5751814710493] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5563 (primes_cons pr37517 (primes_cons pr5751814710493 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1481 : Nat.Prime 1481 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1663 : Nat.Prime 1663 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr106433 : Nat.Prime 106433 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 1663] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr1663 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1277197 : Nat.Prime 1277197 :=
  certify _ 2 [2, 2, 3, 106433] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr106433 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1034529571 : Nat.Prime 1034529571 :=
  certify _ 2 [2, 3, 3, 3, 3, 5, 1277197] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1277197 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1873 : Nat.Prime 1873 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4197001638122179 : Nat.Prime 4197001638122179 :=
  certify _ 2 [2, 3, 19, 19, 1873, 1034529571] (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr19 (primes_cons pr1873 (primes_cons pr1034529571 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2579 : Nat.Prime 2579 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr30949 : Nat.Prime 30949 :=
  certify _ 10 [2, 2, 3, 2579] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr2579 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr384743076954196707533903 : Nat.Prime 384743076954196707533903 :=
  certify _ 5 [2, 1481, 30949, 4197001638122179] (primes_cons pr2 (primes_cons pr1481 (primes_cons pr30949 (primes_cons pr4197001638122179 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr439 : Nat.Prime 439 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr51803 : Nat.Prime 51803 :=
  certify _ 2 [2, 59, 439] (primes_cons pr2 (primes_cons pr59 (primes_cons pr439 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8434891 : Nat.Prime 8434891 :=
  certify _ 3 [2, 3, 3, 5, 17, 37, 149] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr37 (primes_cons pr149 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15730295705029 : Nat.Prime 15730295705029 :=
  certify _ 2 [2, 2, 3, 3, 51803, 8434891] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr51803 (primes_cons pr8434891 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5737 : Nat.Prime 5737 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr428851508588558660627809 : Nat.Prime 428851508588558660627809 :=
  certify _ 14 [2, 2, 2, 2, 2, 3, 59, 839, 5737, 15730295705029] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr59 (primes_cons pr839 (primes_cons pr5737 (primes_cons pr15730295705029 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr27427 : Nat.Prime 27427 :=
  certify _ 5 [2, 3, 7, 653] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr653 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11173 : Nat.Prime 11173 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1720643 : Nat.Prime 1720643 :=
  certify _ 2 [2, 7, 11, 11173] (primes_cons pr2 (primes_cons pr7 (primes_cons pr11 (primes_cons pr11173 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3441287 : Nat.Prime 3441287 :=
  certify _ 5 [2, 1720643] (primes_cons pr2 (primes_cons pr1720643 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9679 : Nat.Prime 9679 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1916443 : Nat.Prime 1916443 :=
  certify _ 2 [2, 3, 3, 11, 9679] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr9679 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr160981213 : Nat.Prime 160981213 :=
  certify _ 2 [2, 2, 3, 7, 1916443] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr1916443 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr495600486788862036745067 : Nat.Prime 495600486788862036745067 :=
  certify _ 2 [2, 47, 347, 27427, 3441287, 160981213] (primes_cons pr2 (primes_cons pr47 (primes_cons pr347 (primes_cons pr27427 (primes_cons pr3441287 (primes_cons pr160981213 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1321 : Nat.Prime 1321 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4977529 : Nat.Prime 4977529 :=
  certify _ 13 [2, 2, 2, 3, 157, 1321] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr157 (primes_cons pr1321 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr318561857 : Nat.Prime 318561857 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 4977529] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr4977529 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr379 : Nat.Prime 379 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1523 : Nat.Prime 1523 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25397549 : Nat.Prime 25397549 :=
  certify _ 2 [2, 2, 11, 379, 1523] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr379 (primes_cons pr1523 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr120841538143 : Nat.Prime 120841538143 :=
  certify _ 3 [2, 3, 13, 61, 25397549] (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr61 (primes_cons pr25397549 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr483366152573 : Nat.Prime 483366152573 :=
  certify _ 2 [2, 2, 120841538143] (primes_cons pr2 (primes_cons pr2 (primes_cons pr120841538143 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr974398217336870116610009 : Nat.Prime 974398217336870116610009 :=
  certify _ 3 [2, 2, 2, 7, 113, 318561857, 483366152573] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr113 (primes_cons pr318561857 (primes_cons pr483366152573 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr977 : Nat.Prime 977 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr26480609 : Nat.Prime 26480609 :=
  certify _ 3 [2, 2, 2, 2, 2, 7, 11, 11, 977] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr11 (primes_cons pr11 (primes_cons pr977 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr383 : Nat.Prime 383 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr82729 : Nat.Prime 82729 :=
  certify _ 7 [2, 2, 2, 3, 3, 3, 383] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr383 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4421 : Nat.Prime 4421 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3448381 : Nat.Prime 3448381 :=
  certify _ 6 [2, 2, 3, 5, 13, 4421] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr13 (primes_cons pr4421 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr689809728209083 : Nat.Prime 689809728209083 :=
  certify _ 2 [2, 3, 13, 31, 82729, 3448381] (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr31 (primes_cons pr82729 (primes_cons pr3448381 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr23453530759108823 : Nat.Prime 23453530759108823 :=
  certify _ 5 [2, 17, 689809728209083] (primes_cons pr2 (primes_cons pr17 (primes_cons pr689809728209083 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2484255110805735721252829 : Nat.Prime 2484255110805735721252829 :=
  certify _ 2 [2, 2, 26480609, 23453530759108823] (primes_cons pr2 (primes_cons pr2 (primes_cons pr26480609 (primes_cons pr23453530759108823 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7753 : Nat.Prime 7753 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr11251 : Nat.Prime 11251 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2153 : Nat.Prime 2153 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5647 : Nat.Prime 5647 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr72947947 : Nat.Prime 72947947 :=
  certify _ 3 [2, 3, 2153, 5647] (primes_cons pr2 (primes_cons pr3 (primes_cons pr2153 (primes_cons pr5647 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13131797627153 : Nat.Prime 13131797627153 :=
  certify _ 3 [2, 2, 2, 2, 11251, 72947947] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr11251 (primes_cons pr72947947 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2963 : Nat.Prime 2963 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr213337 : Nat.Prime 213337 :=
  certify _ 10 [2, 2, 2, 3, 3, 2963] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr2963 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5907844460910617889269777 : Nat.Prime 5907844460910617889269777 :=
  certify _ 3 [2, 2, 2, 2, 17, 7753, 213337, 13131797627153] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr17 (primes_cons pr7753 (primes_cons pr213337 (primes_cons pr13131797627153 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1741 : Nat.Prime 1741 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr153033901 : Nat.Prime 153033901 :=
  certify _ 2 [2, 2, 3, 5, 5, 293, 1741] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr293 (primes_cons pr1741 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4273 : Nat.Prime 4273 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25639 : Nat.Prime 25639 :=
  certify _ 3 [2, 3, 4273] (primes_cons pr2 (primes_cons pr3 (primes_cons pr4273 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16921741 : Nat.Prime 16921741 :=
  certify _ 6 [2, 2, 3, 5, 11, 25639] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 (primes_cons pr25639 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3257 : Nat.Prime 3257 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr911 : Nat.Prime 911 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr350120987 : Nat.Prime 350120987 :=
  certify _ 2 [2, 59, 911, 3257] (primes_cons pr2 (primes_cons pr59 (primes_cons pr911 (primes_cons pr3257 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12693426492169413316475339 : Nat.Prime 12693426492169413316475339 :=
  certify _ 2 [2, 7, 16921741, 153033901, 350120987] (primes_cons pr2 (primes_cons pr7 (primes_cons pr16921741 (primes_cons pr153033901 (primes_cons pr350120987 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr389 : Nat.Prime 389 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1106317 : Nat.Prime 1106317 :=
  certify _ 14 [2, 2, 3, 3, 79, 389] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr79 (primes_cons pr389 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3023 : Nat.Prime 3023 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr163243 : Nat.Prime 163243 :=
  certify _ 3 [2, 3, 3, 3, 3023] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3023 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1632431 : Nat.Prime 1632431 :=
  certify _ 13 [2, 5, 163243] (primes_cons pr2 (primes_cons pr5 (primes_cons pr163243 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7499 : Nat.Prime 7499 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr18777497 : Nat.Prime 18777497 :=
  certify _ 3 [2, 2, 2, 313, 7499] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr313 (primes_cons pr7499 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8219 : Nat.Prime 8219 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr16723314280134459560133661 : Nat.Prime 16723314280134459560133661 :=
  certify _ 11 [2, 2, 3, 5, 8219, 1106317, 1632431, 18777497] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr8219 (primes_cons pr1106317 (primes_cons pr1632431 (primes_cons pr18777497 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8941 : Nat.Prime 8941 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr283 : Nat.Prime 283 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr71317 : Nat.Prime 71317 :=
  certify _ 2 [2, 2, 3, 3, 7, 283] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr283 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8843309 : Nat.Prime 8843309 :=
  certify _ 2 [2, 2, 31, 71317] (primes_cons pr2 (primes_cons pr2 (primes_cons pr31 (primes_cons pr71317 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3677 : Nat.Prime 3677 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr22063 : Nat.Prime 22063 :=
  certify _ 5 [2, 3, 3677] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3677 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr28990783 : Nat.Prime 28990783 :=
  certify _ 5 [2, 3, 3, 73, 22063] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr73 (primes_cons pr22063 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr19458318153784613654141029 : Nat.Prime 19458318153784613654141029 :=
  certify _ 6 [2, 2, 3, 3, 29, 47, 173, 8941, 8843309, 28990783] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr29 (primes_cons pr47 (primes_cons pr173 (primes_cons pr8941 (primes_cons pr8843309 (primes_cons pr28990783 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12527 : Nat.Prime 12527 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr32113189987 : Nat.Prime 32113189987 :=
  certify _ 2 [2, 3, 19, 113, 199, 12527] (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr113 (primes_cons pr199 (primes_cons pr12527 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr513811039793 : Nat.Prime 513811039793 :=
  certify _ 3 [2, 2, 2, 2, 32113189987] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr32113189987 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8616887 : Nat.Prime 8616887 :=
  certify _ 5 [2, 29, 29, 47, 109] (primes_cons pr2 (primes_cons pr29 (primes_cons pr29 (primes_cons pr47 (primes_cons pr109 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr39022390165518103943194777 : Nat.Prime 39022390165518103943194777 :=
  certify _ 5 [2, 2, 2, 3, 3, 163, 751, 8616887, 513811039793] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr163 (primes_cons pr751 (primes_cons pr8616887 (primes_cons pr513811039793 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3137 : Nat.Prime 3137 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4071827 : Nat.Prime 4071827 :=
  certify _ 2 [2, 11, 59, 3137] (primes_cons pr2 (primes_cons pr11 (primes_cons pr59 (primes_cons pr3137 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr691 : Nat.Prime 691 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr29023 : Nat.Prime 29023 :=
  certify _ 3 [2, 3, 7, 691] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr691 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr40516109 : Nat.Prime 40516109 :=
  certify _ 2 [2, 2, 349, 29023] (primes_cons pr2 (primes_cons pr2 (primes_cons pr349 (primes_cons pr29023 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8508382891 : Nat.Prime 8508382891 :=
  certify _ 3 [2, 3, 5, 7, 40516109] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr40516109 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr97761319417591 : Nat.Prime 97761319417591 :=
  certify _ 3 [2, 3, 5, 383, 8508382891] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr383 (primes_cons pr8508382891 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr54255760494211429040961587 : Nat.Prime 54255760494211429040961587 :=
  certify _ 2 [2, 23, 2963, 4071827, 97761319417591] (primes_cons pr2 (primes_cons pr23 (primes_cons pr2963 (primes_cons pr4071827 (primes_cons pr97761319417591 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr122387 : Nat.Prime 122387 :=
  certify _ 2 [2, 11, 5563] (primes_cons pr2 (primes_cons pr11 (primes_cons pr5563 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr128016803 : Nat.Prime 128016803 :=
  certify _ 2 [2, 523, 122387] (primes_cons pr2 (primes_cons pr523 (primes_cons pr122387 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5237 : Nat.Prime 5237 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr29033929 : Nat.Prime 29033929 :=
  certify _ 13 [2, 2, 2, 3, 3, 7, 11, 5237] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr5237 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4133 : Nat.Prime 4133 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr56142673 : Nat.Prime 56142673 :=
  certify _ 7 [2, 2, 2, 2, 3, 283, 4133] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr283 (primes_cons pr4133 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr64271226855658702418693309 : Nat.Prime 64271226855658702418693309 :=
  certify _ 2 [2, 2, 7, 11, 29033929, 56142673, 128016803] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr11 (primes_cons pr29033929 (primes_cons pr56142673 (primes_cons pr128016803 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8803 : Nat.Prime 8803 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1619753 : Nat.Prime 1619753 :=
  certify _ 3 [2, 2, 2, 23, 8803] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr8803 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3239507 : Nat.Prime 3239507 :=
  certify _ 2 [2, 1619753] (primes_cons pr2 (primes_cons pr1619753 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr142538309 : Nat.Prime 142538309 :=
  certify _ 2 [2, 2, 11, 3239507] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr3239507 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr285076619 : Nat.Prime 285076619 :=
  certify _ 2 [2, 142538309] (primes_cons pr2 (primes_cons pr142538309 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr25628388048101 : Nat.Prime 25628388048101 :=
  certify _ 2 [2, 2, 5, 5, 29, 31, 285076619] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr29 (primes_cons pr31 (primes_cons pr285076619 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2460325252617697 : Nat.Prime 2460325252617697 :=
  certify _ 5 [2, 2, 2, 2, 2, 3, 25628388048101] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr25628388048101 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr21521 : Nat.Prime 21521 :=
  certify _ 3 [2, 2, 2, 2, 5, 269] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr269 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3833 : Nat.Prime 3833 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr66974230245831828878019931 : Nat.Prime 66974230245831828878019931 :=
  certify _ 2 [2, 3, 5, 11, 3833, 21521, 2460325252617697] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 (primes_cons pr3833 (primes_cons pr21521 (primes_cons pr2460325252617697 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2273 : Nat.Prime 2273 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr19583 : Nat.Prime 19583 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr469993 : Nat.Prime 469993 :=
  certify _ 5 [2, 2, 2, 3, 19583] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr19583 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2819959 : Nat.Prime 2819959 :=
  certify _ 3 [2, 3, 469993] (primes_cons pr2 (primes_cons pr3 (primes_cons pr469993 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr152277787 : Nat.Prime 152277787 :=
  certify _ 7 [2, 3, 3, 3, 2819959] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr2819959 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2741000167 : Nat.Prime 2741000167 :=
  certify _ 3 [2, 3, 3, 152277787] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr152277787 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10964000669 : Nat.Prime 10964000669 :=
  certify _ 2 [2, 2, 2741000167] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2741000167 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr877120053521 : Nat.Prime 877120053521 :=
  certify _ 3 [2, 2, 2, 2, 5, 10964000669] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr10964000669 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr67785591976209923 : Nat.Prime 67785591976209923 :=
  certify _ 2 [2, 17, 2273, 877120053521] (primes_cons pr2 (primes_cons pr17 (primes_cons pr2273 (primes_cons pr877120053521 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2131 : Nat.Prime 2131 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1597 : Nat.Prime 1597 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr156868112756555381527681481 : Nat.Prime 156868112756555381527681481 :=
  certify _ 3 [2, 2, 2, 5, 17, 1597, 2131, 67785591976209923] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr17 (primes_cons pr1597 (primes_cons pr2131 (primes_cons pr67785591976209923 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr463 : Nat.Prime 463 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5807 : Nat.Prime 5807 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr743297 : Nat.Prime 743297 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 5807] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5807 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8054281 : Nat.Prime 8054281 :=
  certify _ 59 [2, 2, 2, 3, 3, 5, 13, 1721] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr13 (primes_cons pr1721 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1723 : Nat.Prime 1723 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1753571005944499871 : Nat.Prime 1753571005944499871 :=
  certify _ 29 [2, 5, 17, 1723, 743297, 8054281] (primes_cons pr2 (primes_cons pr5 (primes_cons pr17 (primes_cons pr1723 (primes_cons pr743297 (primes_cons pr8054281 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr417587887057433733042492637 : Nat.Prime 417587887057433733042492637 :=
  certify _ 6 [2, 2, 3, 3, 7, 13, 157, 463, 1753571005944499871] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr13 (primes_cons pr157 (primes_cons pr463 (primes_cons pr1753571005944499871 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr997 : Nat.Prime 997 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr33029 : Nat.Prime 33029 :=
  certify _ 2 [2, 2, 23, 359] (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr359 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3424710953 : Nat.Prime 3424710953 :=
  certify _ 3 [2, 2, 2, 13, 997, 33029] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr997 (primes_cons pr33029 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13259 : Nat.Prime 13259 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5197 : Nat.Prime 5197 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr31183 : Nat.Prime 31183 :=
  certify _ 3 [2, 3, 5197] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5197 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11549 : Nat.Prime 11549 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr152192723 : Nat.Prime 152192723 :=
  certify _ 2 [2, 11, 599, 11549] (primes_cons pr2 (primes_cons pr11 (primes_cons pr599 (primes_cons pr11549 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr430999207044354458607335087 : Nat.Prime 430999207044354458607335087 :=
  certify _ 5 [2, 13259, 31183, 152192723, 3424710953] (primes_cons pr2 (primes_cons pr13259 (primes_cons pr31183 (primes_cons pr152192723 (primes_cons pr3424710953 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3631 : Nat.Prime 3631 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr43573 : Nat.Prime 43573 :=
  certify _ 2 [2, 2, 3, 3631] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3631 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1481483 : Nat.Prime 1481483 :=
  certify _ 2 [2, 17, 43573] (primes_cons pr2 (primes_cons pr17 (primes_cons pr43573 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr144751 : Nat.Prime 144751 :=
  certify _ 15 [2, 3, 5, 5, 5, 193] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 (primes_cons pr193 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1080131963 : Nat.Prime 1080131963 :=
  certify _ 2 [2, 7, 13, 41, 144751] (primes_cons pr2 (primes_cons pr7 (primes_cons pr13 (primes_cons pr41 (primes_cons pr144751 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4751 : Nat.Prime 4751 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr228049 : Nat.Prime 228049 :=
  certify _ 11 [2, 2, 2, 2, 3, 4751] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr4751 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr253134391 : Nat.Prime 253134391 :=
  certify _ 11 [2, 3, 5, 37, 228049] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr37 (primes_cons pr228049 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr21873483732291162641 : Nat.Prime 21873483732291162641 :=
  certify _ 6 [2, 2, 2, 2, 5, 253134391, 1080131963] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr253134391 (primes_cons pr1080131963 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr972155829004977255086298091 : Nat.Prime 972155829004977255086298091 :=
  certify _ 2 [2, 3, 5, 1481483, 21873483732291162641] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1481483 (primes_cons pr21873483732291162641 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr491 : Nat.Prime 491 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr315223 : Nat.Prime 315223 :=
  certify _ 5 [2, 3, 107, 491] (primes_cons pr2 (primes_cons pr3 (primes_cons pr107 (primes_cons pr491 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1260893 : Nat.Prime 1260893 :=
  certify _ 2 [2, 2, 315223] (primes_cons pr2 (primes_cons pr2 (primes_cons pr315223 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13900084433 : Nat.Prime 13900084433 :=
  certify _ 3 [2, 2, 2, 2, 13, 53, 1260893] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr53 (primes_cons pr1260893 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr861805234847 : Nat.Prime 861805234847 :=
  certify _ 5 [2, 31, 13900084433] (primes_cons pr2 (primes_cons pr31 (primes_cons pr13900084433 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr45281 : Nat.Prime 45281 :=
  certify _ 3 [2, 2, 2, 2, 2, 5, 283] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr283 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr31515577 : Nat.Prime 31515577 :=
  certify _ 10 [2, 2, 2, 3, 29, 45281] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr29 (primes_cons pr45281 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5987 : Nat.Prime 5987 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr377367518999 : Nat.Prime 377367518999 :=
  certify _ 7 [2, 5987, 31515577] (primes_cons pr2 (primes_cons pr5987 (primes_cons pr31515577 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr754735037999 : Nat.Prime 754735037999 :=
  certify _ 13 [2, 377367518999] (primes_cons pr2 (primes_cons pr377367518999 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1290462259633255525279087553 : Nat.Prime 1290462259633255525279087553 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 31, 754735037999, 861805234847] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr31 (primes_cons pr754735037999 (primes_cons pr861805234847 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr521 : Nat.Prime 521 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr28050641 : Nat.Prime 28050641 :=
  certify _ 3 [2, 2, 2, 2, 5, 521, 673] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr521 (primes_cons pr673 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5590380548737 : Nat.Prime 5590380548737 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 173, 28050641] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr173 (primes_cons pr28050641 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr991 : Nat.Prime 991 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr368653 : Nat.Prime 368653 :=
  certify _ 7 [2, 2, 3, 31, 991] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr31 (primes_cons pr991 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr246793 : Nat.Prime 246793 :=
  certify _ 15 [2, 2, 2, 3, 7, 13, 113] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr13 (primes_cons pr113 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2467931 : Nat.Prime 2467931 :=
  certify _ 2 [2, 5, 246793] (primes_cons pr2 (primes_cons pr5 (primes_cons pr246793 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3997741457412549595391578927 : Nat.Prime 3997741457412549595391578927 :=
  certify _ 3 [2, 3, 131, 368653, 2467931, 5590380548737] (primes_cons pr2 (primes_cons pr3 (primes_cons pr131 (primes_cons pr368653 (primes_cons pr2467931 (primes_cons pr5590380548737 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr153259 : Nat.Prime 153259 :=
  certify _ 7 [2, 3, 7, 41, 89] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr41 (primes_cons pr89 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1171 : Nat.Prime 1171 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1051 : Nat.Prime 1051 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1381 : Nat.Prime 1381 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr140863 : Nat.Prime 140863 :=
  certify _ 3 [2, 3, 17, 1381] (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr1381 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2368752209 : Nat.Prime 2368752209 :=
  certify _ 3 [2, 2, 2, 2, 1051, 140863] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr1051 (primes_cons pr140863 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr47375044181 : Nat.Prime 47375044181 :=
  certify _ 2 [2, 2, 5, 2368752209] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr2368752209 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr27961 : Nat.Prime 27961 :=
  certify _ 13 [2, 2, 2, 3, 5, 233] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr233 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5619952983460144623024954361 : Nat.Prime 5619952983460144623024954361 :=
  certify _ 7 [2, 2, 2, 3, 5, 197, 1171, 27961, 153259, 47375044181] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr197 (primes_cons pr1171 (primes_cons pr27961 (primes_cons pr153259 (primes_cons pr47375044181 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1493 : Nat.Prime 1493 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr9015325229 : Nat.Prime 9015325229 :=
  certify _ 10 [2, 2, 7, 13, 53, 313, 1493] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr13 (primes_cons pr53 (primes_cons pr313 (primes_cons pr1493 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3253 : Nat.Prime 3253 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4781911 : Nat.Prime 4781911 :=
  certify _ 3 [2, 3, 5, 7, 7, 3253] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr7 (primes_cons pr3253 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1721487961 : Nat.Prime 1721487961 :=
  certify _ 13 [2, 2, 2, 3, 3, 5, 4781911] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr4781911 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr229249 : Nat.Prime 229249 :=
  certify _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 199] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr199 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6877471 : Nat.Prime 6877471 :=
  certify _ 3 [2, 3, 5, 229249] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr229249 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7258102029669117491938997933 : Nat.Prime 7258102029669117491938997933 :=
  certify _ 2 [2, 2, 17, 6877471, 1721487961, 9015325229] (primes_cons pr2 (primes_cons pr2 (primes_cons pr17 (primes_cons pr6877471 (primes_cons pr1721487961 (primes_cons pr9015325229 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4139 : Nat.Prime 4139 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4507 : Nat.Prime 4507 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3059333573 : Nat.Prime 3059333573 :=
  certify _ 2 [2, 2, 41, 4139, 4507] (primes_cons pr2 (primes_cons pr2 (primes_cons pr41 (primes_cons pr4139 (primes_cons pr4507 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8171 : Nat.Prime 8171 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr393301 : Nat.Prime 393301 :=
  certify _ 2 [2, 2, 3, 3, 5, 5, 19, 23] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr19 (primes_cons pr23 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr309134587 : Nat.Prime 309134587 :=
  certify _ 2 [2, 3, 131, 393301] (primes_cons pr2 (primes_cons pr3 (primes_cons pr131 (primes_cons pr393301 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4946153393 : Nat.Prime 4946153393 :=
  certify _ 3 [2, 2, 2, 2, 309134587] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr309134587 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr98923067861 : Nat.Prime 98923067861 :=
  certify _ 3 [2, 2, 5, 4946153393] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr4946153393 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr483363631720354139 : Nat.Prime 483363631720354139 :=
  certify _ 2 [2, 13, 23, 8171, 98923067861] (primes_cons pr2 (primes_cons pr13 (primes_cons pr23 (primes_cons pr8171 (primes_cons pr98923067861 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8872623518935722989353251883 : Nat.Prime 8872623518935722989353251883 :=
  certify _ 14 [2, 3, 3059333573, 483363631720354139] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3059333573 (primes_cons pr483363631720354139 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4397 : Nat.Prime 4397 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1537801 : Nat.Prime 1537801 :=
  certify _ 26 [2, 2, 2, 3, 5, 5, 11, 233] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr233 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2113 : Nat.Prime 2113 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25357 : Nat.Prime 25357 :=
  certify _ 2 [2, 2, 3, 2113] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr2113 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr359758828123283 : Nat.Prime 359758828123283 :=
  certify _ 2 [2, 7, 659, 25357, 1537801] (primes_cons pr2 (primes_cons pr7 (primes_cons pr659 (primes_cons pr25357 (primes_cons pr1537801 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr143551 : Nat.Prime 143551 :=
  certify _ 3 [2, 3, 3, 5, 5, 11, 29] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr29 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1859174623293314325589 : Nat.Prime 1859174623293314325589 :=
  certify _ 2 [2, 2, 3, 3, 143551, 359758828123283] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr143551 (primes_cons pr359758828123283 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr17428654025299338987058823957 : Nat.Prime 17428654025299338987058823957 :=
  certify _ 2 [2, 2, 13, 41, 4397, 1859174623293314325589] (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr41 (primes_cons pr4397 (primes_cons pr1859174623293314325589 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr97379 : Nat.Prime 97379 :=
  certify _ 2 [2, 181, 269] (primes_cons pr2 (primes_cons pr181 (primes_cons pr269 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1619 : Nat.Prime 1619 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr52021 : Nat.Prime 52021 :=
  certify _ 2 [2, 2, 3, 3, 5, 17, 17] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr17 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1179107987 : Nat.Prime 1179107987 :=
  certify _ 2 [2, 7, 1619, 52021] (primes_cons pr2 (primes_cons pr7 (primes_cons pr1619 (primes_cons pr52021 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15252940919833 : Nat.Prime 15252940919833 :=
  certify _ 5 [2, 2, 2, 3, 7, 7, 11, 1179107987] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr11 (primes_cons pr1179107987 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9204807085850794343491229 : Nat.Prime 9204807085850794343491229 :=
  certify _ 2 [2, 2, 13, 37, 3221, 97379, 15252940919833] (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr37 (primes_cons pr3221 (primes_cons pr97379 (primes_cons pr15252940919833 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr29823574958156573672911581961 : Nat.Prime 29823574958156573672911581961 :=
  certify _ 23 [2, 2, 2, 3, 3, 3, 3, 5, 9204807085850794343491229] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr9204807085850794343491229 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr19843 : Nat.Prime 19843 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1698600487 : Nat.Prime 1698600487 :=
  certify _ 5 [2, 3, 11, 1297, 19843] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr1297 (primes_cons pr19843 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3607827434389 : Nat.Prime 3607827434389 :=
  certify _ 7 [2, 2, 3, 3, 59, 1698600487] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr59 (primes_cons pr1698600487 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5557 : Nat.Prime 5557 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr22229 : Nat.Prime 22229 :=
  certify _ 2 [2, 2, 5557] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5557 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr666871 : Nat.Prime 666871 :=
  certify _ 3 [2, 3, 5, 22229] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr22229 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr401 : Nat.Prime 401 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr317593 : Nat.Prime 317593 :=
  certify _ 5 [2, 2, 2, 3, 3, 11, 401] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr401 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr41159798208047035943830644623 : Nat.Prime 41159798208047035943830644623 :=
  certify _ 5 [2, 23, 1171, 317593, 666871, 3607827434389] (primes_cons pr2 (primes_cons pr23 (primes_cons pr1171 (primes_cons pr317593 (primes_cons pr666871 (primes_cons pr3607827434389 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10529 : Nat.Prime 10529 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2633 : Nat.Prime 2633 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr65993 : Nat.Prime 65993 :=
  certify _ 3 [2, 2, 2, 73, 113] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr73 (primes_cons pr113 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4201 : Nat.Prime 4201 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr243078263 : Nat.Prime 243078263 :=
  certify _ 5 [2, 7, 4133, 4201] (primes_cons pr2 (primes_cons pr7 (primes_cons pr4133 (primes_cons pr4201 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2374136643903533 : Nat.Prime 2374136643903533 :=
  certify _ 2 [2, 2, 37, 65993, 243078263] (primes_cons pr2 (primes_cons pr2 (primes_cons pr37 (primes_cons pr65993 (primes_cons pr243078263 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr166137418679886939009574000201 : Nat.Prime 166137418679886939009574000201 :=
  certify _ 11 [2, 2, 2, 3, 5, 5, 7, 601, 2633, 10529, 2374136643903533] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr601 (primes_cons pr2633 (primes_cons pr10529 (primes_cons pr2374136643903533 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr14087 : Nat.Prime 14087 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr337 : Nat.Prime 337 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1060201 : Nat.Prime 1060201 :=
  certify _ 22 [2, 2, 2, 3, 3, 5, 5, 19, 31] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr19 (primes_cons pr31 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr14249 : Nat.Prime 14249 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr15629 : Nat.Prime 15629 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr31259 : Nat.Prime 31259 :=
  certify _ 2 [2, 15629] (primes_cons pr2 (primes_cons pr15629 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr236957849213 : Nat.Prime 236957849213 :=
  certify _ 2 [2, 2, 7, 19, 14249, 31259] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr19 (primes_cons pr14249 (primes_cons pr31259 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1507337692160830879 : Nat.Prime 1507337692160830879 :=
  certify _ 3 [2, 3, 1060201, 236957849213] (primes_cons pr2 (primes_cons pr3 (primes_cons pr1060201 (primes_cons pr236957849213 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr60293507686433235161 : Nat.Prime 60293507686433235161 :=
  certify _ 3 [2, 2, 2, 5, 1507337692160830879] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr1507337692160830879 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr166587323506774213995566914939 : Nat.Prime 166587323506774213995566914939 :=
  certify _ 2 [2, 3, 97, 337, 14087, 60293507686433235161] (primes_cons pr2 (primes_cons pr3 (primes_cons pr97 (primes_cons pr337 (primes_cons pr14087 (primes_cons pr60293507686433235161 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr34457 : Nat.Prime 34457 :=
  certify _ 3 [2, 2, 2, 59, 73] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr59 (primes_cons pr73 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr271 : Nat.Prime 271 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2955527 : Nat.Prime 2955527 :=
  certify _ 7 [2, 7, 19, 41, 271] (primes_cons pr2 (primes_cons pr7 (primes_cons pr19 (primes_cons pr41 (primes_cons pr271 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12163 : Nat.Prime 12163 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1869623383 : Nat.Prime 1869623383 :=
  certify _ 6 [2, 3, 11, 17, 137, 12163] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr17 (primes_cons pr137 (primes_cons pr12163 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1847 : Nat.Prime 1847 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr62157498991219 : Nat.Prime 62157498991219 :=
  certify _ 2 [2, 3, 3, 1847, 1869623383] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr1847 (primes_cons pr1869623383 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr31230388308573487960211 : Nat.Prime 31230388308573487960211 :=
  certify _ 2 [2, 5, 17, 2955527, 62157498991219] (primes_cons pr2 (primes_cons pr5 (primes_cons pr17 (primes_cons pr2955527 (primes_cons pr62157498991219 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr180785722311350801340358391737 : Nat.Prime 180785722311350801340358391737 :=
  certify _ 5 [2, 2, 2, 3, 7, 34457, 31230388308573487960211] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr34457 (primes_cons pr31230388308573487960211 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr132007129 : Nat.Prime 132007129 :=
  certify _ 19 [2, 2, 2, 3, 11, 11, 131, 347] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr11 (primes_cons pr131 (primes_cons pr347 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2861 : Nat.Prime 2861 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr16339 : Nat.Prime 16339 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1154056249 : Nat.Prime 1154056249 :=
  certify _ 7 [2, 2, 2, 3, 3, 3, 3, 109, 16339] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr109 (primes_cons pr16339 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr32313574973 : Nat.Prime 32313574973 :=
  certify _ 2 [2, 2, 7, 1154056249] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr1154056249 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr191 : Nat.Prime 191 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr953520409308824443 : Nat.Prime 953520409308824443 :=
  certify _ 2 [2, 3, 3, 3, 191, 2861, 32313574973] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr191 (primes_cons pr2861 (primes_cons pr32313574973 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr306622953722158154212166302093 : Nat.Prime 306622953722158154212166302093 :=
  certify _ 2 [2, 2, 3, 7, 29, 132007129, 953520409308824443] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr29 (primes_cons pr132007129 (primes_cons pr953520409308824443 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2797 : Nat.Prime 2797 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr134257 : Nat.Prime 134257 :=
  certify _ 5 [2, 2, 2, 2, 3, 2797] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr2797 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr292143233 : Nat.Prime 292143233 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 17, 134257] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr17 (primes_cons pr134257 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1229 : Nat.Prime 1229 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr53660566961337079 : Nat.Prime 53660566961337079 :=
  certify _ 7 [2, 3, 3, 19, 19, 23, 1229, 292143233] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr19 (primes_cons pr19 (primes_cons pr23 (primes_cons pr1229 (primes_cons pr292143233 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5309 : Nat.Prime 5309 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr42473 : Nat.Prime 42473 :=
  certify _ 3 [2, 2, 2, 5309] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5309 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr849461 : Nat.Prime 849461 :=
  certify _ 2 [2, 2, 5, 42473] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr42473 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr86645023 : Nat.Prime 86645023 :=
  certify _ 5 [2, 3, 17, 849461] (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr849461 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr407149802097932056954383534691 : Nat.Prime 407149802097932056954383534691 :=
  certify _ 3 [2, 3, 3, 5, 7, 139, 86645023, 53660566961337079] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr139 (primes_cons pr86645023 (primes_cons pr53660566961337079 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr547 : Nat.Prime 547 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1489 : Nat.Prime 1489 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr91759654781 : Nat.Prime 91759654781 :=
  certify _ 2 [2, 2, 5, 43, 131, 547, 1489] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr43 (primes_cons pr131 (primes_cons pr547 (primes_cons pr1489 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8783 : Nat.Prime 8783 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1627 : Nat.Prime 1627 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr331 : Nat.Prime 331 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr493853 : Nat.Prime 493853 :=
  certify _ 2 [2, 2, 331, 373] (primes_cons pr2 (primes_cons pr2 (primes_cons pr331 (primes_cons pr373 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr644667831676459257280097968343 : Nat.Prime 644667831676459257280097968343 :=
  certify _ 5 [2, 31, 1627, 8783, 16057, 493853, 91759654781] (primes_cons pr2 (primes_cons pr31 (primes_cons pr1627 (primes_cons pr8783 (primes_cons pr16057 (primes_cons pr493853 (primes_cons pr91759654781 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr19913 : Nat.Prime 19913 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr8377 : Nat.Prime 8377 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5279470219 : Nat.Prime 5279470219 :=
  certify _ 2 [2, 3, 3, 3, 11, 1061, 8377] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr1061 (primes_cons pr8377 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6304769 : Nat.Prime 6304769 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 47, 131] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr47 (primes_cons pr131 primes_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr105995776429 : Nat.Prime 105995776429 :=
  certify _ 2 [2, 2, 3, 3, 467, 6304769] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr467 (primes_cons pr6304769 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr725243602315707217664497 : Nat.Prime 725243602315707217664497 :=
  certify _ 5 [2, 2, 2, 2, 3, 3, 3, 3, 5279470219, 105995776429] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5279470219 (primes_cons pr105995776429 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr895390102880586025171893983183 : Nat.Prime 895390102880586025171893983183 :=
  certify _ 5 [2, 31, 19913, 725243602315707217664497] (primes_cons pr2 (primes_cons pr31 (primes_cons pr19913 (primes_cons pr725243602315707217664497 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr487 : Nat.Prime 487 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr96665340047 : Nat.Prime 96665340047 :=
  certify _ 5 [2, 11, 37, 59, 487, 4133] (primes_cons pr2 (primes_cons pr11 (primes_cons pr37 (primes_cons pr59 (primes_cons pr487 (primes_cons pr4133 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6573243123197 : Nat.Prime 6573243123197 :=
  certify _ 2 [2, 2, 17, 96665340047] (primes_cons pr2 (primes_cons pr2 (primes_cons pr17 (primes_cons pr96665340047 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr25241253593076481 : Nat.Prime 25241253593076481 :=
  certify _ 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 6573243123197] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr6573243123197 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1322807725243342861492019 : Nat.Prime 1322807725243342861492019 :=
  certify _ 2 [2, 7, 7, 37, 97, 149, 25241253593076481] (primes_cons pr2 (primes_cons pr7 (primes_cons pr7 (primes_cons pr37 (primes_cons pr97 (primes_cons pr149 (primes_cons pr25241253593076481 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1756688659123159320061401233 : Nat.Prime 1756688659123159320061401233 :=
  certify _ 3 [2, 2, 2, 2, 83, 1322807725243342861492019] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr83 (primes_cons pr1322807725243342861492019 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1264815834568674710444208887761 : Nat.Prime 1264815834568674710444208887761 :=
  certify _ 19 [2, 2, 2, 2, 3, 3, 5, 1756688659123159320061401233] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1756688659123159320061401233 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr135649 : Nat.Prime 135649 :=
  certify _ 7 [2, 2, 2, 2, 2, 3, 3, 3, 157] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr157 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr607 : Nat.Prime 607 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr32779 : Nat.Prime 32779 :=
  certify _ 3 [2, 3, 3, 3, 607] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr607 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr21001 : Nat.Prime 21001 :=
  certify _ 11 [2, 2, 2, 3, 5, 5, 5, 7] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr210011 : Nat.Prime 210011 :=
  certify _ 2 [2, 5, 21001] (primes_cons pr2 (primes_cons pr5 (primes_cons pr21001 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5906429588203 : Nat.Prime 5906429588203 :=
  certify _ 3 [2, 3, 11, 13, 32779, 210011] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr13 (primes_cons pr32779 (primes_cons pr210011 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4973 : Nat.Prime 4973 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr218911604604486903755101 : Nat.Prime 218911604604486903755101 :=
  certify _ 24 [2, 2, 3, 3, 5, 5, 7, 7, 13, 13, 4973, 5906429588203] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr7 (primes_cons pr13 (primes_cons pr13 (primes_cons pr4973 (primes_cons pr5906429588203 primes_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1603537573661678376403687559647 : Nat.Prime 1603537573661678376403687559647 :=
  certify _ 3 [2, 3, 3, 3, 135649, 218911604604486903755101] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr135649 (primes_cons pr218911604604486903755101 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7741 : Nat.Prime 7741 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2492603 : Nat.Prime 2492603 :=
  certify _ 2 [2, 7, 23, 7741] (primes_cons pr2 (primes_cons pr7 (primes_cons pr23 (primes_cons pr7741 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr29911237 : Nat.Prime 29911237 :=
  certify _ 19 [2, 2, 3, 2492603] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr2492603 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr119644949 : Nat.Prime 119644949 :=
  certify _ 2 [2, 2, 29911237] (primes_cons pr2 (primes_cons pr2 (primes_cons pr29911237 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13645267143553 : Nat.Prime 13645267143553 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 11, 119644949] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr119644949 primes_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4339 : Nat.Prime 4339 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr32001751 : Nat.Prime 32001751 :=
  certify _ 15 [2, 3, 3, 3, 5, 5, 5, 11, 431] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr431 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr384021013 : Nat.Prime 384021013 :=
  certify _ 2 [2, 2, 3, 32001751] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr32001751 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2143 : Nat.Prime 2143 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2533682526329841487740406547957 : Nat.Prime 2533682526329841487740406547957 :=
  certify _ 2 [2, 2, 13, 2143, 4339, 384021013, 13645267143553] (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr2143 (primes_cons pr4339 (primes_cons pr384021013 (primes_cons pr13645267143553 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr45067201 : Nat.Prime 45067201 :=
  certify _ 17 [2, 2, 2, 2, 2, 2, 3, 5, 5, 41, 229] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr41 (primes_cons pr229 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5249067034873 : Nat.Prime 5249067034873 :=
  certify _ 5 [2, 2, 2, 3, 23, 211, 45067201] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr23 (primes_cons pr211 (primes_cons pr45067201 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr589921 : Nat.Prime 589921 :=
  certify _ 11 [2, 2, 2, 2, 2, 3, 5, 1229] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1229 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16217 : Nat.Prime 16217 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr778417 : Nat.Prime 778417 :=
  certify _ 5 [2, 2, 2, 2, 3, 16217] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr16217 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7523 : Nat.Prime 7523 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr331013 : Nat.Prime 331013 :=
  certify _ 2 [2, 2, 11, 7523] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr7523 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr304005341525645483 : Nat.Prime 304005341525645483 :=
  certify _ 2 [2, 331013, 589921, 778417] (primes_cons pr2 (primes_cons pr331013 (primes_cons pr589921 (primes_cons pr778417 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3191488833255147267076391857319 : Nat.Prime 3191488833255147267076391857319 :=
  certify _ 7 [2, 5249067034873, 304005341525645483] (primes_cons pr2 (primes_cons pr5249067034873 (primes_cons pr304005341525645483 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2713 : Nat.Prime 2713 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr113947 : Nat.Prime 113947 :=
  certify _ 2 [2, 3, 7, 2713] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr2713 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr455789 : Nat.Prime 455789 :=
  certify _ 2 [2, 2, 113947] (primes_cons pr2 (primes_cons pr2 (primes_cons pr113947 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr18401 : Nat.Prime 18401 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr17480951 : Nat.Prime 17480951 :=
  certify _ 11 [2, 5, 5, 19, 18401] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr19 (primes_cons pr18401 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr493313 : Nat.Prime 493313 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 41, 47] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr41 (primes_cons pr47 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr258487 : Nat.Prime 258487 :=
  certify _ 5 [2, 3, 67, 643] (primes_cons pr2 (primes_cons pr3 (primes_cons pr67 (primes_cons pr643 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr23263831 : Nat.Prime 23263831 :=
  certify _ 3 [2, 3, 3, 5, 258487] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr258487 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9640134220166521 : Nat.Prime 9640134220166521 :=
  certify _ 13 [2, 2, 2, 3, 5, 7, 493313, 23263831] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr493313 (primes_cons pr23263831 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10138784846024441760437146581709 : Nat.Prime 10138784846024441760437146581709 :=
  certify _ 2 [2, 2, 3, 11, 455789, 17480951, 9640134220166521] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr455789 (primes_cons pr17480951 (primes_cons pr9640134220166521 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr677 : Nat.Prime 677 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1521330029 : Nat.Prime 1521330029 :=
  certify _ 2 [2, 2, 47, 677, 11953] (primes_cons pr2 (primes_cons pr2 (primes_cons pr47 (primes_cons pr677 (primes_cons pr11953 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4308406642129 : Nat.Prime 4308406642129 :=
  certify _ 13 [2, 2, 2, 2, 3, 59, 1521330029] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr59 (primes_cons pr1521330029 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr667813971007 : Nat.Prime 667813971007 :=
  certify _ 3 [2, 3, 3, 3, 3, 3, 7, 13, 229, 233, 283] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr13 (primes_cons pr229 (primes_cons pr233 (primes_cons pr283 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr277087231346849317230523874513 : Nat.Prime 277087231346849317230523874513 :=
  certify _ 3 [2, 2, 2, 2, 13, 463, 667813971007, 4308406642129] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr463 (primes_cons pr667813971007 (primes_cons pr4308406642129 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr39900561313946301681195437929873 : Nat.Prime 39900561313946301681195437929873 :=
  certify _ 5 [2, 2, 2, 2, 3, 3, 277087231346849317230523874513] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr277087231346849317230523874513 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7526377 : Nat.Prime 7526377 :=
  certify _ 5 [2, 2, 2, 3, 3, 11, 13, 17, 43] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr13 (primes_cons pr17 (primes_cons pr43 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1571 : Nat.Prime 1571 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr474443 : Nat.Prime 474443 :=
  certify _ 2 [2, 151, 1571] (primes_cons pr2 (primes_cons pr151 (primes_cons pr1571 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr717995313740787793 : Nat.Prime 717995313740787793 :=
  certify _ 5 [2, 2, 2, 2, 3, 59, 71, 474443, 7526377] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr59 (primes_cons pr71 (primes_cons pr474443 (primes_cons pr7526377 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1263473 : Nat.Prime 1263473 :=
  certify _ 5 [2, 2, 2, 2, 7, 29, 389] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr29 (primes_cons pr389 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr50821 : Nat.Prime 50821 :=
  certify _ 2 [2, 2, 3, 5, 7, 11, 11] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr11 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr128421922667 : Nat.Prime 128421922667 :=
  certify _ 2 [2, 50821, 1263473] (primes_cons pr2 (primes_cons pr50821 (primes_cons pr1263473 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr44947672933451 : Nat.Prime 44947672933451 :=
  certify _ 6 [2, 5, 5, 7, 128421922667] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr128421922667 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr64544437059542932696040004327287 : Nat.Prime 64544437059542932696040004327287 :=
  certify _ 5 [2, 44947672933451, 717995313740787793] (primes_cons pr2 (primes_cons pr44947672933451 (primes_cons pr717995313740787793 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr35551979 : Nat.Prime 35551979 :=
  certify _ 6 [2, 7, 11, 11, 31, 677] (primes_cons pr2 (primes_cons pr7 (primes_cons pr11 (primes_cons pr11 (primes_cons pr31 (primes_cons pr677 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8008236143259701 : Nat.Prime 8008236143259701 :=
  certify _ 3 [2, 2, 5, 5, 991, 2273, 35551979] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr991 (primes_cons pr2273 (primes_cons pr35551979 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr29838687869785645927 : Nat.Prime 29838687869785645927 :=
  certify _ 5 [2, 3, 3, 3, 3, 23, 8008236143259701] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr23 (primes_cons pr8008236143259701 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr17749 : Nat.Prime 17749 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr70997 : Nat.Prime 70997 :=
  certify _ 2 [2, 2, 17749] (primes_cons pr2 (primes_cons pr2 (primes_cons pr17749 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr66066066010348931520315059947109 : Nat.Prime 66066066010348931520315059947109 :=
  certify _ 2 [2, 2, 641, 12163, 70997, 29838687869785645927] (primes_cons pr2 (primes_cons pr2 (primes_cons pr641 (primes_cons pr12163 (primes_cons pr70997 (primes_cons pr29838687869785645927 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr709 : Nat.Prime 709 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2589269 : Nat.Prime 2589269 :=
  certify _ 2 [2, 2, 11, 83, 709] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr83 (primes_cons pr709 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr813030467 : Nat.Prime 813030467 :=
  certify _ 2 [2, 157, 2589269] (primes_cons pr2 (primes_cons pr157 (primes_cons pr2589269 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4013 : Nat.Prime 4013 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr369197 : Nat.Prime 369197 :=
  certify _ 2 [2, 2, 23, 4013] (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr4013 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr14653 : Nat.Prime 14653 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr58613 : Nat.Prime 58613 :=
  certify _ 2 [2, 2, 14653] (primes_cons pr2 (primes_cons pr2 (primes_cons pr14653 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr259676925133 : Nat.Prime 259676925133 :=
  certify _ 2 [2, 2, 3, 58613, 369197] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr58613 (primes_cons pr369197 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2596769251331 : Nat.Prime 2596769251331 :=
  certify _ 2 [2, 5, 259676925133] (primes_cons pr2 (primes_cons pr5 (primes_cons pr259676925133 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7789 : Nat.Prime 7789 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr76306705239631129869291073833733 : Nat.Prime 76306705239631129869291073833733 :=
  certify _ 2 [2, 2, 3, 7, 37, 1493, 7789, 813030467, 2596769251331] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr37 (primes_cons pr1493 (primes_cons pr7789 (primes_cons pr813030467 (primes_cons pr2596769251331 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15271 : Nat.Prime 15271 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1099513 : Nat.Prime 1099513 :=
  certify _ 5 [2, 2, 2, 3, 3, 15271] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr15271 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9689 : Nat.Prime 9689 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr77513 : Nat.Prime 77513 :=
  certify _ 3 [2, 2, 2, 9689] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr9689 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1093 : Nat.Prime 1093 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr169443419 : Nat.Prime 169443419 :=
  certify _ 2 [2, 1093, 77513] (primes_cons pr2 (primes_cons pr1093 (primes_cons pr77513 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6607 : Nat.Prime 6607 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr118927 : Nat.Prime 118927 :=
  certify _ 3 [2, 3, 3, 6607] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr6607 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10465577 : Nat.Prime 10465577 :=
  certify _ 3 [2, 2, 2, 11, 118927] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr118927 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13049 : Nat.Prime 13049 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25947409711871 : Nat.Prime 25947409711871 :=
  certify _ 7 [2, 5, 19, 13049, 10465577] (primes_cons pr2 (primes_cons pr5 (primes_cons pr19 (primes_cons pr13049 (primes_cons pr10465577 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12152251642797199778887037 : Nat.Prime 12152251642797199778887037 :=
  certify _ 2 [2, 2, 691, 169443419, 25947409711871] (primes_cons pr2 (primes_cons pr2 (primes_cons pr691 (primes_cons pr169443419 (primes_cons pr25947409711871 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr80169351963161265122900536277887 : Nat.Prime 80169351963161265122900536277887 :=
  certify _ 3 [2, 3, 1099513, 12152251642797199778887037] (primes_cons pr2 (primes_cons pr3 (primes_cons pr1099513 (primes_cons pr12152251642797199778887037 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr218083 : Nat.Prime 218083 :=
  certify _ 2 [2, 3, 19, 1913] (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr1913 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6542491 : Nat.Prime 6542491 :=
  certify _ 2 [2, 3, 5, 218083] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr218083 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr100571171653 : Nat.Prime 100571171653 :=
  certify _ 2 [2, 2, 3, 3, 7, 61, 6542491] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr61 (primes_cons pr6542491 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3823 : Nat.Prime 3823 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr32571961 : Nat.Prime 32571961 :=
  certify _ 17 [2, 2, 2, 3, 5, 71, 3823] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr71 (primes_cons pr3823 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1955881114129 : Nat.Prime 1955881114129 :=
  certify _ 7 [2, 2, 2, 2, 3, 3, 3, 139, 32571961] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr139 (primes_cons pr32571961 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr142566705968036019505694366998829 : Nat.Prime 142566705968036019505694366998829 :=
  certify _ 2 [2, 2, 13, 139, 197, 509, 100571171653, 1955881114129] (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr139 (primes_cons pr197 (primes_cons pr509 (primes_cons pr100571171653 (primes_cons pr1955881114129 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3847 : Nat.Prime 3847 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr629263 : Nat.Prime 629263 :=
  certify _ 3 [2, 3, 3, 3, 43, 271] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr43 (primes_cons pr271 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr73972207 : Nat.Prime 73972207 :=
  certify _ 6 [2, 3, 3, 7, 11, 19, 53, 53] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr19 (primes_cons pr53 (primes_cons pr53 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr39367 : Nat.Prime 39367 :=
  certify _ 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr629873 : Nat.Prime 629873 :=
  certify _ 3 [2, 2, 2, 2, 39367] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr39367 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1783 : Nat.Prime 1783 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr39227 : Nat.Prime 39227 :=
  certify _ 2 [2, 11, 1783] (primes_cons pr2 (primes_cons pr11 (primes_cons pr1783 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr247080281711 : Nat.Prime 247080281711 :=
  certify _ 7 [2, 5, 39227, 629873] (primes_cons pr2 (primes_cons pr5 (primes_cons pr39227 (primes_cons pr629873 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1976642253689 : Nat.Prime 1976642253689 :=
  certify _ 3 [2, 2, 2, 247080281711] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr247080281711 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3953284507379 : Nat.Prime 3953284507379 :=
  certify _ 2 [2, 1976642253689] (primes_cons pr2 (primes_cons pr1976642253689 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr250601860866376181315634828733483 : Nat.Prime 250601860866376181315634828733483 :=
  certify _ 2 [2, 3, 59, 3847, 629263, 73972207, 3953284507379] (primes_cons pr2 (primes_cons pr3 (primes_cons pr59 (primes_cons pr3847 (primes_cons pr629263 (primes_cons pr73972207 (primes_cons pr3953284507379 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr14947 : Nat.Prime 14947 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr538093 : Nat.Prime 538093 :=
  certify _ 5 [2, 2, 3, 3, 14947] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr14947 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1153 : Nat.Prime 1153 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr341617 : Nat.Prime 341617 :=
  certify _ 5 [2, 2, 2, 2, 3, 11, 647] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr647 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1840632397 : Nat.Prime 1840632397 :=
  certify _ 2 [2, 2, 3, 449, 341617] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr449 (primes_cons pr341617 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr46689481382303 : Nat.Prime 46689481382303 :=
  certify _ 5 [2, 11, 1153, 1840632397] (primes_cons pr2 (primes_cons pr11 (primes_cons pr1153 (primes_cons pr1840632397 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr33614952795088846223503 : Nat.Prime 33614952795088846223503 :=
  certify _ 3 [2, 3, 223, 538093, 46689481382303] (primes_cons pr2 (primes_cons pr3 (primes_cons pr223 (primes_cons pr538093 (primes_cons pr46689481382303 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr238151 : Nat.Prime 238151 :=
  certify _ 7 [2, 5, 5, 11, 433] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr433 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9479 : Nat.Prime 9479 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr303534059169581075924365821325949 : Nat.Prime 303534059169581075924365821325949 :=
  certify _ 2 [2, 2, 9479, 238151, 33614952795088846223503] (primes_cons pr2 (primes_cons pr2 (primes_cons pr9479 (primes_cons pr238151 (primes_cons pr33614952795088846223503 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr41479 : Nat.Prime 41479 :=
  certify _ 3 [2, 3, 31, 223] (primes_cons pr2 (primes_cons pr3 (primes_cons pr31 (primes_cons pr223 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr912539 : Nat.Prime 912539 :=
  certify _ 2 [2, 11, 41479] (primes_cons pr2 (primes_cons pr11 (primes_cons pr41479 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1825079 : Nat.Prime 1825079 :=
  certify _ 7 [2, 912539] (primes_cons pr2 (primes_cons pr912539 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9311 : Nat.Prime 9311 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr353819 : Nat.Prime 353819 :=
  certify _ 2 [2, 19, 9311] (primes_cons pr2 (primes_cons pr19 (primes_cons pr9311 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8297 : Nat.Prime 8297 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr6388691 : Nat.Prime 6388691 :=
  certify _ 2 [2, 5, 7, 11, 8297] (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr8297 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1101205890289 : Nat.Prime 1101205890289 :=
  certify _ 11 [2, 2, 2, 2, 3, 3, 3, 3, 7, 19, 6388691] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr6388691 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr397 : Nat.Prime 397 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr9617932245784127 : Nat.Prime 9617932245784127 :=
  certify _ 5 [2, 11, 397, 1101205890289] (primes_cons pr2 (primes_cons pr11 (primes_cons pr397 (primes_cons pr1101205890289 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr534870386078384570263100313325241 : Nat.Prime 534870386078384570263100313325241 :=
  certify _ 3 [2, 2, 2, 5, 2153, 353819, 1825079, 9617932245784127] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr2153 (primes_cons pr353819 (primes_cons pr1825079 (primes_cons pr9617932245784127 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr18149 : Nat.Prime 18149 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr14543 : Nat.Prime 14543 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1279 : Nat.Prime 1279 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr16474125933498206465207 : Nat.Prime 16474125933498206465207 :=
  certify _ 5 [2, 11, 13, 19, 23, 37, 61, 173, 1279, 14543, 18149] (primes_cons pr2 (primes_cons pr11 (primes_cons pr13 (primes_cons pr19 (primes_cons pr23 (primes_cons pr37 (primes_cons pr61 (primes_cons pr173 (primes_cons pr1279 (primes_cons pr14543 (primes_cons pr18149 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1019 : Nat.Prime 1019 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr258827 : Nat.Prime 258827 :=
  certify _ 2 [2, 127, 1019] (primes_cons pr2 (primes_cons pr127 (primes_cons pr1019 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8761 : Nat.Prime 8761 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr52567 : Nat.Prime 52567 :=
  certify _ 3 [2, 3, 8761] (primes_cons pr2 (primes_cons pr3 (primes_cons pr8761 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr896571942750724656598046155116653 : Nat.Prime 896571942750724656598046155116653 :=
  certify _ 2 [2, 2, 52567, 258827, 16474125933498206465207] (primes_cons pr2 (primes_cons pr2 (primes_cons pr52567 (primes_cons pr258827 (primes_cons pr16474125933498206465207 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1601731 : Nat.Prime 1601731 :=
  certify _ 3 [2, 3, 3, 5, 13, 37, 37] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr13 (primes_cons pr37 (primes_cons pr37 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1277 : Nat.Prime 1277 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2674039 : Nat.Prime 2674039 :=
  certify _ 3 [2, 3, 349, 1277] (primes_cons pr2 (primes_cons pr3 (primes_cons pr349 (primes_cons pr1277 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr970051 : Nat.Prime 970051 :=
  certify _ 2 [2, 3, 5, 5, 29, 223] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr29 (primes_cons pr223 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9700511 : Nat.Prime 9700511 :=
  certify _ 7 [2, 5, 970051] (primes_cons pr2 (primes_cons pr5 (primes_cons pr970051 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1022225578874674033 : Nat.Prime 1022225578874674033 :=
  certify _ 5 [2, 2, 2, 2, 3, 821, 2674039, 9700511] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr821 (primes_cons pr2674039 (primes_cons pr9700511 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr787 : Nat.Prime 787 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2486558056356373475867945168451691 : Nat.Prime 2486558056356373475867945168451691 :=
  certify _ 2 [2, 3, 3, 3, 5, 7, 787, 1021, 1601731, 1022225578874674033] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr787 (primes_cons pr1021 (primes_cons pr1601731 (primes_cons pr1022225578874674033 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3907 : Nat.Prime 3907 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2939 : Nat.Prime 2939 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr13778033 : Nat.Prime 13778033 :=
  certify _ 3 [2, 2, 2, 2, 293, 2939] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr293 (primes_cons pr2939 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3552831145447 : Nat.Prime 3552831145447 :=
  certify _ 3 [2, 3, 11, 3907, 13778033] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr3907 (primes_cons pr13778033 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8207039945982571 : Nat.Prime 8207039945982571 :=
  certify _ 7 [2, 3, 5, 7, 11, 3552831145447] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr3552831145447 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr150763323807699829271 : Nat.Prime 150763323807699829271 :=
  certify _ 11 [2, 5, 11, 167, 8207039945982571] (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 (primes_cons pr167 (primes_cons pr8207039945982571 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr67501835869051913818856059801 : Nat.Prime 67501835869051913818856059801 :=
  certify _ 19 [2, 2, 2, 3, 3, 5, 5, 251, 991, 150763323807699829271] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr251 (primes_cons pr991 (primes_cons pr150763323807699829271 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2663 : Nat.Prime 2663 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2516603444869993450994591621500883 : Nat.Prime 2516603444869993450994591621500883 :=
  certify _ 2 [2, 7, 2663, 67501835869051913818856059801] (primes_cons pr2 (primes_cons pr7 (primes_cons pr2663 (primes_cons pr67501835869051913818856059801 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3307 : Nat.Prime 3307 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr33071 : Nat.Prime 33071 :=
  certify _ 11 [2, 5, 3307] (primes_cons pr2 (primes_cons pr5 (primes_cons pr3307 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr198427 : Nat.Prime 198427 :=
  certify _ 2 [2, 3, 33071] (primes_cons pr2 (primes_cons pr3 (primes_cons pr33071 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1984271 : Nat.Prime 1984271 :=
  certify _ 7 [2, 5, 198427] (primes_cons pr2 (primes_cons pr5 (primes_cons pr198427 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr301703 : Nat.Prime 301703 :=
  certify _ 5 [2, 251, 601] (primes_cons pr2 (primes_cons pr251 (primes_cons pr601 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2394642054053 : Nat.Prime 2394642054053 :=
  certify _ 2 [2, 2, 301703, 1984271] (primes_cons pr2 (primes_cons pr2 (primes_cons pr301703 (primes_cons pr1984271 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr71069 : Nat.Prime 71069 :=
  certify _ 2 [2, 2, 109, 163] (primes_cons pr2 (primes_cons pr2 (primes_cons pr109 (primes_cons pr163 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9949661 : Nat.Prime 9949661 :=
  certify _ 2 [2, 2, 5, 7, 71069] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr71069 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3119 : Nat.Prime 3119 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr558593867863 : Nat.Prime 558593867863 :=
  certify _ 3 [2, 3, 3, 3119, 9949661] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3119 (primes_cons pr9949661 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2029 : Nat.Prime 2029 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr109567 : Nat.Prime 109567 :=
  certify _ 5 [2, 3, 3, 3, 2029] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr2029 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8552090451643294167284215845430577 : Nat.Prime 8552090451643294167284215845430577 :=
  certify _ 5 [2, 2, 2, 2, 7, 521, 109567, 558593867863, 2394642054053] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr521 (primes_cons pr109567 (primes_cons pr558593867863 (primes_cons pr2394642054053 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr748003 : Nat.Prime 748003 :=
  certify _ 3 [2, 3, 59, 2113] (primes_cons pr2 (primes_cons pr3 (primes_cons pr59 (primes_cons pr2113 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16456067 : Nat.Prime 16456067 :=
  certify _ 2 [2, 11, 748003] (primes_cons pr2 (primes_cons pr11 (primes_cons pr748003 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr403159 : Nat.Prime 403159 :=
  certify _ 6 [2, 3, 7, 29, 331] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr29 (primes_cons pr331 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13575169849 : Nat.Prime 13575169849 :=
  certify _ 7 [2, 2, 2, 3, 23, 61, 403159] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr23 (primes_cons pr61 (primes_cons pr403159 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr811 : Nat.Prime 811 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr241679 : Nat.Prime 241679 :=
  certify _ 7 [2, 149, 811] (primes_cons pr2 (primes_cons pr149 (primes_cons pr811 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr39635357 : Nat.Prime 39635357 :=
  certify _ 2 [2, 2, 41, 241679] (primes_cons pr2 (primes_cons pr2 (primes_cons pr41 (primes_cons pr241679 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr118045489728004660114900771693 : Nat.Prime 118045489728004660114900771693 :=
  certify _ 5 [2, 2, 3, 11, 101, 16456067, 39635357, 13575169849] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr101 (primes_cons pr16456067 (primes_cons pr39635357 (primes_cons pr13575169849 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr59863 : Nat.Prime 59863 :=
  certify _ 5 [2, 3, 11, 907] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr907 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr28266228606350171873833219583432237 : Nat.Prime 28266228606350171873833219583432237 :=
  certify _ 2 [2, 2, 59863, 118045489728004660114900771693] (primes_cons pr2 (primes_cons pr2 (primes_cons pr59863 (primes_cons pr118045489728004660114900771693 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1033 : Nat.Prime 1033 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr12329 : Nat.Prime 12329 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr105509 : Nat.Prime 105509 :=
  certify _ 2 [2, 2, 13, 2029] (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr2029 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr136027 : Nat.Prime 136027 :=
  certify _ 2 [2, 3, 3, 3, 11, 229] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr229 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr544109 : Nat.Prime 544109 :=
  certify _ 2 [2, 2, 136027] (primes_cons pr2 (primes_cons pr2 (primes_cons pr136027 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr40264067 : Nat.Prime 40264067 :=
  certify _ 2 [2, 37, 544109] (primes_cons pr2 (primes_cons pr37 (primes_cons pr544109 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr17474605079 : Nat.Prime 17474605079 :=
  certify _ 7 [2, 7, 31, 40264067] (primes_cons pr2 (primes_cons pr7 (primes_cons pr31 (primes_cons pr40264067 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr637823085383501 : Nat.Prime 637823085383501 :=
  certify _ 2 [2, 2, 5, 5, 5, 73, 17474605079] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 (primes_cons pr73 (primes_cons pr17474605079 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5102584683068009 : Nat.Prime 5102584683068009 :=
  certify _ 3 [2, 2, 2, 637823085383501] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr637823085383501 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr91846524295224163 : Nat.Prime 91846524295224163 :=
  certify _ 2 [2, 3, 3, 5102584683068009] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5102584683068009 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr367386097180896653 : Nat.Prime 367386097180896653 :=
  certify _ 2 [2, 2, 91846524295224163] (primes_cons pr2 (primes_cons pr2 (primes_cons pr91846524295224163 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5736855879663965294283797 : Nat.Prime 5736855879663965294283797 :=
  certify _ 2 [2, 2, 37, 105509, 367386097180896653] (primes_cons pr2 (primes_cons pr2 (primes_cons pr37 (primes_cons pr105509 (primes_cons pr367386097180896653 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr49975622861298477508017567510175837 : Nat.Prime 49975622861298477508017567510175837 :=
  certify _ 5 [2, 2, 3, 3, 19, 1033, 12329, 5736855879663965294283797] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr19 (primes_cons pr1033 (primes_cons pr12329 (primes_cons pr5736855879663965294283797 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr941 : Nat.Prime 941 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4720057 : Nat.Prime 4720057 :=
  certify _ 14 [2, 2, 2, 3, 11, 19, 941] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr19 (primes_cons pr941 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2520510439 : Nat.Prime 2520510439 :=
  certify _ 3 [2, 3, 89, 4720057] (primes_cons pr2 (primes_cons pr3 (primes_cons pr89 (primes_cons pr4720057 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr67943 : Nat.Prime 67943 :=
  certify _ 5 [2, 7, 23, 211] (primes_cons pr2 (primes_cons pr7 (primes_cons pr23 (primes_cons pr211 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr135887 : Nat.Prime 135887 :=
  certify _ 5 [2, 67943] (primes_cons pr2 (primes_cons pr67943 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr59093 : Nat.Prime 59093 :=
  certify _ 3 [2, 2, 11, 17, 79] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr17 (primes_cons pr79 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr98893 : Nat.Prime 98893 :=
  certify _ 2 [2, 2, 3, 3, 41, 67] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr41 (primes_cons pr67 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9719 : Nat.Prime 9719 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3310169834749 : Nat.Prime 3310169834749 :=
  certify _ 2 [2, 2, 3, 7, 41, 9719, 98893] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr41 (primes_cons pr9719 (primes_cons pr98893 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr73830246932400082592024358125565503 : Nat.Prime 73830246932400082592024358125565503 :=
  certify _ 5 [2, 19, 29, 59093, 135887, 2520510439, 3310169834749] (primes_cons pr2 (primes_cons pr19 (primes_cons pr29 (primes_cons pr59093 (primes_cons pr135887 (primes_cons pr2520510439 (primes_cons pr3310169834749 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr55217 : Nat.Prime 55217 :=
  certify _ 3 [2, 2, 2, 2, 7, 17, 29] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr17 (primes_cons pr29 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr993907 : Nat.Prime 993907 :=
  certify _ 5 [2, 3, 3, 55217] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr55217 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr409 : Nat.Prime 409 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1301 : Nat.Prime 1301 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr376662919 : Nat.Prime 376662919 :=
  certify _ 3 [2, 3, 73, 661, 1301] (primes_cons pr2 (primes_cons pr3 (primes_cons pr73 (primes_cons pr661 (primes_cons pr1301 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2221 : Nat.Prime 2221 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr62189 : Nat.Prime 62189 :=
  certify _ 2 [2, 2, 7, 2221] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr2221 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr218959630813289028287 : Nat.Prime 218959630813289028287 :=
  certify _ 5 [2, 13, 263, 1367, 62189, 376662919] (primes_cons pr2 (primes_cons pr13 (primes_cons pr263 (primes_cons pr1367 (primes_cons pr62189 (primes_cons pr376662919 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3941273354639202509167 : Nat.Prime 3941273354639202509167 :=
  certify _ 6 [2, 3, 3, 218959630813289028287] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr218959630813289028287 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr317544710080668715410066568637928559 : Nat.Prime 317544710080668715410066568637928559 :=
  certify _ 3 [2, 3, 3, 7, 11, 11, 13, 409, 993907, 3941273354639202509167] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr11 (primes_cons pr13 (primes_cons pr409 (primes_cons pr993907 (primes_cons pr3941273354639202509167 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr29863 : Nat.Prime 29863 :=
  certify _ 10 [2, 3, 3, 3, 7, 79] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr79 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2347 : Nat.Prime 2347 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr12615922981 : Nat.Prime 12615922981 :=
  certify _ 23 [2, 2, 3, 3, 5, 2347, 29863] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr2347 (primes_cons pr29863 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr34721 : Nat.Prime 34721 :=
  certify _ 3 [2, 2, 2, 2, 2, 5, 7, 31] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr31 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr90691253 : Nat.Prime 90691253 :=
  certify _ 2 [2, 2, 653, 34721] (primes_cons pr2 (primes_cons pr2 (primes_cons pr653 (primes_cons pr34721 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr181382507 : Nat.Prime 181382507 :=
  certify _ 2 [2, 90691253] (primes_cons pr2 (primes_cons pr90691253 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10157420393 : Nat.Prime 10157420393 :=
  certify _ 3 [2, 2, 2, 7, 181382507] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr181382507 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1901 : Nat.Prime 1901 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr651257 : Nat.Prime 651257 :=
  certify _ 3 [2, 2, 2, 127, 641] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr127 (primes_cons pr641 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13025141 : Nat.Prime 13025141 :=
  certify _ 2 [2, 2, 5, 651257] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr651257 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr235772271336403 : Nat.Prime 235772271336403 :=
  certify _ 3 [2, 3, 3, 23, 23, 1901, 13025141] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr23 (primes_cons pr23 (primes_cons pr1901 (primes_cons pr13025141 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr362557112773191194059750942067469589 : Nat.Prime 362557112773191194059750942067469589 :=
  certify _ 6 [2, 2, 3, 10157420393, 12615922981, 235772271336403] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr10157420393 (primes_cons pr12615922981 (primes_cons pr235772271336403 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1601 : Nat.Prime 1601 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr105667 : Nat.Prime 105667 :=
  certify _ 3 [2, 3, 11, 1601] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr1601 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr634003 : Nat.Prime 634003 :=
  certify _ 2 [2, 3, 105667] (primes_cons pr2 (primes_cons pr3 (primes_cons pr105667 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr21556103 : Nat.Prime 21556103 :=
  certify _ 5 [2, 17, 634003] (primes_cons pr2 (primes_cons pr17 (primes_cons pr634003 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr50273 : Nat.Prime 50273 :=
  certify _ 3 [2, 2, 2, 2, 2, 1571] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr1571 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2714743 : Nat.Prime 2714743 :=
  certify _ 5 [2, 3, 3, 3, 50273] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr50273 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr124878179 : Nat.Prime 124878179 :=
  certify _ 2 [2, 23, 2714743] (primes_cons pr2 (primes_cons pr23 (primes_cons pr2714743 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr91858493 : Nat.Prime 91858493 :=
  certify _ 2 [2, 2, 11, 43, 47, 1033] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr43 (primes_cons pr47 (primes_cons pr1033 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr183716987 : Nat.Prime 183716987 :=
  certify _ 2 [2, 91858493] (primes_cons pr2 (primes_cons pr91858493 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr638750159873393 : Nat.Prime 638750159873393 :=
  certify _ 3 [2, 2, 2, 2, 7, 37, 839, 183716987] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr37 (primes_cons pr839 (primes_cons pr183716987 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr513533229884504436863491987 : Nat.Prime 513533229884504436863491987 :=
  certify _ 2 [2, 3, 29, 37, 124878179, 638750159873393] (primes_cons pr2 (primes_cons pr3 (primes_cons pr29 (primes_cons pr37 (primes_cons pr124878179 (primes_cons pr638750159873393 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr464930558287148341289430068880759763 : Nat.Prime 464930558287148341289430068880759763 :=
  certify _ 2 [2, 3, 7, 21556103, 513533229884504436863491987] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr21556103 (primes_cons pr513533229884504436863491987 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr38377 : Nat.Prime 38377 :=
  certify _ 5 [2, 2, 2, 3, 3, 13, 41] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr13 (primes_cons pr41 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr761 : Nat.Prime 761 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr21881 : Nat.Prime 21881 :=
  certify _ 3 [2, 2, 2, 5, 547] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr547 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr946501209323 : Nat.Prime 946501209323 :=
  certify _ 2 [2, 97, 293, 761, 21881] (primes_cons pr2 (primes_cons pr97 (primes_cons pr293 (primes_cons pr761 (primes_cons pr21881 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10331 : Nat.Prime 10331 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr20663 : Nat.Prime 20663 :=
  certify _ 5 [2, 10331] (primes_cons pr2 (primes_cons pr10331 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr148246362893 : Nat.Prime 148246362893 :=
  certify _ 2 [2, 2, 29, 127, 487, 20663] (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 (primes_cons pr127 (primes_cons pr487 (primes_cons pr20663 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr27539 : Nat.Prime 27539 :=
  certify _ 2 [2, 7, 7, 281] (primes_cons pr2 (primes_cons pr7 (primes_cons pr7 (primes_cons pr281 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3449 : Nat.Prime 3449 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2045867927866125347813967785761462133 : Nat.Prime 2045867927866125347813967785761462133 :=
  certify _ 2 [2, 2, 3449, 27539, 38377, 148246362893, 946501209323] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3449 (primes_cons pr27539 (primes_cons pr38377 (primes_cons pr148246362893 (primes_cons pr946501209323 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2687 : Nat.Prime 2687 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr967321 : Nat.Prime 967321 :=
  certify _ 7 [2, 2, 2, 3, 3, 5, 2687] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr2687 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11607853 : Nat.Prime 11607853 :=
  certify _ 2 [2, 2, 3, 967321] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr967321 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2807353 : Nat.Prime 2807353 :=
  certify _ 7 [2, 2, 2, 3, 3, 3, 41, 317] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr41 (primes_cons pr317 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr348740081 : Nat.Prime 348740081 :=
  certify _ 15 [2, 2, 2, 2, 5, 13, 29, 31, 373] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr13 (primes_cons pr29 (primes_cons pr31 (primes_cons pr373 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4513 : Nat.Prime 4513 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr288833 : Nat.Prime 288833 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 4513] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr4513 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr577667 : Nat.Prime 577667 :=
  certify _ 2 [2, 288833] (primes_cons pr2 (primes_cons pr288833 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr805822545484109 : Nat.Prime 805822545484109 :=
  certify _ 2 [2, 2, 577667, 348740081] (primes_cons pr2 (primes_cons pr2 (primes_cons pr577667 (primes_cons pr348740081 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1611645090968219 : Nat.Prime 1611645090968219 :=
  certify _ 2 [2, 805822545484109] (primes_cons pr2 (primes_cons pr805822545484109 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr171929353880466295543667 : Nat.Prime 171929353880466295543667 :=
  certify _ 2 [2, 19, 2807353, 1611645090968219] (primes_cons pr2 (primes_cons pr19 (primes_cons pr2807353 (primes_cons pr1611645090968219 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8317 : Nat.Prime 8317 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr7900882168690369816274969813814378293 : Nat.Prime 7900882168690369816274969813814378293 :=
  certify _ 2 [2, 2, 7, 17, 8317, 11607853, 171929353880466295543667] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr17 (primes_cons pr8317 (primes_cons pr11607853 (primes_cons pr171929353880466295543667 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5407 : Nat.Prime 5407 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr32443 : Nat.Prime 32443 :=
  certify _ 2 [2, 3, 5407] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5407 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr324431 : Nat.Prime 324431 :=
  certify _ 7 [2, 5, 32443] (primes_cons pr2 (primes_cons pr5 (primes_cons pr32443 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3803 : Nat.Prime 3803 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr336230837 : Nat.Prime 336230837 :=
  certify _ 2 [2, 2, 23, 31, 31, 3803] (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr31 (primes_cons pr31 (primes_cons pr3803 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr654365730352661 : Nat.Prime 654365730352661 :=
  certify _ 3 [2, 2, 5, 31, 43, 73, 336230837] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr31 (primes_cons pr43 (primes_cons pr73 (primes_cons pr336230837 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11489 : Nat.Prime 11489 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr206803 : Nat.Prime 206803 :=
  certify _ 2 [2, 3, 3, 11489] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11489 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5279 : Nat.Prime 5279 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr48035373629 : Nat.Prime 48035373629 :=
  certify _ 2 [2, 2, 11, 5279, 206803] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr5279 (primes_cons pr206803 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr90832398749833081466707733395661864413 : Nat.Prime 90832398749833081466707733395661864413 :=
  certify _ 2 [2, 2, 3, 7, 107, 991, 324431, 48035373629, 654365730352661] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr107 (primes_cons pr991 (primes_cons pr324431 (primes_cons pr48035373629 (primes_cons pr654365730352661 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr967 : Nat.Prime 967 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr33019183 : Nat.Prime 33019183 :=
  certify _ 3 [2, 3, 3, 7, 271, 967] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr271 (primes_cons pr967 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6339683137 : Nat.Prime 6339683137 :=
  certify _ 11 [2, 2, 2, 2, 2, 2, 3, 33019183] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr33019183 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr633968313701 : Nat.Prime 633968313701 :=
  certify _ 2 [2, 2, 5, 5, 6339683137] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr6339683137 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15017 : Nat.Prime 15017 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr6066869 : Nat.Prime 6066869 :=
  certify _ 2 [2, 2, 101, 15017] (primes_cons pr2 (primes_cons pr2 (primes_cons pr101 (primes_cons pr15017 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5930844577856052884599 : Nat.Prime 5930844577856052884599 :=
  certify _ 3 [2, 3, 257, 6066869, 633968313701] (primes_cons pr2 (primes_cons pr3 (primes_cons pr257 (primes_cons pr6066869 (primes_cons pr633968313701 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr757577 : Nat.Prime 757577 :=
  certify _ 3 [2, 2, 2, 281, 337] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr281 (primes_cons pr337 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr22727311 : Nat.Prime 22727311 :=
  certify _ 3 [2, 3, 5, 757577] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr757577 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr33797 : Nat.Prime 33797 :=
  certify _ 3 [2, 2, 7, 17, 71] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr17 (primes_cons pr71 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1825039 : Nat.Prime 1825039 :=
  certify _ 3 [2, 3, 3, 3, 33797] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr33797 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr142680538941008935020359128691960497181 : Nat.Prime 142680538941008935020359128691960497181 :=
  certify _ 2 [2, 2, 5, 29, 1825039, 22727311, 5930844577856052884599] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr29 (primes_cons pr1825039 (primes_cons pr22727311 (primes_cons pr5930844577856052884599 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr228619 : Nat.Prime 228619 :=
  certify _ 3 [2, 3, 3, 13, 977] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr13 (primes_cons pr977 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10589 : Nat.Prime 10589 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr211781 : Nat.Prime 211781 :=
  certify _ 10 [2, 2, 5, 10589] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr10589 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr102925567 : Nat.Prime 102925567 :=
  certify _ 6 [2, 3, 3, 3, 3, 3, 211781] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr211781 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3289032742470978049 : Nat.Prime 3289032742470978049 :=
  certify _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 228619, 102925567] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr13 (primes_cons pr228619 (primes_cons pr102925567 primes_nil)))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr61981 : Nat.Prime 61981 :=
  certify _ 7 [2, 2, 3, 5, 1033] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1033 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10660733 : Nat.Prime 10660733 :=
  certify _ 2 [2, 2, 43, 61981] (primes_cons pr2 (primes_cons pr2 (primes_cons pr43 (primes_cons pr61981 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr911650997289262287960497843 : Nat.Prime 911650997289262287960497843 :=
  certify _ 2 [2, 13, 10660733, 3289032742470978049] (primes_cons pr2 (primes_cons pr13 (primes_cons pr10660733 (primes_cons pr3289032742470978049 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr683 : Nat.Prime 683 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr10267 : Nat.Prime 10267 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1601653 : Nat.Prime 1601653 :=
  certify _ 2 [2, 2, 3, 13, 10267] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr10267 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr32817869971 : Nat.Prime 32817869971 :=
  certify _ 2 [2, 3, 5, 683, 1601653] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr683 (primes_cons pr1601653 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr418858214431600765371222077943999615743 : Nat.Prime 418858214431600765371222077943999615743 :=
  certify _ 7 [2, 7, 32817869971, 911650997289262287960497843] (primes_cons pr2 (primes_cons pr7 (primes_cons pr32817869971 (primes_cons pr911650997289262287960497843 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9901 : Nat.Prime 9901 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr78311 : Nat.Prime 78311 :=
  certify _ 14 [2, 5, 41, 191] (primes_cons pr2 (primes_cons pr5 (primes_cons pr41 (primes_cons pr191 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr626489 : Nat.Prime 626489 :=
  certify _ 3 [2, 2, 2, 78311] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr78311 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3343 : Nat.Prime 3343 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4091833 : Nat.Prime 4091833 :=
  certify _ 5 [2, 2, 2, 3, 3, 17, 3343] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr17 (primes_cons pr3343 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16367333 : Nat.Prime 16367333 :=
  certify _ 2 [2, 2, 4091833] (primes_cons pr2 (primes_cons pr2 (primes_cons pr4091833 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr98203999 : Nat.Prime 98203999 :=
  certify _ 3 [2, 3, 16367333] (primes_cons pr2 (primes_cons pr3 (primes_cons pr16367333 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16980548135745037 : Nat.Prime 16980548135745037 :=
  certify _ 2 [2, 2, 3, 23, 626489, 98203999] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr23 (primes_cons pr626489 (primes_cons pr98203999 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3187 : Nat.Prime 3187 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2887 : Nat.Prime 2887 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr36803477 : Nat.Prime 36803477 :=
  certify _ 2 [2, 2, 2887, 3187] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2887 (primes_cons pr3187 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr25763 : Nat.Prime 25763 :=
  certify _ 5 [2, 11, 1171] (primes_cons pr2 (primes_cons pr11 (primes_cons pr1171 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr26587417 : Nat.Prime 26587417 :=
  certify _ 5 [2, 2, 2, 3, 43, 25763] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr43 (primes_cons pr25763 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr873555061600834774759452678246359878231 : Nat.Prime 873555061600834774759452678246359878231 :=
  certify _ 12 [2, 3, 3, 5, 59, 9901, 26587417, 36803477, 16980548135745037] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr59 (primes_cons pr9901 (primes_cons pr26587417 (primes_cons pr36803477 (primes_cons pr16980548135745037 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1039 : Nat.Prime 1039 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr241049 : Nat.Prime 241049 :=
  certify _ 3 [2, 2, 2, 29, 1039] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 (primes_cons pr1039 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr30854273 : Nat.Prime 30854273 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 241049] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr241049 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4703 : Nat.Prime 4703 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1451076459191 : Nat.Prime 1451076459191 :=
  certify _ 7 [2, 5, 4703, 30854273] (primes_cons pr2 (primes_cons pr5 (primes_cons pr4703 (primes_cons pr30854273 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr37727987938967 : Nat.Prime 37727987938967 :=
  certify _ 5 [2, 13, 1451076459191] (primes_cons pr2 (primes_cons pr13 (primes_cons pr1451076459191 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr47310896875464619 : Nat.Prime 47310896875464619 :=
  certify _ 2 [2, 3, 11, 19, 37727987938967] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr19 (primes_cons pr37727987938967 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5077 : Nat.Prime 5077 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr960789693746935482653 : Nat.Prime 960789693746935482653 :=
  certify _ 2 [2, 2, 5077, 47310896875464619] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5077 (primes_cons pr47310896875464619 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr660008796898535624460576522211133 : Nat.Prime 660008796898535624460576522211133 :=
  certify _ 2 [2, 2, 53, 53, 53, 709, 1627, 960789693746935482653] (primes_cons pr2 (primes_cons pr2 (primes_cons pr53 (primes_cons pr53 (primes_cons pr53 (primes_cons pr709 (primes_cons pr1627 (primes_cons pr960789693746935482653 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2426245138102768838367036141769901798641 : Nat.Prime 2426245138102768838367036141769901798641 :=
  certify _ 13 [2, 2, 2, 2, 3, 5, 17, 17, 53, 660008796898535624460576522211133] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr17 (primes_cons pr53 (primes_cons pr660008796898535624460576522211133 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr108929 : Nat.Prime 108929 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 23, 37] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr37 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr22349 : Nat.Prime 22349 :=
  certify _ 2 [2, 2, 37, 151] (primes_cons pr2 (primes_cons pr2 (primes_cons pr37 (primes_cons pr151 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr29977331 : Nat.Prime 29977331 :=
  certify _ 2 [2, 5, 53, 163, 347] (primes_cons pr2 (primes_cons pr5 (primes_cons pr53 (primes_cons pr163 (primes_cons pr347 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr59954663 : Nat.Prime 59954663 :=
  certify _ 5 [2, 29977331] (primes_cons pr2 (primes_cons pr29977331 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr19559 : Nat.Prime 19559 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr24080233 : Nat.Prime 24080233 :=
  certify _ 5 [2, 2, 2, 3, 11, 53, 1721] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr53 (primes_cons pr1721 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr722406991 : Nat.Prime 722406991 :=
  certify _ 3 [2, 3, 5, 24080233] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr24080233 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr335464631738999467233013 : Nat.Prime 335464631738999467233013 :=
  certify _ 2 [2, 2, 3, 3, 11, 19559, 59954663, 722406991] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr19559 (primes_cons pr59954663 (primes_cons pr722406991 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr322046046469439488543692481 : Nat.Prime 322046046469439488543692481 :=
  certify _ 14 [2, 2, 2, 2, 2, 2, 3, 5, 335464631738999467233013] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr335464631738999467233013 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5238730478702747035621124212626626995283 : Nat.Prime 5238730478702747035621124212626626995283 :=
  certify _ 2 [2, 13, 257, 22349, 108929, 322046046469439488543692481] (primes_cons pr2 (primes_cons pr13 (primes_cons pr257 (primes_cons pr22349 (primes_cons pr108929 (primes_cons pr322046046469439488543692481 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr130783 : Nat.Prime 130783 :=
  certify _ 6 [2, 3, 71, 307] (primes_cons pr2 (primes_cons pr3 (primes_cons pr71 (primes_cons pr307 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1569397 : Nat.Prime 1569397 :=
  certify _ 2 [2, 2, 3, 130783] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr130783 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr57389709497 : Nat.Prime 57389709497 :=
  certify _ 3 [2, 2, 2, 7, 653, 1569397] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr653 (primes_cons pr1569397 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr55897577050079 : Nat.Prime 55897577050079 :=
  certify _ 7 [2, 487, 57389709497] (primes_cons pr2 (primes_cons pr487 (primes_cons pr57389709497 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr447180616400633 : Nat.Prime 447180616400633 :=
  certify _ 3 [2, 2, 2, 55897577050079] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr55897577050079 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1671097 : Nat.Prime 1671097 :=
  certify _ 10 [2, 2, 2, 3, 7, 7, 7, 7, 29] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr7 (primes_cons pr7 (primes_cons pr29 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr23899 : Nat.Prime 23899 :=
  certify _ 2 [2, 3, 7, 569] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr569 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr21109689025356495180756967819 : Nat.Prime 21109689025356495180756967819 :=
  certify _ 2 [2, 3, 197, 23899, 1671097, 447180616400633] (primes_cons pr2 (primes_cons pr3 (primes_cons pr197 (primes_cons pr23899 (primes_cons pr1671097 (primes_cons pr447180616400633 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr49340713 : Nat.Prime 49340713 :=
  certify _ 13 [2, 2, 2, 3, 41, 41, 1223] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr41 (primes_cons pr41 (primes_cons pr1223 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr592088557 : Nat.Prime 592088557 :=
  certify _ 2 [2, 2, 3, 49340713] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr49340713 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8524185223972087403947559820167354378807 : Nat.Prime 8524185223972087403947559820167354378807 :=
  certify _ 5 [2, 11, 31, 592088557, 21109689025356495180756967819] (primes_cons pr2 (primes_cons pr11 (primes_cons pr31 (primes_cons pr592088557 (primes_cons pr21109689025356495180756967819 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3617 : Nat.Prime 3617 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2377 : Nat.Prime 2377 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5072519 : Nat.Prime 5072519 :=
  certify _ 7 [2, 11, 97, 2377] (primes_cons pr2 (primes_cons pr11 (primes_cons pr97 (primes_cons pr2377 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr881 : Nat.Prime 881 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr52861 : Nat.Prime 52861 :=
  certify _ 11 [2, 2, 3, 5, 881] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr881 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1657283693809 : Nat.Prime 1657283693809 :=
  certify _ 11 [2, 2, 2, 2, 3, 37, 127, 139, 52861] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 (primes_cons pr127 (primes_cons pr139 (primes_cons pr52861 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1445229649752559998046184711 : Nat.Prime 1445229649752559998046184711 :=
  certify _ 7 [2, 5, 7, 7, 97, 3617, 5072519, 1657283693809] (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr7 (primes_cons pr97 (primes_cons pr3617 (primes_cons pr5072519 (primes_cons pr1657283693809 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1499 : Nat.Prime 1499 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr35977 : Nat.Prime 35977 :=
  certify _ 10 [2, 2, 2, 3, 1499] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr1499 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16491737 : Nat.Prime 16491737 :=
  certify _ 3 [2, 2, 2, 23, 47, 1907] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr47 (primes_cons pr1907 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr157777849480116344267359068169313628282377 : Nat.Prime 157777849480116344267359068169313628282377 :=
  certify _ 3 [2, 2, 2, 23, 35977, 16491737, 1445229649752559998046184711] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr35977 (primes_cons pr16491737 (primes_cons pr1445229649752559998046184711 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5441 : Nat.Prime 5441 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr28123 : Nat.Prime 28123 :=
  certify _ 2 [2, 3, 43, 109] (primes_cons pr2 (primes_cons pr3 (primes_cons pr43 (primes_cons pr109 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2812301 : Nat.Prime 2812301 :=
  certify _ 2 [2, 2, 5, 5, 28123] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr28123 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2328585229 : Nat.Prime 2328585229 :=
  certify _ 6 [2, 2, 3, 3, 23, 2812301] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr23 (primes_cons pr2812301 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3061 : Nat.Prime 3061 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1049 : Nat.Prime 1049 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4616756520048355732337 : Nat.Prime 4616756520048355732337 :=
  certify _ 3 [2, 2, 2, 2, 7, 37, 149, 1049, 3061, 2328585229] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr37 (primes_cons pr149 (primes_cons pr1049 (primes_cons pr3061 (primes_cons pr2328585229 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1283 : Nat.Prime 1283 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr248903 : Nat.Prime 248903 :=
  certify _ 5 [2, 97, 1283] (primes_cons pr2 (primes_cons pr97 (primes_cons pr1283 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr701 : Nat.Prime 701 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr189271 : Nat.Prime 189271 :=
  certify _ 3 [2, 3, 3, 3, 5, 701] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr701 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr178290362521205805563745492948449581777861 : Nat.Prime 178290362521205805563745492948449581777861 :=
  certify _ 6 [2, 2, 3, 3, 3, 3, 3, 5, 31, 5441, 189271, 248903, 4616756520048355732337] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr31 (primes_cons pr5441 (primes_cons pr189271 (primes_cons pr248903 (primes_cons pr4616756520048355732337 primes_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9157 : Nat.Prime 9157 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr613 : Nat.Prime 613 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr40459 : Nat.Prime 40459 :=
  certify _ 2 [2, 3, 11, 613] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr613 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1579 : Nat.Prime 1579 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr75793 : Nat.Prime 75793 :=
  certify _ 10 [2, 2, 2, 2, 3, 1579] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr1579 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr505440410291263 : Nat.Prime 505440410291263 :=
  certify _ 5 [2, 3, 3, 9157, 40459, 75793] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr9157 (primes_cons pr40459 (primes_cons pr75793 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr72783419081941873 : Nat.Prime 72783419081941873 :=
  certify _ 5 [2, 2, 2, 2, 3, 3, 505440410291263] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr505440410291263 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5717 : Nat.Prime 5717 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3299797 : Nat.Prime 3299797 :=
  certify _ 2 [2, 2, 3, 3, 71, 1291] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr71 (primes_cons pr1291 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr971 : Nat.Prime 971 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25247 : Nat.Prime 25247 :=
  certify _ 5 [2, 13, 971] (primes_cons pr2 (primes_cons pr13 (primes_cons pr971 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr166619949719 : Nat.Prime 166619949719 :=
  certify _ 11 [2, 25247, 3299797] (primes_cons pr2 (primes_cons pr25247 (primes_cons pr3299797 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1790521 : Nat.Prime 1790521 :=
  certify _ 11 [2, 2, 2, 3, 5, 43, 347] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr43 (primes_cons pr347 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr479 : Nat.Prime 479 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1546022908383103495946846907873441763693187 : Nat.Prime 1546022908383103495946846907873441763693187 :=
  certify _ 2 [2, 13, 479, 5717, 1790521, 166619949719, 72783419081941873] (primes_cons pr2 (primes_cons pr13 (primes_cons pr479 (primes_cons pr5717 (primes_cons pr1790521 (primes_cons pr166619949719 (primes_cons pr72783419081941873 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr55073 : Nat.Prime 55073 :=
  certify _ 3 [2, 2, 2, 2, 2, 1721] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr1721 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr330439 : Nat.Prime 330439 :=
  certify _ 3 [2, 3, 55073] (primes_cons pr2 (primes_cons pr3 (primes_cons pr55073 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2081029 : Nat.Prime 2081029 :=
  certify _ 6 [2, 2, 3, 37, 43, 109] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 (primes_cons pr43 (primes_cons pr109 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6685213139950661 : Nat.Prime 6685213139950661 :=
  certify _ 3 [2, 2, 5, 7, 23, 151, 6607, 2081029] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr23 (primes_cons pr151 (primes_cons pr6607 (primes_cons pr2081029 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1867 : Nat.Prime 1867 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr235243 : Nat.Prime 235243 :=
  certify _ 2 [2, 3, 3, 7, 1867] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr1867 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr14197 : Nat.Prime 14197 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr149277695492996880940575861467 : Nat.Prime 149277695492996880940575861467 :=
  certify _ 2 [2, 3343, 14197, 235243, 6685213139950661] (primes_cons pr2 (primes_cons pr3343 (primes_cons pr14197 (primes_cons pr235243 (primes_cons pr6685213139950661 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2995005129653661702161827782249505332246899 : Nat.Prime 2995005129653661702161827782249505332246899 :=
  certify _ 2 [2, 7, 41, 139, 761, 330439, 149277695492996880940575861467] (primes_cons pr2 (primes_cons pr7 (primes_cons pr41 (primes_cons pr139 (primes_cons pr761 (primes_cons pr330439 (primes_cons pr149277695492996880940575861467 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2243 : Nat.Prime 2243 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr62310541 : Nat.Prime 62310541 :=
  certify _ 6 [2, 2, 3, 5, 463, 2243] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr463 (primes_cons pr2243 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr18568541219 : Nat.Prime 18568541219 :=
  certify _ 2 [2, 149, 62310541] (primes_cons pr2 (primes_cons pr149 (primes_cons pr62310541 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr295574039124043 : Nat.Prime 295574039124043 :=
  certify _ 2 [2, 3, 7, 379, 18568541219] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr379 (primes_cons pr18568541219 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10667 : Nat.Prime 10667 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr408953 : Nat.Prime 408953 :=
  certify _ 3 [2, 2, 2, 17, 31, 97] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr17 (primes_cons pr31 (primes_cons pr97 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr817907 : Nat.Prime 817907 :=
  certify _ 2 [2, 408953] (primes_cons pr2 (primes_cons pr408953 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16358141 : Nat.Prime 16358141 :=
  certify _ 3 [2, 2, 5, 817907] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr817907 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2212141 : Nat.Prime 2212141 :=
  certify _ 14 [2, 2, 3, 5, 7, 23, 229] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr23 (primes_cons pr229 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr72373028779763 : Nat.Prime 72373028779763 :=
  certify _ 2 [2, 2212141, 16358141] (primes_cons pr2 (primes_cons pr2212141 (primes_cons pr16358141 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12321939990075212926312312014536563 : Nat.Prime 12321939990075212926312312014536563 :=
  certify _ 2 [2, 3, 3, 3, 10667, 72373028779763, 295574039124043] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr10667 (primes_cons pr72373028779763 (primes_cons pr295574039124043 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10193 : Nat.Prime 10193 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25476455056301462817687435041301211844284879 : Nat.Prime 25476455056301462817687435041301211844284879 :=
  certify _ 3 [2, 3, 3, 59, 191, 10193, 12321939990075212926312312014536563] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr59 (primes_cons pr191 (primes_cons pr10193 (primes_cons pr12321939990075212926312312014536563 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr499 : Nat.Prime 499 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr52361 : Nat.Prime 52361 :=
  certify _ 6 [2, 2, 2, 5, 7, 11, 17] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr17 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2879 : Nat.Prime 2879 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr172741 : Nat.Prime 172741 :=
  certify _ 2 [2, 2, 3, 5, 2879] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr2879 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr72377097073 : Nat.Prime 72377097073 :=
  certify _ 10 [2, 2, 2, 2, 3, 7, 29, 43, 172741] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr29 (primes_cons pr43 (primes_cons pr172741 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7307 : Nat.Prime 7307 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr146141 : Nat.Prime 146141 :=
  certify _ 2 [2, 2, 5, 7307] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7307 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr292283 : Nat.Prime 292283 :=
  certify _ 2 [2, 146141] (primes_cons pr2 (primes_cons pr146141 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr84762071 : Nat.Prime 84762071 :=
  certify _ 7 [2, 5, 29, 292283] (primes_cons pr2 (primes_cons pr5 (primes_cons pr29 (primes_cons pr292283 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr61198215263 : Nat.Prime 61198215263 :=
  certify _ 5 [2, 19, 19, 84762071] (primes_cons pr2 (primes_cons pr19 (primes_cons pr19 (primes_cons pr84762071 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr290834140259392098890416628107 : Nat.Prime 290834140259392098890416628107 :=
  certify _ 2 [2, 3, 11, 19, 52361, 61198215263, 72377097073] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr19 (primes_cons pr52361 (primes_cons pr61198215263 (primes_cons pr72377097073 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7313315290962673718698416530378623 : Nat.Prime 7313315290962673718698416530378623 :=
  certify _ 5 [2, 3, 3, 11, 127, 290834140259392098890416628107] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr127 (primes_cons pr290834140259392098890416628107 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2111 : Nat.Prime 2111 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr206879 : Nat.Prime 206879 :=
  certify _ 7 [2, 7, 7, 2111] (primes_cons pr2 (primes_cons pr7 (primes_cons pr7 (primes_cons pr2111 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr63417707277578171376520556746379755471514173 : Nat.Prime 63417707277578171376520556746379755471514173 :=
  certify _ 2 [2, 2, 3, 7, 499, 206879, 7313315290962673718698416530378623] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr499 (primes_cons pr206879 (primes_cons pr7313315290962673718698416530378623 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr22157 : Nat.Prime 22157 :=
  certify _ 2 [2, 2, 29, 191] (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 (primes_cons pr191 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr93059401 : Nat.Prime 93059401 :=
  certify _ 13 [2, 2, 2, 3, 5, 5, 7, 22157] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr22157 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr75407 : Nat.Prime 75407 :=
  certify _ 5 [2, 37, 1019] (primes_cons pr2 (primes_cons pr37 (primes_cons pr1019 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1508141 : Nat.Prime 1508141 :=
  certify _ 2 [2, 2, 5, 75407] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr75407 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1423 : Nat.Prime 1423 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr947 : Nat.Prime 947 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr85358370590683 : Nat.Prime 85358370590683 :=
  certify _ 2 [2, 3, 7, 947, 1423, 1508141] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr947 (primes_cons pr1423 (primes_cons pr1508141 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11087 : Nat.Prime 11087 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr66523 : Nat.Prime 66523 :=
  certify _ 2 [2, 3, 11087] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11087 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr495877 : Nat.Prime 495877 :=
  certify _ 2 [2, 2, 3, 31, 31, 43] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr31 (primes_cons pr31 (primes_cons pr43 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2975263 : Nat.Prime 2975263 :=
  certify _ 3 [2, 3, 495877] (primes_cons pr2 (primes_cons pr3 (primes_cons pr495877 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1493601943459505990752416242537 : Nat.Prime 1493601943459505990752416242537 :=
  certify _ 3 [2, 2, 2, 43, 257, 66523, 2975263, 85358370590683] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr43 (primes_cons pr257 (primes_cons pr66523 (primes_cons pr2975263 (primes_cons pr85358370590683 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr154667466012022710285294094902920505233042143 : Nat.Prime 154667466012022710285294094902920505233042143 :=
  certify _ 5 [2, 3, 191, 971, 93059401, 1493601943459505990752416242537] (primes_cons pr2 (primes_cons pr3 (primes_cons pr191 (primes_cons pr971 (primes_cons pr93059401 (primes_cons pr1493601943459505990752416242537 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7265729 : Nat.Prime 7265729 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 107, 1061] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr107 (primes_cons pr1061 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3373 : Nat.Prime 3373 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr25667 : Nat.Prime 25667 :=
  certify _ 2 [2, 41, 313] (primes_cons pr2 (primes_cons pr41 (primes_cons pr313 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8213441 : Nat.Prime 8213441 :=
  certify _ 6 [2, 2, 2, 2, 2, 2, 5, 25667] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr25667 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr50867 : Nat.Prime 50867 :=
  certify _ 2 [2, 29, 877] (primes_cons pr2 (primes_cons pr29 (primes_cons pr877 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1932947 : Nat.Prime 1932947 :=
  certify _ 2 [2, 19, 50867] (primes_cons pr2 (primes_cons pr19 (primes_cons pr50867 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3506365859 : Nat.Prime 3506365859 :=
  certify _ 2 [2, 907, 1932947] (primes_cons pr2 (primes_cons pr907 (primes_cons pr1932947 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9733 : Nat.Prime 9733 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr38933 : Nat.Prime 38933 :=
  certify _ 2 [2, 2, 9733] (primes_cons pr2 (primes_cons pr2 (primes_cons pr9733 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8409529 : Nat.Prime 8409529 :=
  certify _ 13 [2, 2, 2, 3, 3, 3, 38933] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr38933 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2088930655064946713380404033217 : Nat.Prime 2088930655064946713380404033217 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 3, 167, 269, 8213441, 8409529, 3506365859] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr167 (primes_cons pr269 (primes_cons pr8213441 (primes_cons pr8409529 (primes_cons pr3506365859 primes_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr850538086676514441961211078362446486853371247 : Nat.Prime 850538086676514441961211078362446486853371247 :=
  certify _ 10 [2, 3, 3, 13, 71, 3373, 7265729, 2088930655064946713380404033217] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr13 (primes_cons pr71 (primes_cons pr3373 (primes_cons pr7265729 (primes_cons pr2088930655064946713380404033217 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4079 : Nat.Prime 4079 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr31285931 : Nat.Prime 31285931 :=
  certify _ 2 [2, 5, 13, 59, 4079] (primes_cons pr2 (primes_cons pr5 (primes_cons pr13 (primes_cons pr59 (primes_cons pr4079 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr26497 : Nat.Prime 26497 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 23] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr23 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr43661 : Nat.Prime 43661 :=
  certify _ 2 [2, 2, 5, 37, 59] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr37 (primes_cons pr59 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7039 : Nat.Prime 7039 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr614659559 : Nat.Prime 614659559 :=
  certify _ 13 [2, 7039, 43661] (primes_cons pr2 (primes_cons pr7039 (primes_cons pr43661 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr478271 : Nat.Prime 478271 :=
  certify _ 17 [2, 5, 13, 13, 283] (primes_cons pr2 (primes_cons pr5 (primes_cons pr13 (primes_cons pr13 (primes_cons pr283 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1261886832171921227347 : Nat.Prime 1261886832171921227347 :=
  certify _ 2 [2, 3, 3, 3, 3, 26497, 478271, 614659559] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr26497 (primes_cons pr478271 (primes_cons pr614659559 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr118674788909584758814577946501343 : Nat.Prime 118674788909584758814577946501343 :=
  certify _ 5 [2, 3, 3, 167, 31285931, 1261886832171921227347] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr167 (primes_cons pr31285931 (primes_cons pr1261886832171921227347 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr410852119204982435016068850787649467 : Nat.Prime 410852119204982435016068850787649467 :=
  certify _ 5 [2, 3, 577, 118674788909584758814577946501343] (primes_cons pr2 (primes_cons pr3 (primes_cons pr577 (primes_cons pr118674788909584758814577946501343 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr36479 : Nat.Prime 36479 :=
  certify _ 7 [2, 13, 23, 61] (primes_cons pr2 (primes_cons pr13 (primes_cons pr23 (primes_cons pr61 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2338046015210654462524383394829695725444109 : Nat.Prime 2338046015210654462524383394829695725444109 :=
  certify _ 7 [2, 2, 3, 13, 36479, 410852119204982435016068850787649467] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr36479 (primes_cons pr410852119204982435016068850787649467 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr897809669840891313609363223614603158570537857 : Nat.Prime 897809669840891313609363223614603158570537857 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 2338046015210654462524383394829695725444109] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr2338046015210654462524383394829695725444109 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4271 : Nat.Prime 4271 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr30067841 : Nat.Prime 30067841 :=
  certify _ 6 [2, 2, 2, 2, 2, 2, 2, 5, 11, 4271] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 (primes_cons pr4271 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr60135683 : Nat.Prime 60135683 :=
  certify _ 2 [2, 30067841] (primes_cons pr2 (primes_cons pr30067841 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13001 : Nat.Prime 13001 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr26003 : Nat.Prime 26003 :=
  certify _ 2 [2, 13001] (primes_cons pr2 (primes_cons pr13001 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr17169515652238021 : Nat.Prime 17169515652238021 :=
  certify _ 11 [2, 2, 3, 3, 5, 61, 26003, 60135683] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr61 (primes_cons pr26003 (primes_cons pr60135683 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6599 : Nat.Prime 6599 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr92387 : Nat.Prime 92387 :=
  certify _ 2 [2, 7, 6599] (primes_cons pr2 (primes_cons pr7 (primes_cons pr6599 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr495009547 : Nat.Prime 495009547 :=
  certify _ 3 [2, 3, 19, 47, 92387] (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr47 (primes_cons pr92387 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1138429 : Nat.Prime 1138429 :=
  certify _ 2 [2, 2, 3, 3, 3, 83, 127] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr83 (primes_cons pr127 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr27322297 : Nat.Prime 27322297 :=
  certify _ 10 [2, 2, 2, 3, 1138429] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr1138429 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr314747 : Nat.Prime 314747 :=
  certify _ 2 [2, 241, 653] (primes_cons pr2 (primes_cons pr241 (primes_cons pr653 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2569507455120815910298153735076031039094949 : Nat.Prime 2569507455120815910298153735076031039094949 :=
  certify _ 2 [2, 2, 11, 17, 47, 314747, 27322297, 495009547, 17169515652238021] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr17 (primes_cons pr47 (primes_cons pr314747 (primes_cons pr27322297 (primes_cons pr495009547 (primes_cons pr17169515652238021 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr631 : Nat.Prime 631 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr3242718408362469678796270013665951171337825639 : Nat.Prime 3242718408362469678796270013665951171337825639 :=
  certify _ 7 [2, 631, 2569507455120815910298153735076031039094949] (primes_cons pr2 (primes_cons pr631 (primes_cons pr2569507455120815910298153735076031039094949 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr503 : Nat.Prime 503 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr262567 : Nat.Prime 262567 :=
  certify _ 5 [2, 3, 3, 29, 503] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr29 (primes_cons pr503 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5843 : Nat.Prime 5843 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr13697 : Nat.Prime 13697 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr6821107 : Nat.Prime 6821107 :=
  certify _ 2 [2, 3, 83, 13697] (primes_cons pr2 (primes_cons pr3 (primes_cons pr83 (primes_cons pr13697 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2267 : Nat.Prime 2267 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr93418537 : Nat.Prime 93418537 :=
  certify _ 10 [2, 2, 2, 3, 17, 101, 2267] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr101 (primes_cons pr2267 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr560511223 : Nat.Prime 560511223 :=
  certify _ 5 [2, 3, 93418537] (primes_cons pr2 (primes_cons pr3 (primes_cons pr93418537 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr57172144747 : Nat.Prime 57172144747 :=
  certify _ 5 [2, 3, 17, 560511223] (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr560511223 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr26756563741597 : Nat.Prime 26756563741597 :=
  certify _ 6 [2, 2, 3, 3, 13, 57172144747] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr13 (primes_cons pr57172144747 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9109 : Nat.Prime 9109 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr4877 : Nat.Prime 4877 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr68279 : Nat.Prime 68279 :=
  certify _ 7 [2, 7, 4877] (primes_cons pr2 (primes_cons pr7 (primes_cons pr4877 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1789 : Nat.Prime 1789 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr11432198498827139014329432193 : Nat.Prime 11432198498827139014329432193 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 1789, 9109, 68279, 26756563741597] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr1789 (primes_cons pr9109 (primes_cons pr68279 (primes_cons pr26756563741597 primes_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5024697689112660839919987638790550259885492503 : Nat.Prime 5024697689112660839919987638790550259885492503 :=
  certify _ 3 [2, 3, 7, 5843, 262567, 6821107, 11432198498827139014329432193] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr5843 (primes_cons pr262567 (primes_cons pr6821107 (primes_cons pr11432198498827139014329432193 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr83063 : Nat.Prime 83063 :=
  certify _ 5 [2, 7, 17, 349] (primes_cons pr2 (primes_cons pr7 (primes_cons pr17 (primes_cons pr349 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr80903363 : Nat.Prime 80903363 :=
  certify _ 2 [2, 487, 83063] (primes_cons pr2 (primes_cons pr487 (primes_cons pr83063 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr812051 : Nat.Prime 812051 :=
  certify _ 2 [2, 5, 5, 109, 149] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr109 (primes_cons pr149 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr187513 : Nat.Prime 187513 :=
  certify _ 5 [2, 2, 2, 3, 13, 601] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr601 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr71263 : Nat.Prime 71263 :=
  certify _ 5 [2, 3, 3, 37, 107] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr37 (primes_cons pr107 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr712631 : Nat.Prime 712631 :=
  certify _ 29 [2, 5, 71263] (primes_cons pr2 (primes_cons pr5 (primes_cons pr71263 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5701049 : Nat.Prime 5701049 :=
  certify _ 3 [2, 2, 2, 712631] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr712631 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3917 : Nat.Prime 3917 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr94009 : Nat.Prime 94009 :=
  certify _ 13 [2, 2, 2, 3, 3917] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3917 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1128109 : Nat.Prime 1128109 :=
  certify _ 2 [2, 2, 3, 94009] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr94009 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr953 : Nat.Prime 953 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr75673936591816428289314757 : Nat.Prime 75673936591816428289314757 :=
  certify _ 5 [2, 2, 3, 3, 31, 59, 953, 187513, 1128109, 5701049] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr31 (primes_cons pr59 (primes_cons pr953 (primes_cons pr187513 (primes_cons pr1128109 (primes_cons pr5701049 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5297175561427149980252032991 : Nat.Prime 5297175561427149980252032991 :=
  certify _ 7 [2, 5, 7, 75673936591816428289314757] (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr75673936591816428289314757 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11908971399332540370034960027994136192312926261 : Nat.Prime 11908971399332540370034960027994136192312926261 :=
  certify _ 2 [2, 2, 5, 29, 59, 812051, 80903363, 5297175561427149980252032991] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr29 (primes_cons pr59 (primes_cons pr812051 (primes_cons pr80903363 (primes_cons pr5297175561427149980252032991 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6701 : Nat.Prime 6701 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr53609 : Nat.Prime 53609 :=
  certify _ 3 [2, 2, 2, 6701] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr6701 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr43969 : Nat.Prime 43969 :=
  certify _ 11 [2, 2, 2, 2, 2, 2, 3, 229] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr229 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15413 : Nat.Prime 15413 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2333 : Nat.Prime 2333 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr144697120697 : Nat.Prime 144697120697 :=
  certify _ 3 [2, 2, 2, 503, 2333, 15413] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr503 (primes_cons pr2333 (primes_cons pr15413 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr443 : Nat.Prime 443 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr9999728617128277 : Nat.Prime 9999728617128277 :=
  certify _ 2 [2, 2, 3, 13, 443, 144697120697] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr443 (primes_cons pr144697120697 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2292481444291799884307383 : Nat.Prime 2292481444291799884307383 :=
  certify _ 3 [2, 3, 11, 79, 43969, 9999728617128277] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr79 (primes_cons pr43969 (primes_cons pr9999728617128277 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5112623342616243347985796345111 : Nat.Prime 5112623342616243347985796345111 :=
  certify _ 3 [2, 3, 5, 79, 941, 2292481444291799884307383] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr79 (primes_cons pr941 (primes_cons pr2292481444291799884307383 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr13723 : Nat.Prime 13723 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr82339 : Nat.Prime 82339 :=
  certify _ 2 [2, 3, 13723] (primes_cons pr2 (primes_cons pr3 (primes_cons pr13723 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1683873173630715444119209941040378517 : Nat.Prime 1683873173630715444119209941040378517 :=
  certify _ 2 [2, 2, 82339, 5112623342616243347985796345111] (primes_cons pr2 (primes_cons pr2 (primes_cons pr82339 (primes_cons pr5112623342616243347985796345111 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr22501249964165891659103254402171697011651710193 : Nat.Prime 22501249964165891659103254402171697011651710193 :=
  certify _ 5 [2, 2, 2, 2, 3, 3, 3, 577, 53609, 1683873173630715444119209941040378517] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr577 (primes_cons pr53609 (primes_cons pr1683873173630715444119209941040378517 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4753841 : Nat.Prime 4753841 :=
  certify _ 6 [2, 2, 2, 2, 5, 7, 13, 653] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr653 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr9507683 : Nat.Prime 9507683 :=
  certify _ 2 [2, 4753841] (primes_cons pr2 (primes_cons pr4753841 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr47093 : Nat.Prime 47093 :=
  certify _ 2 [2, 2, 61, 193] (primes_cons pr2 (primes_cons pr2 (primes_cons pr61 (primes_cons pr193 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr941861 : Nat.Prime 941861 :=
  certify _ 2 [2, 2, 5, 47093] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr47093 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr5879 : Nat.Prime 5879 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr82307 : Nat.Prime 82307 :=
  certify _ 2 [2, 7, 5879] (primes_cons pr2 (primes_cons pr7 (primes_cons pr5879 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr423130904003 : Nat.Prime 423130904003 :=
  certify _ 2 [2, 919, 2797, 82307] (primes_cons pr2 (primes_cons pr919 (primes_cons pr2797 (primes_cons pr82307 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8747 : Nat.Prime 8747 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr9751219 : Nat.Prime 9751219 :=
  certify _ 3 [2, 3, 19, 23, 3719] (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr23 (primes_cons pr3719 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr793990787511437027815139 : Nat.Prime 793990787511437027815139 :=
  certify _ 2 [2, 11, 8747, 9751219, 423130904003] (primes_cons pr2 (primes_cons pr11 (primes_cons pr8747 (primes_cons pr9751219 (primes_cons pr423130904003 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr45708801516863074787790181999727839 : Nat.Prime 45708801516863074787790181999727839 :=
  certify _ 6 [2, 3, 61, 167, 941861, 793990787511437027815139] (primes_cons pr2 (primes_cons pr3 (primes_cons pr61 (primes_cons pr167 (primes_cons pr941861 (primes_cons pr793990787511437027815139 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1572047047010836893394052588800625242910951240099 : Nat.Prime 1572047047010836893394052588800625242910951240099 :=
  certify _ 2 [2, 13, 373, 373, 9507683, 45708801516863074787790181999727839] (primes_cons pr2 (primes_cons pr13 (primes_cons pr373 (primes_cons pr373 (primes_cons pr9507683 (primes_cons pr45708801516863074787790181999727839 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr225855697 : Nat.Prime 225855697 :=
  certify _ 5 [2, 2, 2, 2, 3, 11, 11, 37, 1051] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr11 (primes_cons pr37 (primes_cons pr1051 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3203 : Nat.Prime 3203 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2158823 : Nat.Prime 2158823 :=
  certify _ 5 [2, 337, 3203] (primes_cons pr2 (primes_cons pr337 (primes_cons pr3203 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr975164946729263 : Nat.Prime 975164946729263 :=
  certify _ 5 [2, 2158823, 225855697] (primes_cons pr2 (primes_cons pr2158823 (primes_cons pr225855697 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr31205278295336417 : Nat.Prime 31205278295336417 :=
  certify _ 3 [2, 2, 2, 2, 2, 975164946729263] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr975164946729263 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr301079 : Nat.Prime 301079 :=
  certify _ 7 [2, 29, 29, 179] (primes_cons pr2 (primes_cons pr29 (primes_cons pr29 (primes_cons pr179 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr52387747 : Nat.Prime 52387747 :=
  certify _ 3 [2, 3, 29, 301079] (primes_cons pr2 (primes_cons pr3 (primes_cons pr29 (primes_cons pr301079 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr314326483 : Nat.Prime 314326483 :=
  certify _ 7 [2, 3, 52387747] (primes_cons pr2 (primes_cons pr3 (primes_cons pr52387747 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr58851872265655987544588467 : Nat.Prime 58851872265655987544588467 :=
  certify _ 2 [2, 3, 314326483, 31205278295336417] (primes_cons pr2 (primes_cons pr3 (primes_cons pr314326483 (primes_cons pr31205278295336417 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1987 : Nat.Prime 1987 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1283603 : Nat.Prime 1283603 :=
  certify _ 6 [2, 17, 19, 1987] (primes_cons pr2 (primes_cons pr17 (primes_cons pr19 (primes_cons pr1987 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr84717799 : Nat.Prime 84717799 :=
  certify _ 3 [2, 3, 11, 1283603] (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr1283603 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3388711961 : Nat.Prime 3388711961 :=
  certify _ 3 [2, 2, 2, 5, 84717799] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr84717799 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2303759656232679067428772021997698907160973331731 : Nat.Prime 2303759656232679067428772021997698907160973331731 :=
  certify _ 3 [2, 3, 5, 7, 17, 29, 317, 523, 673, 3388711961, 58851872265655987544588467] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr17 (primes_cons pr29 (primes_cons pr317 (primes_cons pr523 (primes_cons pr673 (primes_cons pr3388711961 (primes_cons pr58851872265655987544588467 primes_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr44491 : Nat.Prime 44491 :=
  certify _ 13 [2, 3, 5, 1483] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr1483 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr266947 : Nat.Prime 266947 :=
  certify _ 2 [2, 3, 44491] (primes_cons pr2 (primes_cons pr3 (primes_cons pr44491 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8233 : Nat.Prime 8233 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr634846631 : Nat.Prime 634846631 :=
  certify _ 11 [2, 5, 11, 701, 8233] (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 (primes_cons pr701 (primes_cons pr8233 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10657 : Nat.Prime 10657 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr1385411 : Nat.Prime 1385411 :=
  certify _ 2 [2, 5, 13, 10657] (primes_cons pr2 (primes_cons pr5 (primes_cons pr13 (primes_cons pr10657 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15959 : Nat.Prime 15959 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr606443 : Nat.Prime 606443 :=
  certify _ 2 [2, 19, 15959] (primes_cons pr2 (primes_cons pr19 (primes_cons pr15959 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr565204877 : Nat.Prime 565204877 :=
  certify _ 2 [2, 2, 233, 606443] (primes_cons pr2 (primes_cons pr2 (primes_cons pr233 (primes_cons pr606443 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1770242835586952617417 : Nat.Prime 1770242835586952617417 :=
  certify _ 15 [2, 2, 2, 3, 3, 17, 1847, 1385411, 565204877] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr17 (primes_cons pr1847 (primes_cons pr1385411 (primes_cons pr565204877 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4229 : Nat.Prime 4229 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr253741 : Nat.Prime 253741 :=
  certify _ 7 [2, 2, 3, 5, 4229] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr4229 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16091 : Nat.Prime 16091 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr32183 : Nat.Prime 32183 :=
  certify _ 5 [2, 16091] (primes_cons pr2 (primes_cons pr16091 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2110585127673768171664901804929847 : Nat.Prime 2110585127673768171664901804929847 :=
  certify _ 5 [2, 73, 32183, 253741, 1770242835586952617417] (primes_cons pr2 (primes_cons pr73 (primes_cons pr32183 (primes_cons pr253741 (primes_cons pr1770242835586952617417 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6438270841753671769308626206183887001912398476023 : Nat.Prime 6438270841753671769308626206183887001912398476023 :=
  certify _ 3 [2, 3, 3, 266947, 634846631, 2110585127673768171664901804929847] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr266947 (primes_cons pr634846631 (primes_cons pr2110585127673768171664901804929847 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16061 : Nat.Prime 16061 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5589229 : Nat.Prime 5589229 :=
  certify _ 2 [2, 2, 3, 29, 16061] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr29 (primes_cons pr16061 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7273429 : Nat.Prime 7273429 :=
  certify _ 10 [2, 2, 3, 19, 19, 23, 73] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr19 (primes_cons pr23 (primes_cons pr73 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr244219 : Nat.Prime 244219 :=
  certify _ 14 [2, 3, 13, 31, 101] (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr31 (primes_cons pr101 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6838133 : Nat.Prime 6838133 :=
  certify _ 2 [2, 2, 7, 244219] (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr244219 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr82057597 : Nat.Prime 82057597 :=
  certify _ 2 [2, 2, 3, 6838133] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr6838133 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1095797150339 : Nat.Prime 1095797150339 :=
  certify _ 2 [2, 11, 607, 82057597] (primes_cons pr2 (primes_cons pr11 (primes_cons pr607 (primes_cons pr82057597 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr7583 : Nat.Prime 7583 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2056664535857 : Nat.Prime 2056664535857 :=
  certify _ 3 [2, 2, 2, 2, 7, 571, 4241, 7583] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr571 (primes_cons pr4241 (primes_cons pr7583 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr12414027138432853 : Nat.Prime 12414027138432853 :=
  certify _ 2 [2, 2, 3, 503, 2056664535857] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr503 (primes_cons pr2056664535857 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr74484162830597119 : Nat.Prime 74484162830597119 :=
  certify _ 3 [2, 3, 12414027138432853] (primes_cons pr2 (primes_cons pr3 (primes_cons pr12414027138432853 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr53542413894101277870677027311697 : Nat.Prime 53542413894101277870677027311697 :=
  certify _ 3 [2, 2, 2, 2, 41, 1095797150339, 74484162830597119] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr41 (primes_cons pr1095797150339 (primes_cons pr74484162830597119 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr16250885862456438302728403266100709990940241674283 : Nat.Prime 16250885862456438302728403266100709990940241674283 :=
  certify _ 2 [2, 3733, 5589229, 7273429, 53542413894101277870677027311697] (primes_cons pr2 (primes_cons pr3733 (primes_cons pr5589229 (primes_cons pr7273429 (primes_cons pr53542413894101277870677027311697 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr11329 : Nat.Prime 11329 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr2909 : Nat.Prime 2909 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr720903310660241 : Nat.Prime 720903310660241 :=
  certify _ 3 [2, 2, 2, 2, 5, 47, 107, 467, 1319, 2909] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr47 (primes_cons pr107 (primes_cons pr467 (primes_cons pr1319 (primes_cons pr2909 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr80863735213563091513229461 : Nat.Prime 80863735213563091513229461 :=
  certify _ 6 [2, 2, 3, 5, 17, 17, 571, 11329, 720903310660241] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr17 (primes_cons pr571 (primes_cons pr11329 (primes_cons pr720903310660241 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr271363 : Nat.Prime 271363 :=
  certify _ 2 [2, 3, 7, 7, 13, 71] (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr13 (primes_cons pr71 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr87773703115032484809217944901373 : Nat.Prime 87773703115032484809217944901373 :=
  certify _ 2 [2, 2, 271363, 80863735213563091513229461] (primes_cons pr2 (primes_cons pr2 (primes_cons pr271363 (primes_cons pr80863735213563091513229461 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2469425363438323927622537661855227983 : Nat.Prime 2469425363438323927622537661855227983 :=
  certify _ 3 [2, 3, 3, 3, 521, 87773703115032484809217944901373] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr521 (primes_cons pr87773703115032484809217944901373 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr24694253634383239276225376618552279831 : Nat.Prime 24694253634383239276225376618552279831 :=
  certify _ 13 [2, 5, 2469425363438323927622537661855227983] (primes_cons pr2 (primes_cons pr5 (primes_cons pr2469425363438323927622537661855227983 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr62423 : Nat.Prime 62423 :=
  certify _ 5 [2, 23, 23, 59] (primes_cons pr2 (primes_cons pr23 (primes_cons pr23 (primes_cons pr59 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr124847 : Nat.Prime 124847 :=
  certify _ 5 [2, 62423] (primes_cons pr2 (primes_cons pr62423 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr749083 : Nat.Prime 749083 :=
  certify _ 3 [2, 3, 124847] (primes_cons pr2 (primes_cons pr3 (primes_cons pr124847 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr4969416623 : Nat.Prime 4969416623 :=
  certify _ 5 [2, 31, 107, 749083] (primes_cons pr2 (primes_cons pr31 (primes_cons pr107 (primes_cons pr749083 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr30188144487807429468517775314616630478332881555399 : Nat.Prime 30188144487807429468517775314616630478332881555399 :=
  certify _ 3 [2, 3, 41, 4969416623, 24694253634383239276225376618552279831] (primes_cons pr2 (primes_cons pr3 (primes_cons pr41 (primes_cons pr4969416623 (primes_cons pr24694253634383239276225376618552279831 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr135757 : Nat.Prime 135757 :=
  certify _ 2 [2, 2, 3, 3, 3, 3, 419] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr419 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr8147 : Nat.Prime 8147 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr100069 : Nat.Prime 100069 :=
  certify _ 10 [2, 2, 3, 31, 269] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr31 (primes_cons pr269 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2281 : Nat.Prime 2281 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr16843 : Nat.Prime 16843 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr262740458399 : Nat.Prime 262740458399 :=
  certify _ 17 [2, 11, 31, 89, 257, 16843] (primes_cons pr2 (primes_cons pr11 (primes_cons pr31 (primes_cons pr89 (primes_cons pr257 (primes_cons pr16843 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr235691732503958120629231 : Nat.Prime 235691732503958120629231 :=
  certify _ 6 [2, 3, 5, 131, 2281, 100069, 262740458399] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr131 (primes_cons pr2281 (primes_cons pr100069 (primes_cons pr262740458399 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr654548777719281691489855430414223411653 : Nat.Prime 654548777719281691489855430414223411653 :=
  certify _ 3 [2, 2, 11, 149, 383, 8147, 135757, 235691732503958120629231] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr149 (primes_cons pr383 (primes_cons pr8147 (primes_cons pr135757 (primes_cons pr235691732503958120629231 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3927292666315690148939132582485340469919 : Nat.Prime 3927292666315690148939132582485340469919 :=
  certify _ 3 [2, 3, 654548777719281691489855430414223411653] (primes_cons pr2 (primes_cons pr3 (primes_cons pr654548777719281691489855430414223411653 primes_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1979 : Nat.Prime 1979 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr94993 : Nat.Prime 94993 :=
  certify _ 10 [2, 2, 2, 2, 3, 1979] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr1979 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr116081447 : Nat.Prime 116081447 :=
  certify _ 5 [2, 13, 47, 94993] (primes_cons pr2 (primes_cons pr13 (primes_cons pr47 (primes_cons pr94993 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr96647792885663655914010005321145977743601788472117 : Nat.Prime 96647792885663655914010005321145977743601788472117 :=
  certify _ 2 [2, 2, 53, 116081447, 3927292666315690148939132582485340469919] (primes_cons pr2 (primes_cons pr2 (primes_cons pr53 (primes_cons pr116081447 (primes_cons pr3927292666315690148939132582485340469919 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr35153 : Nat.Prime 35153 :=
  certify _ 3 [2, 2, 2, 2, 13, 13, 13] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr13 (primes_cons pr13 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr27941 : Nat.Prime 27941 :=
  certify _ 2 [2, 2, 5, 11, 127] (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 (primes_cons pr127 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr148254947 : Nat.Prime 148254947 :=
  certify _ 6 [2, 7, 379, 27941] (primes_cons pr2 (primes_cons pr7 (primes_cons pr379 (primes_cons pr27941 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1186039577 : Nat.Prime 1186039577 :=
  certify _ 3 [2, 2, 2, 148254947] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr148254947 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr6673 : Nat.Prime 6673 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr8888437 : Nat.Prime 8888437 :=
  certify _ 2 [2, 2, 3, 3, 37, 6673] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr37 (primes_cons pr6673 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1096371958205799497 : Nat.Prime 1096371958205799497 :=
  certify _ 3 [2, 2, 2, 13, 8888437, 1186039577] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr8888437 (primes_cons pr1186039577 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr15233 : Nat.Prime 15233 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr30467 : Nat.Prime 30467 :=
  certify _ 2 [2, 15233] (primes_cons pr2 (primes_cons pr15233 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr61469 : Nat.Prime 61469 :=
  certify _ 2 [2, 2, 11, 11, 127] (primes_cons pr2 (primes_cons pr2 (primes_cons pr11 (primes_cons pr11 (primes_cons pr127 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2247331227601 : Nat.Prime 2247331227601 :=
  certify _ 7 [2, 2, 2, 2, 3, 5, 5, 30467, 61469] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr30467 (primes_cons pr61469 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr19711287509935613191925426533577 : Nat.Prime 19711287509935613191925426533577 :=
  certify _ 3 [2, 2, 2, 2247331227601, 1096371958205799497] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2247331227601 (primes_cons pr1096371958205799497 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1243089065476057666967248964514278460436811 : Nat.Prime 1243089065476057666967248964514278460436811 :=
  certify _ 2 [2, 5, 17, 61, 173, 35153, 19711287509935613191925426533577] (primes_cons pr2 (primes_cons pr5 (primes_cons pr17 (primes_cons pr61 (primes_cons pr173 (primes_cons pr35153 (primes_cons pr19711287509935613191925426533577 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr243007563193180132781661219304160147225084885561729 : Nat.Prime 243007563193180132781661219304160147225084885561729 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 263, 5807, 1243089065476057666967248964514278460436811] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr263 (primes_cons pr5807 (primes_cons pr1243089065476057666967248964514278460436811 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr10433 : Nat.Prime 10433 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr41627671 : Nat.Prime 41627671 :=
  certify _ 3 [2, 3, 5, 7, 19, 10433] (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr19 (primes_cons pr10433 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr499532053 : Nat.Prime 499532053 :=
  certify _ 2 [2, 2, 3, 41627671] (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr41627671 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1733 : Nat.Prime 1733 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr804113 : Nat.Prime 804113 :=
  certify _ 5 [2, 2, 2, 2, 29, 1733] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 (primes_cons pr1733 primes_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1608227 : Nat.Prime 1608227 :=
  certify _ 2 [2, 804113] (primes_cons pr2 (primes_cons pr804113 primes_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr1026048827 : Nat.Prime 1026048827 :=
  certify _ 2 [2, 11, 29, 1608227] (primes_cons pr2 (primes_cons pr11 (primes_cons pr29 (primes_cons pr1608227 primes_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr50771969 : Nat.Prime 50771969 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 1907] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr1907 primes_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2287 : Nat.Prime 2287 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr5839 : Nat.Prime 5839 := by norm_num1

set_option maxRecDepth 8192 in
private theorem pr81019 : Nat.Prime 81019 :=
  certify _ 2 [2, 3, 3, 7, 643] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr643 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr300524837568457331 : Nat.Prime 300524837568457331 :=
  certify _ 2 [2, 5, 281, 331, 683, 5839, 81019] (primes_cons pr2 (primes_cons pr5 (primes_cons pr281 (primes_cons pr331 (primes_cons pr683 (primes_cons pr5839 (primes_cons pr81019 primes_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr2512482458685148980581780742697 : Nat.Prime 2512482458685148980581780742697 :=
  certify _ 10 [2, 2, 2, 3, 3, 2287, 50771969, 300524837568457331] (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr2287 (primes_cons pr50771969 (primes_cons pr300524837568457331 primes_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr135674052768998044951416160105639 : Nat.Prime 135674052768998044951416160105639 :=
  certify _ 6 [2, 3, 3, 3, 2512482458685148980581780742697] (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr2512482458685148980581780742697 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem pr3476947964407768382127580408559781922605689293750451 : Nat.Prime 3476947964407768382127580408559781922605689293750451 :=
  certify _ 2 [2, 5, 5, 499532053, 1026048827, 135674052768998044951416160105639] (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr499532053 (primes_cons pr1026048827 (primes_cons pr135674052768998044951416160105639 primes_nil)))))) (by decide +kernel)

private def baseChunk0 : List ℕ := [5, 11, 17, 31, 37, 41, 157, 281, 419, 467, 1297, 1889]
set_option maxRecDepth 8192 in
private theorem roots0 : ∀ q ∈ baseChunk0, Nat.Prime q :=
  (primes_cons pr5 (primes_cons pr11 (primes_cons pr17 (primes_cons pr31 (primes_cons pr37 (primes_cons pr41 (primes_cons pr157 (primes_cons pr281 (primes_cons pr419 (primes_cons pr467 (primes_cons pr1297 (primes_cons pr1889 primes_nil))))))))))))

private def baseChunk1 : List ℕ := [7159, 7883, 37273, 38707, 47297, 48413, 168281, 302171, 303049, 770359, 1348331, 2149349]
set_option maxRecDepth 8192 in
private theorem roots1 : ∀ q ∈ baseChunk1, Nat.Prime q :=
  (primes_cons pr7159 (primes_cons pr7883 (primes_cons pr37273 (primes_cons pr38707 (primes_cons pr47297 (primes_cons pr48413 (primes_cons pr168281 (primes_cons pr302171 (primes_cons pr303049 (primes_cons pr770359 (primes_cons pr1348331 (primes_cons pr2149349 primes_nil))))))))))))

private def baseChunk2 : List ℕ := [2315141, 2468419, 3348061, 16388179, 24260857, 31066601, 58325647, 58808371, 79764439, 224890333, 506104609, 553672349]
set_option maxRecDepth 8192 in
private theorem roots2 : ∀ q ∈ baseChunk2, Nat.Prime q :=
  (primes_cons pr2315141 (primes_cons pr2468419 (primes_cons pr3348061 (primes_cons pr16388179 (primes_cons pr24260857 (primes_cons pr31066601 (primes_cons pr58325647 (primes_cons pr58808371 (primes_cons pr79764439 (primes_cons pr224890333 (primes_cons pr506104609 (primes_cons pr553672349 primes_nil))))))))))))

private def baseChunk3 : List ℕ := [773306279, 1080905599, 1328458291, 3695650549, 11547657287, 23207964019, 35854923563, 36329935009, 63709114999, 68183906149, 75963333073, 193947750223]
set_option maxRecDepth 8192 in
private theorem roots3 : ∀ q ∈ baseChunk3, Nat.Prime q :=
  (primes_cons pr773306279 (primes_cons pr1080905599 (primes_cons pr1328458291 (primes_cons pr3695650549 (primes_cons pr11547657287 (primes_cons pr23207964019 (primes_cons pr35854923563 (primes_cons pr36329935009 (primes_cons pr63709114999 (primes_cons pr68183906149 (primes_cons pr75963333073 (primes_cons pr193947750223 primes_nil))))))))))))

private def baseChunk4 : List ℕ := [596783784613, 817594891133, 1325912031617, 2171481562183, 4815679040299, 5054335481491, 6213721628603, 8519821770833, 12720354922309, 17845308772913, 29290330490803, 31197704522059]
set_option maxRecDepth 8192 in
private theorem roots4 : ∀ q ∈ baseChunk4, Nat.Prime q :=
  (primes_cons pr596783784613 (primes_cons pr817594891133 (primes_cons pr1325912031617 (primes_cons pr2171481562183 (primes_cons pr4815679040299 (primes_cons pr5054335481491 (primes_cons pr6213721628603 (primes_cons pr8519821770833 (primes_cons pr12720354922309 (primes_cons pr17845308772913 (primes_cons pr29290330490803 (primes_cons pr31197704522059 primes_nil))))))))))))

private def baseChunk5 : List ℕ := [47991518496023, 93319493968769, 227744787147869, 307728630572063, 662296195691371, 1224993079657241, 1318563461713159, 1588473507031987, 3860105345303771, 5157595818848573, 6473799813159167, 8716224151137539]
set_option maxRecDepth 8192 in
private theorem roots5 : ∀ q ∈ baseChunk5, Nat.Prime q :=
  (primes_cons pr47991518496023 (primes_cons pr93319493968769 (primes_cons pr227744787147869 (primes_cons pr307728630572063 (primes_cons pr662296195691371 (primes_cons pr1224993079657241 (primes_cons pr1318563461713159 (primes_cons pr1588473507031987 (primes_cons pr3860105345303771 (primes_cons pr5157595818848573 (primes_cons pr6473799813159167 (primes_cons pr8716224151137539 primes_nil))))))))))))

private def baseChunk6 : List ℕ := [8853527199026833, 12216290283847873, 68663330567300543, 132777484000711607, 235162029597220949, 436610002347003091, 572051332152416351, 675948359488611961, 2107943441369669767, 3116514004547395303, 4123018885356807419, 7359666446796949177]
set_option maxRecDepth 8192 in
private theorem roots6 : ∀ q ∈ baseChunk6, Nat.Prime q :=
  (primes_cons pr8853527199026833 (primes_cons pr12216290283847873 (primes_cons pr68663330567300543 (primes_cons pr132777484000711607 (primes_cons pr235162029597220949 (primes_cons pr436610002347003091 (primes_cons pr572051332152416351 (primes_cons pr675948359488611961 (primes_cons pr2107943441369669767 (primes_cons pr3116514004547395303 (primes_cons pr4123018885356807419 (primes_cons pr7359666446796949177 primes_nil))))))))))))

private def baseChunk7 : List ℕ := [9239143493384199767, 12148380274329267953, 24891646324659766111, 34312172008386704867, 38977088290742767877, 41675019738155757869, 54792266357111573977, 116098211065923004811, 235848074932029119767, 413620088073801800179, 517445079826349032063, 922368877494083495159]
set_option maxRecDepth 8192 in
private theorem roots7 : ∀ q ∈ baseChunk7, Nat.Prime q :=
  (primes_cons pr9239143493384199767 (primes_cons pr12148380274329267953 (primes_cons pr24891646324659766111 (primes_cons pr34312172008386704867 (primes_cons pr38977088290742767877 (primes_cons pr41675019738155757869 (primes_cons pr54792266357111573977 (primes_cons pr116098211065923004811 (primes_cons pr235848074932029119767 (primes_cons pr413620088073801800179 (primes_cons pr517445079826349032063 (primes_cons pr922368877494083495159 primes_nil))))))))))))

private def baseChunk8 : List ℕ := [1085184200112496233647, 1678833197237156918723, 2584945034754368663269, 3402657732903080948239, 13519922658044224881409, 20037765192130798471427, 30476600038399171050917, 59279443144633310107081, 101236245059179644752981, 117522213920113321782509, 119326009692356394714823, 219280472281628107679639]
set_option maxRecDepth 8192 in
private theorem roots8 : ∀ q ∈ baseChunk8, Nat.Prime q :=
  (primes_cons pr1085184200112496233647 (primes_cons pr1678833197237156918723 (primes_cons pr2584945034754368663269 (primes_cons pr3402657732903080948239 (primes_cons pr13519922658044224881409 (primes_cons pr20037765192130798471427 (primes_cons pr30476600038399171050917 (primes_cons pr59279443144633310107081 (primes_cons pr101236245059179644752981 (primes_cons pr117522213920113321782509 (primes_cons pr119326009692356394714823 (primes_cons pr219280472281628107679639 primes_nil))))))))))))

private def baseChunk9 : List ℕ := [224650819641380626270523, 281529529255193160781291, 324119988313660888920811, 384743076954196707533903, 428851508588558660627809, 495600486788862036745067, 974398217336870116610009, 2484255110805735721252829, 5907844460910617889269777, 12693426492169413316475339, 16723314280134459560133661, 19458318153784613654141029]
set_option maxRecDepth 8192 in
private theorem roots9 : ∀ q ∈ baseChunk9, Nat.Prime q :=
  (primes_cons pr224650819641380626270523 (primes_cons pr281529529255193160781291 (primes_cons pr324119988313660888920811 (primes_cons pr384743076954196707533903 (primes_cons pr428851508588558660627809 (primes_cons pr495600486788862036745067 (primes_cons pr974398217336870116610009 (primes_cons pr2484255110805735721252829 (primes_cons pr5907844460910617889269777 (primes_cons pr12693426492169413316475339 (primes_cons pr16723314280134459560133661 (primes_cons pr19458318153784613654141029 primes_nil))))))))))))

private def baseChunk10 : List ℕ := [39022390165518103943194777, 54255760494211429040961587, 64271226855658702418693309, 66974230245831828878019931, 156868112756555381527681481, 417587887057433733042492637, 430999207044354458607335087, 972155829004977255086298091, 1290462259633255525279087553, 3997741457412549595391578927, 5619952983460144623024954361, 7258102029669117491938997933]
set_option maxRecDepth 8192 in
private theorem roots10 : ∀ q ∈ baseChunk10, Nat.Prime q :=
  (primes_cons pr39022390165518103943194777 (primes_cons pr54255760494211429040961587 (primes_cons pr64271226855658702418693309 (primes_cons pr66974230245831828878019931 (primes_cons pr156868112756555381527681481 (primes_cons pr417587887057433733042492637 (primes_cons pr430999207044354458607335087 (primes_cons pr972155829004977255086298091 (primes_cons pr1290462259633255525279087553 (primes_cons pr3997741457412549595391578927 (primes_cons pr5619952983460144623024954361 (primes_cons pr7258102029669117491938997933 primes_nil))))))))))))

private def baseChunk11 : List ℕ := [8872623518935722989353251883, 17428654025299338987058823957, 29823574958156573672911581961, 41159798208047035943830644623, 166137418679886939009574000201, 166587323506774213995566914939, 180785722311350801340358391737, 306622953722158154212166302093, 407149802097932056954383534691, 644667831676459257280097968343, 895390102880586025171893983183, 1264815834568674710444208887761]
set_option maxRecDepth 8192 in
private theorem roots11 : ∀ q ∈ baseChunk11, Nat.Prime q :=
  (primes_cons pr8872623518935722989353251883 (primes_cons pr17428654025299338987058823957 (primes_cons pr29823574958156573672911581961 (primes_cons pr41159798208047035943830644623 (primes_cons pr166137418679886939009574000201 (primes_cons pr166587323506774213995566914939 (primes_cons pr180785722311350801340358391737 (primes_cons pr306622953722158154212166302093 (primes_cons pr407149802097932056954383534691 (primes_cons pr644667831676459257280097968343 (primes_cons pr895390102880586025171893983183 (primes_cons pr1264815834568674710444208887761 primes_nil))))))))))))

private def baseChunk12 : List ℕ := [1603537573661678376403687559647, 2533682526329841487740406547957, 3191488833255147267076391857319, 10138784846024441760437146581709, 39900561313946301681195437929873, 64544437059542932696040004327287, 66066066010348931520315059947109, 76306705239631129869291073833733, 80169351963161265122900536277887, 142566705968036019505694366998829, 250601860866376181315634828733483, 303534059169581075924365821325949]
set_option maxRecDepth 8192 in
private theorem roots12 : ∀ q ∈ baseChunk12, Nat.Prime q :=
  (primes_cons pr1603537573661678376403687559647 (primes_cons pr2533682526329841487740406547957 (primes_cons pr3191488833255147267076391857319 (primes_cons pr10138784846024441760437146581709 (primes_cons pr39900561313946301681195437929873 (primes_cons pr64544437059542932696040004327287 (primes_cons pr66066066010348931520315059947109 (primes_cons pr76306705239631129869291073833733 (primes_cons pr80169351963161265122900536277887 (primes_cons pr142566705968036019505694366998829 (primes_cons pr250601860866376181315634828733483 (primes_cons pr303534059169581075924365821325949 primes_nil))))))))))))

private def baseChunk13 : List ℕ := [534870386078384570263100313325241, 896571942750724656598046155116653, 2486558056356373475867945168451691, 2516603444869993450994591621500883, 8552090451643294167284215845430577, 28266228606350171873833219583432237, 49975622861298477508017567510175837, 73830246932400082592024358125565503, 317544710080668715410066568637928559, 362557112773191194059750942067469589, 464930558287148341289430068880759763, 2045867927866125347813967785761462133]
set_option maxRecDepth 8192 in
private theorem roots13 : ∀ q ∈ baseChunk13, Nat.Prime q :=
  (primes_cons pr534870386078384570263100313325241 (primes_cons pr896571942750724656598046155116653 (primes_cons pr2486558056356373475867945168451691 (primes_cons pr2516603444869993450994591621500883 (primes_cons pr8552090451643294167284215845430577 (primes_cons pr28266228606350171873833219583432237 (primes_cons pr49975622861298477508017567510175837 (primes_cons pr73830246932400082592024358125565503 (primes_cons pr317544710080668715410066568637928559 (primes_cons pr362557112773191194059750942067469589 (primes_cons pr464930558287148341289430068880759763 (primes_cons pr2045867927866125347813967785761462133 primes_nil))))))))))))

private def baseChunk14 : List ℕ := [7900882168690369816274969813814378293, 90832398749833081466707733395661864413, 142680538941008935020359128691960497181, 418858214431600765371222077943999615743, 873555061600834774759452678246359878231, 2426245138102768838367036141769901798641, 5238730478702747035621124212626626995283, 8524185223972087403947559820167354378807, 157777849480116344267359068169313628282377, 178290362521205805563745492948449581777861, 1546022908383103495946846907873441763693187, 2995005129653661702161827782249505332246899]
set_option maxRecDepth 8192 in
private theorem roots14 : ∀ q ∈ baseChunk14, Nat.Prime q :=
  (primes_cons pr7900882168690369816274969813814378293 (primes_cons pr90832398749833081466707733395661864413 (primes_cons pr142680538941008935020359128691960497181 (primes_cons pr418858214431600765371222077943999615743 (primes_cons pr873555061600834774759452678246359878231 (primes_cons pr2426245138102768838367036141769901798641 (primes_cons pr5238730478702747035621124212626626995283 (primes_cons pr8524185223972087403947559820167354378807 (primes_cons pr157777849480116344267359068169313628282377 (primes_cons pr178290362521205805563745492948449581777861 (primes_cons pr1546022908383103495946846907873441763693187 (primes_cons pr2995005129653661702161827782249505332246899 primes_nil))))))))))))

private def baseChunk15 : List ℕ := [25476455056301462817687435041301211844284879, 63417707277578171376520556746379755471514173, 154667466012022710285294094902920505233042143, 850538086676514441961211078362446486853371247, 897809669840891313609363223614603158570537857, 3242718408362469678796270013665951171337825639, 5024697689112660839919987638790550259885492503, 11908971399332540370034960027994136192312926261, 22501249964165891659103254402171697011651710193, 1572047047010836893394052588800625242910951240099, 2303759656232679067428772021997698907160973331731, 6438270841753671769308626206183887001912398476023]
set_option maxRecDepth 8192 in
private theorem roots15 : ∀ q ∈ baseChunk15, Nat.Prime q :=
  (primes_cons pr25476455056301462817687435041301211844284879 (primes_cons pr63417707277578171376520556746379755471514173 (primes_cons pr154667466012022710285294094902920505233042143 (primes_cons pr850538086676514441961211078362446486853371247 (primes_cons pr897809669840891313609363223614603158570537857 (primes_cons pr3242718408362469678796270013665951171337825639 (primes_cons pr5024697689112660839919987638790550259885492503 (primes_cons pr11908971399332540370034960027994136192312926261 (primes_cons pr22501249964165891659103254402171697011651710193 (primes_cons pr1572047047010836893394052588800625242910951240099 (primes_cons pr2303759656232679067428772021997698907160973331731 (primes_cons pr6438270841753671769308626206183887001912398476023 primes_nil))))))))))))

private def baseChunk16 : List ℕ := [16250885862456438302728403266100709990940241674283, 30188144487807429468517775314616630478332881555399, 96647792885663655914010005321145977743601788472117, 243007563193180132781661219304160147225084885561729, 3476947964407768382127580408559781922605689293750451]
set_option maxRecDepth 8192 in
private theorem roots16 : ∀ q ∈ baseChunk16, Nat.Prime q :=
  (primes_cons pr16250885862456438302728403266100709990940241674283 (primes_cons pr30188144487807429468517775314616630478332881555399 (primes_cons pr96647792885663655914010005321145977743601788472117 (primes_cons pr243007563193180132781661219304160147225084885561729 (primes_cons pr3476947964407768382127580408559781922605689293750451 primes_nil)))))

private theorem primes_append {a b : List ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hb : ∀ p ∈ b, Nat.Prime p) : ∀ p ∈ a++b, Nat.Prime p := by
  intro p hp
  exact (List.mem_append.mp hp).elim (ha p) (hb p)

def witnessPrimes : List ℕ := ((((((((((((((((baseChunk0 ++ baseChunk1) ++ baseChunk2) ++ baseChunk3) ++ baseChunk4) ++ baseChunk5) ++ baseChunk6) ++ baseChunk7) ++ baseChunk8) ++ baseChunk9) ++ baseChunk10) ++ baseChunk11) ++ baseChunk12) ++ baseChunk13) ++ baseChunk14) ++ baseChunk15) ++ baseChunk16)

set_option maxRecDepth 8192 in
theorem listed_prime : ∀ p ∈ witnessPrimes, Nat.Prime p :=
  (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append (primes_append roots0 roots1) roots2) roots3) roots4) roots5) roots6) roots7) roots8) roots9) roots10) roots11) roots12) roots13) roots14) roots15) roots16)

open OMA.S_oeis_a215199 OMA.R_oeis_a215199_R1 Finset

private theorem prime_factor_bounds {k p q n : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hq : q.Prime) (he : k=p*q^n) : p ≤ k ∧ q ≤ k := by
  have hk : 0 < k := he ▸ Nat.mul_pos hp.pos (pow_pos hq.pos _)
  exact ⟨Nat.le_of_dvd hk (he ▸ dvd_mul_right _ _),Nat.le_of_dvd hk
    ((dvd_pow_self q (by omega : n ≠ 0)).trans (he ▸ dvd_mul_left _ _))⟩

theorem first : a 1 = 14 := by
  have hx : Form 1 14 ∧ Form 1 (14+1) := by
    exact ⟨⟨7,2,by decide,by decide,by decide,by decide⟩,
      ⟨5,3,by decide,by decide,by decide,by decide⟩⟩
  have hu := Nat.sInf_le (s := {k : ℕ | Form 1 k ∧ Form 1 (k+1)}) hx
  change a 1 ≤ 14 at hu
  have hm := Nat.sInf_mem (s := {k : ℕ | Form 1 k ∧ Form 1 (k+1)})
    (show ∃ k, Form 1 k ∧ Form 1 (k+1) from ⟨14,hx⟩)
  change Form 1 (a 1) ∧ Form 1 (a 1+1) at hm
  obtain ⟨⟨p,q,hp,hq,hne,h1⟩,⟨r,s,hr,hs,hne',h2⟩⟩ := hm
  have hmin : ∀ k ∈ range 14, ¬ (
      (∃ p ∈ range 15, ∃ q ∈ range 15, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ k=p*q) ∧
      (∃ r ∈ range 15, ∃ s ∈ range 15, Nat.Prime r ∧ Nat.Prime s ∧ r ≠ s ∧ k+1=r*s)) := by decide +kernel
  have a1 := prime_factor_bounds (by decide) hp hq h1
  have a2 := prime_factor_bounds (by decide) hr hs h2
  apply Nat.le_antisymm hu
  by_contra! h
  exact hmin (a 1) (mem_range.mpr h)
    ⟨⟨p,mem_range.mpr (by omega),q,mem_range.mpr (by omega),hp,hq,hne,by simpa using h1⟩,
     ⟨r,mem_range.mpr (by omega),s,mem_range.mpr (by omega),hr,hs,hne',by simpa using h2⟩⟩

/-- A certified local CRT representative for one orientation, including a
compositeness test on its cofactors when it lies below the known witness. -/
private def localCheck (A B bound z : ℕ) : Bool :=
  let bad (u : ℕ) := u < 2 || (2 < u && u%2 == 0) || (3 < u && u%3 == 0)
  decide (A ∣ z ∧ B ∣ z+1 ∧ z < A*B ∧ bound ≤ A*B) &&
    (bound ≤ z || bad (z/A) || bad ((z+1)/B))

private def pairTest (n q s bound : ℕ) : Bool :=
  let A := q^n
  let B := s^n
  let v := ((Nat.gcdA B A) % (A : ℤ)).toNat
  let w := B*v
  localCheck A B bound (w-1) && localCheck B A bound (A*B-w)

private def pairs : List (ℕ × ℕ) := [(2,5),(2,7),(3,5),(3,7),(5,7)]

private theorem local_sound {n q s x p r bound z : ℕ} (hq : q.Prime) (hs : s.Prime)
    (hp : p.Prime) (hr : r.Prime) (hco : q.Coprime s)
    (he : x=p*q^n) (he' : x+1=r*s^n) (hx : x+1 ≤ bound)
    (hcheck : localCheck (q^n) (s^n) bound z = true) : False := by
  change (decide (_ ∧ _ ∧ _ ∧ _) && _) = true at hcheck
  obtain ⟨h,hbad⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hz,hz',hm,hb⟩ := of_decide_eq_true h
  rw [← mul_pow] at hm hb
  have hy : q^n ∣ x := he ▸ dvd_mul_left _ _
  have hy' : s^n ∣ x+1 := he' ▸ dvd_mul_left _ _
  have hzx := (pair_congr hco hy hy' hz hz').eq_of_lt_of_lt (by omega) hm
  subst z
  have hpdiv : x/q^n=p := by rw [he,Nat.mul_div_cancel _ (pow_pos hq.pos _)]
  have hrdiv : (x+1)/s^n=r := by rw [he',Nat.mul_div_cancel _ (pow_pos hs.pos _)]
  have good (u : ℕ) (h : u.Prime) :
      (decide (u < 2) || (decide (2 < u) && (u%2 == 0)) ||
        (decide (3 < u) && (u%3 == 0))) = false := by
    have hle := h.two_le
    have h2 : 2 < u → u%2 ≠ 0 := by
      intro hlt hd
      have heq := ((Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by decide : 2 ≠ 1)
      omega
    have h3 : 3 < u → u%3 ≠ 0 := by
      intro hlt hd
      have heq := ((Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by decide : 3 ≠ 1)
      omega
    simp only [Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_false_iff_not,
      decide_eq_true_eq,beq_eq_false_iff_ne]
    exact ⟨⟨by omega,h2⟩,h3⟩
  change (decide (bound ≤ x) || _ || _) = true at hbad
  rw [hpdiv,hrdiv] at hbad
  dsimp only at hbad
  rw [good p hp,good r hr] at hbad
  simp at hbad
  omega

theorem local_bound {n x B : ℕ} {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (he : x=p*q^n) (he' : x+1=r*s^n) (hx : x+1 ≤ B)
    (hq' : q ∈ ([2,3,5,7] : List ℕ)) (hs' : s ∈ ([2,3,5,7] : List ℕ))
    (hne : q ≠ s) (hqs : 10 ≤ q*s)
    (hcheck : (pairs.all (fun v => pairTest n v.1 v.2 B)) = true) : False := by
  have ordered : (q,s) ∈ pairs ∨ (s,q) ∈ pairs := by
    simp at hq' hs'
    rcases hq' with rfl|rfl|rfl|rfl <;> rcases hs' with rfl|rfl|rfl|rfl <;> norm_num [pairs] at *
  have hco : ∀ b ∈ pairs, b.1.Coprime b.2 := by decide
  rcases ordered with hor|hor
  · obtain ⟨test,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcheck (q,s) hor)
    exact local_sound hq hs hp hr (hco _ hor) he he' hx test
  · obtain ⟨_,test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcheck (s,q) hor)
    exact local_sound hq hs hp hr (hco _ hor).symm he he' hx test



private structure Row where
  n : ℕ
  k : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ

private def table : List Row := [
    ⟨2, 44, 11, 2, 5, 3⟩,
    ⟨3, 135, 5, 3, 17, 2⟩,
    ⟨4, 2511, 31, 3, 157, 2⟩,
    ⟨5, 8991, 37, 3, 281, 2⟩,
    ⟨6, 29888, 467, 2, 41, 3⟩,
    ⟨7, 916352, 7159, 2, 419, 3⟩,
    ⟨8, 12393728, 48413, 2, 1889, 3⟩,
    ⟨9, 155161088, 303049, 2, 7883, 3⟩,
    ⟨10, 2200933376, 2149349, 2, 37273, 3⟩,
    ⟨11, 6856828928, 3348061, 2, 38707, 3⟩,
    ⟨12, 689278976, 168281, 2, 1297, 3⟩,
    ⟨13, 481758175232, 58808371, 2, 302171, 3⟩,
    ⟨14, 3684603215871, 770359, 3, 224890333, 2⟩,
    ⟨15, 35419114668032, 1080905599, 2, 2468419, 3⟩,
    ⟨16, 2035980763136, 31066601, 2, 47297, 3⟩,
    ⟨17, 174123685117952, 1328458291, 2, 1348331, 3⟩,
    ⟨18, 9399153082499072, 35854923563, 2, 24260857, 3⟩,
    ⟨19, 19047348965998592, 36329935009, 2, 16388179, 3⟩,
    ⟨20, 203368956137832447, 58325647, 3, 193947750223, 2⟩,
    ⟨21, 24217192574746623, 2315141, 3, 11547657287, 2⟩,
    ⟨22, 2503092614937444351, 79764439, 3, 596783784613, 2⟩,
    ⟨23, 52124474963472154623, 553672349, 3, 6213721628603, 2⟩,
    ⟨24, 142938890130767740928, 8519821770833, 2, 506104609, 3⟩,
    ⟨25, 3131282614649469534207, 3695650549, 3, 93319493968769, 2⟩,
    ⟨26, 1965640805422351777791, 773306279, 3, 29290330490803, 2⟩,
    ⟨27, 176974592054955188682752, 1318563461713159, 2, 23207964019, 3⟩,
    ⟨28, 1737797404898095794225152, 6473799813159167, 2, 75963333073, 3⟩,
    ⟨29, 4679487209217636400365567, 68183906149, 3, 8716224151137539, 2⟩,
    ⟨30, 13117141811892292893540351, 63709114999, 3, 12216290283847873, 2⟩,
    ⟨31, 505006613190524014220541951, 817594891133, 3, 235162029597220949, 2⟩,
    ⟨32, 2456941763227861514920656896, 572051332152416351, 2, 1325912031617, 3⟩,
    ⟨33, 26770651454114116216738021376, 3116514004547395303, 2, 4815679040299, 3⟩,
    ⟨34, 36214192570001700382339760127, 2171481562183, 3, 2107943441369669767, 2⟩,
    ⟨35, 252876213587691365342312923136, 7359666446796949177, 2, 5054335481491, 3⟩,
    ⟨36, 2678485112032715641283749609472, 38977088290742767877, 2, 17845308772913, 3⟩,
    ⟨37, 5727771098737070828846388871167, 12720354922309, 3, 41675019738155757869, 2⟩,
    ⟨38, 64829425194087839508411656962047, 47991518496023, 3, 235848074932029119767, 2⟩,
    ⟨39, 922948310729306434807733130625023, 227744787147869, 3, 1678833197237156918723, 2⟩,
    ⟨40, 3741261742668860367443756490686463, 307728630572063, 3, 3402657732903080948239, 2⟩,
    ⟨41, 1137873764009102567317422290763776, 517445079826349032063, 2, 31197704522059, 3⟩,
    ⟨42, 134037504469193506669771228989882368, 30476600038399171050917, 2, 1224993079657241, 3⟩,
    ⟨43, 521427496204884919955740985391054848, 59279443144633310107081, 2, 1588473507031987, 3⟩,
    ⟨44, 8718695967292794899972149470530895872, 495600486788862036745067, 2, 8853527199026833, 3⟩,
    ⟨45, 11403958270255724199519616850305482752, 324119988313660888920811, 2, 3860105345303771, 3⟩,
    ⟨46, 1176798624381456978631206819983370747903, 132777484000711607, 3, 16723314280134459560133661, 2⟩,
    ⟨47, 137134357765900119763835127112193277951, 5157595818848573, 3, 974398217336870116610009, 2⟩,
    ⟨48, 5477029649165058983364576839387551105023, 68663330567300543, 3, 19458318153784613654141029, 2⟩,
    ⟨49, 158487035380934883897313152684410273792, 281529529255193160781291, 2, 662296195691371, 3⟩,
    ⟨50, 485261967060483498613221596693348942348288, 430999207044354458607335087, 2, 675948359488611961, 3⟩,
    ⟨51, 940324326273145664755309191750378875518976, 417587887057433733042492637, 2, 436610002347003091, 3⟩,
    ⟨52, 78491679773907398227221981297153210079772672, 17428654025299338987058823957, 2, 12148380274329267953, 3⟩,
    ⟨53, 79917487947355242030196479552358540101287936, 8872623518935722989353251883, 2, 4123018885356807419, 3⟩,
    ⟨54, 537253764273640004114479193772234312068890623, 9239143493384199767, 3, 29823574958156573672911581961, 2⟩,
    ⟨55, 5985731334872279199975300864715301230443757568, 166137418679886939009574000201, 2, 34312172008386704867, 3⟩,
    ⟨56, 13026984186164886940096886073063528076863864831, 24891646324659766111, 3, 180785722311350801340358391737, 2⟩,
    ⟨57, 182279171880185162857127291416040386599260782592, 1264815834568674710444208887761, 2, 116098211065923004811, 3⟩,
    ⟨58, 258078626155791187203993597025829702779799601152, 895390102880586025171893983183, 2, 54792266357111573977, 3⟩,
    ⟨59, 5844611539781799369664080419430899005757421780992, 10138784846024441760437146581709, 2, 413620088073801800179, 3⟩,
    ⟨60, 46002215184732721283592472617664993261731130114047, 1085184200112496233647, 3, 39900561313946301681195437929873, 2⟩,
    ⟨61, 328736442303020075859324594521451076624579148382207, 2584945034754368663269, 3, 142566705968036019505694366998829, 2⟩,
    ⟨62, 351902565665866783909263579099220238856902391365631, 922368877494083495159, 3, 76306705239631129869291073833733, 2⟩,
    ⟨63, 22934450045013336839453454969263427518975866283491328, 2486558056356373475867945168451691, 2, 20037765192130798471427, 3⟩,
    ⟨64, 46423139682532593988821969712039502136812470878076928, 2516603444869993450994591621500883, 2, 13519922658044224881409, 3⟩,
    ⟨65, 1042839770060618862724050878912284511893576983179689983, 101236245059179644752981, 3, 28266228606350171873833219583432237, 2⟩,
    ⟨66, 3687550099386405100067151008089468025403193850350010367, 119326009692356394714823, 3, 49975622861298477508017567510175837, 2⟩,
    ⟨67, 10895421360486112209917594613488873474062971620540022783, 117522213920113321782509, 3, 73830246932400082592024358125565503, 2⟩,
    ⟨68, 107007972342881763801248248826581230215919862798492893183, 384743076954196707533903, 3, 362557112773191194059750942067469589, 2⟩,
    ⟨69, 187445311962188586881829094941984421285609533917792043008, 317544710080668715410066568637928559, 2, 224650819641380626270523, 3⟩,
    ⟨70, 548893121329275323245632230289137377980830022409243328511, 219280472281628107679639, 3, 464930558287148341289430068880759763, 2⟩,
    ⟨71, 18655430569262918309269534061825257501481064784746684350463, 2484255110805735721252829, 3, 7900882168690369816274969813814378293, 2⟩,
    ⟨72, 9661338130932963377050202734286885965693612788734196973568, 2045867927866125347813967785761462133, 2, 428851508588558660627809, 3⟩,
    ⟨73, 857887750829724815668949744908621713256051925725602325200896, 90832398749833081466707733395661864413, 2, 12693426492169413316475339, 3⟩,
    ⟨74, 7912007971625672709569199468150995356591621761119052483264512, 418858214431600765371222077943999615743, 2, 39022390165518103943194777, 3⟩,
    ⟨75, 33001977150759283054121114735707301430697848161442548267614208, 873555061600834774759452678246359878231, 2, 54255760494211429040961587, 3⟩,
    ⟨76, 10780636717644765084484385628340229557401507820322578409455616, 142680538941008935020359128691960497181, 2, 5907844460910617889269777, 3⟩,
    ⟨77, 366643799020862371369690576896888807664813220873666790636388352, 2426245138102768838367036141769901798641, 2, 66974230245831828878019931, 3⟩,
    ⟨78, 2576276902109341781802357923378779358904402571277732790306603008, 8524185223972087403947559820167354378807, 2, 156868112756555381527681481, 3⟩,
    ⟨79, 3166618268852928554110624749506763211932448522134856565631483903, 64271226855658702418693309, 3, 5238730478702747035621124212626626995283, 2⟩,
    ⟨80, 190741715999783245121582185189081487498795662813436635032533860352, 157777849480116344267359068169313628282377, 2, 1290462259633255525279087553, 3⟩,
    ⟨81, 431079645280676183466358867143375326115840027500590979556753539072, 178290362521205805563745492948449581777861, 2, 972155829004977255086298091, 3⟩,
    ⟨82, 7476108046640144575422615716756749959064234913861741304621352091648, 1546022908383103495946846907873441763693187, 2, 5619952983460144623024954361, 3⟩,
    ⟨83, 28965912248932573525717723701651194611612365632084918191489697185791, 7258102029669117491938997933, 3, 2995005129653661702161827782249505332246899, 2⟩,
    ⟨84, 492786308957032153495430124892480783214423354610698518012954635403263, 41159798208047035943830644623, 3, 25476455056301462817687435041301211844284879, 2⟩,
    ⟨85, 5983407779721675387747645833816789140365975733408072882007316812005376, 154667466012022710285294094902920505233042143, 2, 166587323506774213995566914939, 3⟩,
    ⟨86, 69464658622101705434413866374004697914272055394143781560982288621109247, 644667831676459257280097968343, 3, 897809669840891313609363223614603158570537857, 2⟩,
    ⟨87, 131614394054254557706680464601569045204844098431756125690768162780348416, 850538086676514441961211078362446486853371247, 2, 407149802097932056954383534691, 3⟩,
    ⟨88, 1555068613664321710842071908091835584564253523573016619270906899404423167, 1603537573661678376403687559647, 3, 5024697689112660839919987638790550259885492503, 2⟩,
    ⟨89, 7371296260969097565678740652199102405103772990371644874784825051795423231, 2533682526329841487740406547957, 3, 11908971399332540370034960027994136192312926261, 2⟩,
    ⟨90, 27855198264609685423287628715841238764143052809196474764811395767554015231, 3191488833255147267076391857319, 3, 22501249964165891659103254402171697011651710193, 2⟩,
    ⟨91, 8028581907679323022208608269186300626734483947195474581146117211026358271, 306622953722158154212166302093, 3, 3242718408362469678796270013665951171337825639, 2⟩,
    ⟨92, 314029276154375472142983964602308348745536716967292493333033347614507007, 3997741457412549595391578927, 3, 63417707277578171376520556746379755471514173, 2⟩,
    ⟨93, 15568799865080491805289451191912885884475179800072412068865703535854808465407, 66066066010348931520315059947109, 3, 1572047047010836893394052588800625242910951240099, 2⟩,
    ⟨94, 45630661109452110108871224637496672129684613865723602699389501828341279227903, 64544437059542932696040004327287, 3, 2303759656232679067428772021997698907160973331731, 2⟩,
    ⟨95, 643763913055729732578009701181916249552611859940232076163945379817733220204543, 303534059169581075924365821325949, 3, 16250885862456438302728403266100709990940241674283, 2⟩,
    ⟨96, 510092368561309360715891103567658277269356247367897816824307069826237598793727, 80169351963161265122900536277887, 3, 6438270841753671769308626206183887001912398476023, 2⟩,
    ⟨97, 4783502434968200349871566068829537072623040437567672481072142558913028977328128, 30188144487807429468517775314616630478332881555399, 2, 250601860866376181315634828733483, 3⟩,
    ⟨98, 30628908165561283185965169461725852241557730280120447376144133080335959875125248, 96647792885663655914010005321145977743601788472117, 2, 534870386078384570263100313325241, 3⟩,
    ⟨99, 154024341670917090967752149103086323424148860110499436455821346303264968306327551, 896571942750724656598046155116653, 3, 243007563193180132781661219304160147225084885561729, 2⟩,
    ⟨100, 4407555174043827987217022077905666389202944717030083635803164301549625656345624576, 3476947964407768382127580408559781922605689293750451, 2, 8552090451643294167284215845430577, 3⟩]

private def passes (w : Row) : Bool :=
  decide (w.p ∈ witnessPrimes ∧ w.r ∈ witnessPrimes ∧
    w.q ∈ ([2,3] : List ℕ) ∧ w.s ∈ ([2,3] : List ℕ) ∧
    w.p ≠ w.q ∧ w.r ≠ w.s ∧ w.k=w.p*w.q^w.n ∧ w.k+1=w.r*w.s^w.n ∧ w.k+1≤9^w.n) &&
  pairs.all (fun z => pairTest w.n z.1 z.2 (w.k+1))

set_option maxRecDepth 8192 in
private theorem checked : table.all passes = true := by decide +kernel

private theorem standard_prime {q : ℕ} (h : q ∈ ([2,3] : List ℕ)) : q.Prime := by
  simp at h; rcases h with rfl|rfl <;> decide

theorem initial {n : ℕ} (hn : 1 ≤ n) (hupper : n ≤ 100) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ q ∧ r ≠ s ∧
      a n = p*q^n ∧ a n+1 = r*s^n ∧ (q=2 ∨ q=3) ∧ (s=2 ∨ s=3) := by
  rcases hn.eq_or_lt with he|hl
  · subst n
    rw [first]
    exact ⟨7,2,5,3,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,Or.inl rfl,Or.inr rfl⟩
  have cover : ∀ i ∈ Icc 2 100, i ∈ table.map Row.n := by decide +kernel
  obtain ⟨w,hw,he⟩ := List.mem_map.mp (cover n (mem_Icc.mpr ⟨hl,hupper⟩))
  subst n
  obtain ⟨valid,localTests⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked w hw)
  obtain ⟨pin,rin,qin,sin,ne,ne',kx,ky,bd⟩ := of_decide_eq_true valid
  have w1 : Form w.n w.k := ⟨w.p,w.q,listed_prime _ pin,standard_prime qin,ne,kx⟩
  have w2 : Form w.n (w.k+1) := ⟨w.r,w.s,listed_prime _ rin,standard_prime sin,ne',ky⟩
  have least : a w.n ≤ w.k := Nat.sInf_le (s := {t : ℕ | Form w.n t ∧ Form w.n (t+1)}) ⟨w1,w2⟩
  have res := Nat.sInf_mem (s := {t : ℕ | Form w.n t ∧ Form w.n (t+1)})
    (show ∃ t, Form w.n t ∧ Form w.n (t+1) from ⟨_,w1,w2⟩)
  change Form w.n (a w.n) ∧ Form w.n (a w.n+1) at res
  obtain ⟨⟨p,q,hp,hq,hpq,hx⟩,⟨r,s,hr,hs,hrs,hy⟩⟩ := res
  obtain ⟨qmem,smem,hne⟩ := early_bases (by omega) hp hq hr hs hx hy (by omega)
  refine ⟨p,q,r,s,hp,hq,hr,hs,hpq,hrs,hx,hy,?_⟩
  have hprod : q*s < 10 := by
    by_contra! e
    exact local_bound hp hq hr hs hx hy (by omega : a w.n+1≤w.k+1) qmem smem hne e localTests
  simp at qmem smem
  rcases qmem with rfl|rfl|rfl|rfl <;> rcases smem with rfl|rfl|rfl|rfl <;> norm_num at *


end OMA.ConsecPowerInitial

namespace OMA.ConsecPowerLower
open OMA.R_oeis_a215199_R1 OMA.S_oeis_a215199

private def partners : List (ℕ × ℕ) := [(2,3),(2,5),(3,5)]

/-- Newton's modular inverse iteration. The test independently checks the two residues. -/
private def inverseIter (b m : ℕ) : ℕ → ℕ → ℕ
  | 0,v => v
  | t+1,v =>
    let w := inverseIter b m t v
    w*(m+2-(b*w%m))%m

private def residues (q s L : ℕ) : ℕ × ℕ :=
  let A := q^L
  let B := s^L
  let v := inverseIter (B%A) A (L.log2+1) ((B%q)^(q-2)%q)
  let w := B*v
  (w-1,A*B-w)

private def clear (A B bound z : ℕ) : Bool :=
  decide (A ∣ z ∧ B ∣ z+1 ∧ z < A*B ∧ bound ≤ z)

private def clearPair (q s L bound : ℕ) : Bool :=
  let (u,v) := residues q s L
  clear (q^L) (s^L) bound u && clear (s^L) (q^L) bound v

private def window (L U : ℕ) : Bool :=
  partners.all fun p => clearPair p.1 p.2 L (59^U / 10^U)

private theorem clear_sound {q s L n bound z x : ℕ} (hco : q.Coprime s)
    (h : clear (q^L) (s^L) bound z = true) (hl : L ≤ n) (hx : x+1 ≤ bound)
    (h1 : q^n ∣ x) (h2 : s^n ∣ x+1) : False := by
  obtain ⟨hz,hz',hM,hB⟩ := of_decide_eq_true h
  rw [← mul_pow] at hM
  have he := (pair_congr hco ((pow_dvd_pow q hl).trans h1) ((pow_dvd_pow s hl).trans h2) hz hz').eq_of_lt_of_lt
    (by omega) hM
  omega

private def cover (lo hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (hi<lo)
  | (l,u)::rest => decide (l≤lo ∧ lo≤u) && cover (u+1) hi rest

private theorem interval_mem {lo hi n : ℕ} {rows : List (ℕ × ℕ)}
    (hc : cover lo hi rows = true) (hl : lo ≤ n) (hu : n ≤ hi) :
    ∃ p ∈ rows, p.1 ≤ n ∧ n ≤ p.2 := by
  induction rows generalizing lo with
  | nil => have := of_decide_eq_true hc; omega
  | cons row rest ih =>
    obtain ⟨l,u⟩ := row
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : l ≤ lo ∧ lo ≤ u := of_decide_eq_true step
    by_cases h : n ≤ u
    · exact ⟨(l,u),by simp,hh.1.trans hl,h⟩
    · obtain ⟨p,hp,hp'⟩ := ih tail (by omega)
      exact ⟨p,List.mem_cons_of_mem _ hp,hp'⟩


private theorem rat_bound_mono : Monotone (fun n : ℕ => 59^n/10^n) := by
  apply monotone_nat_of_le_succ
  intro n
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 10^(n+1))).mpr
  rw [pow_succ 10 n,pow_succ 59 n]
  calc
    _ = (59^n/10^n*10^n)*10 := by ring
    _ ≤ 59^n*10 := Nat.mul_le_mul_right 10 (Nat.div_mul_le_self _ _)
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

private def rows : List (ℕ × ℕ) := [
    (264,265), (266,267), (268,269), (270,270), (271,273), (274,275), (276,277), (278,279), (280,281),
    (282,283), (284,285), (286,287), (288,289), (290,292), (293,295), (296,297), (298,299), (300,302),
    (303,304), (305,306), (307,308), (309,311), (312,314), (315,317), (318,320), (321,323), (324,326),
    (327,329), (330,332), (333,335), (336,338), (339,340), (341,342), (343,345), (346,348), (349,351),
    (352,354), (355,357), (358,359), (360,362), (363,365), (366,368), (369,370), (371,373), (374,377),
    (378,381), (382,384), (385,387), (388,391), (392,395), (396,398), (399,402), (403,406), (407,410),
    (411,414), (415,417), (418,421), (422,425), (426,428), (429,432), (433,436), (437,439), (440,443),
    (444,447), (448,450), (451,454), (455,458), (459,462), (463,466), (467,470), (471,473), (474,475),
    (476,479), (480,483), (484,487), (488,492), (493,495), (496,500), (501,505), (506,510), (511,513),
    (514,518), (519,523), (524,528), (529,533), (534,538), (539,543), (544,548), (549,552), (553,556),
    (557,561), (562,566), (567,571), (572,575), (576,580), (581,585), (586,590), (591,596), (597,602),
    (603,607), (608,613), (614,619), (620,625), (626,631), (632,637), (638,643), (644,649), (650,654),
    (655,659), (660,665), (666,671), (672,677), (678,683), (684,689), (690,695), (696,701), (702,708),
    (709,715), (716,721), (722,728), (729,734), (735,740), (741,747), (748,753), (754,760), (761,767),
    (768,774), (775,781), (782,788), (789,795), (796,801), (802,806), (807,813), (814,821), (822,829),
    (830,836), (837,844), (845,852), (853,859), (860,867), (868,875), (876,883), (884,890), (891,897),
    (898,905), (906,913), (914,921), (922,930), (931,939), (940,948), (949,957), (958,966), (967,975),
    (976,984), (985,993), (994,1001), (1002,1010), (1011,1020), (1021,1029), (1030,1037), (1038,1046), (1047,1056),
    (1057,1064), (1065,1073), (1074,1083), (1084,1093), (1094,1102), (1103,1112), (1113,1123), (1124,1133), (1134,1143),
    (1144,1153), (1154,1164), (1165,1175), (1176,1186), (1187,1197), (1198,1208), (1209,1219), (1220,1229), (1230,1241),
    (1242,1252), (1253,1264), (1265,1276), (1277,1288), (1289,1300), (1301,1312), (1313,1324), (1325,1335), (1336,1347),
    (1348,1360), (1361,1373), (1374,1386), (1387,1398), (1399,1411), (1412,1424), (1425,1437), (1438,1451), (1452,1465),
    (1466,1477), (1478,1490), (1491,1504), (1505,1518), (1519,1532), (1533,1545), (1546,1558), (1559,1571), (1572,1585),
    (1586,1599), (1600,1613), (1614,1627), (1628,1642), (1643,1657), (1658,1673), (1674,1689), (1690,1705), (1706,1719),
    (1720,1735), (1736,1751), (1752,1767), (1768,1783), (1784,1799), (1800,1815), (1816,1832), (1833,1849), (1850,1866),
    (1867,1884), (1885,1902), (1903,1919), (1920,1937), (1938,1955), (1956,1973), (1974,1991), (1992,2010), (2011,2029),
    (2030,2048), (2049,2067), (2068,2087), (2088,2107), (2108,2127), (2128,2147), (2148,2167), (2168,2187), (2188,2207),
    (2208,2227), (2228,2248), (2249,2269), (2270,2290), (2291,2311), (2312,2333), (2334,2355), (2356,2376), (2377,2398),
    (2399,2420), (2421,2441), (2442,2464), (2465,2487), (2488,2510), (2511,2533), (2534,2557), (2558,2581), (2582,2604),
    (2605,2629), (2630,2653), (2654,2678), (2679,2703), (2704,2729), (2730,2754), (2755,2780), (2781,2806), (2807,2832),
    (2833,2859), (2860,2886), (2887,2913), (2914,2940), (2941,2968), (2969,2996), (2997,3024), (3025,3052), (3053,3081),
    (3082,3110), (3111,3139), (3140,3169), (3170,3199), (3200,3229), (3230,3260), (3261,3291), (3292,3322), (3323,3353),
    (3354,3384), (3385,3416), (3417,3447), (3448,3480), (3481,3513), (3514,3546), (3547,3578), (3579,3612), (3613,3646),
    (3647,3680), (3681,3715), (3716,3750), (3751,3786), (3787,3822), (3823,3857), (3858,3893), (3894,3930), (3931,3966),
    (3967,4003), (4004,4041), (4042,4079), (4080,4116), (4117,4155), (4156,4194), (4195,4233), (4234,4273), (4274,4313),
    (4314,4354), (4355,4394), (4395,4435), (4436,4477), (4478,4519), (4520,4561), (4562,4604), (4605,4647), (4648,4691),
    (4692,4735), (4736,4779), (4780,4823), (4824,4869), (4870,4915), (4916,4962), (4963,5008), (5009,5055), (5056,5102),
    (5103,5150), (5151,5199), (5200,5247), (5248,5296), (5297,5346), (5347,5396), (5397,5447), (5448,5497), (5498,5549),
    (5550,5601), (5602,5653), (5654,5706), (5707,5760), (5761,5814), (5815,5869), (5870,5923), (5924,5979), (5980,6035),
    (6036,6091), (6092,6148), (6149,6206), (6207,6265), (6266,6324), (6325,6382), (6383,6442), (6443,6503), (6504,6564),
    (6565,6626), (6627,6689), (6690,6752), (6753,6814), (6815,6876), (6877,6941), (6942,7007), (7008,7073), (7074,7140),
    (7141,7207), (7208,7275), (7276,7344), (7345,7414), (7415,7484), (7485,7554), (7555,7624), (7625,7696), (7697,7768),
    (7769,7840), (7841,7914), (7915,7989), (7990,8064), (8065,8139), (8140,8216), (8217,8294), (8295,8372), (8373,8449),
    (8450,8529), (8530,8608), (8609,8689), (8690,8771), (8772,8854), (8855,8937), (8938,9021), (9022,9106), (9107,9192),
    (9193,9278), (9279,9366), (9367,9455), (9456,9544), (9545,9633), (9634,9724), (9725,9815), (9816,9907), (9908,10000),
    (10001,10095), (10096,10190), (10191,10287), (10288,10383), (10384,10481), (10482,10580), (10581,10680), (10681,10781), (10782,10883),
    (10884,10985), (10986,11089), (11090,11194), (11195,11300), (11301,11407), (11408,11515), (11516,11624), (11625,11734), (11735,11845),
    (11846,11957), (11958,12070), (12071,12184), (12185,12299), (12300,12416), (12417,12534), (12535,12652), (12653,12771), (12772,12892),
    (12893,13013), (13014,13136), (13137,13260), (13261,13384), (13385,13510), (13511,13638), (13639,13767), (13768,13897), (13898,14028),
    (14029,14161), (14162,14293), (14294,14428), (14429,14564), (14565,14701), (14702,14839), (14840,14979), (14980,15120), (15121,15263),
    (15264,15405), (15406,15551), (15552,15698), (15699,15846), (15847,15995), (15996,16146), (16147,16299), (16300,16453), (16454,16608),
    (16609,16765), (16766,16923), (16924,17083), (17084,17245), (17246,17407), (17408,17572), (17573,17738), (17739,17905), (17906,18075),
    (18076,18246), (18247,18418), (18419,18592), (18593,18768), (18769,18945), (18946,19124), (19125,19303), (19304,19486), (19487,19671),
    (19672,19855), (19856,20043), (20044,20232), (20233,20423), (20424,20616), (20617,20809), (20810,21006), (21007,21204), (21205,21404),
    (21405,21604), (21605,21809), (21810,22015), (22016,22223), (22224,22433), (22434,22644), (22645,22858), (22859,23074), (23075,23291),
    (23292,23511), (23512,23733), (23734,23957), (23958,24183), (24184,24411), (24412,24640), (24641,24873), (24874,25108), (25109,25346),
    (25347,25585), (25586,25827), (25828,26071), (26072,26318), (26319,26567), (26568,26818), (26819,27072), (27073,27328), (27329,27587),
    (27588,27848), (27849,28111), (28112,28377), (28378,28645), (28646,28916), (28917,29190), (29191,29464), (29465,29743), (29744,30025),
    (30026,30308), (30309,30594), (30595,30883), (30884,31175), (31176,31469), (31470,31766), (31767,32067), (32068,32371), (32372,32676),
    (32677,32985), (32986,33297), (33298,33612), (33613,33930), (33931,34250), (34251,34574), (34575,34901), (34902,35231), (35232,35564),
    (35565,35901), (35902,36240), (36241,36583), (36584,36929), (36930,37278), (37279,37631), (37632,37987), (37988,38346), (38347,38708),
    (38709,39074), (39075,39444), (39445,39817), (39818,40194), (40195,40575), (40576,40959), (40960,41347), (41348,41738), (41739,42133),
    (42134,42532), (42533,42935), (42936,43342), (43343,43751), (43752,44164), (44165,44582), (44583,45004), (45005,45429), (45430,45859),
    (45860,46293), (46294,46731), (46732,47173), (47174,47620), (47621,48071), (48072,48526), (48527,48985), (48986,49448), (49449,49916),
    (49917,50388), (50389,50865), (50866,51345), (51346,51831), (51832,52321), (52322,52817), (52818,53317), (53318,53820), (53821,54329),
    (54330,54843), (54844,55362), (55363,55886), (55887,56415), (56416,56949), (56950,57487), (57488,58031), (58032,58581), (58582,59135),
    (59136,59694), (59695,60259), (60260,60829), (60830,61404), (61405,61985), (61986,62572), (62573,63164), (63165,63761), (63762,64365),
    (64366,64974), (64975,65589), (65590,66210), (66211,66836), (66837,67469), (67470,68108), (68109,68753), (68754,69404), (69405,70061),
    (70062,70724), (70725,71394), (71395,72070), (72071,72753), (72754,73441), (73442,74136), (74137,74838), (74839,75547), (75548,76262),
    (76263,76983), (76984,77711), (77712,78447), (78448,79190), (79191,79940), (79941,80696), (80697,81459), (81460,82230), (82231,83008),
    (83009,83794), (83795,84587), (84588,85388), (85389,86197), (86198,87013), (87014,87833), (87834,88664), (88665,89504), (89505,90351),
    (90352,91206), (91207,92069), (92070,92941), (92942,93821), (93822,94709), (94710,95606), (95607,96511), (96512,97425), (97426,98348),
    (98349,99278), (99279,100000)]

set_option maxRecDepth 16384 in
private theorem passed : rows.all (fun p => window p.1 p.2) = true := by decide +kernel

/-- Every possible pair in this certified range has upper endpoint greater than (59/10)^n. -/
theorem lower {n x q s : ℕ} (hl : 264 ≤ n) (hu : n ≤ 100000) (hx : 1 ≤ x)
    (hq : q.Prime) (hs : s.Prime) (dq : q^n ∣ x) (ds : s^n ∣ x+1) :
    59^n < 10^n*(x+1) := by
  by_contra! h
  have den : 0 < 10^n := by positivity
  have divb : x+1 ≤ 59^n/10^n := (Nat.le_div_iff_mul_le den).mpr (by simpa [Nat.mul_comm] using h)
  have small (a : ℕ) (prime : a.Prime) (le : a^n ≤ x+1) : a ∈ ([2,3,5] : List ℕ) := by
    have hpow : (10*a)^n ≤ 59^n := by rw [mul_pow]; exact (Nat.mul_le_mul_left _ le).trans h
    have hle := (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp hpow
    have hb : a ≤ 5 := by omega
    have atwo := prime.two_le
    have four : a ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) prime
    have : a = 2 ∨ a = 3 ∨ a = 5 := by omega
    simpa using this
  have mq := small q hq ((Nat.le_of_dvd hx dq).trans (by omega))
  have ms := small s hs (Nat.le_of_dvd (by omega) ds)
  have ne := bases_ne (by omega) hq dq ds
  have order {i j : ℕ} (hi : i ∈ ([2,3,5] : List ℕ)) (hj : j ∈ ([2,3,5] : List ℕ))
      (e : i ≠ j) : (i,j) ∈ partners ∨ (j,i) ∈ partners := by
    simp at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> norm_num [partners] at *
  have coverage : cover 264 100000 rows = true := by decide +kernel
  obtain ⟨v,hv,lv,uv⟩ := interval_mem coverage hl hu
  have win := List.all_eq_true.mp passed v hv
  have hb := divb.trans (rat_bound_mono uv)
  have co : ∀ p ∈ partners, p.1.Coprime p.2 := by decide
  rcases order mq ms ne with yes|yes
  · obtain ⟨test,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp win (q,s) yes)
    exact clear_sound (co _ yes) test lv hb dq ds
  · obtain ⟨_,test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp win (s,q) yes)
    exact clear_sound (co _ yes).symm test lv hb dq ds

/-- The same lower bound for any defined sequence term. -/
theorem lower_for_a {n : ℕ} (hl : 264 ≤ n) (hu : n ≤ 100000)
    (E : ∃ k, Form n k ∧ Form n (k+1)) : 59^n < 10^n*(a n+1) := by
  have h := Nat.sInf_mem (s := {t : ℕ | Form n t ∧ Form n (t+1)}) E
  change Form n (a n) ∧ Form n (a n+1) at h
  obtain ⟨⟨p,q,hp,hq,_,hx⟩,⟨r,s,_,hs,_,hy⟩⟩ := h
  exact lower hl hu (by rw [hx]; exact Nat.mul_pos hp.pos (pow_pos hq.pos _))
    hq hs (hx ▸ dvd_mul_left _ _) (hy ▸ dvd_mul_left _ _)

end OMA.ConsecPowerLower

theorem OMA.solution : OMA.R_oeis_a215199_R1.H1 := by
  intro n hn hu
  exact OMA.ConsecPowerInitial.initial hn hu
