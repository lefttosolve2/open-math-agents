import OMAStatements.S_oeis_a105403
import Mathlib.NumberTheory.LucasPrimality
import Mathlib

/-!
# A counterexample to the four-term conjecture for A105403

The adjacent primes 17156653171081601 and 17156653171081759 have the same
largest prime factor, 79, after subtracting one. To find this pair we took the
smooth neighbors u = 108586412475200 and u+1 from Mulder, Sterner and
van Woerden's Smooth Twins data (Zenodo record 18234089) and tested
2*r*u+1 and 2*r*(u+1)+1. The supplied prime and composite certificates
are checked independently of that dataset.

The binary modular exponentiation lemmas below are reused from this
repository's proofs/mo-511049.lean (Apache-2.0).
-/
-- Credit: @TerryFYL
namespace A105403Witness
open OMA.S_oeis_a105403

/-- Binary modular exponentiation by structural recursion on a bit-length fuel `k`. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | k + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux k a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

lemma powModAux_spec : ∀ k a e m : ℕ, e < 2 ^ k →
    ((powModAux k a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, a, e, m, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux]
  | k + 1, a, e, m, he => by
    unfold powModAux
    split_ifs with h0 h2
    · subst h0
      simp [ZMod.natCast_mod]
    · have hhalf_lt : e / 2 < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have ih := powModAux_spec k a (e / 2) m hhalf_lt
      rw [ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add, ← two_mul]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]
    · have hhalf_lt : e / 2 < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have ih := powModAux_spec k a (e / 2) m hhalf_lt
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih,
        ← pow_add, ← two_mul, ← pow_succ]
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [heq]

lemma zmod_pow_eq_one (k a e m : ℕ) (he : e < 2 ^ k) (hcomp : powModAux k a e m = 1) :
    (a : ZMod m) ^ e = 1 := by
  rw [← powModAux_spec k a e m he, hcomp, Nat.cast_one]

lemma zmod_pow_ne_one (k a e m r : ℕ) (he : e < 2 ^ k) (hcomp : powModAux k a e m = r)
    (hr1 : 1 < r) (hrm : r < m) : (a : ZMod m) ^ e ≠ 1 := by
  rw [← powModAux_spec k a e m he, hcomp]
  have hm1 : 1 < m := by omega
  have : Fact (1 < m) := ⟨hm1⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hrm, ZMod.val_one] at hv
  omega


private theorem certified (p g : ℕ) (hp : 1 < p) (he : p - 1 < 2 ^ 56)
    (hf : (p-1).primeFactors.sup id ≤ 79)
    (hpow : powModAux 56 g (p-1) p = 1)
    (hsmall : ∀ i : Fin 80, i.val.Prime → i.val ∣ p-1 →
      let v := powModAux 56 g ((p-1)/i.val) p
      1 < v ∧ v < p) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · exact zmod_pow_eq_one 56 g (p-1) p he hpow
  · intro r hr hd
    have hm : r ∈ (p-1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hd, by omega⟩
    have hle : r ≤ 79 := (Finset.le_sup (f := id) hm).trans hf
    obtain ⟨h₁,h₂⟩ := hsmall ⟨r,by omega⟩ hr hd
    exact zmod_pow_ne_one 56 g ((p-1)/r) p _ ((Nat.div_le_self _ _).trans_lt he) rfl h₁ h₂

private abbrev P : ℕ := 17156653171081601
private abbrev Q : ℕ := 17156653171081759
private theorem primeP : Nat.Prime P := by
  apply certified P 3 <;> decide +kernel
private theorem primeQ : Nat.Prime Q := by
  apply certified Q 3 <;> decide +kernel

-- A proper divisor for each integer strictly between P and Q, in order.
private def divisors : Array ℕ := #[2, 157, 2, 3, 2, 53, 2, 91583, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 45131, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 11, 2, 3, 2, 1361, 2, 17, 2, 3, 2, 23, 2, 5, 2, 3, 2, 463, 2, 8503283, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 3294541, 2, 3, 2, 541193, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 79, 2, 121763, 2, 3, 2, 5, 2, 103, 2, 3, 2, 59, 2, 31, 2, 3, 2, 7, 2, 11, 2, 3, 2, 22433, 2, 5, 2, 3, 2, 337, 2, 7, 2, 3, 2, 5, 2, 41, 2, 3, 2, 11, 2, 13, 2, 3, 2, 101, 2, 29, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 2129, 2, 3, 2, 67, 2, 7, 2, 3, 2, 3023, 2]

private theorem no_between {t : ℕ} (h₁ : P < t) (h₂ : t < Q) : ¬t.Prime := by
  have checks : ∀ i : Fin 157,
      let d := divisors.getD i.val 0
      1 < d ∧ d < P+1+i.val ∧ (P+1+i.val) % d = 0 := by decide +kernel
  let i : Fin 157 := ⟨t-(P+1), by dsimp [P,Q] at *; omega⟩
  have ht : P+1+i.val = t := by dsimp [i]; omega
  have h := checks i
  dsimp only at h
  rw [ht] at h
  intro htPrime
  have := htPrime.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h.2.2)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem smallCount : 217 ≤ Nat.count Nat.Prime 1400 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem refute : ¬ (type_of% @OMA.S_oeis_a105403.main) := by
  intro claim
  have locate (p : ℕ) (hp : p.Prime) : ∃ i, Nat.nth Nat.Prime i = p :=
    ⟨Nat.count Nat.Prime p, Nat.nth_count hp⟩
  obtain ⟨i,hi⟩ := locate P primeP
  obtain ⟨j,hj⟩ := locate Q primeQ
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hij : i < j := mono.lt_iff_lt.mp (by rw [hi,hj]; decide)
  have hnext : Nat.nth Nat.Prime (i+1) = Q := by
    have hlo : P < Nat.nth Nat.Prime (i+1) := hi ▸ mono (Nat.lt_succ_self i)
    have hup : Nat.nth Nat.Prime (i+1) ≤ Q := hj ▸ mono.monotone (Nat.succ_le_of_lt hij)
    exact le_antisymm hup (by
      by_contra! h
      exact no_between hlo h (Nat.prime_nth_prime (i+1)))
  have ig : 217 ≤ i := by
    have hk : Nat.nth Nat.Prime 216 < 1400 := Nat.nth_lt_of_lt_count smallCount
    have hpgt : Nat.nth Nat.Prime 216 < Nat.nth Nat.Prime i := by
      rw [hi]
      exact hk.trans (by decide)
    exact mono.lt_iff_lt.mp hpgt
  have hmem : i+1 ∈ {n : ℕ | 1 ≤ n ∧ gpf (prime n - 1) = gpf (prime (n+1) - 1)} := by
    refine ⟨by omega, ?_⟩
    simp only [prime,Nat.add_sub_cancel,hi,hnext]
    decide +kernel
  rw [claim] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega
end A105403Witness

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105403.main) := A105403Witness.refute
