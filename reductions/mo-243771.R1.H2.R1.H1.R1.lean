import OMAReductions.R_mo_243771_R1_H2_R1

/-!
Wilson reflection gives `k! (p-1-k)! = (-1)^(k+1)` modulo `p`.
In particular, prime `(p-1)/2` gives a witness at `p-3`, and for
`p % 6 = 5` prime `(p+1)/6` gives a witness at `p-4`.
The finite certificate checks direct and reflected short factorial residues,
using the extended gcd only to propose a reflected witness. The modular
identity and primality of each proposed witness are checked separately.
-/

namespace OMA.R_mo_243771_R1_H2_R1_H1_R1

open scoped Nat

-- Wilson reflection as in the merged proof of mo-243771.R1.H2.R1.H2.
private theorem reflect (p : ℕ) [Fact p.Prime] : ∀ k : ℕ, k ≤ p - 1 →
    (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p) = (-1) ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro _; simp [ZMod.wilsons_lemma]
  | succ k ih =>
    intro hk
    have h := ih (show k ≤ p - 1 by omega)
    have e : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    rw [e, Nat.factorial_succ, Nat.cast_mul] at h
    have hc : ((p - 1 - (k + 1) + 1 : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, show p - 1 - (k + 1) + 1 + (k + 1) = p by omega, ZMod.natCast_self]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination (-1) * h + (k.factorial : ZMod p) *
      ((p - 1 - (k + 1)).factorial : ZMod p) * hc

private theorem witness_of_reflection {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hk : k + 3 < p) (h : (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1)) :
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : (k.factorial : ZMod p) ≠ 0 := by
    intro hz
    have := hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    omega
  refine ⟨q, p - 1 - k, hq, hqp, by omega, by omega,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  apply mul_left_cancel₀ hne
  rw [mul_comm (k.factorial : ZMod p), h, reflect p k (by omega)]

private theorem half_witness {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (ho : p % 2 = 1)
    (hq : ((p - 1) / 2).Prime) :
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p] := by
  apply witness_of_reflection (k := 2) hp hq (by omega) (by omega)
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (show (p - 1) / 2 * 2 + 1 = p by omega)
  push_cast at h
  rw [ZMod.natCast_self] at h
  norm_num [Nat.factorial] at ⊢
  linear_combination h

private theorem sixth_witness {p : ℕ} (hp : p.Prime) (hp6 : 6 < p) (hr : p % 6 = 5)
    (hq : ((p + 1) / 6).Prime) :
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p] := by
  apply witness_of_reflection (k := 3) hp hq (by omega) (by omega)
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (show (p + 1) / 6 * 6 = p + 1 by omega)
  push_cast at h
  rw [ZMod.natCast_self, zero_add] at h
  norm_num [Nat.factorial] at ⊢
  exact h

private def factorialMod (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | k + 1 => ((k + 1) * factorialMod p k) % p

private theorem factorialMod_eq (p k : ℕ) : factorialMod p k = k.factorial % p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [factorialMod, ih, Nat.mul_mod_mod, Nat.factorial_succ]

private def reflectedCandidate (p k : ℕ) : ℕ :=
  (((if k % 2 = 0 then -1 else 1) * Nat.gcdA (factorialMod p k) p) % (p : ℤ)).toNat

private def certified (p k : ℕ) : Bool :=
  let a := factorialMod p k
  let q := reflectedCandidate p k
  decide (2 < k ∧ k < p ∧ 2 ≤ a ∧ a.minFac = a) ||
    decide (k + 3 < p ∧ q < p ∧ 2 ≤ q ∧ q.minFac = q ∧
      q * a % p = if k % 2 = 0 then p - 1 else 1)

private theorem certified_sound {p k : ℕ} (hp : p.Prime) (hp5 : 5 < p) (h : certified p k) :
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p] := by
  have hcert : (2 < k ∧ k < p ∧ (factorialMod p k).Prime) ∨
    (k + 3 < p ∧ reflectedCandidate p k < p ∧ (reflectedCandidate p k).Prime ∧
      reflectedCandidate p k * factorialMod p k % p = if k % 2 = 0 then p - 1 else 1) := by
    simpa only [certified, Bool.or_eq_true, decide_eq_true_eq, Nat.prime_def_minFac, and_assoc] using h
  rcases hcert with ⟨hk, hkp, ha⟩ | ⟨hk, hqp, hq, hmul⟩
  · refine ⟨factorialMod p k, k, ha, ?_, hk, hkp, ?_⟩
    · rw [factorialMod_eq]
      exact Nat.mod_lt _ hp.pos
    · rw [factorialMod_eq]
      exact Nat.mod_mod _ _
  · let q := reflectedCandidate p k
    apply witness_of_reflection hp hq hqp hk
    have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod p)) (show p - 1 + 1 = p by omega)
      push_cast at h
      rw [ZMod.natCast_self] at h
      exact eq_neg_of_add_eq_zero_left h
    rw [factorialMod_eq, Nat.mul_mod_mod] at hmul
    by_cases he : k % 2 = 0
    · rw [if_pos he] at hmul
      have hz : ((q * k.factorial : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rwa [Nat.mod_eq_of_lt (by omega : p - 1 < p)])
      push_cast at hz
      rw [hneg] at hz
      simpa [show Odd (k + 1) from Nat.odd_iff.mpr (by omega), Odd.neg_one_pow] using hz
    · rw [if_neg he] at hmul
      have hz : ((q * k.factorial : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rwa [Nat.mod_eq_of_lt (by omega : 1 < p)])
      push_cast at hz
      simpa [show Even (k + 1) from Nat.even_iff.mpr (by omega), Even.neg_one_pow] using hz

private def checked (p : ℕ) : Bool :=
  decide (¬ (5 < p ∧ p % 4 = 3 ∧ p.minFac = p)) || (List.range 33).any (certified p)

private theorem checked_sound {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hp4 : p % 4 = 3)
    (h : checked p) : ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p] := by
  have hb : (List.range 33).any (certified p) := by
    simpa [checked, hp.minFac_eq, hp5, hp4] using h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hb
  exact certified_sound hp hp5 hk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
private theorem finite_checked : (List.range 4000).all checked = true := by decide +kernel

/-- Remaining primes congruent to 7 modulo 12 after the half witness and finite check. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 4000 ≤ p → p % 12 = 7 → ¬ ((p - 1) / 2).Prime →
  ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

/-- Remaining primes congruent to 11 modulo 12 after both Wilson witnesses and the finite check. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 4000 ≤ p → p % 12 = 11 → ¬ ((p - 1) / 2).Prime →
  ¬ ((p + 1) / 6).Prime → ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

theorem main : H1 → H2 → OMA.R_mo_243771_R1_H2_R1.H1 := by
  intro h1 h2 p hp hp5 hp4
  by_cases hsmall : p < 4000
  · exact checked_sound hp hp5 hp4 (List.all_eq_true.mp finite_checked p (List.mem_range.mpr hsmall))
  by_cases half : ((p - 1) / 2).Prime
  · exact half_witness hp hp5 (by omega) half
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases (show p % 12 = 7 ∨ p % 12 = 11 by omega) with h | h
  · exact h1 p hp (by omega) h half
  by_cases sixth : ((p + 1) / 6).Prime
  · exact sixth_witness hp (by omega) (by omega) sixth
  · exact h2 p hp (by omega) h half sixth

end OMA.R_mo_243771_R1_H2_R1_H1_R1
