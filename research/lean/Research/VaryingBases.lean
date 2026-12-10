import Mathlib

/-!
# Simultaneous large-prime witnesses when the base may vary

The moduli are the base-two case of the pseudoprime family used in
`Mathlib.NumberTheory.FermatPsp`: for primes p > 3 they are the sums
1 + 4 + ... + 4^(p−1). We control all their prime divisors and use this to
place arbitrarily many pairwise coprime moduli at each base in a subprogression
of any prescribed arithmetic progression.

For the pseudoprime construction, see Chris Caldwell,
[Infinitely many pseudoprimes](https://t5k.org/notes/proofs/a_pseudoprimes.html).
-/

namespace A327468

/-- A base congruent to the inverse of two converts a base-two probable prime
into a solution of the defining congruence. -/
theorem solution_of_probablePrime {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hfermat : Nat.ProbablePrime m 2) (hhalf : m ∣ 2 * k - 1) :
    m ∣ k ^ m + k - 1 := by
  have htwo : (2 : ZMod m) ^ (m - 1) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr
      ((Nat.probablePrime_iff_modEq m (by decide : 1 ≤ 2)).mp hfermat)
  have hh : 2 * (k : ZMod m) = 1 := by
    have hc := (ZMod.natCast_eq_zero_iff ..).mpr hhalf
    simpa [Nat.cast_sub (by omega : 1 ≤ 2*k), sub_eq_zero] using hc
  have hp : (k : ZMod m) ^ (m - 1) = 1 := by
    have hc := congrArg (fun x : ZMod m => x ^ (m - 1)) hh
    simpa [mul_pow, htwo] using hc
  have hkm : (k : ZMod m) ^ m = k := calc
    _ = (k : ZMod m) ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm]
    _ = k := by rw [pow_succ, hp, one_mul]
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_sub (by omega : 1 ≤ k ^ m + k), Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, hkm, ← two_mul, hh, sub_self]

private theorem repunit_identity (p : ℕ) :
    3 * (∑ i ∈ Finset.range p, 4 ^ i) + 1 = 4 ^ p := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- The base-two repunit in radix four has prime factors congruent to one modulo p. -/
theorem repunit_large_factors {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let m := ∑ i ∈ Finset.range p, 4 ^ i
    Nat.ProbablePrime m 2 ∧
      (∀ r ∈ m.primeFactors, p ∣ r - 1) ∧
      (∃ a ∈ m.primeFactors, ∃ b ∈ m.primeFactors, a ≠ b) := by
  dsimp only
  let m := ∑ i ∈ Finset.range p, 4 ^ i
  change Nat.ProbablePrime m 2 ∧ _ ∧ (∃ a ∈ m.primeFactors, ∃ b ∈ m.primeFactors, a ≠ b)
  have hgeom : 3 * m + 1 = 4 ^ p := repunit_identity p
  have hfour : 4 ^ p = (2 ^ p) ^ 2 := by rw [← pow_mul, Nat.mul_comm p 2, pow_mul]; rfl
  have h2large : 8 ≤ 2 ^ p := by
    calc 8 = 2 ^ 3 := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 0 < m := by nlinarith [hfour]
  let _ : Fact p.Prime := ⟨hp⟩
  have hthree : (3 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp3 ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have hmp : (m : ZMod p) = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hgeom
    push_cast at h
    rw [ZMod.pow_card] at h
    apply (mul_left_cancel₀ hthree)
    linear_combination h
  have hpsub : p ∣ m - 1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_sub hm, hmp, Nat.cast_one, sub_self]
  have heven : 2 ∣ 4 ^ p := (by decide : 2 ∣ 4).trans (dvd_pow_self 4 hp.ne_zero)
  have h2sub : 2 ∣ m - 1 := by omega
  have h2p : 2 * p ∣ m - 1 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega)).mul_dvd_of_dvd_of_dvd h2sub hpsub
  have hpow (r : ℕ) (hrm : r ∣ m) : (4 : ZMod r) ^ p = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod r)) hgeom
    push_cast at h
    rwa [(ZMod.natCast_eq_zero_iff ..).2 hrm, mul_zero, zero_add, eq_comm] at h
  have hprob : Nat.ProbablePrime m 2 := by
    apply (Nat.probablePrime_iff_modEq m (by decide)).mpr
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    obtain ⟨j, hj⟩ := h2p
    rw [Nat.cast_one, Nat.cast_pow, hj, pow_mul, pow_mul]
    norm_num only [Nat.cast_ofNat, Nat.reducePow] at *
    change (((4 : ZMod m) ^ p) ^ j) = 1
    simp [hpow m dvd_rfl]
  have hnot3 : ¬3 ∣ m := by
    intro h
    have hc := (ZMod.natCast_eq_zero_iff ..).2 h
    have hc' : (m : ZMod 3) = p := by
      dsimp [m]
      push_cast
      simp [show (4 : ZMod 3) = 1 by decide]
    have hdiv := (ZMod.natCast_eq_zero_iff p 3).mp (hc'.symm.trans hc)
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hdiv
    omega
  have hrule (r : ℕ) (hrm : r ∈ m.primeFactors) : p ∣ r - 1 := by
    have hr := Nat.prime_of_mem_primeFactors hrm
    let _ : Fact r.Prime := ⟨hr⟩
    have hpow' := hpow _ (Nat.dvd_of_mem_primeFactors hrm)
    have hne : (4 : ZMod r) ≠ 1 := by
      intro h4
      have h30 : (3 : ZMod r) = 0 := by linear_combination h4
      have hd := (ZMod.natCast_eq_zero_iff 3 r).mp h30
      have heq := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hd
      exact hnot3 (heq ▸ Nat.dvd_of_mem_primeFactors hrm)
    have hnonzero : (4 : ZMod r) ≠ 0 := by
      intro hz
      simp [hz, hp.ne_zero] at hpow'
    rw [← orderOf_eq_prime hpow' hne]
    exact ZMod.orderOf_dvd_card_sub_one hnonzero
  refine ⟨hprob, hrule, ?_⟩
  let A := 2 ^ p - 1
  let C := (2 ^ p + 1) / 3
  have hA : A + 1 = 2 ^ p := by dsimp [A]; omega
  have hC : C * 3 = 2 ^ p + 1 := by
    apply Nat.div_mul_cancel
    simpa using (hp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 2 1
  have hab : A * C = m := by
    have h : A * (C * 3) = A * (2 ^ p + 1) := by rw [hC]
    rw [← hA] at hfour h
    nlinarith
  have ha := Nat.minFac_prime (show A ≠ 1 by omega)
  have hb := Nat.minFac_prime (show C ≠ 1 by omega)
  have haA := Nat.minFac_dvd A
  have hbC := Nat.minFac_dvd C
  have haM : A.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨ha, hab ▸ dvd_mul_of_dvd_left haA C, hm.ne'⟩
  have hbM : C.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hb, hab ▸ dvd_mul_of_dvd_right hbC A, hm.ne'⟩
  refine ⟨_, haM, _, hbM, ?_⟩
  intro heq
  have hd : A.minFac ∣ 2 ^ p + 1 := hC ▸ dvd_mul_of_dvd_left (heq ▸ hbC) 3
  have h2 : A.minFac ∣ 2 := by
    rw [← hA] at hd
    change A.minFac ∣ A + 2 at hd
    exact (Nat.dvd_add_right haA).mp hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
  have hle' := Nat.le_of_dvd (by have := ha.two_le; omega : 0 < A.minFac - 1) (hrule _ haM)
  omega

private theorem many_probable_primes (B t : ℕ) :
    ∃ S : Finset ℕ, S.card = t ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧
      ∀ m ∈ S, 0 < m ∧ Nat.ProbablePrime m 2 ∧ 2 ≤ m.primeFactors.card ∧
        ∀ r ∈ m.primeFactors, B < r := by
  induction t with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨S, hsize, hcop, hgood⟩ := ih
    obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + S.sup id + 4)
    let m := ∑ i ∈ Finset.range p, 4 ^ i
    have hp3 : 3 < p := by omega
    obtain ⟨hprob, hdiv, a, ha, b, hb, hab⟩ := repunit_large_factors hp hp3
    change a ∈ m.primeFactors at ha
    change b ∈ m.primeFactors at hb
    have hm := (Nat.mem_primeFactors.mp ha).2.2
    have hlarge (r : ℕ) (hr : r ∈ m.primeFactors) : p < r := by
      have := (Nat.prime_of_mem_primeFactors hr).two_le
      have := Nat.le_of_dvd (by omega : 0 < r - 1) (hdiv r hr)
      omega
    have hold (n : ℕ) (hn : n ∈ S) : n < p :=
      lt_of_le_of_lt (Finset.le_sup (f := id) hn) (by omega)
    have hnew : m ∉ S := by
      intro h
      have := hold m h
      have := hlarge a ha
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_primeFactors ha)
      omega
    refine ⟨insert m S, by simp [hsize, hnew], ?_, ?_⟩
    · have hmc (n : ℕ) (hn : n ∈ S) : m.Coprime n := by
        apply Nat.coprime_of_dvd
        intro r hr hrm hrn
        have hl := hlarge r (Nat.mem_primeFactors.mpr ⟨hr, hrm, hm⟩)
        have := Nat.le_of_dvd (hgood n hn).1 hrn
        have := hold n hn
        omega
      rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hcop, fun n hn _ => ⟨hmc n hn, (hmc n hn).symm⟩⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact ⟨Nat.pos_of_ne_zero hm, hprob, Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩,
          fun r hr => (by omega : B ≤ p).trans_lt (hlarge r hr)⟩
      · exact hgood n hn

/-- Every residue class modulo a positive integer contains a full arithmetic
progression of bases sharing the same set of witnesses. The witnesses are
pairwise coprime and each has at least two distinct prime factors above B;
indeed, every prime factor exceeds B. -/
theorem many_in_every_progression (B t r h : ℕ) (hh : 0 < h) :
    ∃ a d : ℕ, 3 ≤ a ∧ 0 < d ∧ (∀ j : ℕ, a + d * j ≡ r [MOD h]) ∧
      ∃ S : Finset ℕ, S.card = t ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧ ∀ m ∈ S,
        0 < m ∧ 2 ≤ m.primeFactors.card ∧ (∀ q ∈ m.primeFactors, B < q) ∧
        ∀ j : ℕ, m ∣ (a + d * j) ^ m + (a + d * j) - 1 := by
  obtain ⟨S, hc, hcop, hgood⟩ := many_probable_primes (B + h) t
  let P := ∏ m ∈ S, m
  have hPcop : P.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro m hm
    exact Nat.coprime_of_probablePrime (hgood m hm).2.1 (hgood m hm).1 (by decide)
  obtain ⟨u, hu⟩ := hPcop.odd_of_right
  have hPh : P.Coprime h := by
    apply Nat.coprime_prod_left_iff.mpr
    intro m hm
    apply Nat.coprime_of_dvd
    intro q hq hqm hqh
    have hl := (hgood m hm).2.2.2 q
      (Nat.mem_primeFactors.mpr ⟨hq, hqm, (hgood m hm).1.ne'⟩)
    have := Nat.le_of_dvd hh hqh
    omega
  obtain ⟨x, hxP, hxh⟩ := Nat.chineseRemainder hPh (u + 1) r
  let d := P * h
  have hd : 0 < d := Nat.mul_pos (by omega) hh
  let a := x + d * 3
  have ha : 3 ≤ a := by dsimp [a]; omega
  have shift (n : ℕ) (hnd : n ∣ d) (j : ℕ) : a + d * j ≡ x [MOD n] := by
    rw [show a + d * j = x + d * (3 + j) by dsimp [a]; ring]
    simpa using (Nat.ModEq.refl x).add (dvd_mul_of_dvd_left hnd (3+j)).modEq_zero_nat
  refine ⟨a, d, ha, hd, fun j => (shift _ (dvd_mul_left h P) j).trans hxh,
    S, hc, hcop, ?_⟩
  intro m hm
  obtain ⟨hmpos, hprob, hcard, hprimes⟩ := hgood m hm
  refine ⟨hmpos, hcard, fun q hq => (by omega : B ≤ B+h).trans_lt (hprimes q hq), ?_⟩
  intro j
  apply solution_of_probablePrime (by omega) hmpos hprob
  have hhalf : 2 * (u + 1) ≡ 1 [MOD P] := by
    rw [show 2 * (u + 1) = 1 + P by omega]
    simp [Nat.ModEq]
  have hcone := ((shift _ (dvd_mul_right P h) j).trans hxP).mul_left 2
  have hdiv : P ∣ 2 * (a + d * j) - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 * (a + d * j))).mp (hcone.trans hhalf).symm
  exact (show m ∣ P from Finset.dvd_prod_of_mem _ hm).trans hdiv

/-- In particular, the common base can exceed any prescribed threshold. -/
theorem many_at_a_common_base (B t K : ℕ) :
    ∃ k : ℕ, K < k ∧ 3 ≤ k ∧ ∃ S : Finset ℕ, S.card = t ∧
      (S : Set ℕ).Pairwise Nat.Coprime ∧ ∀ m ∈ S,
        0 < m ∧ m ∣ k ^ m + k - 1 ∧ 2 ≤ m.primeFactors.card ∧
        ∀ r ∈ m.primeFactors, B < r := by
  obtain ⟨a, d, ha, hd, _, S, hc, hcop, hgood⟩ := many_in_every_progression B t 0 1 (by decide)
  have hK := Nat.le_mul_of_pos_left K hd
  refine ⟨a + d * K, by omega, by omega, S, hc, hcop, ?_⟩
  intro m hm
  obtain ⟨hpos, hcard, hprimes, hall⟩ := hgood m hm
  exact ⟨hpos, hall K, hcard, hprimes⟩

#print axioms many_in_every_progression
#print axioms many_at_a_common_base

/-- At the fixed base b^a, a positive modulus passing the Fermat test to
base b solves the defining congruence exactly when it divides 2*b^a - 1. -/
theorem probablePrime_power_base_iff {b m : ℕ} (a : ℕ) (hb : 0 < b) (hm : 0 < m)
    (hferm : Nat.ProbablePrime m b) :
    m ∣ (b ^ a) ^ m + b ^ a - 1 ↔ m ∣ 2 * b ^ a - 1 := by
  have hF : (b : ZMod m) ^ (m - 1) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr
      ((Nat.probablePrime_iff_modEq m hb).mp hferm)
  have hpow : ((b : ZMod m) ^ a) ^ (m - 1) = 1 := by
    rw [← pow_mul, Nat.mul_comm a (m-1), pow_mul, hF, one_pow]
  have hfix : ((b : ZMod m) ^ a) ^ m = (b : ZMod m) ^ a := calc
    _ = ((b : ZMod m) ^ a) ^ ((m-1)+1) := by rw [Nat.sub_add_cancel hm]
    _ = _ := by rw [pow_succ, hpow, one_mul]
  have hpos : 0 < b ^ a := pow_pos hb _
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (by omega : 1 ≤ (b ^ a)^m + b ^ a),
    Nat.cast_sub (by omega : 1 ≤ 2 * b ^ a), Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, hfix, ← two_mul]
  norm_num

/-- Among the positive solutions at base eight, exactly 1, 3, and 5 pass
the base-two Fermat test. -/
theorem base_eight_probablePrime_iff {m : ℕ} (hm : 0 < m) :
    Nat.ProbablePrime m 2 ∧ m ∣ 8 ^ m + 7 ↔ m ∈ ({1, 3, 5} : Finset ℕ) := by
  constructor
  · rintro ⟨hf, hs⟩
    have hsol : m ∣ (2 ^ 3) ^ m + 2 ^ 3 - 1 := by
      change m ∣ 8 ^ m + 8 - 1
      rw [Nat.add_sub_assoc (by decide : 1 ≤ 8) (8 ^ m)]
      exact hs
    have hdiv : m ∣ 15 := (probablePrime_power_base_iff 3 (by decide) hm hf).mp hsol
    have hmem := Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
    rw [show (15 : ℕ).divisors = {1, 3, 5, 15} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact False.elim ((by decide : ¬Nat.ProbablePrime 15 2) hf)
  · rintro hm'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
    rcases hm' with rfl | rfl | rfl <;> decide

#print axioms probablePrime_power_base_iff
#print axioms base_eight_probablePrime_iff

end A327468
