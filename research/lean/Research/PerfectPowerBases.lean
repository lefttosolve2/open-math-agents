import Research.VaryingBases
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Perfect-power bases in the A327468 congruence

The classical iteration taking a base-two pseudoprime L to `2 ^ L - 1` is due to
Sierpiński. See P. Erdős, [On the converse of Fermat's theorem](https://www.math.stonybrook.edu/~moira/mat331-spr10/papers/1949%20ErdosOn%20the%20Converse%20of%20Fermat%27s.pdf).
We choose L with no small prime factors, so the order of two modulo `2 ^ L - 1`
is coprime to a prescribed power. This permits a perfect-power base to
represent the inverse of two at every selected modulus.
-/

namespace A327468

private theorem two_pow_one_of_mersenne_dvd {n L : ℕ} (hn : n ∣ 2 ^ L - 1) :
    (2 : ZMod n) ^ L = 1 := by
  have h := (ZMod.natCast_eq_zero_iff ..).2 hn
  simpa [Nat.cast_sub (Nat.one_le_pow L 2 (by decide)), sub_eq_zero] using h

private theorem two_ne_one_mod_prime {q : ℕ} [Fact q.Prime] : (2 : ZMod q) ≠ 1 := by
  intro h
  apply one_ne_zero (α := ZMod q)
  linear_combination h

/-- Sierpiński's Mersenne iteration preserves the base-two Fermat test. -/
theorem mersenne_probable {L : ℕ} (hL : 0 < L) (hf : Nat.ProbablePrime L 2) :
    Nat.ProbablePrime (2 ^ L - 1) 2 := by
  have htwice : 2 ^ L = 2 ^ (L - 1) * 2 := by
    calc
      2 ^ L = 2 ^ ((L - 1) + 1) := by rw [Nat.sub_add_cancel hL]
      _ = _ := pow_succ _ _
  have hpos : 0 < (2 : ℕ) ^ (L - 1) := by positivity
  have heq : 2 ^ L - 1 - 1 = 2 * (2 ^ (L - 1) - 1) := by omega
  have hd : L ∣ 2 ^ L - 1 - 1 := heq ▸ dvd_mul_of_dvd_right hf 2
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 hd

/-- Each prime in L occurs as the exact order of two modulo some prime
divisor of its Mersenne number. -/
theorem mersenne_order_witness {L r : ℕ} (hrL : r ∈ L.primeFactors) :
    ∃ q ∈ (2 ^ L - 1).primeFactors, orderOf (2 : ZMod q) = r := by
  have hr := Nat.prime_of_mem_primeFactors hrL
  have hr2 : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr.two_le
  let q := (2 ^ r - 1).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have hqd : q ∣ 2 ^ r - 1 := Nat.minFac_dvd _
  have hrle := Nat.le_of_mem_primeFactors hrL
  have hbig := Nat.pow_le_pow_right (by decide : 0 < 2) hrle
  refine ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd.trans
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.dvd_of_mem_primeFactors hrL)), by omega⟩, ?_⟩
  exact orderOf_eq_prime (two_pow_one_of_mersenne_dvd hqd) two_ne_one_mod_prime

private theorem mersenne_rough {L B : ℕ} (hL : 0 < L)
    (hbig : ∀ r ∈ L.primeFactors, B < r) {q : ℕ} (hqM : q ∈ (2 ^ L - 1).primeFactors) :
    B < q := by
  have hq := Nat.prime_of_mem_primeFactors hqM
  let _ : Fact q.Prime := ⟨hq⟩
  have hpow := two_pow_one_of_mersenne_dvd (Nat.dvd_of_mem_primeFactors hqM)
  let o := orderOf (2 : ZMod q)
  have hd : o ∣ L := orderOf_dvd_of_pow_eq_one hpow
  have ho : o ≠ 1 := fun h => two_ne_one_mod_prime (q := q) (orderOf_eq_one_iff.mp h)
  obtain ⟨r, hr, hro⟩ := Nat.exists_prime_and_dvd ho
  have hbr := hbig r (Nat.mem_primeFactors.mpr ⟨hr, hro.trans hd, hL.ne'⟩)
  have hz : (2 : ZMod q) ≠ 0 := by
    intro h
    simp [h, hL.ne'] at hpow
  have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q - 1)
    (hro.trans (ZMod.orderOf_dvd_card_sub_one hz))
  omega

private theorem mersenne_half_power {L d : ℕ} (hL : 0 < L) (hc : d.Coprime L) :
    ∃ w : ℕ, w.Coprime (2 ^ L - 1) ∧ 2 * w ^ d ≡ 1 [MOD 2 ^ L - 1] := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let v := (-((d : ZMod L)⁻¹)).val
  have hdiv : L ∣ v * d + 1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      show (v : ZMod L) = -((d : ZMod L)⁻¹) from ZMod.natCast_zmod_val _,
      neg_mul, mul_comm, ZMod.coe_mul_inv_eq_one d hc, neg_add_cancel]
  have heven : 2 ∣ (2 : ℕ) ^ L := dvd_pow_self 2 hL.ne'
  have twoC : Nat.Coprime 2 (2 ^ L - 1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    have : 0 < (2 : ℕ) ^ L := by positivity
    omega)
  refine ⟨2 ^ v, twoC.pow_left _, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [← pow_mul, ← pow_succ']
  obtain ⟨j, hj⟩ := hdiv
  rw [hj, pow_mul, two_pow_one_of_mersenne_dvd (dvd_refl (2 ^ L - 1)), one_pow]

private theorem exists_power_modulus (B d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, 0 < m ∧ Nat.ProbablePrime m 2 ∧ 2 ≤ m.primeFactors.card ∧
      (∀ q ∈ m.primeFactors, B < q) ∧
      ∃ w : ℕ, w.Coprime m ∧ 2 * w ^ d ≡ 1 [MOD m] := by
  obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes (B + d + 4)
  let L := ∑ i ∈ Finset.range p, 4 ^ i
  obtain ⟨hf, ho, a, ha, b, hb, hab⟩ := repunit_large_factors hp (by omega)
  change a ∈ L.primeFactors at ha
  change b ∈ L.primeFactors at hb
  have hL := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp ha).2.2
  have hlarge (q : ℕ) (hq : q ∈ L.primeFactors) : p < q := by
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    have := Nat.le_of_dvd (by omega : 0 < q - 1) (ho q hq)
    omega
  have hc : d.Coprime L := by
    apply Nat.coprime_of_dvd
    intro q hq hqd hqL
    have := hlarge q (Nat.mem_primeFactors.mpr ⟨hq, hqL, hL.ne'⟩)
    have := Nat.le_of_dvd hd hqd
    omega
  obtain ⟨q, hq, hqa⟩ := mersenne_order_witness ha
  obtain ⟨s, hs, hsb⟩ := mersenne_order_witness hb
  have hqs : q ≠ s := by rintro rfl; exact hab (hqa.symm.trans hsb)
  exact ⟨_, Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2, mersenne_probable hL hf,
    Finset.one_lt_card.mpr ⟨q, hq, s, hs, hqs⟩,
    fun _ hh => mersenne_rough hL (fun u hu => (by omega : B ≤ p).trans_lt (hlarge u hu)) hh,
    mersenne_half_power hL hc⟩

private theorem power_moduli (B d t : ℕ) (hd : 0 < d) :
    ∃ S : Finset ℕ, S.card = t ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧
      ∀ m ∈ S, 0 < m ∧ Nat.ProbablePrime m 2 ∧ 2 ≤ m.primeFactors.card ∧
        (∀ q ∈ m.primeFactors, B < q) ∧
        ∃ w : ℕ, w.Coprime m ∧ 2 * w ^ d ≡ 1 [MOD m] := by
  induction t with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨S, hsize, hcop, hgood⟩ := ih
    obtain ⟨m, hm, hf, hcard, hlarge, hroot⟩ := exists_power_modulus (B + S.sup id) d hd
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
    have hnew : m ∉ S := by
      intro his
      have hle : m ≤ S.sup id := Finset.le_sup (f := id) his
      have := hlarge q hq
      have := Nat.le_of_mem_primeFactors hq
      omega
    refine ⟨insert m S, by simp [hsize, hnew], ?_, ?_⟩
    · have hmc (n : ℕ) (hn : n ∈ S) : m.Coprime n := by
        apply Nat.coprime_of_dvd
        intro r hr hrm hrn
        have hl := hlarge r (Nat.mem_primeFactors.mpr ⟨hr, hrm, hm.ne'⟩)
        have := Nat.le_of_dvd (hgood n hn).1 hrn
        have hle : n ≤ S.sup id := Finset.le_sup (f := id) hn
        omega
      rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hcop, fun n hn _ => ⟨hmc n hn, (hmc n hn).symm⟩⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact ⟨hm, hf, hcard, fun q hq => (by omega : B ≤ B + S.sup id).trans_lt (hlarge q hq), hroot⟩
      · exact hgood n hn

/-- For any positive degree d, every prescribed residue class of parameters
contains a full class of x whose perfect powers x ^ d share the same arbitrarily
large finite set of pairwise coprime solutions with large prime factors.
An input class coprime to its modulus gives an output class coprime to its modulus. -/
theorem perfect_powers_in_every_progression (B t d r h : ℕ) (hd : 0 < d) (hh : 0 < h) :
    ∃ a N : ℕ, 0 < N ∧ (r.Coprime h → a.Coprime N) ∧ ∃ S : Finset ℕ,
      S.card = t ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧
      (∀ m ∈ S, 0 < m ∧ 2 ≤ m.primeFactors.card ∧ ∀ q ∈ m.primeFactors, B < q) ∧
      ∀ x : ℕ, 0 < x → x ≡ a [MOD N] → x ≡ r [MOD h] ∧
        ∀ m ∈ S, m ∣ (x ^ d) ^ m + x ^ d - 1 := by
  classical
  obtain ⟨S, hcard, hpair, hgood⟩ := power_moduli (B + h) d t hd
  have hroots (m : ℕ) : ∃ w : ℕ, m ∈ S → w.Coprime m ∧ 2 * w ^ d ≡ 1 [MOD m] := by
    by_cases hm : m ∈ S
    · obtain ⟨w, hw⟩ := (hgood m hm).2.2.2.2
      exact ⟨w, fun _ => hw⟩
    · exact ⟨1, fun h => (hm h).elim⟩
  choose w hw using hroots
  obtain ⟨y, hy⟩ := Nat.chineseRemainderOfFinset w id S (fun m hm => (hgood m hm).1.ne') hpair
  let P := ∏ m ∈ S, m
  have hP : 0 < P := Finset.prod_pos fun m hm => (hgood m hm).1
  have hPh : P.Coprime h := by
    apply Nat.coprime_prod_left_iff.mpr
    intro m hm
    apply Nat.coprime_of_dvd
    intro q hq hqm hqh
    have := (hgood m hm).2.2.2.1 q (Nat.mem_primeFactors.mpr ⟨hq, hqm, (hgood m hm).1.ne'⟩)
    have := Nat.le_of_dvd hh hqh
    omega
  obtain ⟨a, haP, hah⟩ := Nat.chineseRemainder hPh y r
  refine ⟨a, P * h, Nat.mul_pos hP hh, ?_, S, hcard, hpair, ?_, ?_⟩
  · intro hr
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · apply Nat.coprime_prod_right_iff.mpr
      intro m hm
      have hma := ((haP.of_dvd (Finset.dvd_prod_of_mem _ hm)).trans (hy m hm)).gcd_eq
      exact hma.trans (hw m hm).1
    · exact hah.gcd_eq.trans hr
  · intro m hm
    obtain ⟨hmpos, _, hc, hbig, _⟩ := hgood m hm
    exact ⟨hmpos, hc, fun q hq => (by omega : B ≤ B + h).trans_lt (hbig q hq)⟩
  · intro x hx hxa
    refine ⟨(hxa.of_dvd (dvd_mul_left h P)).trans hah, ?_⟩
    intro m hm
    have hxm := (((hxa.of_dvd (dvd_mul_right P h)).trans haP).of_dvd
      (show m ∣ P from Finset.dvd_prod_of_mem _ hm)).trans (hy m hm)
    have hhalf := ((hxm.pow d).mul_left 2).trans (hw m hm).2
    apply solution_of_probablePrime (pow_pos hx _) (hgood m hm).1 (hgood m hm).2.1
    exact (Nat.modEq_iff_dvd' (by have := pow_pos hx d; omega : 1 ≤ 2 * x ^ d)).mp hhalf.symm

/-- In a reduced parameter class, infinitely many prime parameters have
perfect powers solving the congruence at every modulus in the same finite set. -/
theorem prime_power_bases (B t d r h : ℕ) (hd : 0 < d) (hh : 0 < h) (hr : r.Coprime h) :
    ∃ S : Finset ℕ, S.card = t ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧
      (∀ m ∈ S, 0 < m ∧ 2 ≤ m.primeFactors.card ∧ ∀ q ∈ m.primeFactors, B < q) ∧
      Set.Infinite {p : ℕ | p.Prime ∧ p ≡ r [MOD h] ∧
        ∀ m ∈ S, m ∣ (p ^ d) ^ m + p ^ d - 1} := by
  obtain ⟨a, N, hN, hco, S, hc, hp, hlarge, hall⟩ := perfect_powers_in_every_progression B t d r h hd hh
  refine ⟨S, hc, hp, hlarge, (Nat.infinite_setOfPred_prime_and_modEq hN.ne' (hco hr)).mono ?_⟩
  rintro p ⟨hpp, hpa⟩
  exact ⟨hpp, hall p hpp.pos hpa⟩

/-- A finite list of degrees admits a single reduced class of prime parameters.
The witness set for each degree is fixed throughout the class. -/
theorem simultaneous_prime_power_bases (degrees : Finset ℕ) (B t r h : ℕ)
    (hdegrees : ∀ d ∈ degrees, 0 < d) (hh : 0 < h) (hr : r.Coprime h) :
    ∃ a N : ℕ, 0 < N ∧ a.Coprime N ∧
      Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD N]} ∧
      (∀ p : ℕ, p.Prime → p ≡ a [MOD N] → p ≡ r [MOD h]) ∧
      ∀ d ∈ degrees, ∃ S : Finset ℕ, S.card = t ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧
        (∀ m ∈ S, 0 < m ∧ 2 ≤ m.primeFactors.card ∧ ∀ q ∈ m.primeFactors, B < q) ∧
        ∀ p : ℕ, p.Prime → p ≡ a [MOD N] → ∀ m ∈ S, m ∣ (p ^ d) ^ m + p ^ d - 1 := by
  induction degrees using Finset.induction_on with
  | empty =>
    exact ⟨r, h, hh, hr, Nat.infinite_setOfPred_prime_and_modEq hh.ne' hr,
      fun _ _ hpr => hpr, by simp⟩
  | @insert d degrees hnew ih =>
    obtain ⟨a, N, hN, ha, _, hsub, hrest⟩ := ih (fun e he => hdegrees e (Finset.mem_insert_of_mem he))
    obtain ⟨b, Q, hQ, hb, T, hT, hpair, hlarge, hall⟩ :=
      perfect_powers_in_every_progression B t d a N (hdegrees d (Finset.mem_insert_self ..)) hN
    have hco := hb ha
    refine ⟨b, Q, hQ, hco, Nat.infinite_setOfPred_prime_and_modEq hQ.ne' hco,
      fun p hp hpb => hsub p hp (hall p hp.pos hpb).1, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨T, hT, hpair, hlarge, fun p hp hpb => (hall p hp.pos hpb).2⟩
    · obtain ⟨S, hc, hpairS, hlargeS, hsol⟩ := hrest e he
      exact ⟨S, hc, hpairS, hlargeS, fun p hp hpb => hsol p hp (hall p hp.pos hpb).1⟩

/-- A residue class of bases admits infinitely many prime d-th powers with
the required shared solutions precisely when it contains a d-th power of
a unit modulo h. -/
theorem prescribed_power_residue_iff (B t d c h : ℕ) (hd : 0 < d) (hh : 0 < h) :
    (∃ u : ℕ, u.Coprime h ∧ u ^ d ≡ c [MOD h]) ↔
      ∃ S : Finset ℕ, S.card = t ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧
        (∀ m ∈ S, 0 < m ∧ 2 ≤ m.primeFactors.card ∧ ∀ q ∈ m.primeFactors, B < q) ∧
        Set.Infinite {p : ℕ | p.Prime ∧ p ^ d ≡ c [MOD h] ∧
          ∀ m ∈ S, m ∣ (p ^ d) ^ m + p ^ d - 1} := by
  constructor
  · rintro ⟨u, hu, hc⟩
    obtain ⟨S, hcard, hpair, hlarge, hinf⟩ := prime_power_bases B t d u h hd hh hu
    refine ⟨S, hcard, hpair, hlarge, hinf.mono ?_⟩
    rintro p ⟨hp, hpu, hsol⟩
    exact ⟨hp, (hpu.pow d).trans hc, hsol⟩
  · rintro ⟨S, _, _, _, hinf⟩
    obtain ⟨p, ⟨hp, hpc, _⟩, hhp⟩ := hinf.exists_gt h
    exact ⟨p, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hhp), hpc⟩

#print axioms mersenne_probable
#print axioms mersenne_order_witness
#print axioms perfect_powers_in_every_progression
#print axioms prime_power_bases
#print axioms simultaneous_prime_power_bases
#print axioms prescribed_power_residue_iff

end A327468
