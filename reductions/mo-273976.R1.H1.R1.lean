import OMAReductions.R_mo_273976_R1
import Mathlib.NumberTheory.Multiplicity

/-! A prime cube divides a prime-index Mersenne number exactly when the divisor
has prime multiplicative order for base two and lifts through its third power.
Lehmer's half-harmonic congruence changes this lift into a question about
reciprocals modulo the square of the divisor. -/

namespace OMA.R_mo_273976_R1_H1_R1

-- Lehmer, On congruences involving Bernoulli numbers and the quotients of Fermat
-- and Wilson (1938), equation (45). The case q = 3 can also be checked directly.
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q →
    let f : ZMod (q ^ 2) := (((2 ^ (q - 1) - 1) / q : ℕ) : ZMod (q ^ 2))
    (∑ j ∈ Finset.range (q / 2), ((j + 1 : ℕ) : ZMod (q ^ 2))⁻¹) =
      -2 * f + (q : ZMod (q ^ 2)) * f ^ 2

-- Nonvanishing of the half-harmonic sum is needed only for prime-order divisors.
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q → (orderOf (2 : ZMod q)).Prime →
    (∑ j ∈ Finset.range (q / 2), ((j + 1 : ℕ) : ZMod (q ^ 2))⁻¹) ≠ 0

lemma mod_power_iff (q n : ℕ) :
    (2 : ZMod q) ^ n = 1 ↔ q ∣ 2 ^ n - 1 := by
  have hpos : 0 < (2 : ℕ) ^ n := by positivity
  calc
    (2 : ZMod q) ^ n = 1 ↔ (1 : ZMod q) = 2 ^ n := eq_comm
    _ ↔ 1 ≡ 2 ^ n [MOD q] := by simpa using ZMod.natCast_eq_natCast_iff 1 (2 ^ n) q
    _ ↔ q ∣ 2 ^ n - 1 := Nat.modEq_iff_dvd' hpos

lemma divisor_order {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hd : q ∣ 2 ^ p - 1) :
    orderOf (2 : ZMod q) = p := by
  letI : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime ((mod_power_iff q p).2 hd)
  intro h
  have one : q ∣ 1 := by
    have pow : (2 : ZMod q) ^ 1 = 1 := by simpa only [pow_one] using h
    simpa using (mod_power_iff q 1).1 pow
  exact hq.ne_one (Nat.dvd_one.mp one)

lemma divisor_odd {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hd : q ∣ 2 ^ p - 1) : 2 < q := by
  have hne : q ≠ 2 := by
    rintro rfl
    have pow := (mod_power_iff 2 p).2 hd
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hz, zero_pow hp.ne_zero] at pow
    exact zero_ne_one pow
  have := hq.two_le
  omega

lemma cube_lift_iff {q e : ℕ} (hq : q.Prime) (hodd : 2 < q) (he : 0 < e)
    (horder : orderOf (2 : ZMod q) = e) :
    q ^ 3 ∣ 2 ^ e - 1 ↔ q ^ 3 ∣ 2 ^ (q - 1) - 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hnot : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hodd
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro h
    exact hnot ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h))
  have hd : q ∣ 2 ^ e - 1 := (mod_power_iff q e).1 (horder ▸ pow_orderOf_eq_one (2 : ZMod q))
  have hdiv : e ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  obtain ⟨k, hk⟩ := hdiv
  have hq1 : 0 < q - 1 := by omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  have hkd : k ∣ q - 1 := ⟨e, by simpa only [Nat.mul_comm k e] using hk⟩
  have hkl := Nat.le_of_dvd hq1 hkd
  have hkn : ¬q ∣ k := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) (by omega)
  have hlarge : 1 < (2 : ℕ) ^ e := one_lt_pow₀ (by decide) he.ne'
  have hlarge' : 1 < (2 : ℕ) ^ (q - 1) := one_lt_pow₀ (by decide) hq1.ne'
  have heq := padicValNat.pow_sub_pow (p := q) (x := 2 ^ e) (y := 1)
    (hq.odd_of_ne_two (by omega)) hlarge hd (fun h => hnot (hq.dvd_of_dvd_pow h)) hk0
  rw [padicValNat.eq_zero_of_not_dvd hkn, Nat.add_zero, one_pow, ← pow_mul, ← hk] at heq
  rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlarge),
    padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlarge'), heq]

-- Dorais and Klyve report the premise of this conditional bound. It is
-- a finite computation, kept explicit here so it can be certified separately.
lemma range_from_wieferich_search
    (sieve : ∀ q : ℕ, q.Prime → q < 6700000000000000 → q ^ 2 ∣ 2 ^ (q - 1) - 1 →
      q = 1093 ∨ q = 3511)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (cube : q ^ 3 ∣ 2 ^ p - 1) :
    6700000000000000 ≤ q ∧ 157 < p := by
  have hd := (dvd_pow_self q (by decide : 3 ≠ 0)).trans cube
  have fermat := (cube_lift_iff hq (divisor_odd hq hp hd) hp.pos (divisor_order hq hp hd)).1 cube
  have hqmin : 6700000000000000 ≤ q := by
    by_contra! small
    obtain rfl | rfl := sieve q hq small ((pow_dvd_pow q (by decide : 2 ≤ 3)).trans fermat)
    · exact (by decide : ¬ (1093 : ℕ) ^ 3 ∣ 2 ^ (1093 - 1) - 1) fermat
    · exact (by decide : ¬ (3511 : ℕ) ^ 3 ∣ 2 ^ (3511 - 1) - 1) fermat
  refine ⟨hqmin, ?_⟩
  by_contra! small
  have hpow : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by decide) hp.ne_zero
  have hc := Nat.le_of_dvd (Nat.sub_pos_of_lt hpow) cube
  have hlow := Nat.pow_le_pow_left hqmin 3
  have hupp := Nat.pow_le_pow_right (by decide : 0 < 2) small
  have hsize : (2 : ℕ) ^ 157 < 6700000000000000 ^ 3 := by decide
  omega

-- Clearing the factor -2+q*f is legitimate even though the modulus is composite.
lemma lehmer_zero_iff (lehmer : H1) {q : ℕ} (hq : q.Prime) (hodd : 2 < q) :
    (∑ j ∈ Finset.range (q / 2), ((j + 1 : ℕ) : ZMod (q ^ 2))⁻¹) = 0 ↔
      q ^ 3 ∣ 2 ^ (q - 1) - 1 := by
  let f : ZMod (q ^ 2) := (((2 ^ (q - 1) - 1) / q : ℕ) : ZMod (q ^ 2))
  have hf := lehmer q hq hodd
  change _ = -2 * f + (q : ZMod (q ^ 2)) * f ^ 2 at hf
  have hqzero : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (q ^ 2) (q ^ 2)).2 (dvd_refl _)
  have hunit : IsUnit (2 : ZMod (q ^ 2)) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hq (by decide : 0 < 2)).2
      (Nat.not_dvd_of_pos_of_lt (by decide) hodd)
  have hdiv : q ∣ 2 ^ (q - 1) - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    exact Nat.pow_card_sub_one_sub_one_mod_card hq
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hodd)).symm
  have hquot : f = 0 ↔ q ^ 3 ∣ 2 ^ (q - 1) - 1 := by
    dsimp only [f]
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_div_iff_mul_dvd hdiv]
    simp only [pow_succ q 2, Nat.mul_comm]
  rw [← hquot, hf]
  constructor
  · intro hz
    apply (hunit.pow 2).mul_left_cancel
    rw [mul_zero]
    calc
      (2 : ZMod (q ^ 2)) ^ 2 * f =
          -(-2 * f + q * f ^ 2) * (2 + q * f) + (q : ZMod (q ^ 2)) ^ 2 * f ^ 3 := by ring
      _ = 0 := by rw [hz, hqzero]; ring
  · intro hz
    simp [hz]

theorem main : H1 → H2 → OMA.R_mo_273976_R1.H1 := by
  intro lehmer nonvanish p q hp hq
  by_contra! tooLarge
  have hpow : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by decide) hp.ne_zero
  have cube : q ^ 3 ∣ 2 ^ p - 1 :=
    (hq.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hpow)).2 (by omega)
  have hd := (dvd_pow_self q (by decide : 3 ≠ 0)).trans cube
  have odd := divisor_odd hq hp hd
  have ord := divisor_order hq hp hd
  exact nonvanish q hq odd (ord.symm ▸ hp)
    ((lehmer_zero_iff lehmer hq odd).2 ((cube_lift_iff hq odd hp.pos ord).1 cube))

-- Under the classical congruence the open hypothesis is also necessary.
lemma nonvanishing_of_solution (lehmer : H1) (h : OMA.R_mo_273976_R1.H1) : H2 := by
  intro q hq odd hp hz
  let p := orderOf (2 : ZMod q)
  have hp' : p.Prime := hp
  have cube : q ^ 3 ∣ 2 ^ p - 1 := (cube_lift_iff hq odd hp'.pos (e := p) rfl).2
    ((lehmer_zero_iff lehmer hq odd).1 hz)
  have hpow : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by decide) hp'.ne_zero
  have low := (hq.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hpow)).1 cube
  have high := h p q hp' hq
  omega

end OMA.R_mo_273976_R1_H1_R1
