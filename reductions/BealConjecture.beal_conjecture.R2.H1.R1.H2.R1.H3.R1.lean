import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
# Coprime factors of the odd leg

The odd leg of the primitive Pythagorean triple is a perfect power.
Its coprime factors give two smaller bases, one of which can be a unit.
The hypotenuse equation restricts the prime divisors of j to 2 and p.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1

/-- If the sum of two coprime odd powers is twice a power of an odd prime,
then every odd prime dividing the common exponent is that prime. -/
private theorem odd_prime_dvd_exponent_of_pow_add_pow_eq_two_mul_prime_pow
    {u v n p l q : ℕ} (hu : 1 < u) (huodd : Odd u) (hvodd : Odd v)
    (hcop : u.Coprime v) (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hn : 0 < n)
    (heq : u ^ n + v ^ n = 2 * p ^ l) : q = p := by
  obtain ⟨k, rfl⟩ := hqn
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hn
  let U := u ^ k
  let V := v ^ k
  have hU : 1 < U := by
    exact lt_of_lt_of_le hu (Nat.le_self_pow hk u)
  have hUV : U.Coprime V := (hcop.pow_left k).pow_right k
  have hsum : U ^ q + V ^ q = 2 * p ^ l := by
    simpa only [Nat.mul_comm q k, pow_mul, U, V] using heq
  obtain ⟨d, hd⟩ := (huodd.pow (n := k)).add_odd (hvodd.pow (n := k))
  change U + V = d + d at hd
  have hdgt : 1 < d := by
    have hV : 0 < V := pow_pos (Nat.pos_of_ne_zero (fun h => by simp [h] at hvodd)) _
    omega
  have hdiv : d ∣ p ^ l := by
    have h := (hq.odd_of_ne_two hq2).add_dvd_pow_add_pow (U : ℤ) (V : ℤ)
    have hnat : U + V ∣ U ^ q + V ^ q := by exact_mod_cast h
    rw [hsum, hd, ← two_mul] at hnat
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hnat
  obtain ⟨s, _, hds⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hs : 0 < s := by
    by_contra! h
    have : s = 0 := by omega
    simp [this] at hds
    omega
  have hsl : s < l := by
    have hUq : U < U ^ q := by
      simpa using Nat.pow_lt_pow_right (m := 1) hU hq.one_lt
    have hVq := Nat.le_self_pow hq.ne_zero V
    apply (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    omega
  have hpd : p ∣ U + V := by
    rw [hd, hds]
    exact dvd_add (dvd_pow_self _ hs.ne') (dvd_pow_self _ hs.ne')
  have hpU : ¬ p ∣ U := by
    intro h
    have hpV : p ∣ V := by simpa using Nat.dvd_sub hpd h
    exact hp.not_dvd_one (hUV ▸ Nat.dvd_gcd h hpV)
  have : Fact p.Prime := ⟨hp⟩
  have hLTE := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) hpd hpU
    (hq.odd_of_ne_two hq2)
  have htwo : padicValNat p 2 = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hsum' : U + V = 2 * p ^ s := by omega
  rw [hsum, hsum', padicValNat.mul (by decide) (pow_ne_zero _ hp.ne_zero),
    padicValNat.mul (by decide) (pow_ne_zero _ hp.ne_zero), htwo,
    padicValNat.prime_pow, padicValNat.prime_pow] at hLTE
  have hpq : p ∣ q := by
    by_contra h
    rw [padicValNat.eq_zero_of_not_dvd h] at hLTE
    omega
  exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq).symm

/-- The exponent in the factored Pythagorean hypotenuse equation has support in
`{2, p}`. The integer equation matches the unit and nonunit lower-factor cases. -/
private theorem pythagorean_hypotenuse_exponent_support {u v j p l : ℕ}
    (hu : 1 < u) (huodd : Odd u) (hvodd : Odd v) (hcop : u.Coprime v)
    (hp : p.Prime) (hp2 : p ≠ 2) (hj : 0 < j)
    (heq : (u : ℤ) ^ (2 * j) + (v : ℤ) ^ (2 * j) = 2 * (p : ℤ) ^ l) :
    ∃ a b : ℕ, j = 2 ^ a * p ^ b := by
  have only_factors : ∀ q : ℕ, q.Prime → q ∣ j → q = 2 ∨ q = p := by
    intro q hq hqj
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    · exact Or.inr (odd_prime_dvd_exponent_of_pow_add_pow_eq_two_mul_prime_pow
        hu huodd hvodd hcop hp hp2 hq hq2 (hqj.mul_left 2) (by omega) (by exact_mod_cast heq))
  clear heq
  revert only_factors
  induction j using Nat.recOnMul with
  | zero => omega
  | one =>
    intro _
    exact ⟨0, 0, by simp⟩
  | prime q hq =>
    intro h
    rcases h q hq (dvd_refl q) with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | mul m n hm hn =>
    intro h
    have hmpos : 0 < m := Nat.pos_of_mul_pos_right hj
    have hnpos : 0 < n := Nat.pos_of_mul_pos_left hj
    obtain ⟨a, b, ha⟩ := hm hmpos (fun q hq hd => h q hq (hd.mul_right n))
    obtain ⟨c, d, hc⟩ := hn hnpos (fun q hq hd => h q hq (hd.mul_left m))
    refine ⟨a + c, b + d, ?_⟩
    rw [ha, hc, pow_add, pow_add]
    ring

/-- The small factor is one. -/
def H1 : Prop :=
  ∀ a u i j p l : ℕ, 0 < a → Even a → 1 < u → Odd u → a.Coprime u →
    2 ≤ i → 2 ≤ j → 2 ≤ l → i.Coprime j →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → 2 < p → p.Prime → p % 4 = 1 →
    (∃ s t : ℕ, j = 2 ^ s * p ^ t) →
    (u : ℤ) ^ (2 * j) - 1 = 2 * (a : ℤ) ^ i →
    (u : ℤ) ^ (2 * j) + 1 ≠ 2 * (p : ℤ) ^ l

/-- Both factors are powers of nonunit odd bases. -/
def H2 : Prop :=
  ∀ a u v i j p l : ℕ, 0 < a → Even a → 1 < v → v < u →
    Odd u → Odd v → u.Coprime v → a.Coprime (u * v) →
    2 ≤ i → 2 ≤ j → 2 ≤ l → i.Coprime j →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → 2 < p → p.Prime → p % 4 = 1 →
    (∃ s t : ℕ, j = 2 ^ s * p ^ t) →
    (u : ℤ) ^ (2 * j) - (v : ℤ) ^ (2 * j) = 2 * (a : ℤ) ^ i →
    (u : ℤ) ^ (2 * j) + (v : ℤ) ^ (2 * j) ≠ 2 * (p : ℤ) ^ l

private theorem leg_factors_coprime {m n : ℕ} (hle : n ≤ m)
    (hcop : m.Coprime n) (hodd : (m + n) % 2 = 1) :
    (m + n).Coprime (m - n) := by
  apply Nat.coprime_of_dvd
  intro q hq hsum hdiff
  have hadd := Nat.dvd_add hsum hdiff
  have htwo : m + n + (m - n) = 2 * m := by omega
  rw [htwo] at hadd
  have hm : q ∣ m := by
    rcases hq.dvd_mul.mp hadd with hq2 | hm
    · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      subst q
      have := Nat.mod_eq_zero_of_dvd hsum
      omega
    · exact hm
  have hn : q ∣ n := by simpa using Nat.dvd_sub hsum hm
  exact hq.not_dvd_one ((show Nat.gcd m n = 1 from hcop) ▸ Nat.dvd_gcd hm hn)

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 a b i j p l m n ha _ hi hj hl hab hae _ ha2 _ hp hp' hp4 hij hn hnm hcop hpar hb he hpow
  let M := m.toNat
  let N := n.toNat
  have hmN : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hnN : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hNM : N < M := by omega
  have hN : 0 < N := by omega
  have hcopN : M.Coprime N := by
    rw [← hmN, ← hnN] at hcop
    exact hcop
  have hodd : (M + N) % 2 = 1 := by omega
  have hminusOdd : (M - N) % 2 = 1 := by omega
  have hcast : ((M - N : ℕ) : ℤ) = m - n := by
    rw [Nat.cast_sub hNM.le, hmN, hnN]
  have hprod : (M + N) * (M - N) = b ^ j := by
    exact_mod_cast (show (↑(M + N) : ℤ) * ↑(M - N) = (b : ℤ) ^ j by
      rw [Nat.cast_add, hmN, hnN, hcast, hb]
      ring)
  have hfac := leg_factors_coprime hNM.le hcopN hodd
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hfac) hprod
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hfac.symm)
    (by simpa only [mul_comm] using hprod : (M - N) * (M + N) = b ^ j)
  have huv : v < u := by
    by_contra! h
    have := Nat.pow_le_pow_left h j
    omega
  have hvpos : 0 < v := by
    by_contra! h
    have : v = 0 := by omega
    rw [this, zero_pow (by omega)] at hv
    omega
  have huodd : Odd u := by
    by_contra h
    have hue : Even u := Nat.not_odd_iff_even.mp h
    have hpw := (hue.pow_of_ne_zero (by omega : j ≠ 0)).two_dvd
    rw [← hu] at hpw
    have := Nat.mod_eq_zero_of_dvd hpw
    omega
  have hvodd : Odd v := by
    by_contra h
    have hve : Even v := Nat.not_odd_iff_even.mp h
    have hpw := (hve.pow_of_ne_zero (by omega : j ≠ 0)).two_dvd
    rw [← hv] at hpw
    have := Nat.mod_eq_zero_of_dvd hpw
    omega
  have hrootcop : u.Coprime v := by
    rw [hu, hv] at hfac
    exact (Nat.coprime_pow_left_iff (by omega) u v).mp
      ((Nat.coprime_pow_right_iff (by omega) (u ^ j) v).mp hfac)
  have hbroot : u * v = b := by
    rw [hu, hv, ← mul_pow] at hprod
    exact Nat.pow_left_injective (by omega) hprod
  rw [← hbroot] at hab
  have hui : (u : ℤ) ^ j = m + n := by
    exact_mod_cast (show (↑(u ^ j) : ℤ) = m + n by rw [← hu, Nat.cast_add, hmN, hnN])
  have hvi : (v : ℤ) ^ j = m - n := by
    rw [← Nat.cast_pow, ← hv, hcast]
  have hd :
      (u : ℤ) ^ (2 * j) - (v : ℤ) ^ (2 * j) = 2 * (a : ℤ) ^ i := by
    rw [Nat.mul_comm 2 j, pow_mul, pow_mul, hui, hvi, he]
    ring
  have hs :
      (u : ℤ) ^ (2 * j) + (v : ℤ) ^ (2 * j) = 2 * (p : ℤ) ^ l := by
    rw [Nat.mul_comm 2 j, pow_mul, pow_mul, hui, hvi, hpow]
    ring
  have hjsupport := pythagorean_hypotenuse_exponent_support
    (show 1 < u by omega) huodd hvodd hrootcop hp' (by omega : p ≠ 2)
    (show 0 < j by omega) hs
  by_cases hv1 : v = 1
  · subst v
    simp only [mul_one] at hab
    simp only [Int.ofNat_one, one_pow] at hd hs
    exact h1 a u i j p l ha hae huv huodd hab hi hj hl hij ha2 hp hp' hp4 hjsupport hd hs
  · exact h2 a u v i j p l ha hae (by omega) huv huodd hvodd hrootcop hab
      hi hj hl hij ha2 hp hp' hp4 hjsupport hd hs

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1
