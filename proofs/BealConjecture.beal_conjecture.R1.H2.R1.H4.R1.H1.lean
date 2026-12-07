import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R1.H4.R1.H1`: Local Obstructions and Equal-Exponent Cyclotomic Descent

Proves pairwise coprimality, `2 ≤ C`, mod-7/9/8/16 obstructions + cubic cyclotomic descent for
`(3, 3, 4)`, mod-16 obstructions + `p`-th cyclotomic descent (`v_p(Q) = 1`, `2 * p ∣ l - 1`) for
`(p, p, 4)` (`p ≥ 5`), and 2-adic/mod-16 obstructions for distinct odd primes `3 ≤ p < q`.
-/

namespace BealR1H2R1H4Aux

lemma exists_pow_of_mul_eq_pow_nat {x y m n : ℕ} (hcop : x.Coprime y)
    (hmul : x * y = m ^ n) : ∃ a b : ℕ, x = a ^ n ∧ y = b ^ n := by
  have h1 : IsUnit (gcd x y) := by have : gcd x y = 1 := hcop; rw [this]; exact isUnit_one
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow h1 hmul
  have h2 : IsUnit (gcd y x) := by have : gcd y x = 1 := hcop.symm; rw [this]; exact isUnit_one
  obtain ⟨b, hb⟩ := exists_associated_pow_of_mul_eq_pow h2 (mul_comm x y ▸ hmul)
  exact ⟨a, b, (associated_iff_eq.mp ha).symm, (associated_iff_eq.mp hb).symm⟩

lemma odd_pow_int_mod2 {z : ℤ} (hz : z % 2 = 1) (n : ℕ) : z ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Int.mul_emod, ih, hz]; decide

lemma sq_dvd_sub_pow_add_linear (x s : ℤ) :
    ∀ k : ℕ, s ^ 2 ∣ (x - s) ^ (k + 1) - x ^ (k + 1) + ((k : ℤ) + 1) * s * x ^ k
  | 0 => ⟨0, by ring⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := sq_dvd_sub_pow_add_linear x s k
    refine ⟨((k : ℤ) + 1) * x ^ k + (x - s) * c, ?_⟩
    have hstep : (x - s) ^ (k + 1) = x ^ (k + 1) - ((k : ℤ) + 1) * s * x ^ k + s ^ 2 * c := by linarith
    have hpow : (x - s) ^ (k + 1 + 1) = (x - s) * (x - s) ^ (k + 1) := by rw [pow_succ']
    rw [hpow, hstep]; push_cast; ring

lemma odd_prime_cofactor_mod_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) (x y : ℤ) :
    ∃ φ : ℤ, x ^ p + y ^ p = (x + y) * φ ∧
      (x + y) ∣ φ - (p : ℤ) * x ^ (p - 1) ∧
      ((p : ℤ) ∣ x + y → (p : ℤ) ^ 2 ∣ φ - (p : ℤ) * x ^ (p - 1)) := by
  let φ : ℤ := ∑ j ∈ Finset.range p, x ^ (p - 1 - j) * (-y) ^ j
  have hmul : x ^ p + y ^ p = (x + y) * φ := by
    have h := geom_sum₂_mul (-y) x p
    rw [Odd.neg_pow hodd y] at h
    have hφ : φ = ∑ j ∈ Finset.range p, (-y) ^ j * x ^ (p - 1 - j) := by
      dsimp [φ]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hφ]; linear_combination h
  have hdiv1 : (x + y) ∣ φ - (p : ℤ) * x ^ (p - 1) := by
    have hsum : φ - (p : ℤ) * x ^ (p - 1) =
        ∑ j ∈ Finset.range p, x ^ (p - 1 - j) * ((-y) ^ j - x ^ j) := by
      have h1 : (p : ℤ) * x ^ (p - 1) = ∑ _j ∈ Finset.range p, x ^ (p - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < p := Finset.mem_range.mp hj
      have hpow : x ^ (p - 1) = x ^ (p - 1 - j) * x ^ j := by rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_sub]
    rw [hsum]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right ((show x + y ∣ (-y) - x from ⟨-1, by ring⟩).trans (sub_dvd_pow_sub_pow _ _ _)) _
  have hdiv2 : (p : ℤ) ∣ x + y → (p : ℤ) ^ 2 ∣ φ - (p : ℤ) * x ^ (p - 1) := by
    intro hps
    let s : ℤ := x + y
    have hy_eq : -y = x - s := by dsimp [s]; ring
    have hp2_s2 : (p : ℤ) ^ 2 ∣ s ^ 2 := pow_dvd_pow_of_dvd hps 2
    have hsum_term : (p : ℤ) ^ 2 ∣
        ∑ j ∈ Finset.range p,
          (x ^ (p - 1 - j) * ((x - s) ^ j - x ^ j) + (j : ℤ) * s * x ^ (p - 2)) := by
      apply Finset.dvd_sum
      intro j hj
      have hj' : j < p := Finset.mem_range.mp hj
      rcases j with _ | m
      · simp
      · have hbase := sq_dvd_sub_pow_add_linear x s m
        have hmul_term : x ^ (p - 1 - (m + 1)) *
            ((x - s) ^ (m + 1) - x ^ (m + 1) + ((m : ℤ) + 1) * s * x ^ m) =
            x ^ (p - 1 - (m + 1)) * ((x - s) ^ (m + 1) - x ^ (m + 1)) +
              ((m + 1 : ℕ) : ℤ) * s * x ^ (p - 2) := by
          have hp2 : 2 ≤ p := hp.two_le
          have hexp : x ^ (p - 1 - (m + 1)) * x ^ m = x ^ (p - 2) := by rw [← pow_add]; congr 1; omega
          push_cast
          calc x ^ (p - 1 - (m + 1)) * ((x - s) ^ (m + 1) - x ^ (m + 1) + ((m : ℤ) + 1) * s * x ^ m)
              = x ^ (p - 1 - (m + 1)) * ((x - s) ^ (m + 1) - x ^ (m + 1)) +
                  ((m : ℤ) + 1) * s * (x ^ (p - 1 - (m + 1)) * x ^ m) := by ring
            _ = x ^ (p - 1 - (m + 1)) * ((x - s) ^ (m + 1) - x ^ (m + 1)) +
                  ((m : ℤ) + 1) * s * x ^ (p - 2) := by rw [hexp]
        rw [← hmul_term]; exact hp2_s2.trans (dvd_mul_of_dvd_right hbase _)
    have hsplit : ∑ j ∈ Finset.range p,
        (x ^ (p - 1 - j) * ((x - s) ^ j - x ^ j) + (j : ℤ) * s * x ^ (p - 2)) =
        (φ - (p : ℤ) * x ^ (p - 1)) + (∑ j ∈ Finset.range p, (j : ℤ)) * (s * x ^ (p - 2)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · have h1 : (p : ℤ) * x ^ (p - 1) = ∑ _j ∈ Finset.range p, x ^ (p - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [φ]; rw [h1, ← Finset.sum_sub_distrib, hy_eq]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < p := Finset.mem_range.mp hj
        have hpow : x ^ (p - 1) = x ^ (p - 1 - j) * x ^ j := by rw [← pow_add]; congr 1; omega
        rw [hpow, ← mul_sub]
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    have htri : (p : ℤ) ∣ ∑ j ∈ Finset.range p, (j : ℤ) := by
      have hnat : ∑ j ∈ Finset.range p, j = p * (p - 1) / 2 := Finset.sum_range_id p
      obtain ⟨k, hk⟩ : 2 ∣ p - 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
      have hnat' : ∑ j ∈ Finset.range p, j = p * k := by
        rw [hnat, hk, show p * (2 * k) = 2 * (p * k) by ring, Nat.mul_div_cancel_left _ (by decide)]
      have hcast : (∑ j ∈ Finset.range p, (j : ℤ)) = ((∑ j ∈ Finset.range p, j : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, hnat']; push_cast; exact ⟨k, rfl⟩
    have hlin_div : (p : ℤ) ^ 2 ∣ (∑ j ∈ Finset.range p, (j : ℤ)) * (s * x ^ (p - 2)) := by
      obtain ⟨a, ha⟩ := htri; obtain ⟨b, hb⟩ := hps
      exact ⟨a * b * x ^ (p - 2), by rw [ha, show s = (p : ℤ) * b from hb]; ring⟩
    rw [hsplit] at hsum_term
    exact (dvd_add_left hlin_div).mp hsum_term
  exact ⟨φ, hmul, hdiv1, hdiv2⟩

lemma cyclotomic_cofactor_odd {p u v : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v) : ((u ^ p + v ^ p) / (u + v)) % 2 = 1 := by
  have hd : u + v ∣ u ^ p + v ^ p := hodd.nat_add_dvd_pow_add_pow u v
  let Q := (u ^ p + v ^ p) / (u + v)
  have hQ_mul : (u + v) * Q = u ^ p + v ^ p := by rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hQ_eq : (Q : ℤ) = ∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j := by
    have hmulZ : ((u : ℤ) + v) * (Q : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by exact_mod_cast hQ_mul
    have hgeom := geom_sum₂_mul (-(v : ℤ)) (u : ℤ) p
    rw [Odd.neg_pow hodd (v : ℤ)] at hgeom
    have hmulZ2 : ((u : ℤ) + v) * (∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) =
        (u : ℤ) ^ p + (v : ℤ) ^ p := by
      have hcomm : (∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) =
          ∑ j ∈ Finset.range p, (-(v : ℤ)) ^ j * (u : ℤ) ^ (p - 1 - j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; linear_combination -hgeom
    exact mul_left_cancel₀ (by omega : (u : ℤ) + v ≠ 0) (by linarith)
  have hQ_mod2 : (Q : ℤ) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso; exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero hu2, Nat.dvd_of_mod_eq_zero hv2⟩) huv
    · have hu_even : (2 : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hu2)
      have hv_odd : (v : ℤ) % 2 = 1 := by exact_mod_cast hv2
      have hsum_mod : (Q : ℤ) % 2 = ((-(v : ℤ)) ^ (p - 1)) % 2 := by
        rw [hQ_eq]
        have hsplit := Finset.sum_range_succ (fun j => (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) (p - 1)
        rw [Nat.sub_add_cancel hp.pos] at hsplit; rw [hsplit]
        obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ∑ j ∈ Finset.range (p - 1), (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j := by
          apply Finset.dvd_sum; intro j hj; have hj' := Finset.mem_range.mp hj
          exact dvd_mul_of_dvd_left (dvd_pow hu_even (by omega)) _
        rw [hk, show p - 1 - (p - 1) = 0 by omega, pow_zero, one_mul]; omega
      rw [hsum_mod]; exact odd_pow_int_mod2 (by omega : (-(v : ℤ)) % 2 = 1) (p - 1)
    · have hv_even : (2 : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hv2)
      have hu_odd : (u : ℤ) % 2 = 1 := by exact_mod_cast hu2
      have hsum_mod : (Q : ℤ) % 2 = ((u : ℤ) ^ (p - 1)) % 2 := by
        rw [hQ_eq]
        have hsplit := Finset.sum_range_succ' (fun j => (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) (p - 1)
        rw [Nat.sub_add_cancel hp.pos] at hsplit; rw [hsplit]
        obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ∑ j ∈ Finset.range (p - 1), (u : ℤ) ^ (p - 1 - (j + 1)) * (-(v : ℤ)) ^ (j + 1) := by
          apply Finset.dvd_sum; intro j _; exact dvd_mul_of_dvd_right (dvd_pow (dvd_neg.mpr hv_even) (Nat.succ_ne_zero j)) _
        rw [hk, Nat.sub_zero, pow_zero, mul_one]; omega
      rw [hsum_mod]; exact odd_pow_int_mod2 hu_odd (p - 1)
    · have h2Q : (2 : ℤ) ∣ (Q : ℤ) - (p : ℤ) := by
        rw [hQ_eq]
        have h1 : (p : ℤ) = ∑ _j ∈ Finset.range p, (1 : ℤ) := by simp
        rw [h1, ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum; intro j _
        have huZ : (u : ℤ) % 2 = 1 := by exact_mod_cast hu2
        have hnvZ : (-(v : ℤ)) % 2 = 1 := by
          have hvZ : (v : ℤ) % 2 = 1 := by exact_mod_cast hv2
          omega
        have hup : (u : ℤ) ^ (p - 1 - j) % 2 = 1 := odd_pow_int_mod2 huZ (p - 1 - j)
        have hvp : (-(v : ℤ)) ^ j % 2 = 1 := odd_pow_int_mod2 hnvZ j
        have hprod : ((u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) % 2 = 1 := by rw [Int.mul_emod, hup, hvp]; decide
        omega
      obtain ⟨k, hk⟩ := h2Q
      have hp_odd : (p : ℤ) % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
      omega
  exact_mod_cast hQ_mod2

lemma two_mul_p_dvd_sub_one_of_dvd_cofactor {p u v q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v) (hq : q.Prime) (hqp : q ≠ p)
    (hdvd : q ∣ (u ^ p + v ^ p) / (u + v)) : 2 * p ∣ q - 1 := by
  have hQ_odd : ((u ^ p + v ^ p) / (u + v)) % 2 = 1 := cyclotomic_cofactor_odd hp hodd hu hv huv
  have hq2 : q ≠ 2 := by intro h2; subst h2; have := Nat.mod_eq_zero_of_dvd hdvd; omega
  have hd : u + v ∣ u ^ p + v ^ p := hodd.nat_add_dvd_pow_add_pow u v
  have hQ_mul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hq_not_uv : ¬ q ∣ u + v := by
    intro hquv
    obtain ⟨φ, hmulZ, hdiv1, _⟩ := odd_prime_cofactor_mod_sq hp hodd (u : ℤ) (v : ℤ)
    have hQ_eq : (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) = φ := by
      have h1 : ((u : ℤ) + v) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
        exact_mod_cast hQ_mul
      exact mul_left_cancel₀ (by omega : (u : ℤ) + v ≠ 0) (by linarith)
    have hq_div_pu : (q : ℤ) ∣ (p : ℤ) * (u : ℤ) ^ (p - 1) := by
      have h1 : (q : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hdvd
      have h2 : (q : ℤ) ∣ (u : ℤ) + v := by exact_mod_cast hquv
      have := dvd_sub h1 (h2.trans hdiv1); simpa using this
    rcases hq.dvd_mul.mp (show q ∣ p * u ^ (p - 1) by exact_mod_cast hq_div_pu) with hqp' | hqup
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')
    · have hqu : q ∣ u := hq.dvd_of_dvd_pow hqup
      have hqv : q ∣ v := (Nat.dvd_add_right hqu).mp hquv
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqu, hqv⟩) huv
  have hq_sum : q ∣ u ^ p + v ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd (u + v)
  have hqv : ¬ q ∣ v := fun h1 =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow h1 hp.ne_zero)).mp hq_sum), h1⟩) huv
  have : Fact q.Prime := ⟨hq⟩
  have hv0 : (v : ZMod q) ≠ 0 := fun h => hqv ((ZMod.natCast_eq_zero_iff v q).mp h)
  have hZ : (u : ZMod q) ^ p + (v : ZMod q) ^ p = 0 := by
    have h0 : ((u ^ p + v ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_sum
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  let y : ZMod q := -((u : ZMod q) * (v : ZMod q)⁻¹)
  have hyp : y ^ p = 1 := by
    dsimp [y]; rw [Odd.neg_pow hodd, mul_pow, inv_pow]
    have hup : (u : ZMod q) ^ p = -((v : ZMod q) ^ p) := eq_neg_of_add_eq_zero_left hZ
    rw [hup, neg_mul, neg_neg, mul_inv_cancel₀ (pow_ne_zero p hv0)]
  have hy0 : y ≠ 0 := fun h0 => by rw [h0, zero_pow hp.ne_zero] at hyp; exact zero_ne_one hyp
  have hy1 : y ≠ 1 := fun h1 => by
    have huv0 : (u : ZMod q) + (v : ZMod q) = 0 := by
      have h2 : -((u : ZMod q) * (v : ZMod q)⁻¹) * (v : ZMod q) = 1 * (v : ZMod q) := by rw [← h1]
      rw [neg_mul, inv_mul_cancel_right₀ hv0, one_mul] at h2; linear_combination -h2
    exact hq_not_uv ((ZMod.natCast_eq_zero_iff (u + v) q).mp (by simpa using huv0))
  let uy : (ZMod q)ˣ := Units.mk0 y hy0
  have hordp : orderOf uy = p :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (by ext; simpa [uy] using hyp))).resolve_left
      (fun h => hy1 (congrArg Units.val (orderOf_eq_one_iff.mp h)))
  have hp_dvd : p ∣ q - 1 := by rw [← ZMod.card_units q, ← hordp]; exact orderOf_dvd_card
  have h2_dvd : 2 ∣ q - 1 := by have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2); have := hq.two_le; omega
  exact (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

lemma mod_eight_eq_one_of_odd_pow_eq_one {p v : ℕ} (hodd : Odd p) (hv_odd : v % 2 = 1)
    (hvp : v ^ p % 8 = 1) : v % 8 = 1 := by
  have hv2 : v ^ 2 % 8 = 1 := by
    have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [Nat.pow_mod, h]
  obtain ⟨k, rfl⟩ := hodd
  have hred : v ^ (2 * k + 1) % 8 = v % 8 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (v ^ 2), hv2, one_pow]; simp
  omega

lemma mod_sixteen_eq_one_of_odd_pow_eq_one {p v : ℕ} (hodd : Odd p) (hv_odd : v % 2 = 1)
    (hvp : v ^ p % 16 = 1) : v % 16 = 1 := by
  have hv4 : v ^ 4 % 16 = 1 := by
    have : v % 16 = 1 ∨ v % 16 = 3 ∨ v % 16 = 5 ∨ v % 16 = 7 ∨
        v % 16 = 9 ∨ v % 16 = 11 ∨ v % 16 = 13 ∨ v % 16 = 15 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hdiv : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
  have hred : v ^ p % 16 = v ^ (p % 4) % 16 := by
    rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (v ^ 4), hv4, one_pow]; simp
  rw [hred] at hvp
  rcases hp4 with h1 | h3
  · rw [h1, pow_one] at hvp; exact hvp
  · rw [h3] at hvp
    have hlt : v % 16 < 16 := Nat.mod_lt v (by decide)
    rw [Nat.pow_mod] at hvp
    generalize v % 16 = m at hlt hvp
    interval_cases m <;> norm_num at hvp <;> rfl

lemma cofactor_gt_p {p u v : ℕ} (hodd : Odd p) (hp5 : 5 ≤ p) (hu : 0 < u) (hv : 0 < v)
    (hpu : p ∣ u + v) : p < (u ^ p + v ^ p) / (u + v) := by
  have huv_ge : p ≤ u + v := Nat.le_of_dvd (by omega) hpu
  have hmax : 3 ≤ max u v := by omega
  have hpow_3 : ∀ n : ℕ, 5 ≤ n → 2 * n < 3 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 4
      · subst hk; decide
      · have hk5 : 5 ≤ k := by omega
        have h1 := ih hk5
        have h2 : 3 ^ (k + 1 - 1) = 3 * 3 ^ (k - 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ']; congr 1; omega
        omega
  have hm_pow : 2 * p * max u v < (max u v) ^ p := by
    have h1 : 2 * p < 3 ^ (p - 1) := hpow_3 p hp5
    have h2 : 3 ^ (p - 1) ≤ (max u v) ^ (p - 1) := Nat.pow_le_pow_left hmax (p - 1)
    have h4 : (max u v) ^ p = (max u v) ^ (p - 1) * max u v := by rw [← pow_succ]; congr 1; omega
    rw [h4]; exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h1 h2) (by omega)
  have hsum_gt : (u + v) * p < u ^ p + v ^ p := by
    have hle1 : u + v ≤ 2 * max u v := by omega
    have hle2 : (max u v) ^ p ≤ u ^ p + v ^ p := by
      rcases le_total u v with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    calc (u + v) * p ≤ (2 * max u v) * p := Nat.mul_le_mul_right p hle1
      _ = 2 * p * max u v := by ring
      _ < (max u v) ^ p := hm_pow
      _ ≤ u ^ p + v ^ p := hle2
  have hd : u + v ∣ u ^ p + v ^ p := hodd.nat_add_dvd_pow_add_pow u v
  have hQ_mul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  rw [← hQ_mul] at hsum_gt
  exact Nat.lt_of_mul_lt_mul_left hsum_gt

end BealR1H2R1H4Aux

open BealR1H2R1H4Aux in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1.H1 := by
  intro p q A B C hp hp2 hq hq2 hpq hA hB hC hcop heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hAC : A.Coprime C := by
    apply Nat.coprime_of_dvd
    intro l hl hlA hlC
    have hlB : l ∣ B ^ q := (Nat.dvd_add_right (dvd_pow hlA hp.ne_zero)).mp
      (by rw [heq]; exact dvd_pow hlC (by decide))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlA, hl.dvd_of_dvd_pow hlB⟩) hcop
  have hBC : B.Coprime C := by
    apply Nat.coprime_of_dvd
    intro l hl hlB hlC
    have hlA : l ∣ A ^ p := (Nat.dvd_add_left (dvd_pow hlB hq.ne_zero)).mp
      (by rw [heq]; exact dvd_pow hlC (by decide))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hl.dvd_of_dvd_pow hlA, hlB⟩) hcop
  have hC2 : 2 ≤ C := by
    by_contra h; push Not at h
    have hC1 : C = 1 := by omega
    subst hC1; rw [one_pow] at heq
    have h1 : 1 ≤ A ^ p := Nat.one_le_pow p A hA
    have h2 : 1 ≤ B ^ q := Nat.one_le_pow q B hB
    omega
  refine ⟨⟨hAC, hBC, hC2⟩, ?_, ?_, ?_⟩
  · intro hp3 hq3; subst hp3; subst hq3
    have hAB_ne : A ≠ B := by
      intro h; subst h
      have hA1 : A = 1 := by have := hcop.gcd_eq_one; simp at this; exact this
      subst hA1
      have h2 : C ^ 4 = 2 := by omega
      have : 2 ^ 4 ≤ C ^ 4 := Nat.pow_le_pow_left hC2 4
      omega
    have hd : A + B ∣ A ^ 3 + B ^ 3 := hp_odd.nat_add_dvd_pow_add_pow A B
    let Q := (A ^ 3 + B ^ 3) / (A + B)
    have hQ_mul : (A + B) * Q = C ^ 4 := by rw [← heq, mul_comm]; exact Nat.div_mul_cancel hd
    have hQ_odd : Q % 2 = 1 := cyclotomic_cofactor_odd Nat.prime_three hp_odd hA hB hcop
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hC7
      have hC4 : C ^ 4 % 7 = 4 := by rw [Nat.pow_mod, hC7]
      have hsum : (A ^ 3 + B ^ 3) % 7 = 4 := by rw [heq]; exact hC4
      have hA3 : A ^ 3 % 7 = 0 ∨ A ^ 3 % 7 = 1 ∨ A ^ 3 % 7 = 6 := by
        rw [Nat.pow_mod]; have hlt := Nat.mod_lt A (by decide : 0 < 7)
        generalize A % 7 = a at hlt ⊢; interval_cases a <;> decide
      have hB3 : B ^ 3 % 7 = 0 ∨ B ^ 3 % 7 = 1 ∨ B ^ 3 % 7 = 6 := by
        rw [Nat.pow_mod]; have hlt := Nat.mod_lt B (by decide : 0 < 7)
        generalize B % 7 = b at hlt ⊢; interval_cases b <;> decide
      omega
    · intro hC7
      have hC4 : C ^ 4 % 7 = 4 := by rw [Nat.pow_mod, hC7]
      have hsum : (A ^ 3 + B ^ 3) % 7 = 4 := by rw [heq]; exact hC4
      have hA3 : A ^ 3 % 7 = 0 ∨ A ^ 3 % 7 = 1 ∨ A ^ 3 % 7 = 6 := by
        rw [Nat.pow_mod]; have hlt := Nat.mod_lt A (by decide : 0 < 7)
        generalize A % 7 = a at hlt ⊢; interval_cases a <;> decide
      have hB3 : B ^ 3 % 7 = 0 ∨ B ^ 3 % 7 = 1 ∨ B ^ 3 % 7 = 6 := by
        rw [Nat.pow_mod]; have hlt := Nat.mod_lt B (by decide : 0 < 7)
        generalize B % 7 = b at hlt ⊢; interval_cases b <;> decide
      omega
    · intro hC9
      have hC4 : C ^ 4 % 9 = 4 := by rw [Nat.pow_mod, hC9]
      have hsum : (A ^ 3 + B ^ 3) % 9 = 4 := by rw [heq]; exact hC4
      have hA3 : A ^ 3 % 9 = 0 ∨ A ^ 3 % 9 = 1 ∨ A ^ 3 % 9 = 8 := by
        rw [Nat.pow_mod]; have hlt := Nat.mod_lt A (by decide : 0 < 9)
        generalize A % 9 = a at hlt ⊢; interval_cases a <;> decide
      have hB3 : B ^ 3 % 9 = 0 ∨ B ^ 3 % 9 = 1 ∨ B ^ 3 % 9 = 8 := by
        rw [Nat.pow_mod]; have hlt := Nat.mod_lt B (by decide : 0 < 9)
        generalize B % 9 = b at hlt ⊢; interval_cases b <;> decide
      omega
    · intro hC9
      have hC4 : C ^ 4 % 9 = 4 := by rw [Nat.pow_mod, hC9]
      have hsum : (A ^ 3 + B ^ 3) % 9 = 4 := by rw [heq]; exact hC4
      have hA3 : A ^ 3 % 9 = 0 ∨ A ^ 3 % 9 = 1 ∨ A ^ 3 % 9 = 8 := by
        rw [Nat.pow_mod]; have hlt := Nat.mod_lt A (by decide : 0 < 9)
        generalize A % 9 = a at hlt ⊢; interval_cases a <;> decide
      have hB3 : B ^ 3 % 9 = 0 ∨ B ^ 3 % 9 = 1 ∨ B ^ 3 % 9 = 8 := by
        rw [Nat.pow_mod]; have hlt := Nat.mod_lt B (by decide : 0 < 9)
        generalize B % 9 = b at hlt ⊢; interval_cases b <;> decide
      omega
    · intro hCe
      obtain ⟨c0, rfl⟩ := hCe
      have h16 : 16 ∣ (A + B) * Q := by rw [hQ_mul]; exact ⟨c0 ^ 4, by ring⟩
      have hcop16 : Nat.Coprime 16 Q := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
        exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ_odd)).pow_left 4
      exact hcop16.dvd_of_dvd_mul_right h16
    · intro hAe
      obtain ⟨a0, rfl⟩ := hAe
      have hB_odd : B % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one B with h0 | h1
        · exfalso; exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, ⟨a0, by omega⟩, Nat.dvd_of_mod_eq_zero h0⟩) hcop
        · exact h1
      have h8A : (a0 + a0) ^ 3 % 8 = 0 := by rw [show a0 + a0 = 2 * a0 by omega, mul_pow]; omega
      have hC_odd : C % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one C with h0 | h1
        · exfalso; have : B ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hB_odd]
          have : C ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hC4_8 : C ^ 4 % 8 = 1 := by
        have : C % 8 = 1 ∨ C % 8 = 3 ∨ C % 8 = 5 ∨ C % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.pow_mod, h]
      exact mod_eight_eq_one_of_odd_pow_eq_one hp_odd hB_odd (by omega)
    · intro hBe
      obtain ⟨b0, rfl⟩ := hBe
      have hA_odd : A % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one A with h0 | h1
        · exfalso; exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero h0, ⟨b0, by omega⟩⟩) hcop
        · exact h1
      have h8B : (b0 + b0) ^ 3 % 8 = 0 := by rw [show b0 + b0 = 2 * b0 by omega, mul_pow]; omega
      have hC_odd : C % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one C with h0 | h1
        · exfalso; have : A ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hA_odd]
          have : C ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hC4_8 : C ^ 4 % 8 = 1 := by
        have : C % 8 = 1 ∨ C % 8 = 3 ∨ C % 8 = 5 ∨ C % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.pow_mod, h]
      exact mod_eight_eq_one_of_odd_pow_eq_one hp_odd hA_odd (by omega)
    · obtain ⟨φ, hmulZ, hdiv1, hdiv2⟩ := odd_prime_cofactor_mod_sq Nat.prime_three hp_odd (A : ℤ) (B : ℤ)
      have hQ_eq : (Q : ℤ) = φ := by
        have h1 : ((A : ℤ) + B) * (Q : ℤ) = (A : ℤ) ^ 3 + (B : ℤ) ^ 3 := by
          have : (A + B) * Q = A ^ 3 + B ^ 3 := by rw [hQ_mul, heq]
          exact_mod_cast this
        exact mul_left_cancel₀ (by omega : (A : ℤ) + B ≠ 0) (by linarith)
      have hcommon : ∀ {l : ℕ}, l.Prime → l ∣ A + B → l ∣ Q → l = 3 := by
        intro l hl hl1 hl2
        have h3 : (l : ℤ) ∣ (3 : ℤ) * (A : ℤ) ^ 2 := by
          have h1 : (l : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hl2
          have h2 : (l : ℤ) ∣ (A : ℤ) + B := by exact_mod_cast hl1
          have := dvd_sub h1 (h2.trans hdiv1); simpa using this
        rcases hl.dvd_mul.mp (show l ∣ 3 * A ^ 2 by exact_mod_cast h3) with hl3 | hlA2
        · exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3
        · exfalso
          have hlA : l ∣ A := hl.dvd_of_dvd_pow hlA2
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlA, (Nat.dvd_add_right hlA).mp hl1⟩) hcop
      by_cases h3 : 3 ∣ A + B
      · right
        have hA_not3 : ¬ 3 ∣ A := fun h =>
          (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, h, (Nat.dvd_add_right h).mp h3⟩) hcop
        have h3Q : 3 ∣ Q := by
          have h3Z : (3 : ℤ) ∣ (A : ℤ) + B := by exact_mod_cast h3
          have h2 : (3 : ℤ) ∣ φ := by have := dvd_add (h3Z.trans hdiv1) ⟨(A : ℤ) ^ 2, rfl⟩; simpa using this
          rw [← hQ_eq] at h2; exact Int.natCast_dvd_natCast.mp h2
        obtain ⟨D, hD⟩ := h3Q
        have hD_not3 : ¬ 3 ∣ D := fun h3D => by
          have h9Q : (3 : ℤ) ^ 2 ∣ φ := by
            rw [← hQ_eq, hD]; obtain ⟨k, rfl⟩ := h3D; exact ⟨(k : ℤ), by push_cast; ring⟩
          obtain ⟨k, hk⟩ : (3 : ℤ) ^ 2 ∣ (3 : ℤ) * (A : ℤ) ^ 2 := by
            have := dvd_sub h9Q (hdiv2 (by exact_mod_cast h3)); simpa using this
          have h3A : (3 : ℤ) ∣ (A : ℤ) ^ 2 := ⟨k, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination hk)⟩
          exact hA_not3 (Nat.prime_three.dvd_of_dvd_pow (by exact_mod_cast h3A))
        have hmul' : (3 * (A + B)) * D = C ^ 4 := by rw [hD] at hQ_mul; linarith
        have hcop' : (3 * (A + B)).Coprime D := by
          apply Nat.coprime_of_dvd
          intro l hl hl1 hlD
          have hl3 : l ≠ 3 := by intro h; subst h; exact hD_not3 hlD
          have hlAB : l ∣ A + B := (hl.dvd_mul.mp hl1).resolve_left
            (fun h => hl3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h))
          exact hl3 (hcommon hl hlAB (by rw [hD]; exact dvd_mul_of_dvd_right hlD 3))
        obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
        have ha_pos : 0 < a := by
          by_contra h; push Not at h; have : a = 0 := by omega
          rw [this] at ha_eq; simp at ha_eq; omega
        have hb_pos : 0 < b := by
          by_contra h; push Not at h; have : b = 0 := by omega
          rw [this] at hb_eq; simp at hb_eq; rw [hb_eq, mul_zero] at hD
          have : 0 < A ^ 3 + B ^ 3 := by positivity
          have : (A + B) * Q = A ^ 3 + B ^ 3 := by rw [hQ_mul, heq]
          rw [hD, mul_zero] at this; omega
        have hab_cop : a.Coprime b :=
          (Nat.coprime_pow_right_iff (n := 4) (by decide) a b).mp
            ((Nat.coprime_pow_left_iff (n := 4) (by decide) a (b ^ 4)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
        have ha3 : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow (by rw [← ha_eq]; exact dvd_mul_right 3 (A + B))
        have hb3 : ¬ 3 ∣ b := fun h => hD_not3 (by rw [hb_eq]; exact dvd_pow h (by decide))
        have hb_odd : b % 2 = 1 := by
          have hD_odd : D % 2 = 1 := by rw [hD, Nat.mul_mod] at hQ_odd; omega
          rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
          · exfalso
            have hD0 : D % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0]
            omega
          · exact h1
        have hl6 : ∀ l : ℕ, l.Prime → l ∣ b → 6 ∣ l - 1 := by
          intro l hlp hlb
          have hl3 : l ≠ 3 := by intro h; subst h; exact hb3 hlb
          exact two_mul_p_dvd_sub_one_of_dvd_cofactor Nat.prime_three hp_odd hA hB hcop hlp hl3
            (by change l ∣ Q; rw [hD, hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hlb (by decide)) 3)
        exact ⟨h3, a, b, ha_pos, hb_pos, hab_cop, ha3, hb3, hb_odd, hl6, ha_eq, by change Q = 3 * b ^ 4; rw [hD, hb_eq]⟩
      · left
        have hcop' : (A + B).Coprime Q := by
          apply Nat.coprime_of_dvd
          intro l hl hl1 hl2
          have := hcommon hl hl1 hl2; subst this; exact h3 hl1
        obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hQ_mul
        have ha_pos : 0 < a := by
          by_contra h; push Not at h; have : a = 0 := by omega
          rw [this] at ha_eq; simp at ha_eq; omega
        have hQ_gt1 : 1 < Q := by
          have hmax : 2 ≤ max A B := by omega
          have hsum_gt : A + B < A ^ 3 + B ^ 3 := by
            rcases le_total A B with h | h
            · rw [max_eq_right h] at hmax
              have hB3 : B < B ^ 3 := by
                have hB2 : 4 ≤ B ^ 2 := by nlinarith
                have hBpow : B ^ 3 = B * B ^ 2 := by ring
                nlinarith
              have : A ≤ A ^ 3 := Nat.le_self_pow (by decide) A; omega
            · rw [max_eq_left h] at hmax
              have hA3 : A < A ^ 3 := by
                have hA2 : 4 ≤ A ^ 2 := by nlinarith
                have hApow : A ^ 3 = A * A ^ 2 := by ring
                nlinarith
              have : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B; omega
          have hmul_ab : (A + B) * Q = A ^ 3 + B ^ 3 := by rw [hQ_mul, heq]
          by_contra h; push Not at h
          have : (A + B) * Q ≤ (A + B) * 1 := Nat.mul_le_mul_left _ (by omega); omega
        have hb_gt1 : 1 < b := by
          by_contra h; push Not at h
          interval_cases b
          · rw [zero_pow (by decide)] at hb_eq; omega
          · rw [one_pow] at hb_eq; omega
        have hab_cop : a.Coprime b :=
          (Nat.coprime_pow_right_iff (n := 4) (by decide) a b).mp
            ((Nat.coprime_pow_left_iff (n := 4) (by decide) a (b ^ 4)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
        have ha3 : ¬ 3 ∣ a := fun h => h3 (by rw [ha_eq]; exact dvd_pow h (by decide))
        have hb3 : ¬ 3 ∣ b := fun h3b => by
          have h3Q : 3 ∣ Q := by rw [hb_eq]; exact dvd_pow h3b (by decide)
          have h3sum : 3 ∣ A ^ 3 + B ^ 3 := by rw [heq, ← hQ_mul]; exact dvd_mul_of_dvd_right h3Q _
          have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
          have hZ : (A : ZMod 3) ^ 3 + (B : ZMod 3) ^ 3 = 0 := by
            have h0 : ((A ^ 3 + B ^ 3 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr h3sum
            simpa [Nat.cast_add, Nat.cast_pow] using h0
          rw [ZMod.pow_card, ZMod.pow_card] at hZ
          exact h3 ((ZMod.natCast_eq_zero_iff (A + B) 3).mp (by simpa using hZ))
        have hb_odd : b % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
          · exfalso
            have hQ0 : Q % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0]
            omega
          · exact h1
        have hl6 : ∀ l : ℕ, l.Prime → l ∣ b → 6 ∣ l - 1 := by
          intro l hlp hlb
          have hl3 : l ≠ 3 := by intro h; subst h; exact hb3 hlb
          exact two_mul_p_dvd_sub_one_of_dvd_cofactor Nat.prime_three hp_odd hA hB hcop hlp hl3
            (by change l ∣ Q; rw [hb_eq]; exact dvd_pow hlb (by decide))
        exact ⟨h3, a, b, ha_pos, hb_gt1, hab_cop, ha3, hb3, hb_odd, hl6, ha_eq, hb_eq⟩
  · intro hp5 hqp
    rcases hqp.symm with rfl
    have hAB_ne : A ≠ B := by
      intro h; subst h
      have hA1 : A = 1 := by have := hcop.gcd_eq_one; simp at this; exact this
      subst hA1
      have h2 : C ^ 4 = 2 := by simpa using heq.symm
      have : 2 ^ 4 ≤ C ^ 4 := Nat.pow_le_pow_left hC2 4; omega
    have hd : A + B ∣ A ^ p + B ^ p := hp_odd.nat_add_dvd_pow_add_pow A B
    let Q := (A ^ p + B ^ p) / (A + B)
    have hQ_mul : (A + B) * Q = C ^ 4 := by rw [← heq, mul_comm]; exact Nat.div_mul_cancel hd
    have hQ_odd : Q % 2 = 1 := cyclotomic_cofactor_odd hp hp_odd hA hB hcop
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hCe
      obtain ⟨c0, rfl⟩ := hCe
      have h16 : 16 ∣ (A + B) * Q := by rw [hQ_mul]; exact ⟨c0 ^ 4, by ring⟩
      have hcop16 : Nat.Coprime 16 Q := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
        exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ_odd)).pow_left 4
      exact hcop16.dvd_of_dvd_mul_right h16
    · intro hAe
      obtain ⟨a0, rfl⟩ := hAe
      have hB_odd : B % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one B with h0 | h1
        · exfalso; exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, ⟨a0, by omega⟩, Nat.dvd_of_mod_eq_zero h0⟩) hcop
        · exact h1
      have h16A : 16 ∣ (a0 + a0) ^ p :=
        dvd_trans (by decide : 16 ∣ 2 ^ 4)
          ((Nat.pow_dvd_pow 2 (by omega : 4 ≤ p)).trans (pow_dvd_pow_of_dvd ⟨a0, by omega⟩ p))
      have hC_odd : C % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one C with h0 | h1
        · exfalso
          have h1 : (a0 + a0) ^ p % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 16) h16A)
          have h2 : B ^ p % 2 = 1 := by rw [Nat.pow_mod, hB_odd, one_pow]; decide
          have h3 : C ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hC4_16 : C ^ 4 % 16 = 1 := by
        have : C % 16 = 1 ∨ C % 16 = 3 ∨ C % 16 = 5 ∨ C % 16 = 7 ∨
            C % 16 = 9 ∨ C % 16 = 11 ∨ C % 16 = 13 ∨ C % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
      have hA16 : (a0 + a0) ^ p % 16 = 0 := Nat.mod_eq_zero_of_dvd h16A
      exact mod_sixteen_eq_one_of_odd_pow_eq_one hp_odd hB_odd (by omega)
    · intro hBe
      obtain ⟨b0, rfl⟩ := hBe
      have hA_odd : A % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one A with h0 | h1
        · exfalso; exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero h0, ⟨b0, by omega⟩⟩) hcop
        · exact h1
      have h16B : 16 ∣ (b0 + b0) ^ p :=
        dvd_trans (by decide : 16 ∣ 2 ^ 4)
          ((Nat.pow_dvd_pow 2 (by omega : 4 ≤ p)).trans (pow_dvd_pow_of_dvd ⟨b0, by omega⟩ p))
      have hC_odd : C % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one C with h0 | h1
        · exfalso
          have h1 : (b0 + b0) ^ p % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 16) h16B)
          have h2 : A ^ p % 2 = 1 := by rw [Nat.pow_mod, hA_odd, one_pow]; decide
          have h3 : C ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hC4_16 : C ^ 4 % 16 = 1 := by
        have : C % 16 = 1 ∨ C % 16 = 3 ∨ C % 16 = 5 ∨ C % 16 = 7 ∨
            C % 16 = 9 ∨ C % 16 = 11 ∨ C % 16 = 13 ∨ C % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
      have hB16 : (b0 + b0) ^ p % 16 = 0 := Nat.mod_eq_zero_of_dvd h16B
      exact mod_sixteen_eq_one_of_odd_pow_eq_one hp_odd hA_odd (by omega)
    · obtain ⟨φ, hmulZ, hdiv1, hdiv2⟩ := odd_prime_cofactor_mod_sq hp hp_odd (A : ℤ) (B : ℤ)
      have hQ_eq : (Q : ℤ) = φ := by
        have h1 : ((A : ℤ) + B) * (Q : ℤ) = (A : ℤ) ^ p + (B : ℤ) ^ p := by
          have : (A + B) * Q = A ^ p + B ^ p := by rw [hQ_mul, heq]
          exact_mod_cast this
        exact mul_left_cancel₀ (by omega : (A : ℤ) + B ≠ 0) (by linarith)
      have hcommon : ∀ {l : ℕ}, l.Prime → l ∣ A + B → l ∣ Q → l = p := by
        intro l hl hl1 hl2
        have h3 : (l : ℤ) ∣ (p : ℤ) * (A : ℤ) ^ (p - 1) := by
          have h1 : (l : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hl2
          have h2 : (l : ℤ) ∣ (A : ℤ) + B := by exact_mod_cast hl1
          have := dvd_sub h1 (h2.trans hdiv1); simpa using this
        rcases hl.dvd_mul.mp (show l ∣ p * A ^ (p - 1) by exact_mod_cast h3) with hlp | hlAp
        · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
        · exfalso
          have hlA : l ∣ A := hl.dvd_of_dvd_pow hlAp
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlA, (Nat.dvd_add_right hlA).mp hl1⟩) hcop
      by_cases hpAB : p ∣ A + B
      · right
        have hA_notp : ¬ p ∣ A := fun h =>
          (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, (Nat.dvd_add_right h).mp hpAB⟩) hcop
        have hpQ : p ∣ Q := by
          have hpZ : (p : ℤ) ∣ (A : ℤ) + B := by exact_mod_cast hpAB
          have h2 : (p : ℤ) ∣ φ := by have := dvd_add (hpZ.trans hdiv1) ⟨(A : ℤ) ^ (p - 1), rfl⟩; simpa using this
          rw [← hQ_eq] at h2; exact Int.natCast_dvd_natCast.mp h2
        obtain ⟨D, hD⟩ := hpQ
        have hD_notp : ¬ p ∣ D := fun hpD => by
          have hp2Q : (p : ℤ) ^ 2 ∣ φ := by
            rw [← hQ_eq, hD]; obtain ⟨k, rfl⟩ := hpD; exact ⟨(k : ℤ), by push_cast; ring⟩
          obtain ⟨k, hk⟩ : (p : ℤ) ^ 2 ∣ (p : ℤ) * (A : ℤ) ^ (p - 1) := by
            have := dvd_sub hp2Q (hdiv2 (by exact_mod_cast hpAB)); simpa using this
          have hpA : (p : ℤ) ∣ (A : ℤ) ^ (p - 1) :=
            ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linear_combination hk)⟩
          exact hA_notp (hp.dvd_of_dvd_pow (by exact_mod_cast hpA))
        have hmul' : ((A + B) * p) * D = C ^ 4 := by rw [hD] at hQ_mul; linarith
        have hcop' : ((A + B) * p).Coprime D := by
          apply Nat.coprime_of_dvd
          intro l hl hl1 hlD
          have hlp : l ≠ p := by intro h; subst h; exact hD_notp hlD
          have hlAB : l ∣ A + B := (hl.dvd_mul.mp hl1).resolve_right
            (fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp h))
          exact hlp (hcommon hl hlAB (by rw [hD]; exact dvd_mul_of_dvd_right hlD p))
        obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
        have ha_pos : 0 < a := by
          by_contra h; push Not at h; have : a = 0 := by omega
          rw [this] at ha_eq; simp at ha_eq
          have : 0 < (A + B) * p := Nat.mul_pos (by omega) hp.pos; omega
        have hD_gt1 : 1 < D := by
          have hQgt := cofactor_gt_p hp_odd hp5 hA hB hpAB
          change p < Q at hQgt; rw [hD] at hQgt
          by_contra h; push Not at h
          have : p * D ≤ p * 1 := Nat.mul_le_mul_left p (by omega); omega
        have hb_gt1 : 1 < b := by
          by_contra h; push Not at h
          interval_cases b
          · rw [zero_pow (by decide)] at hb_eq; omega
          · rw [one_pow] at hb_eq; omega
        have hab_cop : a.Coprime b :=
          (Nat.coprime_pow_right_iff (n := 4) (by decide) a b).mp
            ((Nat.coprime_pow_left_iff (n := 4) (by decide) a (b ^ 4)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
        have hap : p ∣ a := hp.dvd_of_dvd_pow (by rw [← ha_eq]; exact dvd_mul_left p (A + B))
        have hbp : ¬ p ∣ b := fun h => hD_notp (by rw [hb_eq]; exact dvd_pow h (by decide))
        have hb_odd : b % 2 = 1 := by
          have hD_odd : D % 2 = 1 := by
            have hp_o : p % 2 = 1 := Nat.odd_iff.mp hp_odd
            rw [hD, Nat.mul_mod, hp_o] at hQ_odd; omega
          rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
          · exfalso
            have hD0 : D % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0]
            omega
          · exact h1
        have hl2p : ∀ l : ℕ, l.Prime → l ∣ b → 2 * p ∣ l - 1 := by
          intro l hlp hlb
          have hlne : l ≠ p := by intro h; subst h; exact hbp hlb
          exact two_mul_p_dvd_sub_one_of_dvd_cofactor hp hp_odd hA hB hcop hlp hlne
            (by change l ∣ Q; rw [hD, hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hlb (by decide)) p)
        exact ⟨hpAB, a, b, ha_pos, hb_gt1, hab_cop, hap, hbp, hb_odd, hl2p, ha_eq, by change Q = p * b ^ 4; rw [hD, hb_eq]⟩
      · left
        have hcop' : (A + B).Coprime Q := by
          apply Nat.coprime_of_dvd
          intro l hl hl1 hl2
          have := hcommon hl hl1 hl2; subst this; exact hpAB hl1
        obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hQ_mul
        have ha_pos : 0 < a := by
          by_contra h; push Not at h; have : a = 0 := by omega
          rw [this] at ha_eq; simp at ha_eq; omega
        have hQ_gt1 : 1 < Q := by
          have hmax : 2 ≤ max A B := by omega
          have hlt_max : max A B < (max A B) ^ p := by
            have h1 : max A B * 1 < max A B * (max A B) ^ (p - 1) := by
              apply Nat.mul_lt_mul_of_pos_left _ (by omega)
              have : 2 ^ (p - 1) ≤ (max A B) ^ (p - 1) := Nat.pow_le_pow_left hmax (p - 1)
              have : 1 < 2 ^ (p - 1) := calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have h2 : max A B * (max A B) ^ (p - 1) = (max A B) ^ p := by rw [← pow_succ']; congr 1; omega
            linarith
          have hsum_gt : A + B < A ^ p + B ^ p := by
            rcases le_total A B with h | h
            · rw [max_eq_right h] at hlt_max; have := Nat.le_self_pow hp.ne_zero A; omega
            · rw [max_eq_left h] at hlt_max; have := Nat.le_self_pow hp.ne_zero B; omega
          have hmul_ab : (A + B) * Q = A ^ p + B ^ p := by rw [hQ_mul, heq]
          by_contra h; push Not at h
          have : (A + B) * Q ≤ (A + B) * 1 := Nat.mul_le_mul_left _ (by omega); omega
        have hb_gt1 : 1 < b := by
          by_contra h; push Not at h
          interval_cases b
          · rw [zero_pow (by decide)] at hb_eq; omega
          · rw [one_pow] at hb_eq; omega
        have hab_cop : a.Coprime b :=
          (Nat.coprime_pow_right_iff (n := 4) (by decide) a b).mp
            ((Nat.coprime_pow_left_iff (n := 4) (by decide) a (b ^ 4)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
        have hap : ¬ p ∣ a := fun h => hpAB (by rw [ha_eq]; exact dvd_pow h (by decide))
        have hbp : ¬ p ∣ b := fun hpb => by
          have hpQ : p ∣ Q := by rw [hb_eq]; exact dvd_pow hpb (by decide)
          have hpsum : p ∣ A ^ p + B ^ p := by rw [heq, ← hQ_mul]; exact dvd_mul_of_dvd_right hpQ _
          have : Fact p.Prime := ⟨hp⟩
          have hZ : (A : ZMod p) ^ p + (B : ZMod p) ^ p = 0 := by
            have h0 : ((A ^ p + B ^ p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpsum
            simpa [Nat.cast_add, Nat.cast_pow] using h0
          rw [ZMod.pow_card, ZMod.pow_card] at hZ
          exact hpAB ((ZMod.natCast_eq_zero_iff (A + B) p).mp (by simpa using hZ))
        have hb_odd : b % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
          · exfalso
            have hQ0 : Q % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0]
            omega
          · exact h1
        have hl2p : ∀ l : ℕ, l.Prime → l ∣ b → 2 * p ∣ l - 1 := by
          intro l hlp hlb
          have hlne : l ≠ p := by intro h; subst h; exact hbp hlb
          exact two_mul_p_dvd_sub_one_of_dvd_cofactor hp hp_odd hA hB hcop hlp hlne
            (by change l ∣ Q; rw [hb_eq]; exact dvd_pow hlb (by decide))
        exact ⟨hpAB, a, b, ha_pos, hb_gt1, hab_cop, hap, hbp, hb_odd, hl2p, ha_eq, hb_eq⟩
  · intro hlt
    have hq5 : 5 ≤ q := by
      have hne4 : q ≠ 4 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 4) hq
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro hAe
      obtain ⟨a0, rfl⟩ := hAe
      have hB_odd : B % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one B with h0 | h1
        · exfalso; exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, ⟨a0, by omega⟩, Nat.dvd_of_mod_eq_zero h0⟩) hcop
        · exact h1
      have h8A : 8 ∣ (a0 + a0) ^ p :=
        dvd_trans (by decide : 8 ∣ 2 ^ 3)
          ((Nat.pow_dvd_pow 2 (by omega : 3 ≤ p)).trans (pow_dvd_pow_of_dvd ⟨a0, by omega⟩ p))
      have hC_odd : C % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one C with h0 | h1
        · exfalso
          have h1 : (a0 + a0) ^ p % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 8) h8A)
          have h2 : B ^ q % 2 = 1 := by rw [Nat.pow_mod, hB_odd, one_pow]; decide
          have h3 : C ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hC4_8 : C ^ 4 % 8 = 1 := by
        have : C % 8 = 1 ∨ C % 8 = 3 ∨ C % 8 = 5 ∨ C % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.pow_mod, h]
      have hA8 : (a0 + a0) ^ p % 8 = 0 := Nat.mod_eq_zero_of_dvd h8A
      exact mod_eight_eq_one_of_odd_pow_eq_one hq_odd hB_odd (by omega)
    · intro hBe
      obtain ⟨b0, rfl⟩ := hBe
      have hA_odd : A % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one A with h0 | h1
        · exfalso; exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero h0, ⟨b0, by omega⟩⟩) hcop
        · exact h1
      have h16B : 16 ∣ (b0 + b0) ^ q :=
        dvd_trans (by decide : 16 ∣ 2 ^ 4)
          ((Nat.pow_dvd_pow 2 (by omega : 4 ≤ q)).trans (pow_dvd_pow_of_dvd ⟨b0, by omega⟩ q))
      have hC_odd : C % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one C with h0 | h1
        · exfalso
          have h1 : (b0 + b0) ^ q % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 16) h16B)
          have h2 : A ^ p % 2 = 1 := by rw [Nat.pow_mod, hA_odd, one_pow]; decide
          have h3 : C ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hC4_16 : C ^ 4 % 16 = 1 := by
        have : C % 16 = 1 ∨ C % 16 = 3 ∨ C % 16 = 5 ∨ C % 16 = 7 ∨
            C % 16 = 9 ∨ C % 16 = 11 ∨ C % 16 = 13 ∨ C % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
      have hB16 : (b0 + b0) ^ q % 16 = 0 := Nat.mod_eq_zero_of_dvd h16B
      exact mod_sixteen_eq_one_of_odd_pow_eq_one hp_odd hA_odd (by omega)
    · intro hCe
      obtain ⟨c0, rfl⟩ := hCe
      rw [heq]; exact ⟨c0 ^ 4, by ring⟩
