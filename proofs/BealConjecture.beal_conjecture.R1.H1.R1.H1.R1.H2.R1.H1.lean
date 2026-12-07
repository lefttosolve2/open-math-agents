import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H2.R1.H1`: General Sophie Germain / Legendre Criterion and Barlow-Abel Descent

Proves pairwise coprimality, the general Sophie Germain / Legendre / Wendt auxiliary-prime theorem
for the First Case of FLT, full Barlow-Abel factorization in the First Case, and ramified
`v_p(Q) = 1` cyclotomic descent in the Second Case.
-/

namespace BealFLTR1H1SecondAux

lemma exists_pow_of_mul_eq_pow_nat {x y m n : ℕ} (hcop : x.Coprime y)
    (hmul : x * y = m ^ n) : ∃ a b : ℕ, x = a ^ n ∧ y = b ^ n := by
  have h1 : IsUnit (gcd x y) := by
    have : gcd x y = 1 := hcop
    rw [this]; exact isUnit_one
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow h1 hmul
  have h2 : IsUnit (gcd y x) := by
    have : gcd y x = 1 := hcop.symm
    rw [this]; exact isUnit_one
  obtain ⟨b, hb⟩ := exists_associated_pow_of_mul_eq_pow h2 (mul_comm x y ▸ hmul)
  exact ⟨a, b, (associated_iff_eq.mp ha).symm, (associated_iff_eq.mp hb).symm⟩

lemma exists_pow_of_mul_eq_pow_int_odd {x y z : ℤ} {p : ℕ} (hodd : Odd p)
    (hcop : IsCoprime x y) (hmul : x * y = z ^ p) :
    ∃ a b : ℤ, x = a ^ p ∧ y = b ^ p := by
  obtain ⟨a, ha⟩ := exists_associated_pow_of_associated_pow_mul hcop
    (show Associated (z ^ p) (x * y) by rw [hmul])
  obtain ⟨b, hb⟩ := exists_associated_pow_of_associated_pow_mul hcop.symm
    (show Associated (z ^ p) (y * x) by rw [mul_comm, hmul])
  obtain ⟨ua, hua⟩ := ha
  obtain ⟨ub, hub⟩ := hb
  have ha' : ∃ a' : ℤ, x = a' ^ p := by
    rcases Int.units_eq_one_or ua with rfl | rfl
    · exact ⟨a, by simpa using hua.symm⟩
    · refine ⟨-a, ?_⟩; rw [hodd.neg_pow, ← hua]; simp
  have hb' : ∃ b' : ℤ, y = b' ^ p := by
    rcases Int.units_eq_one_or ub with rfl | rfl
    · exact ⟨b, by simpa using hub.symm⟩
    · refine ⟨-b, ?_⟩; rw [hodd.neg_pow, ← hub]; simp
  exact ⟨ha'.choose, hb'.choose, ha'.choose_spec, hb'.choose_spec⟩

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

lemma barlow_int {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hxy : IsCoprime x y) (hsum : x ^ p + y ^ p + z ^ p = 0) (hz : ¬ (p : ℤ) ∣ z) :
    ∃ s α : ℤ, x + y = s ^ p ∧ (x + y) ∣ α ^ p - (p : ℤ) * x ^ (p - 1) := by
  obtain ⟨φ, hmul, hdiv1, _⟩ := odd_prime_cofactor_mod_sq hp hodd x y
  have hprod : (x + y) * φ = (-z) ^ p := by rw [hodd.neg_pow, ← hmul]; linear_combination hsum
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnp : ¬ (p : ℤ) ∣ x + y := fun hd =>
    hz (dvd_neg.mp (hpZ.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_left hd φ)))
  have hcop : IsCoprime (x + y) φ := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h0, -⟩; exact hnp (by rw [h0]; exact dvd_zero _)
    · intro l hl hl1 hl2
      have h3 : l ∣ (p : ℤ) * x ^ (p - 1) := by have := dvd_sub hl2 (hl1.trans hdiv1); simpa using this
      rcases hl.dvd_or_dvd h3 with hlp | hlxp
      · exact hnp ((hl.associated_of_dvd hpZ hlp).symm.dvd.trans hl1)
      · have hlx : l ∣ x := hl.dvd_of_dvd_pow hlxp
        have hly : l ∣ y := by have := dvd_sub hl1 hlx; simpa using this
        obtain ⟨u, v, huv⟩ := hxy
        exact hl.not_isUnit (isUnit_of_dvd_one (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hlx u) (dvd_mul_of_dvd_right hly v)))
  obtain ⟨s, α, hs, hα⟩ := exists_pow_of_mul_eq_pow_int_odd hodd hcop hprod
  exact ⟨s, α, hs, by rw [← hα]; exact hdiv1⟩

lemma sophie_germain_general_int {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : q.Prime)
    (hno : ∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0)
    (hnp : ∀ z : ZMod q, z ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) (hz : ¬ (p : ℤ) ∣ z)
    (hsum : x ^ p + y ^ p + z ^ p = 0) : False := by
  have : Fact q.Prime := ⟨hq⟩
  have hno_sym : ∀ u v w : ZMod q, u ^ p + v ^ p + w ^ p = 0 → u = 0 ∨ v = 0 ∨ w = 0 := by
    intro u v w h
    rcases hno u v (-w) (by rw [hodd.neg_pow]; linear_combination h) with hu | hv | hw
    · exact Or.inl hu
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (neg_eq_zero.mp hw))
  have hstep : ∀ {u v w : ℤ}, IsCoprime u v → IsCoprime u w → IsCoprime v w →
      ¬ (p : ℤ) ∣ u → ¬ (p : ℤ) ∣ v → ¬ (p : ℤ) ∣ w →
      u ^ p + v ^ p + w ^ p = 0 → (q : ℤ) ∣ w → False := by
    intro u v w huv huw hvw hu hv hw h0 hqw
    obtain ⟨s, α, hs, hα⟩ := barlow_int hp hodd huv h0 hw
    obtain ⟨t, _, ht, _⟩ := barlow_int hp hodd hvw (by linear_combination h0) hu
    obtain ⟨r, _, hr, _⟩ := barlow_int hp hodd huw.symm (by linear_combination h0) hv
    have hq_not_u : ¬ (q : ℤ) ∣ u := fun hqu => by
      obtain ⟨a, b, hab⟩ := huw
      have hq1 : (q : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hqu a) (dvd_mul_of_dvd_right hqw b)
      exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hq1))
    have hq_not_v : ¬ (q : ℤ) ∣ v := fun hqv => by
      obtain ⟨a, b, hab⟩ := hvw
      have hq1 : (q : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hqv a) (dvd_mul_of_dvd_right hqw b)
      exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hq1))
    have hwq : (w : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w q).mpr hqw
    have hsum_q : (-s : ZMod q) ^ p + (t : ZMod q) ^ p + (r : ZMod q) ^ p = 0 := by
      have h1 : (s : ZMod q) ^ p = (u : ZMod q) + (v : ZMod q) := by
        have := congrArg (Int.cast : ℤ → ZMod q) hs.symm; simpa using this
      have h2 : (t : ZMod q) ^ p = (v : ZMod q) + (w : ZMod q) := by
        have := congrArg (Int.cast : ℤ → ZMod q) ht.symm; simpa using this
      have h3 : (r : ZMod q) ^ p = (w : ZMod q) + (u : ZMod q) := by
        have := congrArg (Int.cast : ℤ → ZMod q) hr.symm; simpa using this
      rw [hodd.neg_pow, h1, h2, h3, hwq]; ring
    have hsq : (s : ZMod q) = 0 := by
      rcases hno_sym (-s : ZMod q) (t : ZMod q) (r : ZMod q) hsum_q with h1 | h2 | h3
      · exact neg_eq_zero.mp h1
      · exfalso
        have hqvw : (q : ℤ) ∣ v + w := by rw [ht]; exact dvd_pow ((ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp h2) hp.ne_zero
        exact hq_not_v (by have := dvd_sub hqvw hqw; simpa using this)
      · exfalso
        have hqwu : (q : ℤ) ∣ w + u := by rw [hr]; exact dvd_pow ((ZMod.intCast_zmod_eq_zero_iff_dvd r q).mp h3) hp.ne_zero
        exact hq_not_u (by have := dvd_sub hqwu hqw; simpa using this)
    have hquv : (q : ℤ) ∣ u + v := by rw [hs]; exact dvd_pow ((ZMod.intCast_zmod_eq_zero_iff_dvd s q).mp hsq) hp.ne_zero
    have hbar_q : (α : ZMod q) ^ p = (p : ZMod q) * (u : ZMod q) ^ (p - 1) := by
      have h0' : ((α ^ p - (p : ℤ) * u ^ (p - 1) : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hquv.trans hα)
      push_cast at h0'; exact sub_eq_zero.mp h0'
    have hu_pow : (u : ZMod q) = (r : ZMod q) ^ p := by
      have h3 : ((r : ℤ) ^ p : ZMod q) = (w : ZMod q) + (u : ZMod q) := by
        have := congrArg (Int.cast : ℤ → ZMod q) hr.symm; simpa using this
      rw [hwq, zero_add] at h3; simpa using h3.symm
    have hr0 : (r : ZMod q) ≠ 0 := fun h0 => by
      rw [h0, zero_pow hp.ne_zero] at hu_pow
      exact hq_not_u ((ZMod.intCast_zmod_eq_zero_iff_dvd u q).mp hu_pow)
    exact hnp ((α : ZMod q) * ((r : ZMod q) ^ (p - 1))⁻¹) (by
      rw [mul_pow, inv_pow, hbar_q, hu_pow, ← pow_mul, mul_comm p (p - 1), pow_mul,
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero p (pow_ne_zero (p - 1) hr0)), mul_one])
  have hsum_q : (x : ZMod q) ^ p + (y : ZMod q) ^ p + (z : ZMod q) ^ p = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod q) hsum; simpa using this
  rcases hno_sym (x : ZMod q) (y : ZMod q) (z : ZMod q) hsum_q with hx0 | hy0 | hz0
  · exact hstep hyz hxy.symm hxz.symm hy hz hx (by linear_combination hsum) ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hx0)
  · exact hstep hxz hxy hyz.symm hx hz hy (by linear_combination hsum) ((ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hy0)
  · exact hstep hxy hxz hyz hx hy hz hsum ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hz0)

lemma two_mul_p_dvd_sub_one_add {p u v q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v) (hq : q.Prime) (hqp : q ≠ p)
    (hdvd : q ∣ (u ^ p + v ^ p) / (u + v)) : 2 * p ∣ q - 1 := by
  have hd : u + v ∣ u ^ p + v ^ p := hodd.nat_add_dvd_pow_add_pow u v
  have hQ_mul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero hu2, Nat.dvd_of_mod_eq_zero hv2⟩) huv
    · have hsum_odd : (u ^ p + v ^ p) % 2 = 1 := by
        rw [Nat.add_mod, Nat.pow_mod u, hu2, zero_pow hp.ne_zero, Nat.pow_mod v, hv2, one_pow]; decide
      have : 2 ∣ u ^ p + v ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd _
      have := Nat.mod_eq_zero_of_dvd this; omega
    · have hsum_odd : (u ^ p + v ^ p) % 2 = 1 := by
        rw [Nat.add_mod, Nat.pow_mod u, hu2, one_pow, Nat.pow_mod v, hv2, zero_pow hp.ne_zero]; decide
      have : 2 ∣ u ^ p + v ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd _
      have := Nat.mod_eq_zero_of_dvd this; omega
    · have hQ_sum : (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
          ∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j := by
        have h1 : ((u : ℤ) + v) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
          exact_mod_cast hQ_mul
        have hgeom := geom_sum₂_mul (-(v : ℤ)) (u : ℤ) p
        rw [hodd.neg_pow] at hgeom
        have h2 : ((u : ℤ) + v) * (∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) =
            (u : ℤ) ^ p + (v : ℤ) ^ p := by
          have hcomm : (∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) =
              ∑ j ∈ Finset.range p, (-(v : ℤ)) ^ j * (u : ℤ) ^ (p - 1 - j) :=
            Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hcomm]; linear_combination -hgeom
        exact mul_left_cancel₀ (by omega : (u : ℤ) + v ≠ 0) (by linarith)
      have h2Q : (2 : ℤ) ∣ (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) - (p : ℤ) := by
        rw [hQ_sum]
        have h1 : (p : ℤ) = ∑ _j ∈ Finset.range p, (1 : ℤ) := by simp
        rw [h1, ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro j _
        have huZ : (u : ℤ) % 2 = 1 := by exact_mod_cast hu2
        have hnvZ : (-(v : ℤ)) % 2 = 1 := by
          have : (v : ℤ) % 2 = 1 := by exact_mod_cast hv2
          omega
        have hup : (u : ℤ) ^ (p - 1 - j) % 2 = 1 := odd_pow_int_mod2 huZ (p - 1 - j)
        have hvp : (-(v : ℤ)) ^ j % 2 = 1 := odd_pow_int_mod2 hnvZ j
        have hprod : ((u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) % 2 = 1 := by
          rw [Int.mul_emod, hup, hvp]; decide
        omega
      obtain ⟨k, hk⟩ := h2Q
      have hp_odd : (p : ℤ) % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
      have hQ_even : ((((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ)) % 2 = 0 := by
        exact_mod_cast Nat.mod_eq_zero_of_dvd hdvd
      omega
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
    dsimp [y]
    rw [hodd.neg_pow, mul_pow, inv_pow]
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

lemma two_mul_p_dvd_sub_one_sub {p x y q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hy : 0 < y) (hyx : y < x) (hxy : x.Coprime y) (hq : q.Prime) (hqp : q ≠ p)
    (hdvd : q ∣ (x ^ p - y ^ p) / (x - y)) : 2 * p ∣ q - 1 := by
  have hd : x - y ∣ x ^ p - y ^ p := Nat.sub_dvd_pow_sub_pow x y p
  have hQ_mul : (x - y) * ((x ^ p - y ^ p) / (x - y)) = x ^ p - y ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero hx2, Nat.dvd_of_mod_eq_zero hy2⟩) hxy
    · have hx_e : x ^ p % 2 = 0 := by rw [Nat.pow_mod, hx2, zero_pow hp.ne_zero]; decide
      have hy_o : y ^ p % 2 = 1 := by rw [Nat.pow_mod, hy2, one_pow]; decide
      have : 2 ∣ x ^ p - y ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd _
      have := Nat.mod_eq_zero_of_dvd this; omega
    · have hx_o : x ^ p % 2 = 1 := by rw [Nat.pow_mod, hx2, one_pow]; decide
      have hy_e : y ^ p % 2 = 0 := by rw [Nat.pow_mod, hy2, zero_pow hp.ne_zero]; decide
      have : 2 ∣ x ^ p - y ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd _
      have := Nat.mod_eq_zero_of_dvd this; omega
    · have hQ_sum : (((x ^ p - y ^ p) / (x - y) : ℕ) : ℤ) =
          ∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j := by
        let Q0 := (x ^ p - y ^ p) / (x - y)
        have hQ0 : (x - y) * Q0 = x ^ p - y ^ p := hQ_mul
        have h1 : ((x : ℤ) - y) * (Q0 : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
          zify [hyx.le, hle] at hQ0; exact hQ0
        have hgeom := geom_sum₂_mul (y : ℤ) (x : ℤ) p
        have h2 : ((x : ℤ) - y) * (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
            (x : ℤ) ^ p - (y : ℤ) ^ p := by
          have hcomm : (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
              ∑ j ∈ Finset.range p, (y : ℤ) ^ j * (x : ℤ) ^ (p - 1 - j) :=
            Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hcomm]; linear_combination -hgeom
        exact mul_left_cancel₀ (by omega : (x : ℤ) - y ≠ 0) (by linarith)
      have h2Q : (2 : ℤ) ∣ (((x ^ p - y ^ p) / (x - y) : ℕ) : ℤ) - (p : ℤ) := by
        rw [hQ_sum]
        have h1 : (p : ℤ) = ∑ _j ∈ Finset.range p, (1 : ℤ) := by simp
        rw [h1, ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro j _
        have hxZ : (x : ℤ) % 2 = 1 := by exact_mod_cast hx2
        have hyZ : (y : ℤ) % 2 = 1 := by exact_mod_cast hy2
        have hxp : (x : ℤ) ^ (p - 1 - j) % 2 = 1 := odd_pow_int_mod2 hxZ (p - 1 - j)
        have hyp : (y : ℤ) ^ j % 2 = 1 := odd_pow_int_mod2 hyZ j
        have hprod : ((x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) % 2 = 1 := by
          rw [Int.mul_emod, hxp, hyp]; decide
        omega
      obtain ⟨k, hk⟩ := h2Q
      have hp_odd : (p : ℤ) % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
      have hQ_even : ((((x ^ p - y ^ p) / (x - y) : ℕ) : ℤ)) % 2 = 0 := by
        exact_mod_cast Nat.mod_eq_zero_of_dvd hdvd
      omega
  have hq_not_sub : ¬ q ∣ x - y := by
    intro hqsub
    obtain ⟨φ, hmulZ, hdiv1, _⟩ := odd_prime_cofactor_mod_sq hp hodd (x : ℤ) (-(y : ℤ))
    have hQ_eq : (((x ^ p - y ^ p) / (x - y) : ℕ) : ℤ) = φ := by
      let Q0 := (x ^ p - y ^ p) / (x - y)
      have hQ0 : (x - y) * Q0 = x ^ p - y ^ p := hQ_mul
      have h1 : ((x : ℤ) - y) * (Q0 : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
        zify [hyx.le, hle] at hQ0; exact hQ0
      rw [hodd.neg_pow] at hmulZ
      exact mul_left_cancel₀ (by omega : (x : ℤ) - y ≠ 0) (by linear_combination h1 + hmulZ)
    have hq_div_px : (q : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
      have h1 : (q : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hdvd
      have h2 : (q : ℤ) ∣ (x : ℤ) + -(y : ℤ) := by
        have hsubZ : (q : ℤ) ∣ (x : ℤ) - y := by zify [hyx.le] at hqsub; exact hqsub
        simpa [sub_eq_add_neg] using hsubZ
      have := dvd_sub h1 (h2.trans hdiv1); simpa using this
    rcases hq.dvd_mul.mp (show q ∣ p * x ^ (p - 1) by exact_mod_cast hq_div_px) with hqp' | hqxp
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')
    · have hqx : q ∣ x := hq.dvd_of_dvd_pow hqxp
      have hqy : q ∣ y := by
        have hsub : y = x - (x - y) := by omega
        rw [hsub]; exact Nat.dvd_sub hqx hqsub
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqx, hqy⟩) hxy
  have hq_diff : q ∣ x ^ p - y ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd (x - y)
  have hqy : ¬ q ∣ y := fun h1 => by
    have hqxp : q ∣ x ^ p := by
      have : x ^ p = (x ^ p - y ^ p) + y ^ p := by omega
      rw [this]; exact dvd_add hq_diff (dvd_pow h1 hp.ne_zero)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq.dvd_of_dvd_pow hqxp, h1⟩) hxy
  have : Fact q.Prime := ⟨hq⟩
  have hy0 : (y : ZMod q) ≠ 0 := fun h => hqy ((ZMod.natCast_eq_zero_iff y q).mp h)
  have hZ : (x : ZMod q) ^ p = (y : ZMod q) ^ p := by
    have h0 : ((x ^ p - y ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_diff
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow] at h0; exact sub_eq_zero.mp h0
  let t : ZMod q := (x : ZMod q) * (y : ZMod q)⁻¹
  have htp : t ^ p = 1 := by dsimp [t]; rw [mul_pow, inv_pow, hZ, mul_inv_cancel₀ (pow_ne_zero p hy0)]
  have ht0 : t ≠ 0 := fun h0 => by rw [h0, zero_pow hp.ne_zero] at htp; exact zero_ne_one htp
  have ht1 : t ≠ 1 := fun h1 => by
    have hxy0 : (x : ZMod q) - (y : ZMod q) = 0 := by
      have h2 : (x : ZMod q) * (y : ZMod q)⁻¹ * (y : ZMod q) = 1 * (y : ZMod q) := by rw [← h1]
      rw [inv_mul_cancel_right₀ hy0, one_mul] at h2; exact sub_eq_zero.mpr h2
    exact hq_not_sub ((ZMod.natCast_eq_zero_iff (x - y) q).mp (by rw [Nat.cast_sub hyx.le]; exact hxy0))
  let ut : (ZMod q)ˣ := Units.mk0 t ht0
  have hordp : orderOf ut = p :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (by ext; simpa [ut] using htp))).resolve_left
      (fun h => ht1 (congrArg Units.val (orderOf_eq_one_iff.mp h)))
  have hp_dvd : p ∣ q - 1 := by rw [← ZMod.card_units q, ← hordp]; exact orderOf_dvd_card
  have h2_dvd : 2 ∣ q - 1 := by have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2); have := hq.two_le; omega
  exact (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

lemma cofactor_add_gt_p {p u v : ℕ} (hodd : Odd p) (hp5 : 5 ≤ p) (hu : 0 < u) (hv : 0 < v)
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

lemma cofactor_sub_gt_p {p x y : ℕ} (hp5 : 5 ≤ p) (hy : 0 < y) (hyx : y < x) (hx6 : 6 ≤ x) :
    p < (x ^ p - y ^ p) / (x - y) := by
  have hpow6 : ∀ n : ℕ, 5 ≤ n → n < 6 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 4
      · subst hk; decide
      · have hk5 : 5 ≤ k := by omega
        have h1 := ih hk5
        have h2 : 6 ^ (k + 1 - 1) = 6 * 6 ^ (k - 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ']; congr 1; omega
        omega
  have hd : x - y ∣ x ^ p - y ^ p := Nat.sub_dvd_pow_sub_pow x y p
  let Q := (x ^ p - y ^ p) / (x - y)
  have hQ_mul : (x - y) * Q = x ^ p - y ^ p := by rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
  have hQ_eq : (Q : ℤ) = ∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j := by
    have hmulZ : ((x : ℤ) - y) * (Q : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
      zify [hyx.le, hle] at hQ_mul; exact hQ_mul
    have hgeom := geom_sum₂_mul (y : ℤ) (x : ℤ) p
    have hmulZ2 : ((x : ℤ) - y) * (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
        (x : ℤ) ^ p - (y : ℤ) ^ p := by
      have hcomm : (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
          ∑ j ∈ Finset.range p, (y : ℤ) ^ j * (x : ℤ) ^ (p - 1 - j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; linear_combination -hgeom
    exact mul_left_cancel₀ (by omega : (x : ℤ) - y ≠ 0) (by linarith)
  have hQ_ge : x ^ (p - 1) ≤ Q := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have hleZ : ((x : ℤ) ^ (p - 1)) ≤ (Q : ℤ) := by
      rw [hQ_eq]
      simpa using Finset.single_le_sum (f := fun j => (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j)
        (fun j _ => by positivity) h0
    exact_mod_cast hleZ
  have h1 : p < 6 ^ (p - 1) := hpow6 p hp5
  have h2 : 6 ^ (p - 1) ≤ x ^ (p - 1) := Nat.pow_le_pow_left hx6 (p - 1)
  omega

lemma ramified_sub_descent {p x y z : ℕ} (hp : p.Prime) (hodd : Odd p) (hp5 : 5 ≤ p)
    (hy : 0 < y) (hyx : y < x) (hxy : x.Coprime y) (hdiff : x ^ p - y ^ p = z ^ p)
    (hpz : p ∣ z) :
    ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
      (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
      (x - y) * p = s ^ p ∧ (x ^ p - y ^ p) / (x - y) = p * t ^ p := by
  have hd : x - y ∣ x ^ p - y ^ p := Nat.sub_dvd_pow_sub_pow x y p
  let Q := (x ^ p - y ^ p) / (x - y)
  have hQ_mul : (x - y) * Q = z ^ p := by rw [← hdiff, mul_comm]; exact Nat.div_mul_cancel hd
  have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
  have hp_sub : p ∣ x - y := by
    have hp_diff : p ∣ x ^ p - y ^ p := by rw [hdiff]; exact dvd_pow hpz hp.ne_zero
    have : Fact p.Prime := ⟨hp⟩
    have h0 : ((x ^ p - y ^ p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_diff
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, ZMod.pow_card, ZMod.pow_card] at h0
    exact (ZMod.natCast_eq_zero_iff (x - y) p).mp (by rw [Nat.cast_sub hyx.le]; exact h0)
  obtain ⟨φ, hmulZ, hdiv1, hdiv2⟩ := odd_prime_cofactor_mod_sq hp hodd (x : ℤ) (-(y : ℤ))
  have hQ_eq : (Q : ℤ) = φ := by
    have h1 : ((x : ℤ) - y) * (Q : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
      have h0 : (x - y) * Q = x ^ p - y ^ p := by rw [hQ_mul, hdiff]
      zify [hyx.le, hle] at h0; exact h0
    rw [hodd.neg_pow] at hmulZ
    exact mul_left_cancel₀ (by omega : (x : ℤ) - y ≠ 0) (by linear_combination h1 + hmulZ)
  have hx_not_p : ¬ p ∣ x := fun hpx => by
    have hpy : p ∣ y := by
      have hsub : y = x - (x - y) := by omega
      rw [hsub]; exact Nat.dvd_sub hpx hp_sub
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpx, hpy⟩) hxy
  have hp_subZ : (p : ℤ) ∣ (x : ℤ) + -(y : ℤ) := by
    have h1 : (p : ℤ) ∣ (x : ℤ) - y := by zify [hyx.le] at hp_sub; exact hp_sub
    simpa [sub_eq_add_neg] using h1
  have hp_div_Q : p ∣ Q := by
    have h2 : (p : ℤ) ∣ φ := by have := dvd_add (hp_subZ.trans hdiv1) ⟨(x : ℤ) ^ (p - 1), rfl⟩; simpa using this
    rw [← hQ_eq] at h2; exact Int.natCast_dvd_natCast.mp h2
  obtain ⟨B, hB⟩ := hp_div_Q
  have hB_not_p : ¬ p ∣ B := fun hpB => by
    have hp2_Q : (p : ℤ) ^ 2 ∣ φ := by
      rw [← hQ_eq, hB]; obtain ⟨k, rfl⟩ := hpB; exact ⟨(k : ℤ), by push_cast; ring⟩
    obtain ⟨k, hk⟩ : (p : ℤ) ^ 2 ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
      have := dvd_sub hp2_Q (hdiv2 hp_subZ); simpa using this
    have hp_x : (p : ℤ) ∣ (x : ℤ) ^ (p - 1) :=
      ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linear_combination hk)⟩
    exact hx_not_p (hp.dvd_of_dvd_pow (by exact_mod_cast hp_x))
  have hmul' : ((x - y) * p) * B = z ^ p := by rw [hB] at hQ_mul; linarith
  have hcop' : ((x - y) * p).Coprime B := by
    apply Nat.coprime_of_dvd
    intro l hl hl1 hlB
    have hlp : l ≠ p := by intro h; subst h; exact hB_not_p hlB
    have hlsub : l ∣ x - y := (hl.dvd_mul.mp hl1).resolve_right
      (fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp h))
    have hl_div_px : (l : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
      have h1 : (l : ℤ) ∣ φ := by rw [← hQ_eq, hB]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hlB p)
      have h2 : (l : ℤ) ∣ (x : ℤ) + -(y : ℤ) := by
        have hs : (l : ℤ) ∣ (x : ℤ) - y := by zify [hyx.le] at hlsub; exact hlsub
        simpa [sub_eq_add_neg] using hs
      have := dvd_sub h1 (h2.trans hdiv1); simpa using this
    rcases hl.dvd_mul.mp (show l ∣ p * x ^ (p - 1) by exact_mod_cast hl_div_px) with hlp' | hlxp
    · exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp hlp')
    · have hlx : l ∣ x := hl.dvd_of_dvd_pow hlxp
      have hly : l ∣ y := by
        have hsub : y = x - (x - y) := by omega
        rw [hsub]; exact Nat.dvd_sub hlx hlsub
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlx, hly⟩) hxy
  obtain ⟨s, t, hs_eq, ht_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
  have hs_pos : 0 < s := by
    by_contra h; push Not at h; have : s = 0 := by omega
    rw [this, zero_pow hp.ne_zero] at hs_eq
    have : 0 < (x - y) * p := Nat.mul_pos (by omega) hp.pos
    omega
  have hB_gt1 : 1 < B := by
    have hx6 : 6 ≤ x := by have : p ≤ x - y := Nat.le_of_dvd (by omega) hp_sub; omega
    have hQgt := cofactor_sub_gt_p hp5 hy hyx hx6
    change p < Q at hQgt; rw [hB] at hQgt
    by_contra h; push Not at h
    have : p * B ≤ p * 1 := Nat.mul_le_mul_left p (by omega); omega
  have ht_gt1 : 1 < t := by
    by_contra h; push Not at h
    interval_cases t
    · rw [zero_pow hp.ne_zero] at ht_eq; omega
    · rw [one_pow] at ht_eq; omega
  have hst_cop : s.Coprime t :=
    (Nat.coprime_pow_right_iff (n := p) hp.pos s t).mp
      ((Nat.coprime_pow_left_iff (n := p) hp.pos s (t ^ p)).mp (by rw [← hs_eq, ← ht_eq]; exact hcop'))
  have hs_p : p ∣ s := hp.dvd_of_dvd_pow (by rw [← hs_eq]; exact dvd_mul_left p (x - y))
  have ht_not_p : ¬ p ∣ t := fun h => hB_not_p (by rw [ht_eq]; exact dvd_pow h hp.ne_zero)
  have hl2p : ∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1 := by
    intro l hlp hlt
    have hlne : l ≠ p := by intro h; subst h; exact ht_not_p hlt
    exact two_mul_p_dvd_sub_one_sub hp hodd hy hyx hxy hlp hlne
      (by change l ∣ Q; rw [hB, ht_eq]; exact dvd_mul_of_dvd_right (dvd_pow hlt hp.ne_zero) p)
  exact ⟨s, t, hs_pos, ht_gt1, hst_cop, hs_p, ht_not_p, hl2p, hs_eq, by change Q = p * t ^ p; rw [hB, ht_eq]⟩

end BealFLTR1H1SecondAux

open BealFLTR1H1SecondAux in
private lemma master :
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    a ^ p + b ^ p = c ^ p →
    (a.Coprime c ∧ b.Coprime c ∧ a < c ∧ b < c) ∧
    (¬ p ∣ a * b * c →
      (∀ q : ℕ, q.Prime →
        (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
        (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False) ∧
      ∃ s u v α β γ : ℕ, 0 < s ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
        a + b = s ^ p ∧ c - b = u ^ p ∧ c - a = v ^ p ∧
        c = s * α ∧ a = u * β ∧ b = v * γ ∧
        (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * p ∣ l - 1)) ∧
    (p ∣ a * b * c →
      (p ∣ c ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (a + b) * p = s ^ p ∧ (a ^ p + b ^ p) / (a + b) = p * t ^ p) ∨
      (p ∣ a ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - b) * p = s ^ p ∧ (c ^ p - b ^ p) / (c - b) = p * t ^ p) ∨
      (p ∣ b ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - a) * p = s ^ p ∧ (c ^ p - a ^ p) / (c - a) = p * t ^ p)) := by
  intro p a b c hp hp5 ha hb hc hab heq
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hac : a.Coprime c := by
    apply Nat.coprime_of_dvd
    intro l hl hla hlc
    have hlbp : l ∣ b ^ p := (Nat.dvd_add_right (dvd_pow hla hp.ne_zero)).mp
      (by rw [heq]; exact dvd_pow hlc hp.ne_zero)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hl.dvd_of_dvd_pow hlbp⟩) hab
  have hbc : b.Coprime c := by
    apply Nat.coprime_of_dvd
    intro l hl hlb hlc
    have hlap : l ∣ a ^ p := (Nat.dvd_add_left (dvd_pow hlb hp.ne_zero)).mp
      (by rw [heq]; exact dvd_pow hlc hp.ne_zero)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hl.dvd_of_dvd_pow hlap, hlb⟩) hab
  have hlt_a : a < c := by
    by_contra h; push Not at h
    have : c ^ p ≤ a ^ p := Nat.pow_le_pow_left h p
    have : 0 < b ^ p := by positivity
    omega
  have hlt_b : b < c := by
    by_contra h; push Not at h
    have : c ^ p ≤ b ^ p := Nat.pow_le_pow_left h p
    have : 0 < a ^ p := by positivity
    omega
  have hab_ne : a ≠ b := by
    intro h; subst h
    have ha1 : a = 1 := by have := hab.gcd_eq_one; simp at this; exact this
    subst ha1
    have h2 : c ^ p = 2 := by simpa using heq.symm
    by_cases hc1 : c ≤ 1
    · have : c = 1 := by omega
      subst this; rw [one_pow] at h2; omega
    · have : 2 ^ 5 ≤ c ^ p :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hp5).trans (Nat.pow_le_pow_left (by omega) p)
      omega
  refine ⟨⟨hac, hbc, hlt_a, hlt_b⟩, ?_, ?_⟩
  · intro hnp_prod
    have hna : ¬ p ∣ a := fun h => hnp_prod (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
    have hnb : ¬ p ∣ b := fun h => hnp_prod (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
    have hnc : ¬ p ∣ c := fun h => hnp_prod (dvd_mul_of_dvd_right h (a * b))
    have hgen : ∀ q : ℕ, q.Prime →
        (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
        (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False := by
      intro q hq hno hnp
      have hsumZ : (a : ℤ) ^ p + (b : ℤ) ^ p + (-(c : ℤ)) ^ p = 0 := by
        rw [hodd.neg_pow]
        have h1 : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by exact_mod_cast heq
        linarith
      exact sophie_germain_general_int hp hodd hq hno hnp
        (Nat.isCoprime_iff_coprime.mpr hab)
        ((Nat.isCoprime_iff_coprime.mpr hac).neg_right)
        ((Nat.isCoprime_iff_coprime.mpr hbc).neg_right)
        (fun h => hna (Int.natCast_dvd_natCast.mp h))
        (fun h => hnb (Int.natCast_dvd_natCast.mp h))
        (fun h => hnc (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))) hsumZ
    refine ⟨hgen, ?_⟩
    have hadd_ba : ∃ s α : ℕ, 0 < s ∧ 1 < α ∧ a + b = s ^ p ∧ c = s * α ∧
        (∀ l : ℕ, l.Prime → l ∣ α → 2 * p ∣ l - 1) := by
      have hd : a + b ∣ a ^ p + b ^ p := hodd.nat_add_dvd_pow_add_pow a b
      let Q := (a ^ p + b ^ p) / (a + b)
      have hQ_mul : (a + b) * Q = c ^ p := by rw [← heq, mul_comm]; exact Nat.div_mul_cancel hd
      obtain ⟨φ, hmulZ, hdiv1, _⟩ := odd_prime_cofactor_mod_sq hp hodd (a : ℤ) (b : ℤ)
      have hQ_eq : (Q : ℤ) = φ := by
        have h1 : ((a : ℤ) + b) * (Q : ℤ) = (a : ℤ) ^ p + (b : ℤ) ^ p := by
          have : (a + b) * Q = a ^ p + b ^ p := by rw [hQ_mul, heq]
          exact_mod_cast this
        exact mul_left_cancel₀ (by omega : (a : ℤ) + b ≠ 0) (by linarith)
      have hnp_ab : ¬ p ∣ a + b := fun h => hnc (hp.dvd_of_dvd_pow (by rw [← hQ_mul]; exact dvd_mul_of_dvd_left h Q))
      have hcop_Q : (a + b).Coprime Q := by
        apply Nat.coprime_of_dvd
        intro l hl hl1 hl2
        have h3 : (l : ℤ) ∣ (p : ℤ) * (a : ℤ) ^ (p - 1) := by
          have h1 : (l : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hl2
          have h2 : (l : ℤ) ∣ (a : ℤ) + b := by exact_mod_cast hl1
          have := dvd_sub h1 (h2.trans hdiv1); simpa using this
        rcases hl.dvd_mul.mp (show l ∣ p * a ^ (p - 1) by exact_mod_cast h3) with hlp | hlap
        · have := (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp; subst this; exact hnp_ab hl1
        · have hla : l ∣ a := hl.dvd_of_dvd_pow hlap
          have hlb : l ∣ b := (Nat.dvd_add_right hla).mp hl1
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hlb⟩) hab
      obtain ⟨s, α, hs_eq, hα_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop_Q hQ_mul
      have hs_pos : 0 < s := by
        by_contra h; push Not at h; have : s = 0 := by omega
        rw [this, zero_pow hp.ne_zero] at hs_eq; omega
      have hQ_gt1 : 1 < Q := by
        have hmax : 2 ≤ max a b := by omega
        have hlt_max : max a b < (max a b) ^ p := by
          have h1 : max a b * 1 < max a b * (max a b) ^ (p - 1) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by omega)
            have : 2 ^ (p - 1) ≤ (max a b) ^ (p - 1) := Nat.pow_le_pow_left hmax (p - 1)
            have : 1 < 2 ^ (p - 1) := calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have h2 : max a b * (max a b) ^ (p - 1) = (max a b) ^ p := by rw [← pow_succ']; congr 1; omega
          linarith
        have hsum_gt : a + b < a ^ p + b ^ p := by
          rcases le_total a b with h | h
          · rw [max_eq_right h] at hlt_max; have := Nat.le_self_pow hp.ne_zero a; omega
          · rw [max_eq_left h] at hlt_max; have := Nat.le_self_pow hp.ne_zero b; omega
        have hmul_ab : (a + b) * Q = a ^ p + b ^ p := by rw [hQ_mul, heq]
        by_contra h; push Not at h
        have : (a + b) * Q ≤ (a + b) * 1 := Nat.mul_le_mul_left _ (by omega); omega
      have hα_gt1 : 1 < α := by
        by_contra h; push Not at h
        interval_cases α
        · rw [zero_pow hp.ne_zero] at hα_eq; omega
        · rw [one_pow] at hα_eq; omega
      have hc_eq : c = s * α :=
        ((Nat.pow_left_inj hp.ne_zero).mp (by rw [mul_pow, ← hs_eq, ← hα_eq, hQ_mul])).symm
      have hl2p : ∀ l : ℕ, l.Prime → l ∣ α → 2 * p ∣ l - 1 := by
        intro l hl hlα
        have hlne : l ≠ p := fun h => by subst h; exact hnc (by rw [hc_eq]; exact dvd_mul_of_dvd_right hlα s)
        exact two_mul_p_dvd_sub_one_add hp hodd ha hb hab hl hlne
          (by change l ∣ Q; rw [hα_eq]; exact dvd_pow hlα hp.ne_zero)
      exact ⟨s, α, hs_pos, hα_gt1, hs_eq, hc_eq, hl2p⟩
    have hsub_ba : ∀ {x y z : ℕ}, 0 < y → y < x → x.Coprime y → ¬ p ∣ z →
        x ^ p - y ^ p = z ^ p →
        ∃ u β : ℕ, 0 < u ∧ 1 < β ∧ x - y = u ^ p ∧ z = u * β ∧
          (∀ l : ℕ, l.Prime → l ∣ β → 2 * p ∣ l - 1) := by
      intro x y z hy hyx hxy hnz hdiff
      have hd : x - y ∣ x ^ p - y ^ p := Nat.sub_dvd_pow_sub_pow x y p
      let Q := (x ^ p - y ^ p) / (x - y)
      have hQ_mul : (x - y) * Q = z ^ p := by rw [← hdiff, mul_comm]; exact Nat.div_mul_cancel hd
      have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
      obtain ⟨φ, hmulZ, hdiv1, _⟩ := odd_prime_cofactor_mod_sq hp hodd (x : ℤ) (-(y : ℤ))
      have hQ_eq : (Q : ℤ) = φ := by
        have h1 : ((x : ℤ) - y) * (Q : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
          have h0 : (x - y) * Q = x ^ p - y ^ p := by rw [hQ_mul, hdiff]
          zify [hyx.le, hle] at h0; exact h0
        rw [hodd.neg_pow] at hmulZ
        exact mul_left_cancel₀ (by omega : (x : ℤ) - y ≠ 0) (by linear_combination h1 + hmulZ)
      have hnp_sub : ¬ p ∣ x - y := fun h => hnz (hp.dvd_of_dvd_pow (by rw [← hQ_mul]; exact dvd_mul_of_dvd_left h Q))
      have hcop_Q : (x - y).Coprime Q := by
        apply Nat.coprime_of_dvd
        intro l hl hl1 hl2
        have h3 : (l : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
          have h1 : (l : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hl2
          have h2 : (l : ℤ) ∣ (x : ℤ) + -(y : ℤ) := by
            have hs : (l : ℤ) ∣ (x : ℤ) - y := by zify [hyx.le] at hl1; exact hl1
            simpa [sub_eq_add_neg] using hs
          have := dvd_sub h1 (h2.trans hdiv1); simpa using this
        rcases hl.dvd_mul.mp (show l ∣ p * x ^ (p - 1) by exact_mod_cast h3) with hlp | hlxp
        · have := (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp; subst this; exact hnp_sub hl1
        · have hlx : l ∣ x := hl.dvd_of_dvd_pow hlxp
          have hly : l ∣ y := by
            have hsub : y = x - (x - y) := by omega
            rw [hsub]; exact Nat.dvd_sub hlx hl1
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlx, hly⟩) hxy
      obtain ⟨u, β, hu_eq, hβ_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop_Q hQ_mul
      have hu_pos : 0 < u := by
        by_contra h; push Not at h; have : u = 0 := by omega
        rw [this, zero_pow hp.ne_zero] at hu_eq; omega
      have hQ_gt1 : 1 < Q := by
        have hQ_sum : (Q : ℤ) = ∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j := by
          have h1 : ((x : ℤ) - y) * (Q : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
            have h0 : (x - y) * Q = x ^ p - y ^ p := by rw [hQ_mul, hdiff]
            zify [hyx.le, hle] at h0; exact h0
          have hgeom := geom_sum₂_mul (y : ℤ) (x : ℤ) p
          have h2 : ((x : ℤ) - y) * (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
              (x : ℤ) ^ p - (y : ℤ) ^ p := by
            have hcomm : (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
                ∑ j ∈ Finset.range p, (y : ℤ) ^ j * (x : ℤ) ^ (p - 1 - j) :=
              Finset.sum_congr rfl fun j _ => mul_comm _ _
            rw [hcomm]; linear_combination -hgeom
          exact mul_left_cancel₀ (by omega : (x : ℤ) - y ≠ 0) (by linarith)
        have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
        have hleZ : ((x : ℤ) ^ (p - 1)) ≤ (Q : ℤ) := by
          rw [hQ_sum]
          simpa using Finset.single_le_sum (f := fun j => (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j)
            (fun j _ => by positivity) h0
        have hQ_ge : x ^ (p - 1) ≤ Q := by exact_mod_cast hleZ
        have hx2 : 2 ≤ x := by omega
        have : 1 < 2 ^ (p - 1) := calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ (p - 1) ≤ x ^ (p - 1) := Nat.pow_le_pow_left hx2 (p - 1)
        omega
      have hβ_gt1 : 1 < β := by
        by_contra h; push Not at h
        interval_cases β
        · rw [zero_pow hp.ne_zero] at hβ_eq; omega
        · rw [one_pow] at hβ_eq; omega
      have hz_eq : z = u * β :=
        ((Nat.pow_left_inj hp.ne_zero).mp (by rw [mul_pow, ← hu_eq, ← hβ_eq, hQ_mul])).symm
      have hl2p : ∀ l : ℕ, l.Prime → l ∣ β → 2 * p ∣ l - 1 := by
        intro l hl hlβ
        have hlne : l ≠ p := fun h => by subst h; exact hnz (by rw [hz_eq]; exact dvd_mul_of_dvd_right hlβ u)
        exact two_mul_p_dvd_sub_one_sub hp hodd hy hyx hxy hl hlne
          (by change l ∣ Q; rw [hβ_eq]; exact dvd_pow hlβ hp.ne_zero)
      exact ⟨u, β, hu_pos, hβ_gt1, hu_eq, hz_eq, hl2p⟩
    obtain ⟨s, α, hs, hα, hs_eq, hc_eq, hα2p⟩ := hadd_ba
    obtain ⟨u, β, hu, hβ, hu_eq, ha_eq, hβ2p⟩ := hsub_ba hb hlt_b hbc.symm hna (by omega)
    obtain ⟨v, γ, hv, hγ, hv_eq, hb_eq, hγ2p⟩ := hsub_ba ha hlt_a hac.symm hnb (by omega)
    refine ⟨s, u, v, α, β, γ, hs, hu, hv, hα, hβ, hγ, hs_eq, hu_eq, hv_eq, hc_eq, ha_eq, hb_eq, ?_⟩
    intro l hl hldvd
    rcases hl.dvd_mul.mp hldvd with hlαβ | hlγ
    · rcases hl.dvd_mul.mp hlαβ with hlα | hlβ
      · exact hα2p l hl hlα
      · exact hβ2p l hl hlβ
    · exact hγ2p l hl hlγ
  · intro hp_prod
    rcases hp.dvd_mul.mp hp_prod with hpab | hpc
    · rcases hp.dvd_mul.mp hpab with hpa | hpb
      · right; left; exact ⟨hpa, ramified_sub_descent hp hodd hp5 hb hlt_b hbc.symm (by omega) hpa⟩
      · right; right; exact ⟨hpb, ramified_sub_descent hp hodd hp5 ha hlt_a hac.symm (by omega) hpb⟩
    · left
      refine ⟨hpc, ?_⟩
      have hd : a + b ∣ a ^ p + b ^ p := hodd.nat_add_dvd_pow_add_pow a b
      let Q := (a ^ p + b ^ p) / (a + b)
      have hQ_mul : (a + b) * Q = c ^ p := by rw [← heq, mul_comm]; exact Nat.div_mul_cancel hd
      have hp_ab : p ∣ a + b := by
        have hp_sum : p ∣ a ^ p + b ^ p := by rw [heq]; exact dvd_pow hpc hp.ne_zero
        have : Fact p.Prime := ⟨hp⟩
        have h0 : ((a ^ p + b ^ p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_sum
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, ZMod.pow_card, ZMod.pow_card] at h0
        exact (ZMod.natCast_eq_zero_iff (a + b) p).mp (by simpa using h0)
      obtain ⟨φ, hmulZ, hdiv1, hdiv2⟩ := odd_prime_cofactor_mod_sq hp hodd (a : ℤ) (b : ℤ)
      have hQ_eq : (Q : ℤ) = φ := by
        have h1 : ((a : ℤ) + b) * (Q : ℤ) = (a : ℤ) ^ p + (b : ℤ) ^ p := by
          have : (a + b) * Q = a ^ p + b ^ p := by rw [hQ_mul, heq]
          exact_mod_cast this
        exact mul_left_cancel₀ (by omega : (a : ℤ) + b ≠ 0) (by linarith)
      have ha_not_p : ¬ p ∣ a := fun h =>
        (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, (Nat.dvd_add_right h).mp hp_ab⟩) hab
      have hp_abZ : (p : ℤ) ∣ (a : ℤ) + b := by exact_mod_cast hp_ab
      have hp_div_Q : p ∣ Q := by
        have h2 : (p : ℤ) ∣ φ := by have := dvd_add (hp_abZ.trans hdiv1) ⟨(a : ℤ) ^ (p - 1), rfl⟩; simpa using this
        rw [← hQ_eq] at h2; exact Int.natCast_dvd_natCast.mp h2
      obtain ⟨B, hB⟩ := hp_div_Q
      have hB_not_p : ¬ p ∣ B := fun hpB => by
        have hp2_Q : (p : ℤ) ^ 2 ∣ φ := by
          rw [← hQ_eq, hB]; obtain ⟨k, rfl⟩ := hpB; exact ⟨(k : ℤ), by push_cast; ring⟩
        obtain ⟨k, hk⟩ : (p : ℤ) ^ 2 ∣ (p : ℤ) * (a : ℤ) ^ (p - 1) := by
          have := dvd_sub hp2_Q (hdiv2 hp_abZ); simpa using this
        have hp_a : (p : ℤ) ∣ (a : ℤ) ^ (p - 1) :=
          ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linear_combination hk)⟩
        exact ha_not_p (hp.dvd_of_dvd_pow (by exact_mod_cast hp_a))
      have hmul' : ((a + b) * p) * B = c ^ p := by rw [hB] at hQ_mul; linarith
      have hcop' : ((a + b) * p).Coprime B := by
        apply Nat.coprime_of_dvd
        intro l hl hl1 hlB
        have hlp : l ≠ p := by intro h; subst h; exact hB_not_p hlB
        have hlab : l ∣ a + b := (hl.dvd_mul.mp hl1).resolve_right
          (fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp h))
        have hl_div_pa : (l : ℤ) ∣ (p : ℤ) * (a : ℤ) ^ (p - 1) := by
          have h1 : (l : ℤ) ∣ φ := by rw [← hQ_eq, hB]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hlB p)
          have h2 : (l : ℤ) ∣ (a : ℤ) + b := by exact_mod_cast hlab
          have := dvd_sub h1 (h2.trans hdiv1); simpa using this
        rcases hl.dvd_mul.mp (show l ∣ p * a ^ (p - 1) by exact_mod_cast hl_div_pa) with hlp' | hlap
        · exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp hlp')
        · have hla : l ∣ a := hl.dvd_of_dvd_pow hlap
          have hlb : l ∣ b := (Nat.dvd_add_right hla).mp hlab
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hlb⟩) hab
      obtain ⟨s, t, hs_eq, ht_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
      have hs_pos : 0 < s := by
        by_contra h; push Not at h; have : s = 0 := by omega
        rw [this, zero_pow hp.ne_zero] at hs_eq
        have : 0 < (a + b) * p := Nat.mul_pos (by omega) hp.pos
        omega
      have hB_gt1 : 1 < B := by
        have hQgt := cofactor_add_gt_p hodd hp5 ha hb hp_ab
        change p < Q at hQgt; rw [hB] at hQgt
        by_contra h; push Not at h
        have : p * B ≤ p * 1 := Nat.mul_le_mul_left p (by omega); omega
      have ht_gt1 : 1 < t := by
        by_contra h; push Not at h
        interval_cases t
        · rw [zero_pow hp.ne_zero] at ht_eq; omega
        · rw [one_pow] at ht_eq; omega
      have hst_cop : s.Coprime t :=
        (Nat.coprime_pow_right_iff (n := p) hp.pos s t).mp
          ((Nat.coprime_pow_left_iff (n := p) hp.pos s (t ^ p)).mp (by rw [← hs_eq, ← ht_eq]; exact hcop'))
      have hs_p : p ∣ s := hp.dvd_of_dvd_pow (by rw [← hs_eq]; exact dvd_mul_left p (a + b))
      have ht_not_p : ¬ p ∣ t := fun h => hB_not_p (by rw [ht_eq]; exact dvd_pow h hp.ne_zero)
      have hl2p : ∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1 := by
        intro l hlp hlt
        have hlne : l ≠ p := by intro h; subst h; exact ht_not_p hlt
        exact two_mul_p_dvd_sub_one_add hp hodd ha hb hab hlp hlne
          (by change l ∣ Q; rw [hB, ht_eq]; exact dvd_mul_of_dvd_right (dvd_pow hlt hp.ne_zero) p)
      exact ⟨s, t, hs_pos, ht_gt1, hst_cop, hs_p, ht_not_p, hl2p, hs_eq, by change Q = p * t ^ p; rw [hB, ht_eq]⟩

private lemma odd_pow_mod4_one_or_three {x : ℤ} {p : ℕ} (hx : ¬ (2 : ℤ) ∣ x) :
    x ^ p % 4 = 1 ∨ x ^ p % 4 = 3 := by
  have hx2 : x % 2 = 1 := by omega
  have hpow : ∀ n : ℕ, x ^ n % 2 = 1 := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, Int.mul_emod, ih, hx2]; decide
  have hxp2 : x ^ p % 2 = 1 := hpow p
  omega

private lemma frey_from_triple {p a b c : ℕ} {A B C : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : A ^ p + B ^ p + C ^ p = 0)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (h2A : (2 : ℤ) ∣ A) (hB4 : B ^ p % 4 = 1)
    (hsq : (A * B * C) ^ 2 = ((a : ℤ) * b * c) ^ 2) :
    ∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2 := by
  set u : ℤ := A ^ p
  set v : ℤ := B ^ p
  set w : ℤ := C ^ p
  have h16u : (16 : ℤ) ∣ u := by
    have : (2 : ℤ) ^ 4 ∣ A ^ p := (pow_dvd_pow_of_dvd h2A 4).trans (pow_dvd_pow A (by omega))
    simpa [u] using this
  obtain ⟨u₀, hu₀⟩ := h16u
  have h4d : (4 : ℤ) ∣ v - u - 1 := by
    apply Int.dvd_of_emod_eq_zero
    rw [hu₀]
    omega
  obtain ⟨d, hd⟩ := h4d
  let e : ℤ := -(u₀ * v)
  have h16e : 16 * e = -(u * v) := by
    dsimp [e]; linear_combination v * hu₀
  let E : WeierstrassCurve ℤ := { a₁ := 1, a₂ := d, a₃ := 0, a₄ := e, a₆ := 0 }
  have hb2 : E.b₂ = v - u := by
    simp only [E, WeierstrassCurve.b₂]; linear_combination -hd
  have hc4 : E.c₄ = u ^ 2 + u * v + v ^ 2 := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₄]
    rw [hb2]
    linear_combination -3 * h16e
  have hc4_w : E.c₄ = w ^ 2 - u * v := by
    linear_combination hc4 + (u + v - w) * hsum
  have hΔ_uvw : 256 * E.Δ = (A * B * C) ^ (2 * p) := by
    have hΔ_raw : 256 * E.Δ = (16 * e) ^ 2 * (E.b₂ ^ 2 - 64 * e) := by
      simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h64e : 64 * e = -4 * (u * v) := by linear_combination 4 * h16e
    rw [hΔ_raw, hb2, h16e, h64e]
    have hpow_abc : (A * B * C) ^ (2 * p) = (u * v * w) ^ 2 := by
      dsimp [u, v, w]; rw [mul_comm 2 p, pow_mul, mul_pow, mul_pow, mul_pow]; ring
    rw [hpow_abc]
    linear_combination (u * v) ^ 2 * (u + v - w) * hsum
  have hΔ : 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) := by
    rw [hΔ_uvw, pow_mul, hsq, ← pow_mul]
  have habc_pos : 0 < ((a : ℤ) * b * c) ^ (2 * p) := by
    positivity
  have hΔ_pos : 0 < E.Δ := by linarith
  have hΔ_ne : E.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hnat : 2 ^ 8 * E.Δ.natAbs = (a * b * c) ^ (2 * p) := by
    have h1 := congrArg Int.natAbs hΔ
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
    simpa [show (256 : ℕ) = 2 ^ 8 by norm_num] using h1
  refine ⟨E, hΔ_pos, hΔ, ?_, ?_, ?_⟩
  · intro l hl hlΔ hlc4
    by_cases hl2 : l = 2
    · subst hl2
      have hu2 : u % 2 = 0 := by rw [hu₀]; omega
      have hv2 : v % 2 = 1 := by omega
      have hc4_odd : E.c₄ % 2 = 1 := by
        rw [hc4]
        have hu2' : u ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, hu2]; decide
        have huv2 : (u * v) % 2 = 0 := by rw [Int.mul_emod, hu2]; simp
        have hv2' : v ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hv2]; decide
        omega
      have := Int.emod_eq_zero_of_dvd hlc4
      omega
    · have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
      have hl_abc : (l : ℤ) ∣ A * B * C :=
        hlZ.dvd_of_dvd_pow (by rw [← hΔ_uvw]; exact dvd_mul_of_dvd_right hlΔ 256)
      rcases hlZ.dvd_or_dvd hl_abc with hlAB | hlC
      · rcases hlZ.dvd_or_dvd hlAB with hlA | hlB
        · have hlu : (l : ℤ) ∣ u := dvd_pow hlA hp.ne_zero
          have hlv2 : (l : ℤ) ∣ v ^ 2 := by
            have hid : v ^ 2 = E.c₄ - u * (u + v) := by linear_combination -hc4
            rw [hid]; exact dvd_sub hlc4 (dvd_mul_of_dvd_left hlu _)
          have hlB : (l : ℤ) ∣ B := hlZ.dvd_of_dvd_pow (hlZ.dvd_of_dvd_pow hlv2)
          exact hlZ.not_isUnit (hAB.isUnit_of_dvd' hlA hlB)
        · have hlv : (l : ℤ) ∣ v := dvd_pow hlB hp.ne_zero
          have hlu2 : (l : ℤ) ∣ u ^ 2 := by
            have hid : u ^ 2 = E.c₄ - v * (u + v) := by linear_combination -hc4
            rw [hid]; exact dvd_sub hlc4 (dvd_mul_of_dvd_left hlv _)
          have hlA : (l : ℤ) ∣ A := hlZ.dvd_of_dvd_pow (hlZ.dvd_of_dvd_pow hlu2)
          exact hlZ.not_isUnit (hAB.isUnit_of_dvd' hlA hlB)
      · have hlw : (l : ℤ) ∣ w := dvd_pow hlC hp.ne_zero
        have hluv : (l : ℤ) ∣ u * v := by
          have hid : u * v = w ^ 2 - E.c₄ := by linear_combination hc4_w
          rw [hid]; exact dvd_sub (dvd_pow hlw (by norm_num)) hlc4
        rcases hlZ.dvd_or_dvd hluv with hlu | hlv
        · exact hlZ.not_isUnit (hAC.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlu) hlC)
        · exact hlZ.not_isUnit (hBC.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlv) hlC)
  · intro l hl hgt2
    have hfac := congrArg (fun n : ℕ => n.factorization l) hnat
    rw [Nat.factorization_mul (by norm_num) hΔ_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega),
      mul_zero, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
    rw [hfac]
    exact dvd_mul_right (2 * p) _
  · have hfac := congrArg (fun n : ℕ => n.factorization 2) hnat
    rw [Nat.factorization_mul (by norm_num) hΔ_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
    have h2_abc : 2 ∣ a * b * c := by
      have h2sq : (2 : ℤ) ∣ ((a : ℤ) * b * c) ^ 2 := by
        rw [← hsq]; exact dvd_pow (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2A B) C) (by norm_num)
      have h2nat : 2 ∣ (a * b * c) ^ 2 := by exact_mod_cast h2sq
      exact Nat.prime_two.dvd_of_dvd_pow h2nat
    have h1le : 1 ≤ (a * b * c).factorization 2 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by positivity)).mp h2_abc
    have hmul : 2 * 5 * 1 ≤ 2 * p * (a * b * c).factorization 2 := by
      have : 2 * 5 ≤ 2 * p := by omega
      nlinarith
    omega

private lemma choose_mod4_one {p a b c : ℕ} {A x y : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : A ^ p + x ^ p + y ^ p = 0)
    (hAx : IsCoprime A x) (hAy : IsCoprime A y) (hxy : IsCoprime x y)
    (h2A : (2 : ℤ) ∣ A) (hsq : (A * x * y) ^ 2 = ((a : ℤ) * b * c) ^ 2) :
    ∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2 := by
  have hx_not2 : ¬ (2 : ℤ) ∣ x := fun hx => Int.prime_two.not_isUnit (hAx.isUnit_of_dvd' h2A hx)
  have hy_not2 : ¬ (2 : ℤ) ∣ y := fun hy => Int.prime_two.not_isUnit (hAy.isUnit_of_dvd' h2A hy)
  have h4A : (4 : ℤ) ∣ A ^ p := (pow_dvd_pow_of_dvd h2A 2).trans (pow_dvd_pow A (by omega))
  have h4xy : (4 : ℤ) ∣ x ^ p + y ^ p := by
    have : x ^ p + y ^ p = -(A ^ p) := by linear_combination hsum
    rw [this]; exact dvd_neg.mpr h4A
  have h4mod : (x ^ p + y ^ p) % 4 = 0 := Int.emod_eq_zero_of_dvd h4xy
  rcases odd_pow_mod4_one_or_three (p := p) hx_not2 with hx1 | hx3
  · exact frey_from_triple hp hp5 ha hb hc hsum hAx hAy hxy h2A hx1 hsq
  · have hy1 : y ^ p % 4 = 1 := by
      rcases odd_pow_mod4_one_or_three (p := p) hy_not2 with hy1 | hy3
      · exact hy1
      · omega
    exact frey_from_triple hp hp5 ha hb hc (by linear_combination hsum) hAy hAx hxy.symm h2A hy1
      (by linear_combination hsq)

private lemma frey_hellegouarch_flt {p a b c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b)
    (hac : a.Coprime c) (hbc : b.Coprime c) (heq : a ^ p + b ^ p = c ^ p) :
    ∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have heqZ : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by exact_mod_cast heq
  have hsumZ : (a : ℤ) ^ p + (b : ℤ) ^ p + (-(c : ℤ)) ^ p = 0 := by
    rw [hodd.neg_pow]; linear_combination heqZ
  have habZ : IsCoprime (a : ℤ) (b : ℤ) := hab.isCoprime
  have hacZ : IsCoprime (a : ℤ) (-(c : ℤ)) := hac.isCoprime.neg_right
  have hbcZ : IsCoprime (b : ℤ) (-(c : ℤ)) := hbc.isCoprime.neg_right
  rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
  · exact choose_mod4_one hp hp5 ha hb hc hsumZ habZ hacZ hbcZ
      (by exact_mod_cast Nat.dvd_of_mod_eq_zero ha2) (by ring)
  · rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
    · exact choose_mod4_one hp hp5 ha hb hc (by linear_combination hsumZ) habZ.symm hbcZ hacZ
        (by exact_mod_cast Nat.dvd_of_mod_eq_zero hb2) (by ring)
    · have hc2 : 2 ∣ c := by
        have hsum_even : (a ^ p + b ^ p) % 2 = 0 := by
          rw [Nat.add_mod, Nat.pow_mod a, ha2, one_pow, Nat.pow_mod b, hb2, one_pow]; decide
        rw [heq] at hsum_even
        exact Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hsum_even)
      exact choose_mod4_one hp hp5 ha hb hc (by linear_combination hsumZ) hacZ.symm hbcZ.symm habZ
        (dvd_neg.mpr (by exact_mod_cast hc2)) (by ring)

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p a b c hp hp5 ha hb hc hab hpdiv heq
  obtain ⟨hcop, _, hsc⟩ := master p a b c hp hp5 ha hb hc hab heq
  exact ⟨hcop, frey_hellegouarch_flt hp hp5 ha hb hc hab hcop.1 hcop.2.1 heq, hsc hpdiv⟩
