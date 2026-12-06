import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H1`: 2-adic/mod-16 obstructions and `p`-th cyclotomic descent

Proves pairwise coprimality, `u ≠ v`, `2 ≤ w`, `Even w → 8 ∣ u + v` (for `r = 3`),
`Even w → 16 ∣ u + v`, `Even u → v % 16 = 1`, `Even v → u % 16 = 1` (for `r = 4`),
and the full unramified/ramified `p`-th cyclotomic cofactor descent with `v_p(Q) = 1`,
`1 < b`, `b` odd, and `2 * p ∣ q - 1` for every prime `q ∣ b`.
-/

namespace BealDMR3H3Aux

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

/-- First-order Taylor remainder modulo `s ^ 2`. -/
lemma sq_dvd_sub_pow_add_linear (x s : ℤ) :
    ∀ k : ℕ, s ^ 2 ∣ (x - s) ^ (k + 1) - x ^ (k + 1) + ((k : ℤ) + 1) * s * x ^ k
  | 0 => ⟨0, by ring⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := sq_dvd_sub_pow_add_linear x s k
    refine ⟨((k : ℤ) + 1) * x ^ k + (x - s) * c, ?_⟩
    have hstep : (x - s) ^ (k + 1) = x ^ (k + 1) - ((k : ℤ) + 1) * s * x ^ k + s ^ 2 * c := by
      linarith
    have hpow : (x - s) ^ (k + 1 + 1) = (x - s) * (x - s) ^ (k + 1) := by rw [pow_succ']
    rw [hpow, hstep]
    push_cast
    ring

/-- Integer cyclotomic cofactor `φ = (x^p + y^p) / (x + y)` for an odd prime `p`, together with
`x + y ∣ φ - p * x ^ (p - 1)` and, when `p ∣ x + y`, `p ^ 2 ∣ φ - p * x ^ (p - 1)`. -/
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
    rw [hφ]
    linear_combination h
  have hdiv1 : (x + y) ∣ φ - (p : ℤ) * x ^ (p - 1) := by
    have hsum : φ - (p : ℤ) * x ^ (p - 1) =
        ∑ j ∈ Finset.range p, x ^ (p - 1 - j) * ((-y) ^ j - x ^ j) := by
      have h1 : (p : ℤ) * x ^ (p - 1) = ∑ _j ∈ Finset.range p, x ^ (p - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < p := Finset.mem_range.mp hj
      have hpow : x ^ (p - 1) = x ^ (p - 1 - j) * x ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_sub]
    rw [hsum]
    apply Finset.dvd_sum
    intro j _
    have h1 : (-y) - x ∣ (-y) ^ j - x ^ j := sub_dvd_pow_sub_pow _ _ _
    have h2 : x + y ∣ (-y) - x := ⟨-1, by ring⟩
    exact dvd_mul_of_dvd_right (h2.trans h1) _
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
          have hexp : x ^ (p - 1 - (m + 1)) * x ^ m = x ^ (p - 2) := by
            rw [← pow_add]; congr 1; omega
          push_cast
          calc x ^ (p - 1 - (m + 1)) *
                ((x - s) ^ (m + 1) - x ^ (m + 1) + ((m : ℤ) + 1) * s * x ^ m)
              = x ^ (p - 1 - (m + 1)) * ((x - s) ^ (m + 1) - x ^ (m + 1)) +
                  ((m : ℤ) + 1) * s * (x ^ (p - 1 - (m + 1)) * x ^ m) := by ring
            _ = x ^ (p - 1 - (m + 1)) * ((x - s) ^ (m + 1) - x ^ (m + 1)) +
                  ((m : ℤ) + 1) * s * x ^ (p - 2) := by rw [hexp]
        rw [← hmul_term]
        exact hp2_s2.trans (dvd_mul_of_dvd_right hbase _)
    have hsplit : ∑ j ∈ Finset.range p,
        (x ^ (p - 1 - j) * ((x - s) ^ j - x ^ j) + (j : ℤ) * s * x ^ (p - 2)) =
        (φ - (p : ℤ) * x ^ (p - 1)) +
          (∑ j ∈ Finset.range p, (j : ℤ)) * (s * x ^ (p - 2)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · have h1 : (p : ℤ) * x ^ (p - 1) = ∑ _j ∈ Finset.range p, x ^ (p - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [φ]
        rw [h1, ← Finset.sum_sub_distrib, hy_eq]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < p := Finset.mem_range.mp hj
        have hpow : x ^ (p - 1) = x ^ (p - 1 - j) * x ^ j := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, ← mul_sub]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    have htri : (p : ℤ) ∣ ∑ j ∈ Finset.range p, (j : ℤ) := by
      have hnat : ∑ j ∈ Finset.range p, j = p * (p - 1) / 2 := Finset.sum_range_id p
      have h2_div : 2 ∣ p - 1 := by
        obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
      obtain ⟨k, hk⟩ := h2_div
      have hnat' : ∑ j ∈ Finset.range p, j = p * k := by
        rw [hnat, hk, show p * (2 * k) = 2 * (p * k) by ring, Nat.mul_div_cancel_left _ (by decide)]
      have hcast : (∑ j ∈ Finset.range p, (j : ℤ)) = ((∑ j ∈ Finset.range p, j : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, hnat']; push_cast; exact ⟨k, rfl⟩
    have hlin_div : (p : ℤ) ^ 2 ∣ (∑ j ∈ Finset.range p, (j : ℤ)) * (s * x ^ (p - 2)) := by
      obtain ⟨a, ha⟩ := htri
      obtain ⟨b, hb⟩ := hps
      refine ⟨a * b * x ^ (p - 2), ?_⟩
      rw [ha, show s = (p : ℤ) * b from hb]; ring
    rw [hsplit] at hsum_term
    exact (dvd_add_left hlin_div).mp hsum_term
  exact ⟨φ, hmul, hdiv1, hdiv2⟩

lemma odd_pow_int_mod2 {z : ℤ} (hz : z % 2 = 1) (n : ℕ) : z ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Int.mul_emod, ih, hz]; decide

/-- For coprime `u, v` and odd prime `p`, `(u ^ p + v ^ p) / (u + v)` is odd. -/
lemma cyclotomic_cofactor_odd {p u v : ℕ} (hp : p.Prime) (hodd : Odd p) (huv : u.Coprime v) :
    ((u ^ p + v ^ p) / (u + v)) % 2 = 1 := by
  have hd : u + v ∣ u ^ p + v ^ p := hodd.nat_add_dvd_pow_add_pow u v
  have huv_pos : 0 < u + v := by
    by_contra h; push Not at h
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    rw [hu0, hv0] at huv; simp at huv
  let Q := (u ^ p + v ^ p) / (u + v)
  have hQ_mul : (u + v) * Q = u ^ p + v ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hQ_eq : (Q : ℤ) = ∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j := by
    have hmulZ : ((u : ℤ) + v) * (Q : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by exact_mod_cast hQ_mul
    have hgeom := geom_sum₂_mul (-(v : ℤ)) (u : ℤ) p
    rw [Odd.neg_pow hodd (v : ℤ)] at hgeom
    have hmulZ2 : ((u : ℤ) + v) *
        (∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) =
        (u : ℤ) ^ p + (v : ℤ) ^ p := by
      have hcomm : (∑ j ∈ Finset.range p, (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) =
          ∑ j ∈ Finset.range p, (-(v : ℤ)) ^ j * (u : ℤ) ^ (p - 1 - j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; linear_combination -hgeom
    exact mul_left_cancel₀ (by omega : (u : ℤ) + v ≠ 0) (by linarith)
  have hQ_mod2 : (Q : ℤ) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero hu2, Nat.dvd_of_mod_eq_zero hv2⟩) huv
    · have hu_even : (2 : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hu2)
      have hv_odd : (v : ℤ) % 2 = 1 := by exact_mod_cast hv2
      have hsum_mod : (Q : ℤ) % 2 = ((-(v : ℤ)) ^ (p - 1)) % 2 := by
        rw [hQ_eq]
        have hsplit := Finset.sum_range_succ (fun j => (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) (p - 1)
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
        rw [hp1] at hsplit
        rw [hsplit]
        have hfirst_even : (2 : ℤ) ∣ ∑ j ∈ Finset.range (p - 1),
            (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j := by
          apply Finset.dvd_sum
          intro j hj
          have hj' : j < p - 1 := Finset.mem_range.mp hj
          exact dvd_mul_of_dvd_left (dvd_pow hu_even (by omega)) _
        obtain ⟨k, hk⟩ := hfirst_even
        rw [hk, show p - 1 - (p - 1) = 0 by omega, pow_zero, one_mul]
        omega
      rw [hsum_mod]
      have hnegv : (-(v : ℤ)) % 2 = 1 := by omega
      exact odd_pow_int_mod2 hnegv (p - 1)
    · have hv_even : (2 : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hv2)
      have hu_odd : (u : ℤ) % 2 = 1 := by exact_mod_cast hu2
      have hsum_mod : (Q : ℤ) % 2 = ((u : ℤ) ^ (p - 1)) % 2 := by
        rw [hQ_eq]
        have hsplit := Finset.sum_range_succ' (fun j => (u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) (p - 1)
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
        rw [hp1] at hsplit
        rw [hsplit]
        have hrest_even : (2 : ℤ) ∣ ∑ j ∈ Finset.range (p - 1),
            (u : ℤ) ^ (p - 1 - (j + 1)) * (-(v : ℤ)) ^ (j + 1) := by
          apply Finset.dvd_sum
          intro j _
          exact dvd_mul_of_dvd_right (dvd_pow (dvd_neg.mpr hv_even) (Nat.succ_ne_zero j)) _
        obtain ⟨k, hk⟩ := hrest_even
        rw [hk, Nat.sub_zero, pow_zero, mul_one]
        omega
      rw [hsum_mod]
      exact odd_pow_int_mod2 hu_odd (p - 1)
    · have h2Q : (2 : ℤ) ∣ (Q : ℤ) - (p : ℤ) := by
        rw [hQ_eq]
        have h1 : (p : ℤ) = ∑ _j ∈ Finset.range p, (1 : ℤ) := by simp
        rw [h1, ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro j _
        have hu_odd : (u : ℤ) % 2 = 1 := by exact_mod_cast hu2
        have hnv_odd : (-(v : ℤ)) % 2 = 1 := by
          have : (v : ℤ) % 2 = 1 := by exact_mod_cast hv2
          omega
        have hup : (u : ℤ) ^ (p - 1 - j) % 2 = 1 := odd_pow_int_mod2 hu_odd (p - 1 - j)
        have hvp : (-(v : ℤ)) ^ j % 2 = 1 := odd_pow_int_mod2 hnv_odd j
        have hprod : ((u : ℤ) ^ (p - 1 - j) * (-(v : ℤ)) ^ j) % 2 = 1 := by
          rw [Int.mul_emod, hup, hvp]; decide
        omega
      obtain ⟨k, hk⟩ := h2Q
      have hp_odd : (p : ℤ) % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
      omega
  exact_mod_cast hQ_mod2

/-- Every prime divisor `q ≠ p` of `(u ^ p + v ^ p) / (u + v)` satisfies `2 * p ∣ q - 1`. -/
lemma two_mul_p_dvd_sub_one_of_dvd_cofactor {p u v q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (huv : u.Coprime v) (hq : q.Prime) (hqp : q ≠ p)
    (hdvd : q ∣ (u ^ p + v ^ p) / (u + v)) : 2 * p ∣ q - 1 := by
  have hQ_odd : ((u ^ p + v ^ p) / (u + v)) % 2 = 1 := cyclotomic_cofactor_odd hp hodd huv
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hd : u + v ∣ u ^ p + v ^ p := hodd.nat_add_dvd_pow_add_pow u v
  have hQ_mul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hq_not_uv : ¬ q ∣ u + v := by
    intro hquv
    obtain ⟨φ, hmulZ, hdiv1, _⟩ := odd_prime_cofactor_mod_sq hp hodd (u : ℤ) (v : ℤ)
    have huv_pos : 0 < u + v := by
      by_contra h; push Not at h
      have hu0 : u = 0 := by omega
      have hv0 : v = 0 := by omega
      rw [hu0, hv0] at huv; simp at huv
    have hQ_eq : (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) = φ := by
      have h1 : ((u : ℤ) + v) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
        exact_mod_cast hQ_mul
      exact mul_left_cancel₀ (by omega : (u : ℤ) + v ≠ 0) (by linarith)
    have hq_div_φ : (q : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hdvd
    have hq_div_uv : (q : ℤ) ∣ (u : ℤ) + v := by exact_mod_cast hquv
    have hq_div_diff : (q : ℤ) ∣ φ - (p : ℤ) * (u : ℤ) ^ (p - 1) := hq_div_uv.trans hdiv1
    have hq_div_pu : (q : ℤ) ∣ (p : ℤ) * (u : ℤ) ^ (p - 1) := by
      have := dvd_sub hq_div_φ hq_div_diff; simpa using this
    have hq_div_pu_N : q ∣ p * u ^ (p - 1) := by exact_mod_cast hq_div_pu
    rcases hq.dvd_mul.mp hq_div_pu_N with hqp' | hqup
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')
    · have hqu : q ∣ u := hq.dvd_of_dvd_pow hqup
      have hqv : q ∣ v := (Nat.dvd_add_right hqu).mp hquv
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqu, hqv⟩) huv
  have hq_sum : q ∣ u ^ p + v ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd (u + v)
  have hqv : ¬ q ∣ v := by
    intro h1
    have hqup : q ∣ u ^ p := (Nat.dvd_add_left (dvd_pow h1 hp.ne_zero)).mp hq_sum
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq.dvd_of_dvd_pow hqup, h1⟩) huv
  have : Fact q.Prime := ⟨hq⟩
  have hv0 : (v : ZMod q) ≠ 0 := fun h => hqv ((ZMod.natCast_eq_zero_iff v q).mp h)
  have hZ : (u : ZMod q) ^ p + (v : ZMod q) ^ p = 0 := by
    have h0 : ((u ^ p + v ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_sum
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  let y : ZMod q := -((u : ZMod q) * (v : ZMod q)⁻¹)
  have hyp : y ^ p = 1 := by
    dsimp [y]
    rw [Odd.neg_pow hodd, mul_pow, inv_pow]
    have hup : (u : ZMod q) ^ p = -((v : ZMod q) ^ p) := eq_neg_of_add_eq_zero_left hZ
    rw [hup, neg_mul, neg_neg, mul_inv_cancel₀ (pow_ne_zero p hv0)]
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at hyp; exact zero_ne_one hyp
  have hy1 : y ≠ 1 := by
    intro h1
    have huv0 : (u : ZMod q) + (v : ZMod q) = 0 := by
      have h2 : -((u : ZMod q) * (v : ZMod q)⁻¹) * (v : ZMod q) = 1 * (v : ZMod q) := by rw [← h1]
      rw [neg_mul, inv_mul_cancel_right₀ hv0, one_mul] at h2
      linear_combination -h2
    have huv_dvd : q ∣ u + v := (ZMod.natCast_eq_zero_iff (u + v) q).mp (by simpa using huv0)
    exact hq_not_uv huv_dvd
  let uy : (ZMod q)ˣ := Units.mk0 y hy0
  have huyp : uy ^ p = 1 := by ext; simpa [uy] using hyp
  have huy1 : uy ≠ 1 := fun h => hy1 (congrArg Units.val h)
  have hord_dvd : orderOf uy ∣ p := orderOf_dvd_of_pow_eq_one huyp
  have hord_ne1 : orderOf uy ≠ 1 := fun h => huy1 (orderOf_eq_one_iff.mp h)
  have hordp : orderOf uy = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hp_dvd : p ∣ q - 1 := by rw [← ZMod.card_units q, ← hordp]; exact orderOf_dvd_card
  have h2_dvd : 2 ∣ q - 1 := by
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hq2' := hq.two_le
    omega
  exact (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

lemma mod_sixteen_eq_one_of_odd_pow_eq_one {p v : ℕ} (hodd : Odd p) (hv_odd : v % 2 = 1)
    (hvp : v ^ p % 16 = 1) : v % 16 = 1 := by
  have hv4 : v ^ 4 % 16 = 1 := by
    have : v % 16 = 1 ∨ v % 16 = 3 ∨ v % 16 = 5 ∨ v % 16 = 7 ∨
        v % 16 = 9 ∨ v % 16 = 11 ∨ v % 16 = 13 ∨ v % 16 = 15 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hdiv : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
  have hred : v ^ p % 16 = v ^ (p % 4) % 16 := by
    rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (v ^ 4), hv4, one_pow]
    simp
  rw [hred] at hvp
  rcases hp4 with h1 | h3
  · rw [h1, pow_one] at hvp; exact hvp
  · rw [h3] at hvp
    have hlt : v % 16 < 16 := Nat.mod_lt v (by decide)
    rw [Nat.pow_mod] at hvp
    generalize v % 16 = m at hlt hvp
    interval_cases m <;> norm_num at hvp <;> rfl

lemma cofactor_gt_p {p u v : ℕ} (hodd : Odd p) (hp5 : 5 ≤ p) (hu : 0 < u) (hv : 0 < v)
    (hne : u ≠ v) (hpu : p ∣ u + v) : p < (u ^ p + v ^ p) / (u + v) := by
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
    have h3 : 2 * p < (max u v) ^ (p - 1) := lt_of_lt_of_le h1 h2
    have h4 : (max u v) ^ p = (max u v) ^ (p - 1) * max u v := by
      rw [← pow_succ]; congr 1; omega
    rw [h4]
    exact Nat.mul_lt_mul_of_pos_right h3 (by omega)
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

end BealDMR3H3Aux

open BealDMR3H3Aux in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1.H1 := by
  intro p r u v w hp hp5 hr hu hv huv heq
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> omega
  have hr3 : 3 ≤ r := by rcases hr with rfl | rfl <;> omega
  have hcop_uw : u.Coprime w := by
    apply Nat.coprime_of_dvd
    intro l hl hlu hlw
    have hlw' : l ∣ u ^ p + v ^ p := by rw [heq]; exact dvd_pow hlw hr0
    have hlvp : l ∣ v ^ p := (Nat.dvd_add_right (dvd_pow hlu hp.ne_zero)).mp hlw'
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlu, hl.dvd_of_dvd_pow hlvp⟩) huv
  have hcop_vw : v.Coprime w := by
    apply Nat.coprime_of_dvd
    intro l hl hlv hlw
    have hlw' : l ∣ u ^ p + v ^ p := by rw [heq]; exact dvd_pow hlw hr0
    have hlup : l ∣ u ^ p := (Nat.dvd_add_left (dvd_pow hlv hp.ne_zero)).mp hlw'
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hl.dvd_of_dvd_pow hlup, hlv⟩) huv
  have huv_ne : u ≠ v := by
    intro h; subst h
    have hu1 : u = 1 := by have := huv.gcd_eq_one; simp at this; exact this
    subst hu1
    have h2 : w ^ r = 2 := by simpa using heq.symm
    by_cases hw1 : w ≤ 1
    · interval_cases w
      · rw [zero_pow hr0] at h2; omega
      · rw [one_pow] at h2; omega
    · have h2le : 2 ≤ w := by omega
      have hpow : 2 ^ 3 ≤ w ^ r :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hr3).trans (Nat.pow_le_pow_left h2le r)
      omega
  have hw2 : 2 ≤ w := by
    by_contra h; push Not at h
    interval_cases w
    · rw [zero_pow hr0] at heq
      have : 0 < u ^ p + v ^ p := by positivity
      omega
    · rw [one_pow] at heq
      have h1 : 1 ≤ u ^ p := Nat.one_le_pow p u hu
      have h2 : 1 ≤ v ^ p := Nat.one_le_pow p v hv
      omega
  have hd : u + v ∣ u ^ p + v ^ p := hodd.nat_add_dvd_pow_add_pow u v
  let Q := (u ^ p + v ^ p) / (u + v)
  have hQ_mul : (u + v) * Q = w ^ r := by
    rw [← heq, mul_comm]; exact Nat.div_mul_cancel hd
  have hQ_odd : Q % 2 = 1 := cyclotomic_cofactor_odd hp hodd huv
  have hmod3 : r = 3 → Even w → 8 ∣ u + v := by
    intro hr_eq hwe; subst hr_eq
    obtain ⟨w0, rfl⟩ := hwe
    have h8 : 8 ∣ (u + v) * Q := by rw [hQ_mul]; exact ⟨w0 ^ 3, by ring⟩
    have hcop8 : Nat.Coprime 8 Q := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ_odd)).pow_left 3
    exact hcop8.dvd_of_dvd_mul_right h8
  have hmod4 : r = 4 → (Even w → 16 ∣ u + v) ∧ (Even u → v % 16 = 1) ∧ (Even v → u % 16 = 1) := by
    intro hr_eq; subst hr_eq
    refine ⟨?_, ?_, ?_⟩
    · intro hwe
      obtain ⟨w0, rfl⟩ := hwe
      have h16 : 16 ∣ (u + v) * Q := by rw [hQ_mul]; exact ⟨w0 ^ 4, by ring⟩
      have hcop16 : Nat.Coprime 16 Q := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
        exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ_odd)).pow_left 4
      exact hcop16.dvd_of_dvd_mul_right h16
    · intro hue
      obtain ⟨u0, rfl⟩ := hue
      have hv_odd : v % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
        · exfalso
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨2, Nat.prime_two, ⟨u0, by omega⟩, Nat.dvd_of_mod_eq_zero h0⟩) huv
        · exact h1
      have h16u : 16 ∣ (u0 + u0) ^ p := by
        have h2u : 2 ∣ u0 + u0 := ⟨u0, by omega⟩
        exact dvd_trans (by decide : 16 ∣ 2 ^ 4)
          ((Nat.pow_dvd_pow 2 (by omega : 4 ≤ p)).trans (pow_dvd_pow_of_dvd h2u p))
      have hw_odd : w % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
        · exfalso
          have h1 : (u0 + u0) ^ p % 2 = 0 := by
            have : 2 ∣ (u0 + u0) ^ p := dvd_trans (by decide : 2 ∣ 16) h16u
            exact Nat.mod_eq_zero_of_dvd this
          have h2 : v ^ p % 2 = 1 := by rw [Nat.pow_mod, hv_odd, one_pow]; decide
          have h3 : w ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hw4_16 : w ^ 4 % 16 = 1 := by
        have : w % 16 = 1 ∨ w % 16 = 3 ∨ w % 16 = 5 ∨ w % 16 = 7 ∨
            w % 16 = 9 ∨ w % 16 = 11 ∨ w % 16 = 13 ∨ w % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
      have hvp16 : v ^ p % 16 = 1 := by
        have hu16 : (u0 + u0) ^ p % 16 = 0 := Nat.mod_eq_zero_of_dvd h16u
        omega
      exact mod_sixteen_eq_one_of_odd_pow_eq_one hodd hv_odd hvp16
    · intro hve
      obtain ⟨v0, rfl⟩ := hve
      have hu_odd : u % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
        · exfalso
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero h0, ⟨v0, by omega⟩⟩) huv
        · exact h1
      have h16v : 16 ∣ (v0 + v0) ^ p := by
        have h2v : 2 ∣ v0 + v0 := ⟨v0, by omega⟩
        exact dvd_trans (by decide : 16 ∣ 2 ^ 4)
          ((Nat.pow_dvd_pow 2 (by omega : 4 ≤ p)).trans (pow_dvd_pow_of_dvd h2v p))
      have hw_odd : w % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
        · exfalso
          have h1 : (v0 + v0) ^ p % 2 = 0 := by
            have : 2 ∣ (v0 + v0) ^ p := dvd_trans (by decide : 2 ∣ 16) h16v
            exact Nat.mod_eq_zero_of_dvd this
          have h2 : u ^ p % 2 = 1 := by rw [Nat.pow_mod, hu_odd, one_pow]; decide
          have h3 : w ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hw4_16 : w ^ 4 % 16 = 1 := by
        have : w % 16 = 1 ∨ w % 16 = 3 ∨ w % 16 = 5 ∨ w % 16 = 7 ∨
            w % 16 = 9 ∨ w % 16 = 11 ∨ w % 16 = 13 ∨ w % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
      have hup16 : u ^ p % 16 = 1 := by
        have hv16 : (v0 + v0) ^ p % 16 = 0 := Nat.mod_eq_zero_of_dvd h16v
        omega
      exact mod_sixteen_eq_one_of_odd_pow_eq_one hodd hu_odd hup16
  refine ⟨⟨hcop_uw, hcop_vw, huv_ne, hw2⟩, hmod3, hmod4, ?_⟩
  obtain ⟨φ, hmulZ, hdiv1, hdiv2⟩ := odd_prime_cofactor_mod_sq hp hodd (u : ℤ) (v : ℤ)
  have hQ_eq_φ : (Q : ℤ) = φ := by
    have h1 : ((u : ℤ) + v) * (Q : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
      have : (u + v) * Q = u ^ p + v ^ p := by rw [hQ_mul, heq]
      exact_mod_cast this
    exact mul_left_cancel₀ (by omega : (u : ℤ) + v ≠ 0) (by linarith)
  have hcommon : ∀ {l : ℕ}, l.Prime → l ∣ u + v → l ∣ Q → l = p := by
    intro l hl hl1 hl2
    have hl_div_φ : (l : ℤ) ∣ φ := by rw [← hQ_eq_φ]; exact Int.natCast_dvd_natCast.mpr hl2
    have hl_div_uv : (l : ℤ) ∣ (u : ℤ) + v := by exact_mod_cast hl1
    have hl_div_pu : (l : ℤ) ∣ (p : ℤ) * (u : ℤ) ^ (p - 1) := by
      have := dvd_sub hl_div_φ (hl_div_uv.trans hdiv1); simpa using this
    have hl_div_pu_N : l ∣ p * u ^ (p - 1) := by exact_mod_cast hl_div_pu
    rcases hl.dvd_mul.mp hl_div_pu_N with hlp | hlup
    · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
    · exfalso
      have hlu : l ∣ u := hl.dvd_of_dvd_pow hlup
      have hlv : l ∣ v := (Nat.dvd_add_right hlu).mp hl1
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlu, hlv⟩) huv
  by_cases hpu : p ∣ u + v
  · right
    have hu_not_p : ¬ p ∣ u := by
      intro h; have h' := (Nat.dvd_add_right h).mp hpu
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, h'⟩) huv
    have hp_div_Q : p ∣ Q := by
      have hp_uvZ : (p : ℤ) ∣ (u : ℤ) + v := by exact_mod_cast hpu
      have h1 : (p : ℤ) ∣ φ - (p : ℤ) * (u : ℤ) ^ (p - 1) := hp_uvZ.trans hdiv1
      have h2 : (p : ℤ) ∣ φ := by
        have := dvd_add h1 ⟨(u : ℤ) ^ (p - 1), rfl⟩; simpa using this
      rw [← hQ_eq_φ] at h2
      exact Int.natCast_dvd_natCast.mp h2
    obtain ⟨B, hB⟩ := hp_div_Q
    have hB_not_p : ¬ p ∣ B := by
      intro hpB
      have hp2_Q : (p : ℤ) ^ 2 ∣ φ := by
        rw [← hQ_eq_φ, hB]
        obtain ⟨k, rfl⟩ := hpB
        exact ⟨(k : ℤ), by push_cast; ring⟩
      have hp2_diff : (p : ℤ) ^ 2 ∣ φ - (p : ℤ) * (u : ℤ) ^ (p - 1) :=
        hdiv2 (by exact_mod_cast hpu)
      have hp2_pu : (p : ℤ) ^ 2 ∣ (p : ℤ) * (u : ℤ) ^ (p - 1) := by
        have := dvd_sub hp2_Q hp2_diff; simpa using this
      obtain ⟨k, hk⟩ := hp2_pu
      have hp_u : (p : ℤ) ∣ (u : ℤ) ^ (p - 1) :=
        ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linear_combination hk)⟩
      have hp_uN : p ∣ u ^ (p - 1) := by exact_mod_cast hp_u
      exact hu_not_p (hp.dvd_of_dvd_pow hp_uN)
    have hmul' : ((u + v) * p) * B = w ^ r := by rw [hB] at hQ_mul; linarith
    have hcop' : ((u + v) * p).Coprime B := by
      apply Nat.coprime_of_dvd
      intro l hl hl1 hlB
      have hlp : l ≠ p := by intro h; subst h; exact hB_not_p hlB
      have hlu : l ∣ u + v := (hl.dvd_mul.mp hl1).resolve_right
        (fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp h))
      exact hlp (hcommon hl hlu (by rw [hB]; exact dvd_mul_of_dvd_right hlB p))
    obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
    have ha_pos : 0 < a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      rw [this, zero_pow hr0] at ha_eq
      have : 0 < (u + v) * p := Nat.mul_pos (by omega) hp.pos
      omega
    have hB_gt1 : 1 < B := by
      have hQgt := cofactor_gt_p hodd hp5 hu hv huv_ne hpu
      change p < Q at hQgt
      rw [hB] at hQgt
      nlinarith [hp.pos]
    have hb_gt1 : 1 < b := by
      by_contra h; push Not at h
      interval_cases b
      · rw [zero_pow hr0] at hb_eq; omega
      · rw [one_pow] at hb_eq; omega
    have hab_cop : a.Coprime b :=
      (Nat.coprime_pow_right_iff (n := r) (by omega) a b).mp
        ((Nat.coprime_pow_left_iff (n := r) (by omega) a (b ^ r)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
    have ha_p : p ∣ a := hp.dvd_of_dvd_pow (by rw [← ha_eq]; exact dvd_mul_left p (u + v))
    have hb_not_p : ¬ p ∣ b := fun h => hB_not_p (by rw [hb_eq]; exact dvd_pow h hr0)
    have hb_odd : b % 2 = 1 := by
      have hB_odd : B % 2 = 1 := by
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hodd
        rw [hB, Nat.mul_mod, hp_odd] at hQ_odd; omega
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exfalso; have : B % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0, zero_pow hr0]; rfl
        omega
      · exact h1
    have hq2p : ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1 := by
      intro q hqp hqb
      have hqne : q ≠ p := by intro h; subst h; exact hb_not_p hqb
      have hqQ : q ∣ (u ^ p + v ^ p) / (u + v) := by
        change q ∣ Q; rw [hB, hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqb hr0) p
      exact two_mul_p_dvd_sub_one_of_dvd_cofactor hp hodd huv hqp hqne hqQ
    exact ⟨hpu, a, b, ha_pos, hb_gt1, hab_cop, ha_p, hb_not_p, hb_odd, hq2p, ha_eq,
      by change Q = p * b ^ r; rw [hB, hb_eq]⟩
  · left
    have hcop' : (u + v).Coprime Q := by
      apply Nat.coprime_of_dvd
      intro l hl hl1 hl2
      have hlp := hcommon hl hl1 hl2
      subst hlp; exact hpu hl1
    obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hQ_mul
    have ha_pos : 0 < a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      rw [this, zero_pow hr0] at ha_eq; omega
    have hQ_gt1 : 1 < Q := by
      have hsum_gt : u + v < u ^ p + v ^ p := by
        have hmax : 2 ≤ max u v := by omega
        have hlt_max : max u v < (max u v) ^ p := by
          have h2p : 2 ^ 1 < 2 ^ p := Nat.pow_lt_pow_right (by decide) (by omega)
          have h1 : max u v * 1 < max u v * (max u v) ^ (p - 1) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by omega)
            have : 2 ^ (p - 1) ≤ (max u v) ^ (p - 1) := Nat.pow_le_pow_left hmax (p - 1)
            have : 1 < 2 ^ (p - 1) := by
              calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have h2 : max u v * (max u v) ^ (p - 1) = (max u v) ^ p := by
            rw [← pow_succ']; congr 1; omega
          linarith
        rcases le_total u v with h | h
        · rw [max_eq_right h] at hlt_max
          have hu_le : u ≤ u ^ p := Nat.le_self_pow hp.ne_zero u
          omega
        · rw [max_eq_left h] at hlt_max
          have hv_le : v ≤ v ^ p := Nat.le_self_pow hp.ne_zero v
          omega
      have hmul' : (u + v) * Q = u ^ p + v ^ p := by rw [hQ_mul, heq]
      nlinarith
    have hb_gt1 : 1 < b := by
      by_contra h; push Not at h
      interval_cases b
      · rw [zero_pow hr0] at hb_eq; omega
      · rw [one_pow] at hb_eq; omega
    have hab_cop : a.Coprime b :=
      (Nat.coprime_pow_right_iff (n := r) (by omega) a b).mp
        ((Nat.coprime_pow_left_iff (n := r) (by omega) a (b ^ r)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
    have ha_not_p : ¬ p ∣ a := fun h => hpu (by rw [ha_eq]; exact dvd_pow h hr0)
    have hb_not_p : ¬ p ∣ b := by
      intro hpb
      have hpQ : p ∣ Q := by rw [hb_eq]; exact dvd_pow hpb hr0
      have hp_uv_dvd : p ∣ u + v := by
        have hmul_p : p ∣ w ^ r := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hpQ (u + v)
        -- wait: p ∣ Q with ¬ p ∣ u + v is actually impossible by Fermat's Little Theorem!
        have hp_sum : p ∣ u ^ p + v ^ p := by rw [heq]; exact hmul_p
        have : Fact p.Prime := ⟨hp⟩
        have hZ : (u : ZMod p) ^ p + (v : ZMod p) ^ p = 0 := by
          have h0 : ((u ^ p + v ^ p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_sum
          simpa [Nat.cast_add, Nat.cast_pow] using h0
        rw [ZMod.pow_card, ZMod.pow_card] at hZ
        exact (ZMod.natCast_eq_zero_iff (u + v) p).mp (by simpa using hZ)
      exact hpu hp_uv_dvd
    have hb_odd : b % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exfalso; have : Q % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0, zero_pow hr0]; rfl
        omega
      · exact h1
    have hq2p : ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1 := by
      intro q hqp hqb
      have hqne : q ≠ p := by intro h; subst h; exact hb_not_p hqb
      have hqQ : q ∣ (u ^ p + v ^ p) / (u + v) := by
        change q ∣ Q; rw [hb_eq]; exact dvd_pow hqb hr0
      exact two_mul_p_dvd_sub_one_of_dvd_cofactor hp hodd huv hqp hqne hqQ
    exact ⟨hpu, a, b, ha_pos, hb_gt1, hab_cop, ha_not_p, hb_not_p, hb_odd, hq2p, ha_eq, hb_eq⟩
