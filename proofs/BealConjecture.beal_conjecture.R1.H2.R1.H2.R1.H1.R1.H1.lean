import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R1.H2.R1.H1.R1.H1`: `4*p`-Cyclotomic Descent for `(u^2)^p + (v^2)^p = 2*w^p`

Proves pairwise coprimality, `w % 4 = 1`, `2 ≤ w`, `p % 4 = 1` in the ramified branch,
`v_p(Q) = 1`, `1 < b`, `a % 4 = 1 ∧ b % 4 = 1`, and `4 * p ∣ q - 1` for every prime `q ∣ b`.
-/

namespace BealOddB4pAux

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

lemma mod_four_eq_one_of_prime_dvd (n : ℕ) (hn : 0 < n)
    (hq4 : ∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1) : n % 4 = 1 := by
  revert hn hq4
  refine Nat.strongRecOn (motive := fun n => 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1) → n % 4 = 1) n ?_
  intro n ih hn hq4
  by_cases h1 : n = 1
  · subst h1; rfl
  · let q := n.minFac
    have hqp : q.Prime := Nat.minFac_prime h1
    have hqd : q ∣ n := Nat.minFac_dvd n
    obtain ⟨m, hm⟩ := hqd
    have hm_pos : 0 < m := by
      by_contra h; push Not at h
      have : m = 0 := by omega
      rw [this, mul_zero] at hm; omega
    have hm_lt : m < n := by
      have hq2 := hqp.two_le; nlinarith
    have hm4 : m % 4 = 1 := ih m hm_lt hm_pos (fun l hl hlm => hq4 l hl (by rw [hm]; exact dvd_mul_of_dvd_right hlm q))
    have hq_mod : q % 4 = 1 := hq4 q hqp ⟨m, hm⟩
    rw [hm, Nat.mul_mod, hq_mod, hm4]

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
      have h2_div : 2 ∣ p - 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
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

lemma p_dvd_sub_one_of_dvd_cofactor {p x y q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hx : 0 < x) (hy : 0 < y) (hxy : x.Coprime y) (hq : q.Prime) (hqp : q ≠ p)
    (hdvd : q ∣ (x ^ p + y ^ p) / (x + y)) : p ∣ q - 1 := by
  have hd : x + y ∣ x ^ p + y ^ p := hodd.nat_add_dvd_pow_add_pow x y
  have hQ_mul : (x + y) * ((x ^ p + y ^ p) / (x + y)) = x ^ p + y ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hq_not_xy : ¬ q ∣ x + y := by
    intro hqxy
    obtain ⟨φ, hmulZ, hdiv1, _⟩ := odd_prime_cofactor_mod_sq hp hodd (x : ℤ) (y : ℤ)
    have hQ_eq : (((x ^ p + y ^ p) / (x + y) : ℕ) : ℤ) = φ := by
      have h1 : ((x : ℤ) + y) * (((x ^ p + y ^ p) / (x + y) : ℕ) : ℤ) = (x : ℤ) ^ p + (y : ℤ) ^ p := by
        exact_mod_cast hQ_mul
      exact mul_left_cancel₀ (by omega : (x : ℤ) + y ≠ 0) (by linarith)
    have hq_div_φ : (q : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hdvd
    have hq_div_xy : (q : ℤ) ∣ (x : ℤ) + y := by exact_mod_cast hqxy
    have hq_div_px : (q : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
      have := dvd_sub hq_div_φ (hq_div_xy.trans hdiv1); simpa using this
    have hq_div_px_N : q ∣ p * x ^ (p - 1) := by exact_mod_cast hq_div_px
    rcases hq.dvd_mul.mp hq_div_px_N with hqp' | hqxp
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')
    · have hqx : q ∣ x := hq.dvd_of_dvd_pow hqxp
      have hqy : q ∣ y := (Nat.dvd_add_right hqx).mp hqxy
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqx, hqy⟩) hxy
  have hq_sum : q ∣ x ^ p + y ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd (x + y)
  have hqy : ¬ q ∣ y := by
    intro h1
    have hqxp : q ∣ x ^ p := (Nat.dvd_add_left (dvd_pow h1 hp.ne_zero)).mp hq_sum
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq.dvd_of_dvd_pow hqxp, h1⟩) hxy
  have : Fact q.Prime := ⟨hq⟩
  have hy0 : (y : ZMod q) ≠ 0 := fun h => hqy ((ZMod.natCast_eq_zero_iff y q).mp h)
  have hZ : (x : ZMod q) ^ p + (y : ZMod q) ^ p = 0 := by
    have h0 : ((x ^ p + y ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_sum
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  let t : ZMod q := -((x : ZMod q) * (y : ZMod q)⁻¹)
  have htp : t ^ p = 1 := by
    dsimp [t]
    rw [Odd.neg_pow hodd, mul_pow, inv_pow]
    have hxp : (x : ZMod q) ^ p = -((y : ZMod q) ^ p) := eq_neg_of_add_eq_zero_left hZ
    rw [hxp, neg_mul, neg_neg, mul_inv_cancel₀ (pow_ne_zero p hy0)]
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at htp; exact zero_ne_one htp
  have ht1 : t ≠ 1 := by
    intro h1
    have hxy0 : (x : ZMod q) + (y : ZMod q) = 0 := by
      have h2 : -((x : ZMod q) * (y : ZMod q)⁻¹) * (y : ZMod q) = 1 * (y : ZMod q) := by rw [← h1]
      rw [neg_mul, inv_mul_cancel_right₀ hy0, one_mul] at h2
      linear_combination -h2
    have hxy_dvd : q ∣ x + y := (ZMod.natCast_eq_zero_iff (x + y) q).mp (by simpa using hxy0)
    exact hq_not_xy hxy_dvd
  let ut : (ZMod q)ˣ := Units.mk0 t ht0
  have hutp : ut ^ p = 1 := by ext; simpa [ut] using htp
  have hut1 : ut ≠ 1 := fun h => ht1 (congrArg Units.val h)
  have hord_dvd : orderOf ut ∣ p := orderOf_dvd_of_pow_eq_one hutp
  have hord_ne1 : orderOf ut ≠ 1 := fun h => hut1 (orderOf_eq_one_iff.mp h)
  have hordp : orderOf ut = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  rw [← ZMod.card_units q, ← hordp]
  exact orderOf_dvd_card

lemma cofactor_gt_p_sq {p u v : ℕ} (hodd : Odd p) (hp5 : 5 ≤ p) (hu : 0 < u) (huv : u < v)
    (hpu : p ∣ u ^ 2 + v ^ 2) : p < ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) := by
  have huv_ge : p ≤ u ^ 2 + v ^ 2 := Nat.le_of_dvd (by positivity) hpu
  have hv2_ge : 3 ≤ v ^ 2 := by
    have hv2 : 2 ≤ v := by omega
    nlinarith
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
  have hv_pow : 2 * p * v ^ 2 < (v ^ 2) ^ p := by
    have h1 : 2 * p < 3 ^ (p - 1) := hpow_3 p hp5
    have h2 : 3 ^ (p - 1) ≤ (v ^ 2) ^ (p - 1) := Nat.pow_le_pow_left hv2_ge (p - 1)
    have h3 : 2 * p < (v ^ 2) ^ (p - 1) := lt_of_lt_of_le h1 h2
    have h4 : (v ^ 2) ^ p = (v ^ 2) ^ (p - 1) * v ^ 2 := by rw [← pow_succ]; congr 1; omega
    rw [h4]
    exact Nat.mul_lt_mul_of_pos_right h3 (by positivity)
  have hsum_gt : (u ^ 2 + v ^ 2) * p < (u ^ 2) ^ p + (v ^ 2) ^ p := by
    have hle1 : u ^ 2 + v ^ 2 ≤ 2 * v ^ 2 := by nlinarith
    calc (u ^ 2 + v ^ 2) * p ≤ (2 * v ^ 2) * p := Nat.mul_le_mul_right p hle1
      _ = 2 * p * v ^ 2 := by ring
      _ < (v ^ 2) ^ p := hv_pow
      _ ≤ (u ^ 2) ^ p + (v ^ 2) ^ p := Nat.le_add_left _ _
  have hd : u ^ 2 + v ^ 2 ∣ (u ^ 2) ^ p + (v ^ 2) ^ p :=
    hodd.nat_add_dvd_pow_add_pow (u ^ 2) (v ^ 2)
  have hQ_mul : (u ^ 2 + v ^ 2) * (((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2)) =
      (u ^ 2) ^ p + (v ^ 2) ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  rw [← hQ_mul] at hsum_gt
  exact Nat.lt_of_mul_lt_mul_left hsum_gt

end BealOddB4pAux

open BealOddB4pAux in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p u v w hp hp5 hu huv hw huo hvo hwo hcop hqw heq
  have hv : 0 < v := by omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hcop2 : (u ^ 2).Coprime (v ^ 2) := (hcop.pow_left 2).pow_right 2
  have hcop_uw : u.Coprime w := by
    apply Nat.coprime_of_dvd
    intro l hl hlu hlw
    have hlne2 : l ≠ 2 := by
      intro h; subst h; have := Nat.mod_eq_zero_of_dvd hlu; omega
    have hlw' : l ∣ (u ^ 2) ^ p + (v ^ 2) ^ p := by
      rw [heq]; exact dvd_mul_of_dvd_right (dvd_pow hlw hp.ne_zero) 2
    have hlvp : l ∣ (v ^ 2) ^ p :=
      (Nat.dvd_add_right (dvd_pow (dvd_pow hlu (by decide)) hp.ne_zero)).mp hlw'
    have hlv : l ∣ v := hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow hlvp)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlu, hlv⟩) hcop
  have hcop_vw : v.Coprime w := by
    apply Nat.coprime_of_dvd
    intro l hl hlv hlw
    have hlw' : l ∣ (u ^ 2) ^ p + (v ^ 2) ^ p := by
      rw [heq]; exact dvd_mul_of_dvd_right (dvd_pow hlw hp.ne_zero) 2
    have hlup : l ∣ (u ^ 2) ^ p :=
      (Nat.dvd_add_left (dvd_pow (dvd_pow hlv (by decide)) hp.ne_zero)).mp hlw'
    have hlu : l ∣ u := hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow hlup)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlu, hlv⟩) hcop
  have hw4 : w % 4 = 1 := mod_four_eq_one_of_prime_dvd w hw hqw
  have hw2 : 2 ≤ w := by
    by_contra h; push Not at h
    have hw1 : w = 1 := by omega
    subst hw1
    have hv3 : 3 ≤ v := by omega
    have hv2p : 2 < (v ^ 2) ^ p := by
      have h1 : 9 ≤ v ^ 2 := by nlinarith
      have h2 : 9 ^ 1 ≤ (v ^ 2) ^ p :=
        (Nat.pow_le_pow_right (by decide : 0 < 9) (by omega)).trans (Nat.pow_le_pow_left h1 p)
      omega
    rw [one_pow, mul_one] at heq; omega
  refine ⟨⟨hcop_uw, hcop_vw, hw4, hw2⟩, ?_⟩
  have hsum_even : 2 ∣ u ^ 2 + v ^ 2 := by
    have hu2 : u ^ 2 % 2 = 1 := by rw [Nat.pow_mod, huo]
    have hv2 : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hvo]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨M, hM⟩ := hsum_even
  have hd : u ^ 2 + v ^ 2 ∣ (u ^ 2) ^ p + (v ^ 2) ^ p :=
    hodd.nat_add_dvd_pow_add_pow (u ^ 2) (v ^ 2)
  let Q := ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2)
  have hQ_mul0 : (u ^ 2 + v ^ 2) * Q = 2 * w ^ p := by
    rw [← heq, mul_comm]; exact Nat.div_mul_cancel hd
  have hMQ : M * Q = w ^ p := by
    rw [hM] at hQ_mul0; linarith
  obtain ⟨φ, hmulZ, hdiv1, hdiv2⟩ := odd_prime_cofactor_mod_sq hp hodd ((u : ℤ) ^ 2) ((v : ℤ) ^ 2)
  have hQ_eq_φ : (Q : ℤ) = φ := by
    have h1 : (((u : ℤ) ^ 2) + (v : ℤ) ^ 2) * (Q : ℤ) = ((u : ℤ) ^ 2) ^ p + ((v : ℤ) ^ 2) ^ p := by
      have : (u ^ 2 + v ^ 2) * Q = (u ^ 2) ^ p + (v ^ 2) ^ p := by rw [hQ_mul0, heq]
      exact_mod_cast this
    have hpos : (0 : ℤ) < (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by positivity
    exact mul_left_cancel₀ hpos.ne' (by linarith)
  have hcommon : ∀ {l : ℕ}, l.Prime → l ∣ M → l ∣ Q → l = p := by
    intro l hl hlM hlQ
    have hl_sum : l ∣ u ^ 2 + v ^ 2 := by rw [hM]; exact dvd_mul_of_dvd_right hlM 2
    have hl_div_φ : (l : ℤ) ∣ φ := by rw [← hQ_eq_φ]; exact Int.natCast_dvd_natCast.mpr hlQ
    have hl_div_uv : (l : ℤ) ∣ (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast hl_sum
    have hl_div_pu : (l : ℤ) ∣ (p : ℤ) * ((u : ℤ) ^ 2) ^ (p - 1) := by
      have := dvd_sub hl_div_φ (hl_div_uv.trans hdiv1); simpa using this
    have hl_div_pu_N : l ∣ p * (u ^ 2) ^ (p - 1) := by exact_mod_cast hl_div_pu
    rcases hl.dvd_mul.mp hl_div_pu_N with hlp | hlup
    · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
    · exfalso
      have hlu2 : l ∣ u ^ 2 := hl.dvd_of_dvd_pow hlup
      have hlv2 : l ∣ v ^ 2 := (Nat.dvd_add_right hlu2).mp hl_sum
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlu2, hlv2⟩) hcop2
  by_cases hpu : p ∣ u ^ 2 + v ^ 2
  · right
    have hpM : p ∣ M := by
      rw [hM] at hpu
      exact (hp.dvd_mul.mp hpu).resolve_left (by intro h; have := Nat.le_of_dvd (by decide) h; omega)
    have hpw : p ∣ w := hp.dvd_of_dvd_pow (by rw [← hMQ]; exact dvd_mul_of_dvd_left hpM Q)
    have hp4 : p % 4 = 1 := hqw p hp hpw
    have hu_not_p : ¬ p ∣ u ^ 2 := by
      intro h; have h' := (Nat.dvd_add_right h).mp hpu
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, h'⟩) hcop2
    have hp_div_Q : p ∣ Q := by
      have hp_uvZ : (p : ℤ) ∣ (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast hpu
      have h1 : (p : ℤ) ∣ φ - (p : ℤ) * ((u : ℤ) ^ 2) ^ (p - 1) := hp_uvZ.trans hdiv1
      have h2 : (p : ℤ) ∣ φ := by
        have := dvd_add h1 ⟨((u : ℤ) ^ 2) ^ (p - 1), rfl⟩; simpa using this
      rw [← hQ_eq_φ] at h2
      exact Int.natCast_dvd_natCast.mp h2
    obtain ⟨B, hB⟩ := hp_div_Q
    have hB_not_p : ¬ p ∣ B := by
      intro hpB
      have hp2_Q : (p : ℤ) ^ 2 ∣ φ := by
        rw [← hQ_eq_φ, hB]
        obtain ⟨k, rfl⟩ := hpB
        exact ⟨(k : ℤ), by push_cast; ring⟩
      have hp2_diff : (p : ℤ) ^ 2 ∣ φ - (p : ℤ) * ((u : ℤ) ^ 2) ^ (p - 1) :=
        hdiv2 (by exact_mod_cast hpu)
      have hp2_pu : (p : ℤ) ^ 2 ∣ (p : ℤ) * ((u : ℤ) ^ 2) ^ (p - 1) := by
        have := dvd_sub hp2_Q hp2_diff; simpa using this
      obtain ⟨k, hk⟩ := hp2_pu
      have hp_u : (p : ℤ) ∣ ((u : ℤ) ^ 2) ^ (p - 1) :=
        ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linear_combination hk)⟩
      have hp_uN : p ∣ (u ^ 2) ^ (p - 1) := by exact_mod_cast hp_u
      exact hu_not_p (hp.dvd_of_dvd_pow hp_uN)
    have hmul' : (M * p) * B = w ^ p := by rw [hB] at hMQ; linarith
    have hcop' : (M * p).Coprime B := by
      apply Nat.coprime_of_dvd
      intro l hl hl1 hlB
      have hlp : l ≠ p := by intro h; subst h; exact hB_not_p hlB
      have hlM : l ∣ M := (hl.dvd_mul.mp hl1).resolve_right
        (fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp h))
      exact hlp (hcommon hl hlM (by rw [hB]; exact dvd_mul_of_dvd_right hlB p))
    obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
    have ha_pos : 0 < a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      rw [this, zero_pow hp.ne_zero] at ha_eq
      have hMpos : 0 < M := by
        have : 0 < u ^ 2 + v ^ 2 := by positivity
        omega
      have : 0 < M * p := Nat.mul_pos hMpos hp.pos
      omega
    have hB_gt1 : 1 < B := by
      have hQgt := cofactor_gt_p_sq hodd hp5 hu huv hpu
      change p < Q at hQgt
      rw [hB] at hQgt
      nlinarith [hp.pos]
    have hb_gt1 : 1 < b := by
      by_contra h; push Not at h
      interval_cases b
      · rw [zero_pow hp.ne_zero] at hb_eq; omega
      · rw [one_pow] at hb_eq; omega
    have hab_cop : a.Coprime b :=
      (Nat.coprime_pow_right_iff (n := p) hp.pos a b).mp
        ((Nat.coprime_pow_left_iff (n := p) hp.pos a (b ^ p)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
    have ha_p : p ∣ a := hp.dvd_of_dvd_pow (by rw [← ha_eq]; exact dvd_mul_left p M)
    have hb_not_p : ¬ p ∣ b := fun h => hB_not_p (by rw [hb_eq]; exact dvd_pow h hp.ne_zero)
    have ha4 : a % 4 = 1 := mod_four_eq_one_of_prime_dvd a ha_pos fun q hqp hqa =>
      hqw q hqp (hqp.dvd_of_dvd_pow (by rw [← hmul', ha_eq]; exact dvd_mul_of_dvd_left (dvd_pow hqa hp.ne_zero) B))
    have hb4 : b % 4 = 1 := mod_four_eq_one_of_prime_dvd b (by omega) fun q hqp hqb =>
      hqw q hqp (hqp.dvd_of_dvd_pow (by rw [← hmul', hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqb hp.ne_zero) (M * p)))
    have hq4p : ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1 := by
      intro q hqp hqb
      have hqne : q ≠ p := by intro h; subst h; exact hb_not_p hqb
      have hqQ : q ∣ ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) := by
        change q ∣ Q; rw [hB, hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqb hp.ne_zero) p
      have hp_dvd := p_dvd_sub_one_of_dvd_cofactor hp hodd (by positivity) (by positivity) hcop2 hqp hqne hqQ
      have hqw' : q ∣ w := hqp.dvd_of_dvd_pow
        (by rw [← hmul', hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqb hp.ne_zero) (M * p))
      have hq4 : q % 4 = 1 := hqw q hqp hqw'
      have h4_dvd : 4 ∣ q - 1 := by have := hqp.two_le; omega
      have hcop4p : Nat.Coprime 4 p := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (Nat.coprime_two_left.mpr hodd).pow_left 2
      exact hcop4p.mul_dvd_of_dvd_of_dvd h4_dvd hp_dvd
    exact ⟨hpu, hp4, a, b, ha_pos, hb_gt1, hab_cop, ha_p, hb_not_p, ha4, hb4, hq4p,
      by rw [hM]; linarith, by change Q = p * b ^ p; rw [hB, hb_eq]⟩
  · left
    have hcop' : M.Coprime Q := by
      apply Nat.coprime_of_dvd
      intro l hl hlM hlQ
      have hlp := hcommon hl hlM hlQ
      subst hlp; exact hpu (by rw [hM]; exact dvd_mul_of_dvd_right hlM 2)
    obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hMQ
    have ha_pos : 0 < a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      rw [this, zero_pow hp.ne_zero] at ha_eq
      have : 0 < u ^ 2 + v ^ 2 := by positivity
      omega
    have hQ_gt1 : 1 < Q := by
      have hv2 : 4 ≤ v ^ 2 := by
        have : 2 ≤ v := by omega
        nlinarith
      have hsum_gt : u ^ 2 + v ^ 2 < (u ^ 2) ^ p + (v ^ 2) ^ p := by
        have hlt_v : v ^ 2 < (v ^ 2) ^ p := by
          have h1 : v ^ 2 * 1 < v ^ 2 * (v ^ 2) ^ (p - 1) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            have : 4 ^ (p - 1) ≤ (v ^ 2) ^ (p - 1) := Nat.pow_le_pow_left hv2 (p - 1)
            have : 1 < 4 ^ (p - 1) := by
              calc 1 < 4 ^ 1 := by decide
                _ ≤ 4 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have h2 : v ^ 2 * (v ^ 2) ^ (p - 1) = (v ^ 2) ^ p := by rw [← pow_succ']; congr 1; omega
          linarith
        have hu_le : u ^ 2 ≤ (u ^ 2) ^ p := Nat.le_self_pow hp.ne_zero (u ^ 2)
        omega
      have hmul' : (u ^ 2 + v ^ 2) * Q = (u ^ 2) ^ p + (v ^ 2) ^ p := by rw [hQ_mul0, heq]
      by_contra h; push Not at h
      have hle1 : (u ^ 2 + v ^ 2) * Q ≤ (u ^ 2 + v ^ 2) * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hb_gt1 : 1 < b := by
      by_contra h; push Not at h
      interval_cases b
      · rw [zero_pow hp.ne_zero] at hb_eq; omega
      · rw [one_pow] at hb_eq; omega
    have hab_cop : a.Coprime b :=
      (Nat.coprime_pow_right_iff (n := p) hp.pos a b).mp
        ((Nat.coprime_pow_left_iff (n := p) hp.pos a (b ^ p)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
    have ha_not_p : ¬ p ∣ a := fun h => hpu (by rw [hM, ha_eq]; exact dvd_mul_of_dvd_right (dvd_pow h hp.ne_zero) 2)
    have hb_not_p : ¬ p ∣ b := by
      intro hpb
      have hpQ : p ∣ Q := by rw [hb_eq]; exact dvd_pow hpb hp.ne_zero
      have hp_sum : p ∣ (u ^ 2) ^ p + (v ^ 2) ^ p := by
        rw [← heq] at hQ_mul0; rw [← hQ_mul0]; exact dvd_mul_of_dvd_right hpQ _
      have : Fact p.Prime := ⟨hp⟩
      have hZ : ((u ^ 2 : ℕ) : ZMod p) ^ p + ((v ^ 2 : ℕ) : ZMod p) ^ p = 0 := by
        have h0 : (((u ^ 2) ^ p + (v ^ 2) ^ p : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hp_sum
        simpa [Nat.cast_add, Nat.cast_pow] using h0
      rw [ZMod.pow_card, ZMod.pow_card] at hZ
      exact hpu ((ZMod.natCast_eq_zero_iff (u ^ 2 + v ^ 2) p).mp (by simpa using hZ))
    have ha4 : a % 4 = 1 := mod_four_eq_one_of_prime_dvd a ha_pos fun q hqp hqa =>
      hqw q hqp (hqp.dvd_of_dvd_pow (by rw [← hMQ, ha_eq]; exact dvd_mul_of_dvd_left (dvd_pow hqa hp.ne_zero) Q))
    have hb4 : b % 4 = 1 := mod_four_eq_one_of_prime_dvd b (by omega) fun q hqp hqb =>
      hqw q hqp (hqp.dvd_of_dvd_pow (by rw [← hMQ, hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqb hp.ne_zero) M))
    have hq4p : ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1 := by
      intro q hqp hqb
      have hqne : q ≠ p := by intro h; subst h; exact hb_not_p hqb
      have hqQ : q ∣ ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) := by
        change q ∣ Q; rw [hb_eq]; exact dvd_pow hqb hp.ne_zero
      have hp_dvd := p_dvd_sub_one_of_dvd_cofactor hp hodd (by positivity) (by positivity) hcop2 hqp hqne hqQ
      have hqw' : q ∣ w := hqp.dvd_of_dvd_pow
        (by rw [← hMQ, hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqb hp.ne_zero) M)
      have hq4 : q % 4 = 1 := hqw q hqp hqw'
      have h4_dvd : 4 ∣ q - 1 := by have := hqp.two_le; omega
      have hcop4p : Nat.Coprime 4 p := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (Nat.coprime_two_left.mpr hodd).pow_left 2
      exact hcop4p.mul_dvd_of_dvd_of_dvd h4_dvd hp_dvd
    exact ⟨hpu, a, b, ha_pos, hb_gt1, hab_cop, ha_not_p, hb_not_p, ha4, hb4, hq4p,
      by rw [hM, ha_eq], hb_eq⟩
