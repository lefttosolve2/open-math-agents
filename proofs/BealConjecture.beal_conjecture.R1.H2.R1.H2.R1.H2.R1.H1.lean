import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R1.H2.R1.H2.R1.H1`: `2*p`-th Power Cyclotomic Descent

Proves pairwise coprimality, `u ^ 2 < w`, `w % 16 = u ^ 2 % 16`, and the full unramified/ramified
`2 * p`-th power cyclotomic descent of `w ^ p - (u ^ 2) ^ p = 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p`
with `v_p(Q) = 1`, `1 < b`, odd coprime `a, b`, and `2 * p ∣ q - 1` for every prime `q ∣ b`.
-/

namespace BealEvenB2pAux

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

lemma odd_prime_sub_cofactor_mod_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) (x y : ℤ) :
    ∃ φ : ℤ, x ^ p - y ^ p = (x - y) * φ ∧
      (x - y) ∣ φ - (p : ℤ) * x ^ (p - 1) ∧
      ((p : ℤ) ∣ x - y → (p : ℤ) ^ 2 ∣ φ - (p : ℤ) * x ^ (p - 1)) := by
  let φ : ℤ := ∑ j ∈ Finset.range p, x ^ (p - 1 - j) * y ^ j
  have hmul : x ^ p - y ^ p = (x - y) * φ := by
    have h := geom_sum₂_mul y x p
    have hφ : φ = ∑ j ∈ Finset.range p, y ^ j * x ^ (p - 1 - j) := by
      dsimp [φ]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hφ]
    linear_combination h
  have hdiv1 : (x - y) ∣ φ - (p : ℤ) * x ^ (p - 1) := by
    have hsum : φ - (p : ℤ) * x ^ (p - 1) =
        ∑ j ∈ Finset.range p, x ^ (p - 1 - j) * (y ^ j - x ^ j) := by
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
    have h1 : y - x ∣ y ^ j - x ^ j := sub_dvd_pow_sub_pow _ _ _
    have h2 : x - y ∣ y - x := ⟨-1, by ring⟩
    exact dvd_mul_of_dvd_right (h2.trans h1) _
  have hdiv2 : (p : ℤ) ∣ x - y → (p : ℤ) ^ 2 ∣ φ - (p : ℤ) * x ^ (p - 1) := by
    intro hps
    let s : ℤ := x - y
    have hy_eq : y = x - s := by dsimp [s]; ring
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

lemma odd_pow_int_mod2 {z : ℤ} (hz : z % 2 = 1) (n : ℕ) : z ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Int.mul_emod, ih, hz]; decide

lemma sub_cofactor_odd {p x y : ℕ} (hodd : Odd p) (hyx : y < x)
    (hx : x % 2 = 1) (hy : y % 2 = 1) : ((x ^ p - y ^ p) / (x - y)) % 2 = 1 := by
  have hd : x - y ∣ x ^ p - y ^ p := Nat.sub_dvd_pow_sub_pow x y p
  let Q := (x ^ p - y ^ p) / (x - y)
  have hQ_mul : (x - y) * Q = x ^ p - y ^ p := by rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hQ_eq : (Q : ℤ) = ∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j := by
    have hmulZ : ((x : ℤ) - y) * (Q : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
      have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
      zify [hyx.le, hle] at hQ_mul; exact hQ_mul
    have hgeom := geom_sum₂_mul (y : ℤ) (x : ℤ) p
    have hmulZ2 : ((x : ℤ) - y) *
        (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
        (x : ℤ) ^ p - (y : ℤ) ^ p := by
      have hcomm : (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
          ∑ j ∈ Finset.range p, (y : ℤ) ^ j * (x : ℤ) ^ (p - 1 - j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; linear_combination -hgeom
    exact mul_left_cancel₀ (by omega : (x : ℤ) - y ≠ 0) (by linarith)
  have h2Q : (2 : ℤ) ∣ (Q : ℤ) - (p : ℤ) := by
    rw [hQ_eq]
    have h1 : (p : ℤ) = ∑ _j ∈ Finset.range p, (1 : ℤ) := by simp
    rw [h1, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    have hxZ : (x : ℤ) % 2 = 1 := by exact_mod_cast hx
    have hyZ : (y : ℤ) % 2 = 1 := by exact_mod_cast hy
    have hxp : (x : ℤ) ^ (p - 1 - j) % 2 = 1 := odd_pow_int_mod2 hxZ (p - 1 - j)
    have hyp : (y : ℤ) ^ j % 2 = 1 := odd_pow_int_mod2 hyZ j
    have hprod : ((x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) % 2 = 1 := by
      rw [Int.mul_emod, hxp, hyp]; decide
    omega
  obtain ⟨k, hk⟩ := h2Q
  have hp_odd : (p : ℤ) % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
  have hQ_mod2 : (Q : ℤ) % 2 = 1 := by omega
  exact_mod_cast hQ_mod2

lemma two_mul_p_dvd_sub_one_of_dvd_sub_cofactor {p x y q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hyx : y < x) (hx : x % 2 = 1) (hy : y % 2 = 1) (hxy : x.Coprime y)
    (hq : q.Prime) (hqp : q ≠ p) (hdvd : q ∣ (x ^ p - y ^ p) / (x - y)) : 2 * p ∣ q - 1 := by
  have hQ_odd : ((x ^ p - y ^ p) / (x - y)) % 2 = 1 := sub_cofactor_odd hodd hyx hx hy
  have hq2 : q ≠ 2 := by intro h2; subst h2; have := Nat.mod_eq_zero_of_dvd hdvd; omega
  have hd : x - y ∣ x ^ p - y ^ p := Nat.sub_dvd_pow_sub_pow x y p
  have hQ_mul : (x - y) * ((x ^ p - y ^ p) / (x - y)) = x ^ p - y ^ p := by
    rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hq_not_sub : ¬ q ∣ x - y := by
    intro hqsub
    obtain ⟨φ, hmulZ, hdiv1, _⟩ := odd_prime_sub_cofactor_mod_sq hp hodd (x : ℤ) (y : ℤ)
    have hQ_eq : (((x ^ p - y ^ p) / (x - y) : ℕ) : ℤ) = φ := by
      have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
      let Q0 := (x ^ p - y ^ p) / (x - y)
      have hQ0 : (x - y) * Q0 = x ^ p - y ^ p := hQ_mul
      have h1 : ((x : ℤ) - y) * (Q0 : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
        zify [hyx.le, hle] at hQ0; exact hQ0
      exact mul_left_cancel₀ (by omega : (x : ℤ) - y ≠ 0) (by linarith)
    have hq_div_φ : (q : ℤ) ∣ φ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hdvd
    have hq_div_sub : (q : ℤ) ∣ (x : ℤ) - y := by zify [hyx.le] at hqsub; exact hqsub
    have hq_div_px : (q : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
      have := dvd_sub hq_div_φ (hq_div_sub.trans hdiv1); simpa using this
    have hq_div_px_N : q ∣ p * x ^ (p - 1) := by exact_mod_cast hq_div_px
    rcases hq.dvd_mul.mp hq_div_px_N with hqp' | hqxp
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')
    · have hqx : q ∣ x := hq.dvd_of_dvd_pow hqxp
      have hqy : q ∣ y := by
        have h1 : y = x - (x - y) := by omega
        rw [h1]; exact Nat.dvd_sub hqx hqsub
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqx, hqy⟩) hxy
  have hq_diff : q ∣ x ^ p - y ^ p := by rw [← hQ_mul]; exact dvd_mul_of_dvd_right hdvd (x - y)
  have hqy : ¬ q ∣ y := by
    intro h1
    have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
    have hqxp : q ∣ x ^ p := by
      have : x ^ p = (x ^ p - y ^ p) + y ^ p := by omega
      rw [this]; exact dvd_add hq_diff (dvd_pow h1 hp.ne_zero)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq.dvd_of_dvd_pow hqxp, h1⟩) hxy
  have : Fact q.Prime := ⟨hq⟩
  have hy0 : (y : ZMod q) ≠ 0 := fun h => hqy ((ZMod.natCast_eq_zero_iff y q).mp h)
  have hZ : (x : ZMod q) ^ p = (y : ZMod q) ^ p := by
    have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
    have h0 : ((x ^ p - y ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_diff
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow] at h0
    exact sub_eq_zero.mp h0
  let t : ZMod q := (x : ZMod q) * (y : ZMod q)⁻¹
  have htp : t ^ p = 1 := by
    dsimp [t]; rw [mul_pow, inv_pow, hZ, mul_inv_cancel₀ (pow_ne_zero p hy0)]
  have ht0 : t ≠ 0 := by intro h0; rw [h0, zero_pow hp.ne_zero] at htp; exact zero_ne_one htp
  have ht1 : t ≠ 1 := by
    intro h1
    have hxy0 : (x : ZMod q) - (y : ZMod q) = 0 := by
      have h2 : (x : ZMod q) * (y : ZMod q)⁻¹ * (y : ZMod q) = 1 * (y : ZMod q) := by rw [← h1]
      rw [inv_mul_cancel_right₀ hy0, one_mul] at h2
      exact sub_eq_zero.mpr h2
    have hsub_dvd : q ∣ x - y := by
      apply (ZMod.natCast_eq_zero_iff (x - y) q).mp
      rw [Nat.cast_sub hyx.le]; exact hxy0
    exact hq_not_sub hsub_dvd
  let ut : (ZMod q)ˣ := Units.mk0 t ht0
  have hutp : ut ^ p = 1 := by ext; simpa [ut] using htp
  have hut1 : ut ≠ 1 := fun h => ht1 (congrArg Units.val h)
  have hord_dvd : orderOf ut ∣ p := orderOf_dvd_of_pow_eq_one hutp
  have hord_ne1 : orderOf ut ≠ 1 := fun h => hut1 (orderOf_eq_one_iff.mp h)
  have hordp : orderOf ut = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hp_dvd : p ∣ q - 1 := by rw [← ZMod.card_units q, ← hordp]; exact orderOf_dvd_card
  have h2_dvd : 2 ∣ q - 1 := by
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hq2' := hq.two_le
    omega
  exact (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

lemma sub_cofactor_gt_p {p x y : ℕ} (hp5 : 5 ≤ p) (hy : 0 < y) (hyx : y < x) (hx9 : 9 ≤ x) :
    p < (x ^ p - y ^ p) / (x - y) := by
  have hpow2 : ∀ n : ℕ, 5 ≤ n → n < 9 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 4
      · subst hk; decide
      · have hk5 : 5 ≤ k := by omega
        have h1 := ih hk5
        have h2 : 9 ^ (k + 1 - 1) = 9 * 9 ^ (k - 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ']; congr 1; omega
        omega
  have hd : x - y ∣ x ^ p - y ^ p := Nat.sub_dvd_pow_sub_pow x y p
  let Q := (x ^ p - y ^ p) / (x - y)
  have hQ_mul : (x - y) * Q = x ^ p - y ^ p := by rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hQ_eq : (Q : ℤ) = ∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j := by
    have hle : y ^ p ≤ x ^ p := Nat.pow_le_pow_left hyx.le p
    have hmulZ : ((x : ℤ) - y) * (Q : ℤ) = (x : ℤ) ^ p - (y : ℤ) ^ p := by
      zify [hyx.le, hle] at hQ_mul; exact hQ_mul
    have hgeom := geom_sum₂_mul (y : ℤ) (x : ℤ) p
    have hmulZ2 : ((x : ℤ) - y) *
        (∑ j ∈ Finset.range p, (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j) =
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
      have hsingle := Finset.single_le_sum (f := fun j => (x : ℤ) ^ (p - 1 - j) * (y : ℤ) ^ j)
        (fun j _ => by positivity) h0
      simpa using hsingle
    exact_mod_cast hleZ
  have h1 : p < 9 ^ (p - 1) := hpow2 p hp5
  have h2 : 9 ^ (p - 1) ≤ x ^ (p - 1) := Nat.pow_le_pow_left hx9 (p - 1)
  omega

end BealEvenB2pAux

open BealEvenB2pAux in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p u v w k hp hp5 hk hu hv hw huo hvo hwo hcop hw8 hqw heq
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2p0 : 2 * p ≠ 0 := by omega
  have hcop_uw : u.Coprime w := by
    apply Nat.coprime_of_dvd
    intro l hl hlu hlw
    have hlne2 : l ≠ 2 := by intro h; subst h; have := Nat.mod_eq_zero_of_dvd hlu; omega
    have hlw' : l ∣ 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p := by
      have h1 : l ∣ (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p := by
        rw [heq]; exact dvd_pow hlw hp.ne_zero
      exact (Nat.dvd_add_right (dvd_pow (dvd_pow hlu (by decide)) hp.ne_zero)).mp h1
    rcases hl.dvd_mul.mp hlw' with hl2 | hlvp
    · exact hlne2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow hl2))
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨l, hl, hlu, hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow hlvp)⟩) hcop
  have hcop_vw : v.Coprime w := by
    apply Nat.coprime_of_dvd
    intro l hl hlv hlw
    have hlw' : l ∣ (u ^ 2) ^ p := by
      have h1 : l ∣ (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p := by
        rw [heq]; exact dvd_pow hlw hp.ne_zero
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow (dvd_pow hlv (by decide)) hp.ne_zero) _)).mp h1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨l, hl, hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow hlw'), hlv⟩) hcop
  have hlt : u ^ 2 < w := by
    by_contra h; push Not at h
    have hpow : w ^ p ≤ (u ^ 2) ^ p := Nat.pow_le_pow_left h p
    have hpos : 0 < 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p := by positivity
    omega
  have hw9 : 9 ≤ w := by
    have hu1 : 1 ≤ u ^ 2 := by nlinarith
    omega
  have hu2_odd : u ^ 2 % 2 = 1 := by rw [Nat.pow_mod, huo]
  have hd : w - u ^ 2 ∣ w ^ p - (u ^ 2) ^ p := Nat.sub_dvd_pow_sub_pow w (u ^ 2) p
  let Q := (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2)
  have hdiff_eq : w ^ p - (u ^ 2) ^ p = 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p := by omega
  have hQ_mul : (w - u ^ 2) * Q = 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p := by
    rw [← hdiff_eq, mul_comm]; exact Nat.div_mul_cancel hd
  have hQ_odd : Q % 2 = 1 := sub_cofactor_odd hodd hlt hwo hu2_odd
  have h2pow_dvd : 2 ^ (2 * p * k - 6) ∣ w - u ^ 2 := by
    have h1 : 2 ^ (2 * p * k - 6) ∣ (w - u ^ 2) * Q := by rw [hQ_mul]; exact dvd_mul_right _ _
    have hcop2Q : (2 ^ (2 * p * k - 6)).Coprime Q :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ_odd)).pow_left _
    exact hcop2Q.dvd_of_dvd_mul_right h1
  obtain ⟨M, hM⟩ := h2pow_dvd
  have hw16 : w % 16 = u ^ 2 % 16 := by
    have h10 : 10 ≤ 2 * p * k := by nlinarith
    have hge4 : 4 ≤ 2 * p * k - 6 := by omega
    have h16 : 16 ∣ w - u ^ 2 :=
      dvd_trans (by decide : 16 ∣ 2 ^ 4)
        ((Nat.pow_dvd_pow 2 hge4).trans ⟨M, hM⟩)
    obtain ⟨t, ht⟩ := h16
    omega
  refine ⟨⟨hcop_uw, hcop_vw, hlt, hw16⟩, ?_⟩
  have hMQ : M * Q = v ^ (2 * p) := by
    have h2pos : 0 < 2 ^ (2 * p * k - 6) := by positivity
    have h1 : 2 ^ (2 * p * k - 6) * (M * Q) = 2 ^ (2 * p * k - 6) * v ^ (2 * p) := by
      calc 2 ^ (2 * p * k - 6) * (M * Q) = (2 ^ (2 * p * k - 6) * M) * Q := by ring
        _ = (w - u ^ 2) * Q := by rw [← hM]
        _ = 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p := hQ_mul
        _ = 2 ^ (2 * p * k - 6) * v ^ (2 * p) := by rw [← pow_mul]
    exact Nat.eq_of_mul_eq_mul_left h2pos h1
  have hM_odd : M % 2 = 1 := by
    have hv2p : v ^ (2 * p) % 2 = 1 := by rw [Nat.pow_mod, hvo, one_pow]; decide
    rcases Nat.mod_two_eq_zero_or_one M with h0 | h1
    · exfalso; have : (M * Q) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    · exact h1
  have hcop_wu2 : w.Coprime (u ^ 2) := (hcop_uw.symm).pow_right 2
  obtain ⟨φ, hmulZ, hdiv1, hdiv2⟩ := odd_prime_sub_cofactor_mod_sq hp hodd (w : ℤ) ((u : ℤ) ^ 2)
  have hQ_eq_φ : (Q : ℤ) = φ := by
    have hle : (u ^ 2) ^ p ≤ w ^ p := Nat.pow_le_pow_left hlt.le p
    have h1 : ((w : ℤ) - (u : ℤ) ^ 2) * (Q : ℤ) = (w : ℤ) ^ p - ((u : ℤ) ^ 2) ^ p := by
      have h0 : (w - u ^ 2) * Q = w ^ p - (u ^ 2) ^ p := by rw [hQ_mul, hdiff_eq]
      zify [hlt.le, hle] at h0; exact h0
    have hltZ : ((u : ℤ) ^ 2) < (w : ℤ) := by exact_mod_cast hlt
    exact mul_left_cancel₀ (by omega : (w : ℤ) - (u : ℤ) ^ 2 ≠ 0) (by linarith)
  have hcommon : ∀ {l : ℕ}, l.Prime → l ∣ M → l ∣ Q → l = p := by
    intro l hl hlM hlQ
    have hl_sub : l ∣ w - u ^ 2 := by rw [hM]; exact dvd_mul_of_dvd_right hlM _
    have hl_div_φ : (l : ℤ) ∣ φ := by rw [← hQ_eq_φ]; exact Int.natCast_dvd_natCast.mpr hlQ
    have hl_div_sub : (l : ℤ) ∣ (w : ℤ) - (u : ℤ) ^ 2 := by zify [hlt.le] at hl_sub; exact hl_sub
    have hl_div_pw : (l : ℤ) ∣ (p : ℤ) * (w : ℤ) ^ (p - 1) := by
      have := dvd_sub hl_div_φ (hl_div_sub.trans hdiv1); simpa using this
    have hl_div_pw_N : l ∣ p * w ^ (p - 1) := by exact_mod_cast hl_div_pw
    rcases hl.dvd_mul.mp hl_div_pw_N with hlp | hlwp
    · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
    · exfalso
      have hlw : l ∣ w := hl.dvd_of_dvd_pow hlwp
      have hlu2 : l ∣ u ^ 2 := by
        have : u ^ 2 = w - (w - u ^ 2) := by omega
        rw [this]; exact Nat.dvd_sub hlw hl_sub
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlw, hlu2⟩) hcop_wu2
  have hQ_gt_p : p < Q := sub_cofactor_gt_p hp5 (by positivity) hlt hw9
  by_cases hp_sub : p ∣ w - u ^ 2
  · right
    have hpM : p ∣ M := by
      rw [hM] at hp_sub
      exact (hp.dvd_mul.mp hp_sub).resolve_left (fun h => by
        have := hp.dvd_of_dvd_pow h
        have := Nat.le_of_dvd (by decide) this
        omega)
    have hw_not_p : ¬ p ∣ w := by
      intro hpw
      have hpu2 : p ∣ u ^ 2 := by
        have : u ^ 2 = w - (w - u ^ 2) := by omega
        rw [this]; exact Nat.dvd_sub hpw hp_sub
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpw, hpu2⟩) hcop_wu2
    have hp_div_Q : p ∣ Q := by
      have hp_subZ : (p : ℤ) ∣ (w : ℤ) - (u : ℤ) ^ 2 := by zify [hlt.le] at hp_sub; exact hp_sub
      have h1 : (p : ℤ) ∣ φ - (p : ℤ) * (w : ℤ) ^ (p - 1) := hp_subZ.trans hdiv1
      have h2 : (p : ℤ) ∣ φ := by
        have := dvd_add h1 ⟨(w : ℤ) ^ (p - 1), rfl⟩; simpa using this
      rw [← hQ_eq_φ] at h2
      exact Int.natCast_dvd_natCast.mp h2
    obtain ⟨B, hB⟩ := hp_div_Q
    have hB_not_p : ¬ p ∣ B := by
      intro hpB
      have hp2_Q : (p : ℤ) ^ 2 ∣ φ := by
        rw [← hQ_eq_φ, hB]
        obtain ⟨t, rfl⟩ := hpB
        exact ⟨(t : ℤ), by push_cast; ring⟩
      have hp2_diff : (p : ℤ) ^ 2 ∣ φ - (p : ℤ) * (w : ℤ) ^ (p - 1) :=
        hdiv2 (by zify [hlt.le] at hp_sub; exact hp_sub)
      have hp2_pw : (p : ℤ) ^ 2 ∣ (p : ℤ) * (w : ℤ) ^ (p - 1) := by
        have := dvd_sub hp2_Q hp2_diff; simpa using this
      obtain ⟨t, ht⟩ := hp2_pw
      have hp_w : (p : ℤ) ∣ (w : ℤ) ^ (p - 1) :=
        ⟨t, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linear_combination ht)⟩
      have hp_wN : p ∣ w ^ (p - 1) := by exact_mod_cast hp_w
      exact hw_not_p (hp.dvd_of_dvd_pow hp_wN)
    have hmul' : (M * p) * B = v ^ (2 * p) := by rw [hB] at hMQ; linarith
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
      rw [this, zero_pow h2p0] at ha_eq
      have hMpos : 0 < M := by
        have : 0 < w - u ^ 2 := by omega
        by_contra h0; push Not at h0; have : M = 0 := by omega
        rw [this, mul_zero] at hM; omega
      have : 0 < M * p := Nat.mul_pos hMpos hp.pos
      omega
    have hB_gt1 : 1 < B := by
      rw [hB] at hQ_gt_p
      by_contra h; push Not at h
      have hle1 : p * B ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
      omega
    have hb_gt1 : 1 < b := by
      by_contra h; push Not at h
      interval_cases b
      · rw [zero_pow h2p0] at hb_eq; omega
      · rw [one_pow] at hb_eq; omega
    have hab_cop : a.Coprime b :=
      (Nat.coprime_pow_right_iff (n := 2 * p) (by omega) a b).mp
        ((Nat.coprime_pow_left_iff (n := 2 * p) (by omega) a (b ^ (2 * p))).mp
          (by rw [← ha_eq, ← hb_eq]; exact hcop'))
    have ha_odd : a % 2 = 1 := by
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hodd
      have hMp_odd : (M * p) % 2 = 1 := by rw [Nat.mul_mod, hM_odd, hp_odd]
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · exfalso; have : (M * p) % 2 = 0 := by rw [ha_eq, Nat.pow_mod, h0, zero_pow h2p0]; rfl
        omega
      · exact h1
    have hb_odd : b % 2 = 1 := by
      have hB_odd : B % 2 = 1 := by
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hodd
        rw [hB, Nat.mul_mod, hp_odd] at hQ_odd; omega
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exfalso; have : B % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0, zero_pow h2p0]; rfl
        omega
      · exact h1
    have ha_p : p ∣ a := hp.dvd_of_dvd_pow (by rw [← ha_eq]; exact dvd_mul_left p M)
    have hb_not_p : ¬ p ∣ b := fun h => hB_not_p (by rw [hb_eq]; exact dvd_pow h h2p0)
    have hq2p : ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1 := by
      intro q hqp hqb
      have hqne : q ≠ p := by intro h; subst h; exact hb_not_p hqb
      have hqQ : q ∣ (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) := by
        change q ∣ Q; rw [hB, hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqb h2p0) p
      exact two_mul_p_dvd_sub_one_of_dvd_sub_cofactor hp hodd hlt hwo hu2_odd hcop_wu2 hqp hqne hqQ
    exact ⟨hp_sub, a, b, ha_pos, hb_gt1, hab_cop, ha_odd, hb_odd, ha_p, hb_not_p, hq2p,
      by rw [hM]; calc (2 ^ (2 * p * k - 6) * M) * p = 2 ^ (2 * p * k - 6) * (M * p) := by ring
        _ = 2 ^ (2 * p * k - 6) * a ^ (2 * p) := by rw [ha_eq],
      by change Q = p * b ^ (2 * p); rw [hB, hb_eq]⟩
  · left
    have hcop' : M.Coprime Q := by
      apply Nat.coprime_of_dvd
      intro l hl hlM hlQ
      have hlp := hcommon hl hlM hlQ
      subst hlp; exact hp_sub (by rw [hM]; exact dvd_mul_of_dvd_right hlM _)
    obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hMQ
    have ha_pos : 0 < a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      rw [this, zero_pow h2p0] at ha_eq
      rw [ha_eq, mul_zero] at hM; omega
    have hb_gt1 : 1 < b := by
      by_contra h; push Not at h
      interval_cases b
      · rw [zero_pow h2p0] at hb_eq; omega
      · rw [one_pow] at hb_eq; omega
    have hab_cop : a.Coprime b :=
      (Nat.coprime_pow_right_iff (n := 2 * p) (by omega) a b).mp
        ((Nat.coprime_pow_left_iff (n := 2 * p) (by omega) a (b ^ (2 * p))).mp
          (by rw [← ha_eq, ← hb_eq]; exact hcop'))
    have ha_odd : a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · exfalso; have : M % 2 = 0 := by rw [ha_eq, Nat.pow_mod, h0, zero_pow h2p0]; rfl
        omega
      · exact h1
    have hb_odd : b % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exfalso; have : Q % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0, zero_pow h2p0]; rfl
        omega
      · exact h1
    have ha_not_p : ¬ p ∣ a := fun h => hp_sub (by rw [hM, ha_eq]; exact dvd_mul_of_dvd_right (dvd_pow h h2p0) _)
    have hb_not_p : ¬ p ∣ b := by
      intro hpb
      have hpQ : p ∣ Q := by rw [hb_eq]; exact dvd_pow hpb h2p0
      have hp_diff : p ∣ w ^ p - (u ^ 2) ^ p := by
        rw [← hdiff_eq] at hQ_mul; rw [← hQ_mul]; exact dvd_mul_of_dvd_right hpQ _
      have hle : (u ^ 2) ^ p ≤ w ^ p := Nat.pow_le_pow_left hlt.le p
      have : Fact p.Prime := ⟨hp⟩
      have hZ : (w : ZMod p) ^ p - ((u ^ 2 : ℕ) : ZMod p) ^ p = 0 := by
        have h0 : ((w ^ p - (u ^ 2) ^ p : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hp_diff
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow] at h0; exact h0
      rw [ZMod.pow_card, ZMod.pow_card] at hZ
      have hsub0 : ((w - u ^ 2 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_sub hlt.le]; exact hZ
      exact hp_sub ((ZMod.natCast_eq_zero_iff (w - u ^ 2) p).mp hsub0)
    have hq2p : ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1 := by
      intro q hqp hqb
      have hqne : q ≠ p := by intro h; subst h; exact hb_not_p hqb
      have hqQ : q ∣ (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) := by
        change q ∣ Q; rw [hb_eq]; exact dvd_pow hqb h2p0
      exact two_mul_p_dvd_sub_one_of_dvd_sub_cofactor hp hodd hlt hwo hu2_odd hcop_wu2 hqp hqne hqQ
    exact ⟨hp_sub, a, b, ha_pos, hb_gt1, hab_cop, ha_odd, hb_odd, ha_not_p, hb_not_p, hq2p,
      by rw [← ha_eq, ← hM]; omega, hb_eq⟩
