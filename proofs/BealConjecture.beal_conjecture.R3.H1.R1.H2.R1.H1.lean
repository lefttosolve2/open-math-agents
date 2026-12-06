import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H1`: Mod-16 obstruction and equal-exponent cyclotomic descent

Proves:
1. When `r = 4` and `Even c`, `16 ∣ a ^ i + b ^ j`.
2. Whenever `a ^ p + b ^ e = c ^ p` with `p` an odd prime, `e > 0`, and pairwise coprime positive
   `a, b, c`, we have `a < c` and the complete unramified/ramified cyclotomic cofactor descent for
   `c ^ p - a ^ p = (c - a) * Q`, proving `v_p(Q) = 1` in the ramified case via `ZMod (p ^ 2)` and
   `2 * p ∣ l - 1` for every prime `l ∣ t` via multiplicative order in `(ZMod l)ˣ`.
-/

namespace BealDistinctCycloAux

lemma exists_pow_of_mul_eq_pow_nat {x y m n : ℕ} (hcop : x.Coprime y)
    (hmul : x * y = m ^ n) : ∃ u v : ℕ, x = u ^ n ∧ y = v ^ n := by
  have h1 : IsUnit (gcd x y) := by
    have : gcd x y = 1 := hcop
    rw [this]; exact isUnit_one
  obtain ⟨u, hu⟩ := exists_associated_pow_of_mul_eq_pow h1 hmul
  have h2 : IsUnit (gcd y x) := by
    have : gcd y x = 1 := hcop.symm
    rw [this]; exact isUnit_one
  obtain ⟨v, hv⟩ := exists_associated_pow_of_mul_eq_pow h2 (mul_comm x y ▸ hmul)
  exact ⟨u, v, (associated_iff_eq.mp hu).symm, (associated_iff_eq.mp hv).symm⟩

lemma add_pow_zmod_sq {R : Type*} [CommRing R] (x y : R) (hy2 : y ^ 2 = 0) :
    ∀ n : ℕ, (x + y) ^ n = x ^ n + (n : R) * x ^ (n - 1) * y := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    cases k with
    | zero => simp
    | succ m =>
      have h1 : (x ^ (m + 1) + ((m + 1 : ℕ) : R) * x ^ m * y) * (x + y) =
          x ^ (m + 2) + ((m + 2 : ℕ) : R) * x ^ (m + 1) * y +
            ((m + 1 : ℕ) : R) * x ^ m * y ^ 2 := by
        push_cast; ring
      simp only [Nat.add_sub_cancel]
      rw [h1, hy2, mul_zero, add_zero]

lemma cyclotomic_sub_descent {a b c p e : ℕ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hp : p.Prime) (hpodd : Odd p) (he : 0 < e) (heq : a ^ p + b ^ e = c ^ p) :
    a < c ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s * t = b ∧ s.Coprime t ∧
      (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
      ((¬ p ∣ c - a ∧ c - a = s ^ e ∧ (c ^ p - a ^ p) / (c - a) = t ^ e) ∨
       (p ∣ c - a ∧ p ∣ s ∧ ¬ p ∣ t ∧ p * (c - a) = s ^ e ∧
         (c ^ p - a ^ p) / (c - a) = p * t ^ e)) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hpodd
    have hp2 := hp.two_le
    omega
  have he0 : e ≠ 0 := he.ne'
  have hlt : a < c := by
    by_contra h; push Not at h
    have hpow : c ^ p ≤ a ^ p := Nat.pow_le_pow_left h p
    have hbe : 0 < b ^ e := Nat.pow_pos hb
    omega
  refine ⟨hlt, ?_⟩
  set d := c - a with hd_def
  have hd_pos : 0 < d := by omega
  have hc_eq : c = a + d := by omega
  set Q := ∑ i ∈ Finset.range p, c ^ i * a ^ (p - 1 - i) with hQ_def
  have hQ_pos : 0 < Q := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have hle := Finset.single_le_sum (f := fun i => c ^ i * a ^ (p - 1 - i))
      (fun _ _ => Nat.zero_le _) h0
    have ha_pow : 0 < a ^ (p - 1) := Nat.pow_pos ha
    simp only [pow_zero, one_mul, Nat.sub_zero] at hle
    exact lt_of_lt_of_le ha_pow hle
  have hmul_sub : d * Q = c ^ p - a ^ p := by
    zify [hlt.le, show a ^ p ≤ c ^ p from Nat.pow_le_pow_left hlt.le p]
    have hgeom := geom_sum₂_mul (c : ℤ) (a : ℤ) p
    have hcast : (Q : ℤ) = ∑ i ∈ Finset.range p, (c : ℤ) ^ i * (a : ℤ) ^ (p - 1 - i) := by
      simp [hQ_def]
    have hdZ : (d : ℤ) = (c : ℤ) - (a : ℤ) := by
      have : (a : ℤ) + (d : ℤ) = (c : ℤ) := by exact_mod_cast hc_eq.symm
      linarith
    rw [hcast, hdZ]; linear_combination hgeom
  have hdQ_eq : d * Q = b ^ e := by
    rw [hmul_sub]; omega
  have hdiv_eq : (c ^ p - a ^ p) / d = Q := by
    rw [← hmul_sub, Nat.mul_div_cancel_left Q hd_pos]
  have hd_cop_a : d.Coprime a := by
    apply Nat.coprime_of_dvd
    intro l hl hld hla
    have hlc : l ∣ c := by rw [hc_eq]; exact dvd_add hla hld
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hlc⟩) hac
  have hcommon : ∀ l : ℕ, l.Prime → l ∣ d → l ∣ Q → l = p := by
    intro l hl hld hlQ
    have : Fact l.Prime := ⟨hl⟩
    have hc_mod : (c : ZMod l) = (a : ZMod l) := by
      have hd0 : (d : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff d l).mpr hld
      have h1 := congrArg (fun n : ℕ => (n : ZMod l)) hc_eq
      push_cast at h1; rw [hd0, add_zero] at h1; exact h1
    have hQ_mod : (Q : ZMod l) = (p : ZMod l) * (a : ZMod l) ^ (p - 1) := by
      simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hc_mod]
      have hterm : ∀ i ∈ Finset.range p,
          (a : ZMod l) ^ i * (a : ZMod l) ^ (p - 1 - i) = (a : ZMod l) ^ (p - 1) := by
        intro i hi
        have hip : i < p := Finset.mem_range.mp hi
        rw [← pow_add, show i + (p - 1 - i) = p - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hQ0 : (Q : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff Q l).mpr hlQ
    rw [hQ0] at hQ_mod
    have ha_ne0 : (a : ZMod l) ≠ 0 := by
      intro h0
      have hla : l ∣ a := (ZMod.natCast_eq_zero_iff a l).mp h0
      exact hl.not_dvd_one (hd_cop_a.gcd_eq_one ▸ Nat.dvd_gcd hld hla)
    have hp0 : (p : ZMod l) = 0 := by
      rcases mul_eq_zero.mp hQ_mod.symm with h1 | h2
      · exact h1
      · exact absurd h2 (pow_ne_zero (p - 1) ha_ne0)
    have hlp : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp hp0
    exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
  have hprime_dvd_Q : ∀ l : ℕ, l.Prime → l ∣ Q → ¬ l ∣ d → 2 * p ∣ l - 1 := by
    intro l hl hlQ hnd
    have : Fact l.Prime := ⟨hl⟩
    have hl_ne2 : l ≠ 2 := by
      intro h2; subst h2
      have hQ0 : (Q : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff Q 2).mpr hlQ
      have hd1 : d % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
        · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnd
        · exact h1
      have ha_c_par : (a % 2 = 0 ∧ c % 2 = 1) ∨ (a % 2 = 1 ∧ c % 2 = 0) := by omega
      have hQ_odd : (Q : ZMod 2) = 1 := by
        rcases ha_c_par with ⟨ha2, hc2⟩ | ⟨ha2, hc2⟩
        · have ha0 : (a : ZMod 2) = 0 := by rw [← ZMod.natCast_mod, ha2]; rfl
          have hc1 : (c : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hc2]; rfl
          simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ha0, hc1, one_pow, one_mul]
          rw [Finset.sum_eq_single (p - 1)]
          · simp
          · intro i hi hne
            have hip : i < p := Finset.mem_range.mp hi
            rw [zero_pow (by omega)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · have ha1 : (a : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, ha2]; rfl
          have hc0 : (c : ZMod 2) = 0 := by rw [← ZMod.natCast_mod, hc2]; rfl
          simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ha1, hc0, one_pow, mul_one]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hne
            rw [zero_pow hne]
          · intro hmem; exact absurd (Finset.mem_range.mpr hp.pos) hmem
      rw [hQ0] at hQ_odd; exact zero_ne_one hQ_odd
    have hl_nd_a : ¬ l ∣ a := by
      intro hla
      have hlb : l ∣ b := hl.dvd_of_dvd_pow (by rw [← hdQ_eq]; exact dvd_mul_of_dvd_right hlQ d)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hlb⟩) hab
    have hl_nd_c : ¬ l ∣ c := by
      intro hlc
      have hlb : l ∣ b := hl.dvd_of_dvd_pow (by rw [← hdQ_eq]; exact dvd_mul_of_dvd_right hlQ d)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlb, hlc⟩) hbc
    have ha0 : (a : ZMod l) ≠ 0 := fun h => hl_nd_a ((ZMod.natCast_eq_zero_iff a l).mp h)
    have hc0 : (c : ZMod l) ≠ 0 := fun h => hl_nd_c ((ZMod.natCast_eq_zero_iff c l).mp h)
    have hpow_eq : (c : ZMod l) ^ p = (a : ZMod l) ^ p := by
      have hl_sub : l ∣ c ^ p - a ^ p := by rw [← hmul_sub]; exact dvd_mul_of_dvd_right hlQ d
      have h0 : ((c ^ p - a ^ p : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ l).mpr hl_sub
      rw [Nat.cast_sub (Nat.pow_le_pow_left hlt.le p), Nat.cast_pow, Nat.cast_pow] at h0
      exact sub_eq_zero.mp h0
    let x : ZMod l := (c : ZMod l) * (a : ZMod l)⁻¹
    have hx_ne0 : x ≠ 0 := mul_ne_zero hc0 (inv_ne_zero ha0)
    have hx_pow : x ^ p = 1 := by
      dsimp [x]; rw [mul_pow, inv_pow, hpow_eq, mul_inv_cancel₀ (pow_ne_zero p ha0)]
    have hx_ne1 : x ≠ 1 := by
      intro hx1
      have hca : (c : ZMod l) = (a : ZMod l) := by
        have h1 : x * (a : ZMod l) = 1 * (a : ZMod l) := by rw [hx1]
        dsimp [x] at h1
        rwa [mul_assoc, inv_mul_cancel₀ ha0, mul_one, one_mul] at h1
      have hd0 : (d : ZMod l) = 0 := by
        have h1 := congrArg (fun n : ℕ => (n : ZMod l)) hc_eq
        push_cast at h1; rw [hca] at h1
        exact add_left_cancel (show (a : ZMod l) + (d : ZMod l) = (a : ZMod l) + 0 by
          rw [add_zero]; exact h1.symm)
      exact hnd ((ZMod.natCast_eq_zero_iff d l).mp hd0)
    let ux : (ZMod l)ˣ := Units.mk0 x hx_ne0
    have hux_pow : ux ^ p = 1 := by ext; simpa [ux] using hx_pow
    have hux_ne1 : ux ≠ 1 := fun h => hx_ne1 (by simpa [ux] using congrArg Units.val h)
    have hord_dvd : orderOf ux ∣ p := orderOf_dvd_of_pow_eq_one hux_pow
    have hord_ne1 : orderOf ux ≠ 1 := fun h1 => hux_ne1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf ux = p := ((Nat.dvd_prime hp).mp hord_dvd).resolve_left hord_ne1
    have hp_dvd : p ∣ l - 1 := by
      rw [← ZMod.card_units l, ← hord_eq]
      exact orderOf_dvd_card
    have hl_odd : l % 2 = 1 := Nat.odd_iff.mp (hl.odd_of_ne_two hl_ne2)
    have hl2 := hl.two_le
    have h2_dvd : 2 ∣ l - 1 := by omega
    have h2p_cop : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    exact h2p_cop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  by_cases hpd : p ∣ d
  · have hQ_mod_p2 : ((Q : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (p - 1) := by
      have hd2_dvd : p ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hpd 2
      have hd2_zero : (d : ZMod (p ^ 2)) ^ 2 = 0 := by
        have h := (ZMod.natCast_eq_zero_iff (d ^ 2) (p ^ 2)).mpr hd2_dvd
        push_cast at h; exact h
      have hc_cast : (c : ZMod (p ^ 2)) = (a : ZMod (p ^ 2)) + (d : ZMod (p ^ 2)) := by
        have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hc_eq
        push_cast at h; exact h
      simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hc_cast]
      have hterm : ∀ i ∈ Finset.range p,
          ((a : ZMod (p ^ 2)) + (d : ZMod (p ^ 2))) ^ i * (a : ZMod (p ^ 2)) ^ (p - 1 - i) =
          (a : ZMod (p ^ 2)) ^ (p - 1) +
            (i : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (p - 2) * (d : ZMod (p ^ 2)) := by
        intro i hi
        have hip : i < p := Finset.mem_range.mp hi
        rw [add_pow_zmod_sq (a : ZMod (p ^ 2)) (d : ZMod (p ^ 2)) hd2_zero i]
        rw [add_mul, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
        cases i with
        | zero => simp
        | succ k =>
          have hk : k + (p - 1 - (k + 1)) = p - 2 := by omega
          calc
            (a : ZMod (p ^ 2)) ^ (p - 1) +
                ((k + 1 : ℕ) : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ k * (d : ZMod (p ^ 2)) *
                  (a : ZMod (p ^ 2)) ^ (p - 1 - (k + 1))
              = (a : ZMod (p ^ 2)) ^ (p - 1) +
                ((k + 1 : ℕ) : ZMod (p ^ 2)) *
                  ((a : ZMod (p ^ 2)) ^ k * (a : ZMod (p ^ 2)) ^ (p - 1 - (k + 1))) *
                  (d : ZMod (p ^ 2)) := by ring
            _ = (a : ZMod (p ^ 2)) ^ (p - 1) +
                ((k + 1 : ℕ) : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (p - 2) *
                  (d : ZMod (p ^ 2)) := by rw [← pow_add, hk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have hsum_zero :
          (∑ i ∈ Finset.range p,
            (i : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (p - 2) * (d : ZMod (p ^ 2))) = 0 := by
        have hpull :
            (∑ i ∈ Finset.range p,
              (i : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (p - 2) * (d : ZMod (p ^ 2))) =
            ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) *
              (a : ZMod (p ^ 2)) ^ (p - 2) := by
          rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hpull]
        have hp_dvd_sum : p ∣ ∑ i ∈ Finset.range p, i := by
          rw [Finset.sum_range_id]
          refine ⟨(p - 1) / 2, ?_⟩
          have h2 : p - 1 = 2 * ((p - 1) / 2) := by obtain ⟨k, rfl⟩ := hpodd; omega
          calc
            p * (p - 1) / 2 = p * (2 * ((p - 1) / 2)) / 2 := by rw [← h2]
            _ = 2 * (p * ((p - 1) / 2)) / 2 := by ring_nf
            _ = p * ((p - 1) / 2) := Nat.mul_div_right _ (by decide)
        have hp2_dvd : p ^ 2 ∣ (∑ i ∈ Finset.range p, i) * d := by
          rw [pow_two]; exact mul_dvd_mul hp_dvd_sum hpd
        have hz : (((∑ i ∈ Finset.range p, i) * d : ℕ) : ZMod (p ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hp2_dvd
        rw [Nat.cast_mul] at hz; rw [hz, zero_mul]
      rw [hsum_zero, add_zero]
    have hpQ : p ∣ Q := by
      have hQ_eq : Q % p ^ 2 = (p * a ^ (p - 1)) % p ^ 2 := by
        have h := congrArg ZMod.val hQ_mod_p2
        rw [ZMod.val_natCast] at h
        have hcast : (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (p - 1) =
            ((p * a ^ (p - 1) : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
        rw [hcast, ZMod.val_natCast] at h; exact h
      have h1 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      have h2 : p ∣ (p * a ^ (p - 1)) % p ^ 2 := (Nat.dvd_mod_iff h1).mpr (dvd_mul_right p _)
      rw [← hQ_eq] at h2; exact (Nat.dvd_mod_iff h1).mp h2
    have hnp2Q : ¬ p ^ 2 ∣ Q := by
      intro hp2Q
      have hQ0 : (Q : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Q (p ^ 2)).mpr hp2Q
      rw [hQ0] at hQ_mod_p2
      have hcast : ((p * a ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast; exact hQ_mod_p2.symm
      have hp2_dvd : p ^ 2 ∣ p * a ^ (p - 1) := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp hcast
      rw [pow_two] at hp2_dvd
      have hp_dvd_ap : p ∣ a ^ (p - 1) := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2_dvd
      have hpa : p ∣ a := hp.dvd_of_dvd_pow hp_dvd_ap
      exact hp.not_dvd_one (hd_cop_a.gcd_eq_one ▸ Nat.dvd_gcd hpd hpa)
    set Q' := Q / p with hQ'_def
    have hQ_eq_pQ' : Q = p * Q' := (Nat.mul_div_cancel' hpQ).symm
    have hQ'_pos : 0 < Q' := by
      by_contra h0
      have : Q' = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero] at hQ_eq_pQ'; exact hQ_pos.ne' hQ_eq_pQ'
    have hnpQ' : ¬ p ∣ Q' := by
      intro h; apply hnp2Q; rw [hQ_eq_pQ', pow_two]; exact mul_dvd_mul_left p h
    have hcop_pd_Q' : (p * d).Coprime Q' := by
      apply Nat.coprime_of_dvd
      intro l hl hlpd hlQ'
      rcases hl.dvd_mul.mp hlpd with hlp | hld
      · have h1 : l = p := ((Nat.dvd_prime hp).mp hlp).resolve_left hl.ne_one
        subst h1; exact hnpQ' hlQ'
      · have hlQ : l ∣ Q := by rw [hQ_eq_pQ']; exact dvd_mul_of_dvd_right hlQ' p
        have h1 : l = p := hcommon l hl hld hlQ
        subst h1; exact hnpQ' hlQ'
    have hmul_eq : (p * d) * Q' = b ^ e := by
      calc (p * d) * Q' = d * (p * Q') := by ring
        _ = d * Q := by rw [← hQ_eq_pQ']
        _ = b ^ e := hdQ_eq
    obtain ⟨s, t, hs_eq, ht_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop_pd_Q' hmul_eq
    have hs_pos : 0 < s := by
      by_contra h0
      have : s = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, zero_pow he0] at hs_eq
      have : 0 < p * d := Nat.mul_pos hp.pos hd_pos
      omega
    have ht_pos : 0 < t := by
      by_contra h0
      have : t = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, zero_pow he0] at ht_eq; omega
    have hst_eq : s * t = b := by
      have h1 : (s * t) ^ e = b ^ e := by rw [mul_pow, ← hs_eq, ← ht_eq, hmul_eq]
      exact Nat.pow_left_injective he0 h1
    have hst_cop : s.Coprime t :=
      (Nat.coprime_pow_right_iff he s t).mp
        ((Nat.coprime_pow_left_iff he s (t ^ e)).mp (by rw [← hs_eq, ← ht_eq]; exact hcop_pd_Q'))
    have hps : p ∣ s := hp.dvd_of_dvd_pow (by rw [← hs_eq]; exact dvd_mul_right p d)
    have hnpt : ¬ p ∣ t := fun hpt => hnpQ' (by rw [ht_eq]; exact dvd_pow hpt he0)
    refine ⟨s, t, hs_pos, ht_pos, hst_eq, hst_cop, ?_, Or.inr ⟨hpd, hps, hnpt, hs_eq, ?_⟩⟩
    · intro l hl hlt'
      have hlQ' : l ∣ Q' := by rw [ht_eq]; exact dvd_pow hlt' he0
      have hlQ : l ∣ Q := by rw [hQ_eq_pQ']; exact dvd_mul_of_dvd_right hlQ' p
      have hld : ¬ l ∣ d := fun h =>
        hl.not_dvd_one (hcop_pd_Q'.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right h p) hlQ')
      exact hprime_dvd_Q l hl hlQ hld
    · rw [hdiv_eq, hQ_eq_pQ', ht_eq]
  · have hcop_dQ : d.Coprime Q := by
      apply Nat.coprime_of_dvd
      intro l hl hld hlQ
      have h1 : l = p := hcommon l hl hld hlQ
      subst h1; exact hpd hld
    obtain ⟨s, t, hs_eq, ht_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop_dQ hdQ_eq
    have hs_pos : 0 < s := by
      by_contra h0
      have : s = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, zero_pow he0] at hs_eq; omega
    have ht_pos : 0 < t := by
      by_contra h0
      have : t = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, zero_pow he0] at ht_eq; omega
    have hst_eq : s * t = b := by
      have h1 : (s * t) ^ e = b ^ e := by rw [mul_pow, ← hs_eq, ← ht_eq, hdQ_eq]
      exact Nat.pow_left_injective he0 h1
    have hst_cop : s.Coprime t :=
      (Nat.coprime_pow_right_iff he s t).mp
        ((Nat.coprime_pow_left_iff he s (t ^ e)).mp (by rw [← hs_eq, ← ht_eq]; exact hcop_dQ))
    refine ⟨s, t, hs_pos, ht_pos, hst_eq, hst_cop, ?_, Or.inl ⟨hpd, hs_eq, ?_⟩⟩
    · intro l hl hlt'
      have hlQ : l ∣ Q := by rw [ht_eq]; exact dvd_pow hlt' he0
      have hld : ¬ l ∣ d := fun h =>
        hl.not_dvd_one (hcop_dQ.gcd_eq_one ▸ Nat.dvd_gcd h hlQ)
      exact hprime_dvd_Q l hl hlQ hld
    · rw [hdiv_eq, ht_eq]

end BealDistinctCycloAux

open BealDistinctCycloAux in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H1 := by
  intro a b c i j r ha hb hc hab hi hj hr _ hcop heq
  have hi_pos : 0 < i := by rcases hi with rfl | ⟨hip, _⟩ <;> [decide; exact hip.pos]
  have hj_pos : 0 < j := by rcases hj with rfl | ⟨hjp, _⟩ <;> [decide; exact hjp.pos]
  refine ⟨?_, ?_, ?_⟩
  · intro hr4 hec
    subst hr4
    obtain ⟨c0, rfl⟩ := hec
    rw [heq]; exact ⟨c0 ^ 4, by ring⟩
  · intro hri hip hio
    subst hri
    exact cyclotomic_sub_descent ha hb hc hab hcop.1 hcop.2 hip hio hj_pos heq
  · intro hrj hjp hjo
    subst hrj
    exact cyclotomic_sub_descent hb ha hc hab.symm hcop.2 hcop.1 hjp hjo hi_pos
      (by rw [add_comm]; exact heq)
