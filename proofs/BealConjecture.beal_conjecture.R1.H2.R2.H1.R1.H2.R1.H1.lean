import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R2.H1.R1.H2.R1.H1`

Establishes local mod-8/16/3/5 obstructions and equal-exponent cyclotomic cofactor descent
for the pure-`ℕ` sum equation `a^p + b^q = w^4`.
-/

private lemma odd_pow_mod_eight {n k : ℕ} (hn : n % 2 = 1) (hk : k % 2 = 1) :
    n ^ k % 8 = n % 8 := by
  have hk' : k = 2 * (k / 2) + 1 := by omega
  have hsq : n ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
    have hodd : (n % 8) % 2 = 1 := by omega
    generalize n % 8 = r at hlt hodd ⊢
    interval_cases r <;> omega
  rw [hk', pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow]
  simp

private lemma even_pow_mod_eight {n k : ℕ} (hn : 2 ∣ n) (hk : 3 ≤ k) :
    n ^ k % 8 = 0 := by
  obtain ⟨m, rfl⟩ := hn
  have h3 : 8 ∣ (2 * m) ^ 3 := ⟨m ^ 3, by ring⟩
  exact Nat.mod_eq_zero_of_dvd (dvd_trans h3 (pow_dvd_pow (2 * m) hk))

private lemma pow4_mod_sixteen_of_even {n : ℕ} (hn : 2 ∣ n) : n ^ 4 % 16 = 0 := by
  obtain ⟨m, rfl⟩ := hn
  exact Nat.mod_eq_zero_of_dvd ⟨m ^ 4, by ring⟩

private lemma pow4_mod_sixteen_of_odd {n : ℕ} (hn : n % 2 = 1) : n ^ 4 % 16 = 1 := by
  rw [Nat.pow_mod]
  have hlt : n % 16 < 16 := Nat.mod_lt n (by decide)
  have hodd : (n % 16) % 2 = 1 := by omega
  generalize n % 16 = r at hlt hodd ⊢
  interval_cases r <;> omega

private lemma pow4_mod_three (n : ℕ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  rw [Nat.pow_mod]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize n % 3 = r at hlt ⊢
  interval_cases r <;> decide

private lemma pow4_mod_five (n : ℕ) : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
  rw [Nat.pow_mod]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  generalize n % 5 = r at hlt ⊢
  interval_cases r <;> decide

private lemma exists_pow_four_of_mul_eq_pow_four {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) (h : a * b = c ^ 4) :
    (∃ u : ℕ, 0 < u ∧ a = u ^ 4) ∧ (∃ v : ℕ, 0 < v ∧ b = v ^ 4) := by
  have hfact : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y → x * y = c ^ 4 →
      ∃ u : ℕ, 0 < u ∧ x = u ^ 4 := by
    intro x y hx hy hxy hxyc
    let u := ∏ q ∈ x.primeFactors, q ^ (c.factorization q)
    refine ⟨u, ?_, ?_⟩
    · apply Finset.prod_pos
      intro q hq
      exact pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    · have hu4 : u ^ 4 = ∏ q ∈ x.primeFactors, q ^ (4 * c.factorization q) := by
        dsimp only [u]
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro q _
        rw [← pow_mul, mul_comm]
      rw [hu4]
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx.ne']
      rw [Finsupp.prod, Nat.support_factorization]
      apply Finset.prod_congr rfl
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_x : q ∣ x := Nat.dvd_of_mem_primeFactors hq
      have hq_ndvd_y : ¬ q ∣ y := by
        intro hqy
        exact hq_prime.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_x hqy)
      have hy0 : y.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_ndvd_y
      have hmul : (x * y).factorization q = x.factorization q + y.factorization q :=
        Nat.factorization_mul hx.ne' hy.ne' ▸ Finsupp.add_apply _ _ q
      have hc4 : (c ^ 4).factorization q = 4 * c.factorization q := by
        rw [Nat.factorization_pow]; rfl
      have heqf : x.factorization q = 4 * c.factorization q := by
        rw [← hc4, ← hxyc, hmul, hy0, add_zero]
      rw [heqf]
  exact ⟨hfact a b ha hb hcop h, hfact b a hb ha hcop.symm (by rw [mul_comm]; exact h)⟩

private lemma add_pow_zmod_sq {n : ℕ} (a b : ZMod n) (hb : b ^ 2 = 0) :
    ∀ i : ℕ, (a + b) ^ i = a ^ i + (i : ZMod n) * a ^ (i - 1) * b
  | 0 => by simp
  | 1 => by simp
  | j + 2 => by
    have ih := add_pow_zmod_sq a b hb (j + 1)
    rw [pow_succ, ih]
    have hsub : j + 1 - 1 = j := rfl
    have hsub2 : j + 2 - 1 = j + 1 := rfl
    rw [hsub, hsub2]
    push_cast
    linear_combination ((j : ZMod n) + 1) * a ^ j * hb

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro p q a b w hp hq hp2 hq2 ha hb hw hab haw hbw hev heq
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have h2_cases :
      (2 ∣ w ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ (a ^ p + b ^ q) % 16 = 0) ∨
      (2 ∣ a ∧ b % 2 = 1 ∧ w % 2 = 1 ∧ b % 8 = 1 ∧ (a ^ p + b ^ q) % 16 = 1) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ (a ^ p + b ^ q) % 16 = 1) := by
    by_cases h2w : 2 ∣ w
    · left
      have ha2 : a % 2 = 1 := by
        by_contra h
        exact (by decide : ¬ 2 ∣ 1) (haw.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2w)
      have hb2 : b % 2 = 1 := by
        by_contra h
        exact (by decide : ¬ 2 ∣ 1) (hbw.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2w)
      have h16 : (a ^ p + b ^ q) % 16 = 0 := by
        rw [heq]; exact pow4_mod_sixteen_of_even h2w
      have h8 : (a ^ p + b ^ q) % 8 = 0 := by omega
      have hap8 : a ^ p % 8 = a % 8 := odd_pow_mod_eight ha2 hp_odd
      have hbq8 : b ^ q % 8 = b % 8 := odd_pow_mod_eight hb2 hq_odd
      have hab8 : (a + b) % 8 = 0 := by omega
      exact ⟨h2w, ha2, hb2, hab8, h16⟩
    · have hw2 : w % 2 = 1 := by omega
      have h16 : (a ^ p + b ^ q) % 16 = 1 := by
        rw [heq]; exact pow4_mod_sixteen_of_odd hw2
      by_cases h2a : 2 ∣ a
      · right; left
        have hb2 : b % 2 = 1 := by
          by_contra h
          exact (by decide : ¬ 2 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd h2a (Nat.dvd_of_mod_eq_zero (by omega)))
        have hap8 : a ^ p % 8 = 0 := even_pow_mod_eight h2a (by omega)
        have hbq8 : b ^ q % 8 = b % 8 := odd_pow_mod_eight hb2 hq_odd
        have hb8 : b % 8 = 1 := by omega
        exact ⟨h2a, hb2, hw2, hb8, h16⟩
      · right; right
        have h2b : 2 ∣ b := by
          rcases Nat.prime_two.dvd_mul.mp hev with h2ab | h2w'
          · exact (Nat.prime_two.dvd_mul.mp h2ab).resolve_left h2a
          · exact absurd h2w' h2w
        have ha2 : a % 2 = 1 := by omega
        have hbq8 : b ^ q % 8 = 0 := even_pow_mod_eight h2b (by omega)
        have hap8 : a ^ p % 8 = a % 8 := odd_pow_mod_eight ha2 hp_odd
        have ha8 : a % 8 = 1 := by omega
        exact ⟨h2b, ha2, hw2, ha8, h16⟩
  have h3m : (a ^ p + b ^ q) % 3 = 0 ∨ (a ^ p + b ^ q) % 3 = 1 := by
    rw [heq]; exact pow4_mod_three w
  have h5m : (a ^ p + b ^ q) % 5 = 0 ∨ (a ^ p + b ^ q) % 5 = 1 := by
    rw [heq]; exact pow4_mod_five w
  refine ⟨h2_cases, h3m, h5m, ?_⟩
  intro hpq
  subst hpq
  have hp_odd_prop : Odd p := hp.odd_of_ne_two (by omega)
  have hp1_even : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp_odd_prop
    exact ⟨k, by omega⟩
  set d := a + b with hd_def
  have hd_pos : 0 < d := Nat.add_pos_left ha b
  have hd_dvd : d ∣ a ^ p + b ^ p := hp_odd_prop.nat_add_dvd_pow_add_pow a b
  set Q := (a ^ p + b ^ p) / d with hQ_def
  have hdQ_eq : d * Q = w ^ 4 := by
    rw [Nat.mul_div_cancel' hd_dvd, heq]
  have hQ_pos : 0 < Q := by
    by_contra h0
    have hQz : Q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hQz, mul_zero] at hdQ_eq
    exact (pow_pos hw 4).ne' hdQ_eq.symm
  have hQ_int : (Q : ℤ) = ∑ i ∈ Finset.range p, (a : ℤ) ^ i * (-(b : ℤ)) ^ (p - 1 - i) := by
    have hd_ne : ((a : ℤ) + (b : ℤ)) ≠ 0 := by omega
    apply mul_left_cancel₀ hd_ne
    have h1 : ((a : ℤ) + (b : ℤ)) * (Q : ℤ) = (a : ℤ) ^ p + (b : ℤ) ^ p := by
      have hN : (a + b) * Q = a ^ p + b ^ p := Nat.mul_div_cancel' hd_dvd
      exact_mod_cast hN
    rw [h1, mul_comm]
    have hgeom := geom_sum₂_mul (a : ℤ) (-(b : ℤ)) p
    rw [sub_neg_eq_add, hp_odd_prop.neg_pow, sub_neg_eq_add] at hgeom
    exact hgeom.symm
  have hQ_zmod : ∀ m : ℕ, (Q : ZMod m) =
      ∑ i ∈ Finset.range p, (a : ZMod m) ^ i * (-(b : ZMod m)) ^ (p - 1 - i) := by
    intro m
    have h := congrArg (fun z : ℤ => (z : ZMod m)) hQ_int
    push_cast at h
    exact h
  have hd_cop_b : d.Coprime b := by
    apply Nat.coprime_of_dvd
    intro r hr hrd hrb
    have hra : r ∣ a := (Nat.dvd_add_left hrb).mp hrd
    exact hr.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hra hrb)
  have h_common_prime : ∀ r : ℕ, r.Prime → r ∣ d → r ∣ Q → r = p := by
    intro r hr hrd hrQ
    have : Fact r.Prime := ⟨hr⟩
    have hd0 : (d : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff d r).mpr hrd
    have ha_mod : (a : ZMod r) = -(b : ZMod r) := by
      have h : (a : ZMod r) + (b : ZMod r) = 0 := by
        simpa [hd_def, Nat.cast_add] using hd0
      linear_combination h
    have hQmod : (Q : ZMod r) = (p : ZMod r) * (-(b : ZMod r)) ^ (p - 1) := by
      rw [hQ_zmod r]
      have hterm : ∀ i ∈ Finset.range p,
          (a : ZMod r) ^ i * (-(b : ZMod r)) ^ (p - 1 - i) = (-(b : ZMod r)) ^ (p - 1) := by
        intro i hi
        have hip : i < p := Finset.mem_range.mp hi
        rw [ha_mod, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hQ0 : (Q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff Q r).mpr hrQ
    rw [hQmod] at hQ0
    have hb0 : (b : ZMod r) ≠ 0 := by
      intro hbz
      have hrb : r ∣ b := (ZMod.natCast_eq_zero_iff b r).mp hbz
      exact hr.not_dvd_one (hd_cop_b.gcd_eq_one ▸ Nat.dvd_gcd hrd hrb)
    have hnbp0 : (-(b : ZMod r)) ^ (p - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb0)
    have hp0 : (p : ZMod r) = 0 := (mul_eq_zero.mp hQ0).resolve_right hnbp0
    have hrp : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp hp0
    exact ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
  have hprime_dvd_Q : ∀ l : ℕ, l.Prime → l ∣ Q → ¬ l ∣ d → 2 * p ∣ l - 1 := by
    intro l hl hlQ hld
    have hl_ne2 : l ≠ 2 := by
      rintro rfl
      have h2w4 : 2 ∣ w ^ 4 := by rw [← hdQ_eq]; exact dvd_mul_of_dvd_right hlQ d
      have h2w : 2 ∣ w := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2w4
      have ha2 : a % 2 = 1 := by
        by_contra h
        exact (by decide : ¬ 2 ∣ 1) (haw.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2w)
      have hb2 : b % 2 = 1 := by
        by_contra h
        exact (by decide : ¬ 2 ∣ 1) (hbw.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2w)
      have hQ_odd : (Q : ZMod 2) = 1 := by
        rw [hQ_zmod 2]
        have ha2z : (a : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, ha2]; rfl
        have hb2z : (b : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hb2]; rfl
        have hp2z : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hp_odd]; rfl
        have hneg1 : (-1 : ZMod 2) = 1 := by decide
        simp [ha2z, hb2z, hneg1, hp2z]
      have hQ_zero : (Q : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff Q 2).mpr hlQ
      rw [hQ_zero] at hQ_odd
      exact zero_ne_one hQ_odd
    have hl_ndvd_b : ¬ l ∣ b := by
      intro hlb
      have hsum : a ^ p + b ^ p = d * Q := by rw [hdQ_eq, heq]
      have hl_sum : l ∣ a ^ p + b ^ p := by rw [hsum]; exact dvd_mul_of_dvd_right hlQ d
      have hla_p : l ∣ a ^ p := (Nat.dvd_add_left (dvd_pow hlb (by omega))).mp hl_sum
      have hla : l ∣ a := hl.dvd_of_dvd_pow hla_p
      exact hl.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hla hlb)
    have : Fact l.Prime := ⟨hl⟩
    have hb0 : (b : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hnb0 : (-(b : ZMod l)) ≠ 0 := neg_ne_zero.mpr hb0
    have hd0 : (d : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hQ0 : (Q : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff Q l).mpr hlQ
    have hapZ : (a : ZMod l) ^ p = (-(b : ZMod l)) ^ p := by
      have hN : a ^ p + b ^ p = d * Q := by rw [hdQ_eq, heq]
      have h := congrArg (fun n : ℕ => (n : ZMod l)) hN
      push_cast at h
      rw [hQ0, mul_zero] at h
      rw [hp_odd_prop.neg_pow]
      linear_combination h
    set x : ZMod l := (a : ZMod l) * (-(b : ZMod l))⁻¹
    have hx_pow : x ^ p = 1 := by
      dsimp only [x]
      rw [mul_pow, hapZ, ← mul_pow, mul_inv_cancel₀ hnb0, one_pow]
    have hx_ne1 : x ≠ 1 := by
      intro hx1
      have habZ : (a : ZMod l) = -(b : ZMod l) := by
        calc
          (a : ZMod l) = x * (-(b : ZMod l)) := by
            dsimp only [x]; rw [mul_assoc, inv_mul_cancel₀ hnb0, mul_one]
          _ = 1 * (-(b : ZMod l)) := by rw [hx1]
          _ = -(b : ZMod l) := one_mul _
      have hd_zero : (d : ZMod l) = 0 := by
        dsimp only [d]
        push_cast
        linear_combination habZ
      exact hd0 hd_zero
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hx_pow
      exact zero_ne_one hx_pow
    let ux : (ZMod l)ˣ := Units.mk0 x hx0
    have hux_pow : ux ^ p = 1 := by ext; simpa [ux] using hx_pow
    have hux_ne1 : ux ≠ 1 := fun h => hx_ne1 (by simpa [ux] using congrArg Units.val h)
    have hord_dvd : orderOf ux ∣ p := orderOf_dvd_of_pow_eq_one hux_pow
    have hord_ne1 : orderOf ux ≠ 1 := fun h1 => hux_ne1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf ux = p := ((Nat.dvd_prime hp).mp hord_dvd).resolve_left hord_ne1
    have hp_dvd : p ∣ l - 1 := by
      rw [← ZMod.card_units l, ← hord_eq]
      exact orderOf_dvd_card
    have hl_odd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left hl_ne2
    have h2_dvd : 2 ∣ l - 1 := by omega
    have h2p_cop : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    exact h2p_cop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  by_cases hpd : p ∣ d
  · have hQ_mod_p2 : ((Q : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) ^ (p - 1) := by
      have hd2_dvd : p ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hpd 2
      have hd2_zero : (d : ZMod (p ^ 2)) ^ 2 = 0 := by
        have h := (ZMod.natCast_eq_zero_iff (d ^ 2) (p ^ 2)).mpr hd2_dvd
        push_cast at h; exact h
      have ha_cast : (a : ZMod (p ^ 2)) = (-(b : ZMod (p ^ 2))) + (d : ZMod (p ^ 2)) := by
        have h : (d : ZMod (p ^ 2)) = (a : ZMod (p ^ 2)) + (b : ZMod (p ^ 2)) := by
          dsimp only [d]; push_cast; rfl
        linear_combination -h
      rw [hQ_zmod (p ^ 2)]
      have hterm : ∀ i ∈ Finset.range p,
          (a : ZMod (p ^ 2)) ^ i * (-(b : ZMod (p ^ 2))) ^ (p - 1 - i) =
          (-(b : ZMod (p ^ 2))) ^ (p - 1) +
            (i : ZMod (p ^ 2)) * (-(b : ZMod (p ^ 2))) ^ (p - 2) * (d : ZMod (p ^ 2)) := by
        intro i hi
        have hip : i < p := Finset.mem_range.mp hi
        rw [ha_cast, add_pow_zmod_sq (-(b : ZMod (p ^ 2))) (d : ZMod (p ^ 2)) hd2_zero i]
        rw [add_mul, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
        cases i with
        | zero => simp
        | succ j =>
          have hj : j + (p - 1 - (j + 1)) = p - 2 := by omega
          calc
            (-(b : ZMod (p ^ 2))) ^ (p - 1) +
                ((j + 1 : ℕ) : ZMod (p ^ 2)) * (-(b : ZMod (p ^ 2))) ^ j * (d : ZMod (p ^ 2)) *
                  (-(b : ZMod (p ^ 2))) ^ (p - 1 - (j + 1))
              = (-(b : ZMod (p ^ 2))) ^ (p - 1) +
                ((j + 1 : ℕ) : ZMod (p ^ 2)) *
                  ((-(b : ZMod (p ^ 2))) ^ j * (-(b : ZMod (p ^ 2))) ^ (p - 1 - (j + 1))) *
                  (d : ZMod (p ^ 2)) := by ring
            _ = (-(b : ZMod (p ^ 2))) ^ (p - 1) +
                ((j + 1 : ℕ) : ZMod (p ^ 2)) * (-(b : ZMod (p ^ 2))) ^ (p - 2) *
                  (d : ZMod (p ^ 2)) := by rw [← pow_add, hj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, hp1_even.neg_pow]
      have hsum_zero :
          (∑ i ∈ Finset.range p,
            (i : ZMod (p ^ 2)) * (-(b : ZMod (p ^ 2))) ^ (p - 2) * (d : ZMod (p ^ 2))) = 0 := by
        have hpull :
            (∑ i ∈ Finset.range p,
              (i : ZMod (p ^ 2)) * (-(b : ZMod (p ^ 2))) ^ (p - 2) * (d : ZMod (p ^ 2))) =
            ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) *
              (-(b : ZMod (p ^ 2))) ^ (p - 2) := by
          rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hpull]
        have hp_dvd_sum : p ∣ ∑ i ∈ Finset.range p, i := by
          rw [Finset.sum_range_id]
          refine ⟨(p - 1) / 2, ?_⟩
          have h2 : p - 1 = 2 * ((p - 1) / 2) := by omega
          calc
            p * (p - 1) / 2 = p * (2 * ((p - 1) / 2)) / 2 := by rw [← h2]
            _ = 2 * (p * ((p - 1) / 2)) / 2 := by ring_nf
            _ = p * ((p - 1) / 2) := Nat.mul_div_right _ (by decide)
        have hp2_dvd : p ^ 2 ∣ (∑ i ∈ Finset.range p, i) * d := by
          rw [pow_two]; exact mul_dvd_mul hp_dvd_sum hpd
        have hz : (((∑ i ∈ Finset.range p, i) * d : ℕ) : ZMod (p ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hp2_dvd
        rw [Nat.cast_mul] at hz
        rw [hz, zero_mul]
      rw [hsum_zero, add_zero]
    have hpQ : p ∣ Q := by
      have hQ_eq : Q % p ^ 2 = (p * b ^ (p - 1)) % p ^ 2 := by
        have h := congrArg ZMod.val hQ_mod_p2
        rw [ZMod.val_natCast] at h
        have hcast : (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) ^ (p - 1) =
            ((p * b ^ (p - 1) : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
        rw [hcast, ZMod.val_natCast] at h
        exact h
      have h1 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      have h2 : p ∣ (p * b ^ (p - 1)) % p ^ 2 := (Nat.dvd_mod_iff h1).mpr (dvd_mul_right p _)
      rw [← hQ_eq] at h2
      exact (Nat.dvd_mod_iff h1).mp h2
    have hnp2Q : ¬ p ^ 2 ∣ Q := by
      intro hp2Q
      have hQ0 : (Q : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Q (p ^ 2)).mpr hp2Q
      rw [hQ0] at hQ_mod_p2
      have hcast : ((p * b ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast; exact hQ_mod_p2.symm
      have hp2_dvd : p ^ 2 ∣ p * b ^ (p - 1) := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp hcast
      rw [pow_two] at hp2_dvd
      have hpb : p ∣ b := hp.dvd_of_dvd_pow ((mul_dvd_mul_iff_left hp.ne_zero).mp hp2_dvd)
      exact hp.not_dvd_one (hd_cop_b.gcd_eq_one ▸ Nat.dvd_gcd hpd hpb)
    set Q' := Q / p with hQ'_def
    have hQ_eq_pQ' : Q = p * Q' := (Nat.mul_div_cancel' hpQ).symm
    have hQ'_pos : 0 < Q' := by
      by_contra h0
      have : Q' = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero] at hQ_eq_pQ'
      exact hQ_pos.ne' hQ_eq_pQ'
    have hnpQ' : ¬ p ∣ Q' := by
      intro h; apply hnp2Q; rw [hQ_eq_pQ', pow_two]; exact mul_dvd_mul_left p h
    have hcop_pd_Q' : (p * d).Coprime Q' := by
      apply Nat.coprime_of_dvd
      intro r hr hrpd hrQ'
      rcases hr.dvd_mul.mp hrpd with hrp | hrd
      · have rfl_p : r = p := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
        subst rfl_p; exact hnpQ' hrQ'
      · have hrQ : r ∣ Q := by rw [hQ_eq_pQ']; exact dvd_mul_of_dvd_right hrQ' p
        have rfl_p : r = p := h_common_prime r hr hrd hrQ
        subst rfl_p; exact hnpQ' hrQ'
    have hmul_eq : (p * d) * Q' = w ^ 4 := by
      calc (p * d) * Q' = d * (p * Q') := by ring
        _ = d * Q := by rw [← hQ_eq_pQ']
        _ = w ^ 4 := hdQ_eq
    obtain ⟨⟨u, hu_pos, hu_eq⟩, ⟨v, hv_pos, hv_eq⟩⟩ :=
      exists_pow_four_of_mul_eq_pow_four (Nat.mul_pos hp.pos hd_pos) hQ'_pos hcop_pd_Q' hmul_eq
    have huv_eq : u * v = w := by
      have h4 : (u * v) ^ 4 = w ^ 4 := by rw [mul_pow, ← hu_eq, ← hv_eq, hmul_eq]
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) h4
    have huv_cop : u.Coprime v := by
      apply Nat.coprime_of_dvd
      intro r hr hru hrv
      have hr1 : r ∣ p * d := by rw [hu_eq]; exact dvd_pow hru (by decide)
      have hr2 : r ∣ Q' := by rw [hv_eq]; exact dvd_pow hrv (by decide)
      exact hr.not_dvd_one (hcop_pd_Q'.gcd_eq_one ▸ Nat.dvd_gcd hr1 hr2)
    have hpu : p ∣ u := hp.dvd_of_dvd_pow (by rw [← hu_eq]; exact dvd_mul_right p d)
    have hnpv : ¬ p ∣ v := fun hpv => hnpQ' (by rw [hv_eq]; exact dvd_pow hpv (by decide))
    refine ⟨u, v, hu_pos, hv_pos, huv_eq, huv_cop, ?_, Or.inr ⟨hpd, hpu, hnpv, hu_eq, ?_⟩⟩
    · intro l hl hlv
      have hlQ' : l ∣ Q' := by rw [hv_eq]; exact dvd_pow hlv (by decide)
      have hlQ : l ∣ Q := by rw [hQ_eq_pQ']; exact dvd_mul_of_dvd_right hlQ' p
      have hld : ¬ l ∣ d := fun h =>
        hl.not_dvd_one (hcop_pd_Q'.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right h p) hlQ')
      exact hprime_dvd_Q l hl hlQ hld
    · rw [hQ_eq_pQ', hv_eq]
  · have hcop_dQ : d.Coprime Q := by
      apply Nat.coprime_of_dvd
      intro r hr hrd hrQ
      have rfl_p : r = p := h_common_prime r hr hrd hrQ
      subst rfl_p; exact hpd hrd
    obtain ⟨⟨u, hu_pos, hu_eq⟩, ⟨v, hv_pos, hv_eq⟩⟩ :=
      exists_pow_four_of_mul_eq_pow_four hd_pos hQ_pos hcop_dQ hdQ_eq
    have huv_eq : u * v = w := by
      have h4 : (u * v) ^ 4 = w ^ 4 := by rw [mul_pow, ← hu_eq, ← hv_eq, hdQ_eq]
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) h4
    have huv_cop : u.Coprime v := by
      apply Nat.coprime_of_dvd
      intro r hr hru hrv
      have hr1 : r ∣ d := by rw [hu_eq]; exact dvd_pow hru (by decide)
      have hr2 : r ∣ Q := by rw [hv_eq]; exact dvd_pow hrv (by decide)
      exact hr.not_dvd_one (hcop_dQ.gcd_eq_one ▸ Nat.dvd_gcd hr1 hr2)
    refine ⟨u, v, hu_pos, hv_pos, huv_eq, huv_cop, ?_, Or.inl ⟨hpd, hu_eq, ?_⟩⟩
    · intro l hl hlv
      have hlQ : l ∣ Q := by rw [hv_eq]; exact dvd_pow hlv (by decide)
      have hld : ¬ l ∣ d := fun h => hl.not_dvd_one (hcop_dQ.gcd_eq_one ▸ Nat.dvd_gcd h hlQ)
      exact hprime_dvd_Q l hl hlQ hld
    · exact hv_eq
