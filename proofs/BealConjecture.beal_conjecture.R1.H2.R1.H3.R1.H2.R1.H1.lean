import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2.R1.H1`

Establishes pairwise coprimality, exact 2-adic/mod-8/mod-16 parity obstructions, mod-3 and mod-5
obstructions, and equal-exponent cyclotomic cofactor descent for `A^4 + B^p = C^q`.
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
  have h3 : 8 ∣ (2 * m) ^ 3 := by
    refine ⟨m ^ 3, ?_⟩
    ring
  have hk' : (2 * m) ^ 3 ∣ (2 * m) ^ k := pow_dvd_pow (2 * m) hk
  exact Nat.mod_eq_zero_of_dvd (dvd_trans h3 hk')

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
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_pow (by decide)] at h
    exact (Nat.mul_pos ha hb).ne' h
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
      rw [Finsupp.prod]
      rw [Nat.support_factorization]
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
        rw [Nat.factorization_pow]
        rfl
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

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro A B C p q hA hB hC hp hpprime hq hqprime hgcd heq
  have hAB : A.Coprime B := hgcd
  have hp_odd : p % 2 = 1 := by
    rcases hpprime.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hq_odd : q % 2 = 1 := by
    rcases hqprime.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hAC : A.Coprime C := by
    apply Nat.coprime_of_dvd
    intro r hr hrA hrC
    have hrA4 : r ∣ A ^ 4 := dvd_pow hrA (by decide)
    have hrCq : r ∣ C ^ q := dvd_pow hrC (by omega)
    have hrBp : r ∣ B ^ p := (Nat.dvd_add_right hrA4).mp (heq ▸ hrCq)
    exact hr.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd hrA (hr.dvd_of_dvd_pow hrBp))
  have hBC : B.Coprime C := by
    apply Nat.coprime_of_dvd
    intro r hr hrB hrC
    have hrBp : r ∣ B ^ p := dvd_pow hrB (by omega)
    have hrCq : r ∣ C ^ q := dvd_pow hrC (by omega)
    have hrA4 : r ∣ A ^ 4 := (Nat.dvd_add_left hrBp).mp (heq ▸ hrCq)
    exact hr.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd (hr.dvd_of_dvd_pow hrA4) hrB)
  have h2_cases :
      (2 ∣ A ∧ B % 2 = 1 ∧ C % 2 = 1 ∧ B % 8 = C % 8 ∧ B ^ p % 16 = C ^ q % 16) ∨
      (2 ∣ B ∧ A % 2 = 1 ∧ C % 2 = 1 ∧ C % 8 = 1 ∧ (B ^ p + 1) % 16 = C ^ q % 16) ∨
      (2 ∣ C ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ B % 8 = 7 ∧ (B ^ p + 1) % 16 = C ^ q % 16) := by
    by_cases h2A : 2 ∣ A
    · left
      have hB2 : B % 2 = 1 := by
        by_contra h
        have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero (by omega)
        exact (by decide : ¬ 2 ∣ 1) (hAB.gcd_eq_one ▸ Nat.dvd_gcd h2A h2B)
      have hC2 : C % 2 = 1 := by
        by_contra h
        have h2C : 2 ∣ C := Nat.dvd_of_mod_eq_zero (by omega)
        exact (by decide : ¬ 2 ∣ 1) (hAC.gcd_eq_one ▸ Nat.dvd_gcd h2A h2C)
      have hA16 : A ^ 4 % 16 = 0 := pow4_mod_sixteen_of_even h2A
      have h16 : B ^ p % 16 = C ^ q % 16 := by
        have h := congrArg (· % 16) heq
        omega
      have h8 : B ^ p % 8 = C ^ q % 8 := by omega
      rw [odd_pow_mod_eight hB2 hp_odd, odd_pow_mod_eight hC2 hq_odd] at h8
      exact ⟨h2A, hB2, hC2, h8, h16⟩
    · have hA2 : A % 2 = 1 := by omega
      by_cases h2B : 2 ∣ B
      · right; left
        have hC2 : C % 2 = 1 := by
          by_contra h
          have h2C : 2 ∣ C := Nat.dvd_of_mod_eq_zero (by omega)
          exact (by decide : ¬ 2 ∣ 1) (hBC.gcd_eq_one ▸ Nat.dvd_gcd h2B h2C)
        have hA16 : A ^ 4 % 16 = 1 := pow4_mod_sixteen_of_odd hA2
        have h16 : (B ^ p + 1) % 16 = C ^ q % 16 := by
          have h := congrArg (· % 16) heq
          omega
        have hBp8 : B ^ p % 8 = 0 := even_pow_mod_eight h2B (by omega)
        have hCq8 : C ^ q % 8 = 1 := by omega
        rw [odd_pow_mod_eight hC2 hq_odd] at hCq8
        exact ⟨h2B, hA2, hC2, hCq8, h16⟩
      · right; right
        have hB2 : B % 2 = 1 := by omega
        have h2C : 2 ∣ C := by
          have hA4_2 : A ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hA2]
          have hBp_2 : B ^ p % 2 = 1 := by rw [Nat.pow_mod, hB2, one_pow]; decide
          have hCq_2 : C ^ q % 2 = 0 := by
            have h := congrArg (· % 2) heq
            omega
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two (Nat.dvd_of_mod_eq_zero hCq_2)
        have hA16 : A ^ 4 % 16 = 1 := pow4_mod_sixteen_of_odd hA2
        have h16 : (B ^ p + 1) % 16 = C ^ q % 16 := by
          have h := congrArg (· % 16) heq
          omega
        have hCq8 : C ^ q % 8 = 0 := even_pow_mod_eight h2C (by omega)
        have hBp8 : B ^ p % 8 = 7 := by omega
        rw [odd_pow_mod_eight hB2 hp_odd] at hBp8
        exact ⟨h2C, hA2, hB2, hBp8, h16⟩
  have hev : 2 ∣ A * B * C := by
    rcases h2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h B) C
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h A) C
    · exact dvd_mul_of_dvd_right h (A * B)
  have h3m : C ^ q % 3 = B ^ p % 3 ∨ C ^ q % 3 = (B ^ p + 1) % 3 := by
    have h := congrArg (· % 3) heq
    rcases pow4_mod_three A with h0 | h1
    · left; omega
    · right; omega
  have h5m : C ^ q % 5 = B ^ p % 5 ∨ C ^ q % 5 = (B ^ p + 1) % 5 := by
    have h := congrArg (· % 5) heq
    rcases pow4_mod_five A with h0 | h1
    · left; omega
    · right; omega
  refine ⟨hAC, hBC, hev, h2_cases, h3m, h5m, ?_⟩
  intro hpq
  subst hpq
  have hA_pos : 0 < A := Nat.pos_of_ne_zero hA
  have hB_pos : 0 < B := Nat.pos_of_ne_zero hB
  have hC_pos : 0 < C := Nat.pos_of_ne_zero hC
  have hBp_lt_Cp : B ^ p < C ^ p := by
    have hA4_pos : 0 < A ^ 4 := pow_pos hA_pos 4
    omega
  have hBC_lt : B < C := by
    by_contra hle
    have hCB : C ≤ B := Nat.le_of_not_lt hle
    exact (Nat.not_lt.mpr (Nat.pow_le_pow_left hCB p)) hBp_lt_Cp
  refine ⟨hBC_lt, ?_⟩
  set d := C - B with hd_def
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hBC_lt
  have hC_eq : C = B + d := by omega
  set Q := ∑ i ∈ Finset.range p, C ^ i * B ^ (p - 1 - i) with hQ_def
  have hdQ_eq : d * Q = A ^ 4 := by
    have hZ : ((d : ℤ) * (Q : ℤ)) = (C : ℤ) ^ p - (B : ℤ) ^ p := by
      have hgeom := geom_sum₂_mul (C : ℤ) (B : ℤ) p
      have hQ_cast : (Q : ℤ) = ∑ i ∈ Finset.range p, (C : ℤ) ^ i * (B : ℤ) ^ (p - 1 - i) := by
        simp [hQ_def]
      have hd_cast : (d : ℤ) = (C : ℤ) - (B : ℤ) := by
        omega
      rw [hQ_cast, hd_cast, mul_comm]
      exact hgeom
    have hZ2 : (C : ℤ) ^ p - (B : ℤ) ^ p = (A : ℤ) ^ 4 := by
      have heqZ : (A : ℤ) ^ 4 + (B : ℤ) ^ p = (C : ℤ) ^ p := by exact_mod_cast heq
      linarith
    have hZ3 : ((d * Q : ℕ) : ℤ) = ((A ^ 4 : ℕ) : ℤ) := by
      push_cast
      rw [hZ, hZ2]
    exact_mod_cast hZ3
  have hdiv_eq : (C ^ p - B ^ p) / (C - B) = Q := by
    have hsub : C ^ p - B ^ p = d * Q := by omega
    rw [hsub, ← hd_def, Nat.mul_div_cancel_left Q hd_pos]
  have hQ_pos : 0 < Q := by
    by_contra hQ0
    have hQz : Q = 0 := by omega
    rw [hQz, mul_zero] at hdQ_eq
    exact (pow_pos hA_pos 4).ne' hdQ_eq.symm
  have hd_cop_B : d.Coprime B := by
    apply Nat.coprime_of_dvd
    intro r hr hrd hrB
    have hrC : r ∣ C := by rw [hC_eq]; exact dvd_add hrB hrd
    exact hr.not_dvd_one (hBC.gcd_eq_one ▸ Nat.dvd_gcd hrB hrC)
  have h_common_prime : ∀ r : ℕ, r.Prime → r ∣ d → r ∣ Q → r = p := by
    intro r hr hrd hrQ
    have : Fact r.Prime := ⟨hr⟩
    have hd0 : (d : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff d r).mpr hrd
    have hCmod : (C : ZMod r) = (B : ZMod r) := by
      have h := congrArg (fun n : ℕ => (n : ZMod r)) hC_eq
      push_cast at h
      rw [hd0, add_zero] at h
      exact h
    have hQmod : (Q : ZMod r) = (p : ZMod r) * (B : ZMod r) ^ (p - 1) := by
      simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      have hterm : ∀ i ∈ Finset.range p,
          (C : ZMod r) ^ i * (B : ZMod r) ^ (p - 1 - i) = (B : ZMod r) ^ (p - 1) := by
        intro i hi
        have hip : i < p := Finset.mem_range.mp hi
        rw [hCmod, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hQ0 : (Q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff Q r).mpr hrQ
    rw [hQmod] at hQ0
    have hB0 : (B : ZMod r) ≠ 0 := by
      intro hBzero
      have hrB : r ∣ B := (ZMod.natCast_eq_zero_iff B r).mp hBzero
      exact hr.not_dvd_one (hd_cop_B.gcd_eq_one ▸ Nat.dvd_gcd hrd hrB)
    have hBp0 : (B : ZMod r) ^ (p - 1) ≠ 0 := pow_ne_zero _ hB0
    have hp0 : (p : ZMod r) = 0 := (mul_eq_zero.mp hQ0).resolve_right hBp0
    have hrp : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp hp0
    exact ((Nat.dvd_prime hpprime).mp hrp).resolve_left hr.ne_one
  have hprime_dvd_Q : ∀ l : ℕ, l.Prime → l ∣ Q → ¬ l ∣ d → 2 * p ∣ l - 1 := by
    intro l hl hlQ hld
    have hl_ne2 : l ≠ 2 := by
      rintro rfl
      have h2A4 : 2 ∣ A ^ 4 := by rw [← hdQ_eq]; exact dvd_mul_of_dvd_right hlQ d
      have h2A : 2 ∣ A := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2A4
      have hB2 : B % 2 = 1 := by
        by_contra h
        have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero (by omega)
        exact (by decide : ¬ 2 ∣ 1) (hAB.gcd_eq_one ▸ Nat.dvd_gcd h2A h2B)
      have hC2 : C % 2 = 1 := by
        by_contra h
        have h2C : 2 ∣ C := Nat.dvd_of_mod_eq_zero (by omega)
        exact (by decide : ¬ 2 ∣ 1) (hAC.gcd_eq_one ▸ Nat.dvd_gcd h2A h2C)
      have hQ_odd : (Q : ZMod 2) = 1 := by
        simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
        have hB2z : (B : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hB2]; rfl
        have hC2z : (C : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hC2]; rfl
        have hp2z : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hp_odd]; rfl
        simp [hB2z, hC2z, hp2z]
      have hQ_zero : (Q : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff Q 2).mpr hlQ
      rw [hQ_zero] at hQ_odd
      exact zero_ne_one hQ_odd
    have hl_ndvd_B : ¬ l ∣ B := by
      intro hlB
      have hCp_eq : C ^ p = B ^ p + d * Q := by omega
      have hlCp : l ∣ C ^ p := by
        rw [hCp_eq]
        exact dvd_add (dvd_pow hlB (by omega)) (dvd_mul_of_dvd_right hlQ d)
      have hlC : l ∣ C := hl.dvd_of_dvd_pow hlCp
      exact hl.not_dvd_one (hBC.gcd_eq_one ▸ Nat.dvd_gcd hlB hlC)
    have : Fact l.Prime := ⟨hl⟩
    have hB0 : (B : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hd0 : (d : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hQ0 : (Q : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff Q l).mpr hlQ
    have hCpZ : (C : ZMod l) ^ p = (B : ZMod l) ^ p := by
      have hCp_eq : C ^ p = B ^ p + d * Q := by omega
      have h := congrArg (fun n : ℕ => (n : ZMod l)) hCp_eq
      push_cast at h
      rw [hQ0, mul_zero, add_zero] at h
      exact h
    set x : ZMod l := (C : ZMod l) * (B : ZMod l)⁻¹
    have hx_pow : x ^ p = 1 := by
      dsimp only [x]
      rw [mul_pow, hCpZ, ← mul_pow, mul_inv_cancel₀ hB0, one_pow]
    have hx_ne1 : x ≠ 1 := by
      intro hx1
      have hCB : (C : ZMod l) = (B : ZMod l) := by
        calc
          (C : ZMod l) = x * (B : ZMod l) := by
            dsimp only [x]; rw [mul_assoc, inv_mul_cancel₀ hB0, mul_one]
          _ = 1 * (B : ZMod l) := by rw [hx1]
          _ = (B : ZMod l) := one_mul _
      have hCd : (C : ZMod l) = (B : ZMod l) + (d : ZMod l) := by
        have h := congrArg (fun n : ℕ => (n : ZMod l)) hC_eq
        push_cast at h
        exact h
      have hd_zero : (d : ZMod l) = 0 := by linear_combination hCB - hCd
      exact hd0 hd_zero
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hx_pow
      exact zero_ne_one hx_pow
    let ux : (ZMod l)ˣ := Units.mk0 x hx0
    have hux_pow : ux ^ p = 1 := by
      ext
      simpa [ux] using hx_pow
    have hux_ne1 : ux ≠ 1 := by
      intro h
      exact hx_ne1 (by simpa [ux] using congrArg Units.val h)
    have hord_dvd : orderOf ux ∣ p := orderOf_dvd_of_pow_eq_one hux_pow
    have hord_ne1 : orderOf ux ≠ 1 := fun h1 => hux_ne1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf ux = p := ((Nat.dvd_prime hpprime).mp hord_dvd).resolve_left hord_ne1
    have hp_dvd : p ∣ l - 1 := by
      rw [← ZMod.card_units l, ← hord_eq]
      exact orderOf_dvd_card
    have hl_odd : l % 2 = 1 := by
      rcases hl.eq_two_or_odd with rfl | h
      · exact absurd rfl hl_ne2
      · exact h
    have h2_dvd : 2 ∣ l - 1 := by omega
    have h2p_cop : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm]
      exact hpprime.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    exact h2p_cop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  by_cases hpd : p ∣ d
  · -- Ramified case: p ∣ C - B
    have hQ_mod_p2 : ((Q : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ (p - 1) := by
      have hd2_dvd : p ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hpd 2
      have hd2_zero : (d : ZMod (p ^ 2)) ^ 2 = 0 := by
        have h := (ZMod.natCast_eq_zero_iff (d ^ 2) (p ^ 2)).mpr hd2_dvd
        push_cast at h
        exact h
      have hC_cast : (C : ZMod (p ^ 2)) = (B : ZMod (p ^ 2)) + (d : ZMod (p ^ 2)) := by
        have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hC_eq
        push_cast at h
        exact h
      simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hC_cast]
      have hterm : ∀ i ∈ Finset.range p,
          ((B : ZMod (p ^ 2)) + (d : ZMod (p ^ 2))) ^ i * (B : ZMod (p ^ 2)) ^ (p - 1 - i) =
          (B : ZMod (p ^ 2)) ^ (p - 1) +
            (i : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ (p - 2) * (d : ZMod (p ^ 2)) := by
        intro i hi
        have hip : i < p := Finset.mem_range.mp hi
        rw [add_pow_zmod_sq (B : ZMod (p ^ 2)) (d : ZMod (p ^ 2)) hd2_zero i]
        rw [add_mul, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
        cases i with
        | zero => simp
        | succ j =>
          have hj : j + (p - 1 - (j + 1)) = p - 2 := by omega
          calc
            (B : ZMod (p ^ 2)) ^ (p - 1) +
                ((j + 1 : ℕ) : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ j * (d : ZMod (p ^ 2)) *
                  (B : ZMod (p ^ 2)) ^ (p - 1 - (j + 1))
              = (B : ZMod (p ^ 2)) ^ (p - 1) +
                ((j + 1 : ℕ) : ZMod (p ^ 2)) *
                  ((B : ZMod (p ^ 2)) ^ j * (B : ZMod (p ^ 2)) ^ (p - 1 - (j + 1))) *
                  (d : ZMod (p ^ 2)) := by ring
            _ = (B : ZMod (p ^ 2)) ^ (p - 1) +
                ((j + 1 : ℕ) : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ (p - 2) *
                  (d : ZMod (p ^ 2)) := by rw [← pow_add, hj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have hsum_zero :
          (∑ i ∈ Finset.range p,
            (i : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ (p - 2) * (d : ZMod (p ^ 2))) = 0 := by
        have hpull :
            (∑ i ∈ Finset.range p,
              (i : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ (p - 2) * (d : ZMod (p ^ 2))) =
            ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) *
              (B : ZMod (p ^ 2)) ^ (p - 2) := by
          rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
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
          rw [pow_two]
          exact mul_dvd_mul hp_dvd_sum hpd
        have hz : (((∑ i ∈ Finset.range p, i) * d : ℕ) : ZMod (p ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hp2_dvd
        rw [Nat.cast_mul] at hz
        rw [hz, zero_mul]
      rw [hsum_zero, add_zero]
    have hpQ : p ∣ Q := by
      have hQ_eq : Q % p ^ 2 = (p * B ^ (p - 1)) % p ^ 2 := by
        have h := congrArg ZMod.val hQ_mod_p2
        rw [ZMod.val_natCast] at h
        have hcast : (p : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ (p - 1) =
            ((p * B ^ (p - 1) : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
        rw [hcast, ZMod.val_natCast] at h
        exact h
      have h1 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      have h2 : p ∣ (p * B ^ (p - 1)) % p ^ 2 :=
        (Nat.dvd_mod_iff h1).mpr (dvd_mul_right p _)
      rw [← hQ_eq] at h2
      exact (Nat.dvd_mod_iff h1).mp h2
    have hnp2Q : ¬ p ^ 2 ∣ Q := by
      intro hp2Q
      have hQ0 : (Q : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Q (p ^ 2)).mpr hp2Q
      rw [hQ0] at hQ_mod_p2
      have hcast : ((p * B ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast
        exact hQ_mod_p2.symm
      have hp2_dvd : p ^ 2 ∣ p * B ^ (p - 1) := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp hcast
      rw [pow_two] at hp2_dvd
      have hp_dvd_Bp : p ∣ B ^ (p - 1) := (mul_dvd_mul_iff_left hpprime.ne_zero).mp hp2_dvd
      have hpB : p ∣ B := hpprime.dvd_of_dvd_pow hp_dvd_Bp
      exact hpprime.not_dvd_one (hd_cop_B.gcd_eq_one ▸ Nat.dvd_gcd hpd hpB)
    set Q' := Q / p with hQ'_def
    have hQ_eq_pQ' : Q = p * Q' := (Nat.mul_div_cancel' hpQ).symm
    have hQ'_pos : 0 < Q' := by
      by_contra h0
      have : Q' = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero] at hQ_eq_pQ'
      exact hQ_pos.ne' hQ_eq_pQ'
    have hnpQ' : ¬ p ∣ Q' := by
      intro h
      apply hnp2Q
      rw [hQ_eq_pQ', pow_two]
      exact mul_dvd_mul_left p h
    have hcop_pd_Q' : (p * d).Coprime Q' := by
      apply Nat.coprime_of_dvd
      intro r hr hrpd hrQ'
      rcases hr.dvd_mul.mp hrpd with hrp | hrd
      · have rfl_p : r = p := ((Nat.dvd_prime hpprime).mp hrp).resolve_left hr.ne_one
        subst rfl_p
        exact hnpQ' hrQ'
      · have hrQ : r ∣ Q := by rw [hQ_eq_pQ']; exact dvd_mul_of_dvd_right hrQ' p
        have rfl_p : r = p := h_common_prime r hr hrd hrQ
        subst rfl_p
        exact hnpQ' hrQ'
    have hmul_eq : (p * d) * Q' = A ^ 4 := by
      calc
        (p * d) * Q' = d * (p * Q') := by ring
        _ = d * Q := by rw [← hQ_eq_pQ']
        _ = A ^ 4 := hdQ_eq
    obtain ⟨⟨u, hu_pos, hu_eq⟩, ⟨v, hv_pos, hv_eq⟩⟩ :=
      exists_pow_four_of_mul_eq_pow_four (Nat.mul_pos hpprime.pos hd_pos) hQ'_pos hcop_pd_Q' hmul_eq
    have huv_eq : u * v = A := by
      have h4 : (u * v) ^ 4 = A ^ 4 := by
        rw [mul_pow, ← hu_eq, ← hv_eq, hmul_eq]
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) h4
    have huv_cop : u.Coprime v := by
      apply Nat.coprime_of_dvd
      intro r hr hru hrv
      have hr1 : r ∣ p * d := by rw [hu_eq]; exact dvd_pow hru (by decide)
      have hr2 : r ∣ Q' := by rw [hv_eq]; exact dvd_pow hrv (by decide)
      exact hr.not_dvd_one (hcop_pd_Q'.gcd_eq_one ▸ Nat.dvd_gcd hr1 hr2)
    have hpu : p ∣ u := by
      have hpu4 : p ∣ u ^ 4 := by rw [← hu_eq]; exact dvd_mul_right p d
      exact hpprime.dvd_of_dvd_pow hpu4
    have hnpv : ¬ p ∣ v := fun hpv => hnpQ' (by rw [hv_eq]; exact dvd_pow hpv (by decide))
    refine ⟨u, v, hu_pos, hv_pos, huv_eq, huv_cop, ?_, Or.inr ⟨hpd, hpu, hnpv, hu_eq, ?_⟩⟩
    · intro l hl hlv
      have hlQ' : l ∣ Q' := by rw [hv_eq]; exact dvd_pow hlv (by decide)
      have hlQ : l ∣ Q := by rw [hQ_eq_pQ']; exact dvd_mul_of_dvd_right hlQ' p
      have hld : ¬ l ∣ d := by
        intro h
        exact hl.not_dvd_one (hcop_pd_Q'.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right h p) hlQ')
      exact hprime_dvd_Q l hl hlQ hld
    · rw [hdiv_eq, hQ_eq_pQ', hv_eq]
  · -- Unramified case: ¬ p ∣ C - B
    have hcop_dQ : d.Coprime Q := by
      apply Nat.coprime_of_dvd
      intro r hr hrd hrQ
      have rfl_p : r = p := h_common_prime r hr hrd hrQ
      subst rfl_p
      exact hpd hrd
    obtain ⟨⟨u, hu_pos, hu_eq⟩, ⟨v, hv_pos, hv_eq⟩⟩ :=
      exists_pow_four_of_mul_eq_pow_four hd_pos hQ_pos hcop_dQ hdQ_eq
    have huv_eq : u * v = A := by
      have h4 : (u * v) ^ 4 = A ^ 4 := by
        rw [mul_pow, ← hu_eq, ← hv_eq, hdQ_eq]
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
      have hld : ¬ l ∣ d := by
        intro h
        exact hl.not_dvd_one (hcop_dQ.gcd_eq_one ▸ Nat.dvd_gcd h hlQ)
      exact hprime_dvd_Q l hl hlQ hld
    · rw [hdiv_eq, hv_eq]
