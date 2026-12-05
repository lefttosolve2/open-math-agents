import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R2.H1.R1.H2.R1.H2`

Establishes local mod-8/16/3/5 obstructions and equal-exponent cyclotomic cofactor descent
for the pure-`ℕ` difference equation `x^r = y^s + w^4`.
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

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro r s x y w hr hs hr2 hs2 hx hy hw hxy hxw hyw hev heq
  have hr_odd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
  have hs_odd : s % 2 = 1 := hs.eq_two_or_odd.resolve_left (by omega)
  have h2_cases :
      (2 ∣ w ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 8 = y % 8 ∧ x ^ r % 16 = y ^ s % 16) ∨
      (2 ∣ x ∧ y % 2 = 1 ∧ w % 2 = 1 ∧ y % 8 = 7 ∧ (y ^ s + 1) % 16 = x ^ r % 16) ∨
      (2 ∣ y ∧ x % 2 = 1 ∧ w % 2 = 1 ∧ x % 8 = 1 ∧ (y ^ s + 1) % 16 = x ^ r % 16) := by
    by_cases h2w : 2 ∣ w
    · left
      have hx2 : x % 2 = 1 := by
        by_contra h
        exact (by decide : ¬ 2 ∣ 1) (hxw.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2w)
      have hy2 : y % 2 = 1 := by
        by_contra h
        exact (by decide : ¬ 2 ∣ 1) (hyw.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2w)
      have hw16 : w ^ 4 % 16 = 0 := pow4_mod_sixteen_of_even h2w
      have h16 : x ^ r % 16 = y ^ s % 16 := by
        have h := congrArg (· % 16) heq
        omega
      have h8 : x ^ r % 8 = y ^ s % 8 := by omega
      rw [odd_pow_mod_eight hx2 hr_odd, odd_pow_mod_eight hy2 hs_odd] at h8
      exact ⟨h2w, hx2, hy2, h8, h16⟩
    · have hw2 : w % 2 = 1 := by omega
      have hw16 : w ^ 4 % 16 = 1 := pow4_mod_sixteen_of_odd hw2
      have h16 : (y ^ s + 1) % 16 = x ^ r % 16 := by
        have h := congrArg (· % 16) heq
        omega
      by_cases h2x : 2 ∣ x
      · right; left
        have hy2 : y % 2 = 1 := by
          by_contra h
          exact (by decide : ¬ 2 ∣ 1) (hxy.gcd_eq_one ▸ Nat.dvd_gcd h2x (Nat.dvd_of_mod_eq_zero (by omega)))
        have hxr8 : x ^ r % 8 = 0 := even_pow_mod_eight h2x (by omega)
        have hys8 : y ^ s % 8 = 7 := by omega
        rw [odd_pow_mod_eight hy2 hs_odd] at hys8
        exact ⟨h2x, hy2, hw2, hys8, h16⟩
      · right; right
        have h2y : 2 ∣ y := by
          rcases Nat.prime_two.dvd_mul.mp hev with h2xy | h2w'
          · exact (Nat.prime_two.dvd_mul.mp h2xy).resolve_left h2x
          · exact absurd h2w' h2w
        have hx2 : x % 2 = 1 := by omega
        have hys8 : y ^ s % 8 = 0 := even_pow_mod_eight h2y (by omega)
        have hxr8 : x ^ r % 8 = 1 := by omega
        rw [odd_pow_mod_eight hx2 hr_odd] at hxr8
        exact ⟨h2y, hx2, hw2, hxr8, h16⟩
  have h3m : x ^ r % 3 = y ^ s % 3 ∨ x ^ r % 3 = (y ^ s + 1) % 3 := by
    have h := congrArg (· % 3) heq
    rcases pow4_mod_three w with h0 | h1
    · left; omega
    · right; omega
  have h5m : x ^ r % 5 = y ^ s % 5 ∨ x ^ r % 5 = (y ^ s + 1) % 5 := by
    have h := congrArg (· % 5) heq
    rcases pow4_mod_five w with h0 | h1
    · left; omega
    · right; omega
  refine ⟨h2_cases, h3m, h5m, ?_⟩
  intro hrs
  subst hrs
  have hyr_lt_xr : y ^ r < x ^ r := by
    have hw4 : 0 < w ^ 4 := pow_pos hw 4
    omega
  have hyx_lt : y < x := by
    by_contra hle
    exact (Nat.not_lt.mpr (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) r)) hyr_lt_xr
  refine ⟨hyx_lt, ?_⟩
  set d := x - y with hd_def
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hyx_lt
  have hx_eq : x = y + d := by omega
  set Q := ∑ i ∈ Finset.range r, x ^ i * y ^ (r - 1 - i) with hQ_def
  have hdQ_eq : d * Q = w ^ 4 := by
    have hZ : ((d : ℤ) * (Q : ℤ)) = (x : ℤ) ^ r - (y : ℤ) ^ r := by
      have hgeom := geom_sum₂_mul (x : ℤ) (y : ℤ) r
      have hQ_cast : (Q : ℤ) = ∑ i ∈ Finset.range r, (x : ℤ) ^ i * (y : ℤ) ^ (r - 1 - i) := by
        simp [hQ_def]
      have hd_cast : (d : ℤ) = (x : ℤ) - (y : ℤ) := by omega
      rw [hQ_cast, hd_cast, mul_comm]
      exact hgeom
    have hZ2 : (x : ℤ) ^ r - (y : ℤ) ^ r = (w : ℤ) ^ 4 := by
      have heqZ : (x : ℤ) ^ r = (y : ℤ) ^ r + (w : ℤ) ^ 4 := by exact_mod_cast heq
      linarith
    have hZ3 : ((d * Q : ℕ) : ℤ) = ((w ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hZ, hZ2]
    exact_mod_cast hZ3
  have hdiv_eq : (x ^ r - y ^ r) / (x - y) = Q := by
    have hsub : x ^ r - y ^ r = d * Q := by omega
    rw [hsub, ← hd_def, Nat.mul_div_cancel_left Q hd_pos]
  have hQ_pos : 0 < Q := by
    by_contra h0
    have hQz : Q = 0 := by omega
    rw [hQz, mul_zero] at hdQ_eq
    exact (pow_pos hw 4).ne' hdQ_eq.symm
  have hd_cop_y : d.Coprime y := by
    apply Nat.coprime_of_dvd
    intro q hq hqd hqy
    have hqx : q ∣ x := by rw [hx_eq]; exact dvd_add hqy hqd
    exact hq.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hqx hqy)
  have h_common_prime : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = r := by
    intro q hq hqd hqQ
    have : Fact q.Prime := ⟨hq⟩
    have hd0 : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hqd
    have hxmod : (x : ZMod q) = (y : ZMod q) := by
      have h := congrArg (fun n : ℕ => (n : ZMod q)) hx_eq
      push_cast at h; rw [hd0, add_zero] at h; exact h
    have hQmod : (Q : ZMod q) = (r : ZMod q) * (y : ZMod q) ^ (r - 1) := by
      simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      have hterm : ∀ i ∈ Finset.range r,
          (x : ZMod q) ^ i * (y : ZMod q) ^ (r - 1 - i) = (y : ZMod q) ^ (r - 1) := by
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        rw [hxmod, ← pow_add, show i + (r - 1 - i) = r - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    rw [hQmod] at hQ0
    have hy0 : (y : ZMod q) ≠ 0 := by
      intro hyz
      have hqy : q ∣ y := (ZMod.natCast_eq_zero_iff y q).mp hyz
      exact hq.not_dvd_one (hd_cop_y.gcd_eq_one ▸ Nat.dvd_gcd hqd hqy)
    have hr0 : (r : ZMod q) = 0 := (mul_eq_zero.mp hQ0).resolve_right (pow_ne_zero _ hy0)
    have hqr : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hr0
    exact ((Nat.dvd_prime hr).mp hqr).resolve_left hq.ne_one
  have hprime_dvd_Q : ∀ l : ℕ, l.Prime → l ∣ Q → ¬ l ∣ d → 2 * r ∣ l - 1 := by
    intro l hl hlQ hld
    have hl_ne2 : l ≠ 2 := by
      rintro rfl
      have h2w4 : 2 ∣ w ^ 4 := by rw [← hdQ_eq]; exact dvd_mul_of_dvd_right hlQ d
      have h2w : 2 ∣ w := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2w4
      have hx2 : x % 2 = 1 := by
        by_contra h
        exact (by decide : ¬ 2 ∣ 1) (hxw.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2w)
      have hy2 : y % 2 = 1 := by
        by_contra h
        exact (by decide : ¬ 2 ∣ 1) (hyw.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2w)
      have hQ_odd : (Q : ZMod 2) = 1 := by
        simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
        have hx2z : (x : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hx2]; rfl
        have hy2z : (y : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hy2]; rfl
        have hr2z : (r : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hr_odd]; rfl
        simp [hx2z, hy2z, hr2z]
      have hQ_zero : (Q : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff Q 2).mpr hlQ
      rw [hQ_zero] at hQ_odd
      exact zero_ne_one hQ_odd
    have hl_ndvd_y : ¬ l ∣ y := by
      intro hly
      have hxr_eq : x ^ r = y ^ r + d * Q := by omega
      have hlxr : l ∣ x ^ r := by
        rw [hxr_eq]
        exact dvd_add (dvd_pow hly (by omega)) (dvd_mul_of_dvd_right hlQ d)
      exact hl.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd (hl.dvd_of_dvd_pow hlxr) hly)
    have : Fact l.Prime := ⟨hl⟩
    have hy0 : (y : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hd0 : (d : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hQ0 : (Q : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff Q l).mpr hlQ
    have hxrZ : (x : ZMod l) ^ r = (y : ZMod l) ^ r := by
      have hxr_eq : x ^ r = y ^ r + d * Q := by omega
      have h := congrArg (fun n : ℕ => (n : ZMod l)) hxr_eq
      push_cast at h; rw [hQ0, mul_zero, add_zero] at h; exact h
    set z : ZMod l := (x : ZMod l) * (y : ZMod l)⁻¹
    have hz_pow : z ^ r = 1 := by
      dsimp only [z]
      rw [mul_pow, hxrZ, ← mul_pow, mul_inv_cancel₀ hy0, one_pow]
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      have hxyZ : (x : ZMod l) = (y : ZMod l) := by
        calc (x : ZMod l) = z * (y : ZMod l) := by
              dsimp only [z]; rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
          _ = 1 * (y : ZMod l) := by rw [hz1]
          _ = (y : ZMod l) := one_mul _
      have hxd : (x : ZMod l) = (y : ZMod l) + (d : ZMod l) := by
        have h := congrArg (fun n : ℕ => (n : ZMod l)) hx_eq
        push_cast at h; exact h
      exact hd0 (by linear_combination hxyZ - hxd)
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hz_pow; exact zero_ne_one hz_pow
    let uz : (ZMod l)ˣ := Units.mk0 z hz0
    have huz_pow : uz ^ r = 1 := by ext; simpa [uz] using hz_pow
    have huz_ne1 : uz ≠ 1 := fun h => hz_ne1 (by simpa [uz] using congrArg Units.val h)
    have hord_dvd : orderOf uz ∣ r := orderOf_dvd_of_pow_eq_one huz_pow
    have hord_ne1 : orderOf uz ≠ 1 := fun h1 => huz_ne1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf uz = r := ((Nat.dvd_prime hr).mp hord_dvd).resolve_left hord_ne1
    have hr_dvd : r ∣ l - 1 := by
      rw [← ZMod.card_units l, ← hord_eq]
      exact orderOf_dvd_card
    have hl_odd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left hl_ne2
    have h2_dvd : 2 ∣ l - 1 := by omega
    have h2r_cop : Nat.Coprime 2 r := by
      rw [Nat.coprime_comm]
      exact hr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    exact h2r_cop.mul_dvd_of_dvd_of_dvd h2_dvd hr_dvd
  by_cases hrd : r ∣ d
  · have hQ_mod_r2 : ((Q : ℕ) : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) ^ (r - 1) := by
      have hd2_dvd : r ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hrd 2
      have hd2_zero : (d : ZMod (r ^ 2)) ^ 2 = 0 := by
        have h := (ZMod.natCast_eq_zero_iff (d ^ 2) (r ^ 2)).mpr hd2_dvd
        push_cast at h; exact h
      have hx_cast : (x : ZMod (r ^ 2)) = (y : ZMod (r ^ 2)) + (d : ZMod (r ^ 2)) := by
        have h := congrArg (fun n : ℕ => (n : ZMod (r ^ 2))) hx_eq
        push_cast at h; exact h
      simp only [hQ_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hx_cast]
      have hterm : ∀ i ∈ Finset.range r,
          ((y : ZMod (r ^ 2)) + (d : ZMod (r ^ 2))) ^ i * (y : ZMod (r ^ 2)) ^ (r - 1 - i) =
          (y : ZMod (r ^ 2)) ^ (r - 1) +
            (i : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) ^ (r - 2) * (d : ZMod (r ^ 2)) := by
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        rw [add_pow_zmod_sq (y : ZMod (r ^ 2)) (d : ZMod (r ^ 2)) hd2_zero i]
        rw [add_mul, ← pow_add, show i + (r - 1 - i) = r - 1 by omega]
        cases i with
        | zero => simp
        | succ j =>
          have hj : j + (r - 1 - (j + 1)) = r - 2 := by omega
          calc
            (y : ZMod (r ^ 2)) ^ (r - 1) +
                ((j + 1 : ℕ) : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) ^ j * (d : ZMod (r ^ 2)) *
                  (y : ZMod (r ^ 2)) ^ (r - 1 - (j + 1))
              = (y : ZMod (r ^ 2)) ^ (r - 1) +
                ((j + 1 : ℕ) : ZMod (r ^ 2)) *
                  ((y : ZMod (r ^ 2)) ^ j * (y : ZMod (r ^ 2)) ^ (r - 1 - (j + 1))) *
                  (d : ZMod (r ^ 2)) := by ring
            _ = (y : ZMod (r ^ 2)) ^ (r - 1) +
                ((j + 1 : ℕ) : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) ^ (r - 2) *
                  (d : ZMod (r ^ 2)) := by rw [← pow_add, hj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have hsum_zero :
          (∑ i ∈ Finset.range r,
            (i : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) ^ (r - 2) * (d : ZMod (r ^ 2))) = 0 := by
        have hpull :
            (∑ i ∈ Finset.range r,
              (i : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) ^ (r - 2) * (d : ZMod (r ^ 2))) =
            ((∑ i ∈ Finset.range r, i : ℕ) : ZMod (r ^ 2)) * (d : ZMod (r ^ 2)) *
              (y : ZMod (r ^ 2)) ^ (r - 2) := by
          rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hpull]
        have hr_dvd_sum : r ∣ ∑ i ∈ Finset.range r, i := by
          rw [Finset.sum_range_id]
          refine ⟨(r - 1) / 2, ?_⟩
          have h2 : r - 1 = 2 * ((r - 1) / 2) := by omega
          calc
            r * (r - 1) / 2 = r * (2 * ((r - 1) / 2)) / 2 := by rw [← h2]
            _ = 2 * (r * ((r - 1) / 2)) / 2 := by ring_nf
            _ = r * ((r - 1) / 2) := Nat.mul_div_right _ (by decide)
        have hr2_dvd : r ^ 2 ∣ (∑ i ∈ Finset.range r, i) * d := by
          rw [pow_two]; exact mul_dvd_mul hr_dvd_sum hrd
        have hz : (((∑ i ∈ Finset.range r, i) * d : ℕ) : ZMod (r ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ (r ^ 2)).mpr hr2_dvd
        rw [Nat.cast_mul] at hz; rw [hz, zero_mul]
      rw [hsum_zero, add_zero]
    have hrQ : r ∣ Q := by
      have hQ_eq : Q % r ^ 2 = (r * y ^ (r - 1)) % r ^ 2 := by
        have h := congrArg ZMod.val hQ_mod_r2
        rw [ZMod.val_natCast] at h
        have hcast : (r : ZMod (r ^ 2)) * (y : ZMod (r ^ 2)) ^ (r - 1) =
            ((r * y ^ (r - 1) : ℕ) : ZMod (r ^ 2)) := by push_cast; rfl
        rw [hcast, ZMod.val_natCast] at h; exact h
      have h1 : r ∣ r ^ 2 := dvd_pow_self r (by decide)
      have h2 : r ∣ (r * y ^ (r - 1)) % r ^ 2 := (Nat.dvd_mod_iff h1).mpr (dvd_mul_right r _)
      rw [← hQ_eq] at h2
      exact (Nat.dvd_mod_iff h1).mp h2
    have hnr2Q : ¬ r ^ 2 ∣ Q := by
      intro hr2Q
      have hQ0 : (Q : ZMod (r ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Q (r ^ 2)).mpr hr2Q
      rw [hQ0] at hQ_mod_r2
      have hcast : ((r * y ^ (r - 1) : ℕ) : ZMod (r ^ 2)) = 0 := by
        push_cast; exact hQ_mod_r2.symm
      have hr2_dvd : r ^ 2 ∣ r * y ^ (r - 1) := (ZMod.natCast_eq_zero_iff _ (r ^ 2)).mp hcast
      rw [pow_two] at hr2_dvd
      have hry : r ∣ y := hr.dvd_of_dvd_pow ((mul_dvd_mul_iff_left hr.ne_zero).mp hr2_dvd)
      exact hr.not_dvd_one (hd_cop_y.gcd_eq_one ▸ Nat.dvd_gcd hrd hry)
    set Q' := Q / r with hQ'_def
    have hQ_eq_rQ' : Q = r * Q' := (Nat.mul_div_cancel' hrQ).symm
    have hQ'_pos : 0 < Q' := by
      by_contra h0
      have : Q' = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero] at hQ_eq_rQ'
      exact hQ_pos.ne' hQ_eq_rQ'
    have hnrQ' : ¬ r ∣ Q' := by
      intro h; apply hnr2Q; rw [hQ_eq_rQ', pow_two]; exact mul_dvd_mul_left r h
    have hcop_rd_Q' : (r * d).Coprime Q' := by
      apply Nat.coprime_of_dvd
      intro q hq hqrd hqQ'
      rcases hq.dvd_mul.mp hqrd with hqr | hqd
      · have rfl_r : q = r := ((Nat.dvd_prime hr).mp hqr).resolve_left hq.ne_one
        subst rfl_r; exact hnrQ' hqQ'
      · have hqQ : q ∣ Q := by rw [hQ_eq_rQ']; exact dvd_mul_of_dvd_right hqQ' r
        have rfl_r : q = r := h_common_prime q hq hqd hqQ
        subst rfl_r; exact hnrQ' hqQ'
    have hmul_eq : (r * d) * Q' = w ^ 4 := by
      calc (r * d) * Q' = d * (r * Q') := by ring
        _ = d * Q := by rw [← hQ_eq_rQ']
        _ = w ^ 4 := hdQ_eq
    obtain ⟨⟨u, hu_pos, hu_eq⟩, ⟨v, hv_pos, hv_eq⟩⟩ :=
      exists_pow_four_of_mul_eq_pow_four (Nat.mul_pos hr.pos hd_pos) hQ'_pos hcop_rd_Q' hmul_eq
    have huv_eq : u * v = w := by
      have h4 : (u * v) ^ 4 = w ^ 4 := by rw [mul_pow, ← hu_eq, ← hv_eq, hmul_eq]
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) h4
    have huv_cop : u.Coprime v := by
      apply Nat.coprime_of_dvd
      intro q hq hqu hqv
      have hq1 : q ∣ r * d := by rw [hu_eq]; exact dvd_pow hqu (by decide)
      have hq2 : q ∣ Q' := by rw [hv_eq]; exact dvd_pow hqv (by decide)
      exact hq.not_dvd_one (hcop_rd_Q'.gcd_eq_one ▸ Nat.dvd_gcd hq1 hq2)
    have hru : r ∣ u := hr.dvd_of_dvd_pow (by rw [← hu_eq]; exact dvd_mul_right r d)
    have hnrv : ¬ r ∣ v := fun hrv => hnrQ' (by rw [hv_eq]; exact dvd_pow hrv (by decide))
    refine ⟨u, v, hu_pos, hv_pos, huv_eq, huv_cop, ?_, Or.inr ⟨hrd, hru, hnrv, hu_eq, ?_⟩⟩
    · intro l hl hlv
      have hlQ' : l ∣ Q' := by rw [hv_eq]; exact dvd_pow hlv (by decide)
      have hlQ : l ∣ Q := by rw [hQ_eq_rQ']; exact dvd_mul_of_dvd_right hlQ' r
      have hld : ¬ l ∣ d := fun h =>
        hl.not_dvd_one (hcop_rd_Q'.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right h r) hlQ')
      exact hprime_dvd_Q l hl hlQ hld
    · rw [hdiv_eq, hQ_eq_rQ', hv_eq]
  · have hcop_dQ : d.Coprime Q := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hqQ
      have rfl_r : q = r := h_common_prime q hq hqd hqQ
      subst rfl_r; exact hrd hqd
    obtain ⟨⟨u, hu_pos, hu_eq⟩, ⟨v, hv_pos, hv_eq⟩⟩ :=
      exists_pow_four_of_mul_eq_pow_four hd_pos hQ_pos hcop_dQ hdQ_eq
    have huv_eq : u * v = w := by
      have h4 : (u * v) ^ 4 = w ^ 4 := by rw [mul_pow, ← hu_eq, ← hv_eq, hdQ_eq]
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) h4
    have huv_cop : u.Coprime v := by
      apply Nat.coprime_of_dvd
      intro q hq hqu hqv
      have hq1 : q ∣ d := by rw [hu_eq]; exact dvd_pow hqu (by decide)
      have hq2 : q ∣ Q := by rw [hv_eq]; exact dvd_pow hqv (by decide)
      exact hq.not_dvd_one (hcop_dQ.gcd_eq_one ▸ Nat.dvd_gcd hq1 hq2)
    refine ⟨u, v, hu_pos, hv_pos, huv_eq, huv_cop, ?_, Or.inl ⟨hrd, hu_eq, ?_⟩⟩
    · intro l hl hlv
      have hlQ : l ∣ Q := by rw [hv_eq]; exact dvd_pow hlv (by decide)
      have hld : ¬ l ∣ d := fun h => hl.not_dvd_one (hcop_dQ.gcd_eq_one ▸ Nat.dvd_gcd h hlQ)
      exact hprime_dvd_Q l hl hlQ hld
    · rw [hdiv_eq, hv_eq]
