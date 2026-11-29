import OMAStatements.S_oeis_a318135
import Mathlib

open OMA.S_oeis_a318135

private lemma s_add_six (n : ℕ) : s (n + 6) = g^[6] (s n) := by
  simp only [Function.iterate_succ', Function.comp_apply, g, s]
  rfl

private lemma A_compat (A : ℕ → ℕ) (hA0 : ∀ m, A m < 10 ^ m)
    (hA1 : ∀ m, A (m + 1) % 10 ^ m = A m) : ∀ d m, A (m + d) % 10 ^ m = A m := by
  intro d
  induction d with
  | zero =>
    intro m
    exact Nat.mod_eq_of_lt (hA0 m)
  | succ d ih =>
    intro m
    have hdvd : 10 ^ m ∣ 10 ^ (m + d) := Nat.pow_dvd_pow 10 (Nat.le_add_right m d)
    rw [← Nat.add_assoc, ← ih m, ← hA1 (m + d), Nat.mod_mod_of_dvd _ hdvd]

private lemma g_sub_g (x y : ℕ) :
    (g x : ℤ) - (g y : ℤ) = ((x : ℤ) - y) * ((x : ℤ) + y) := by
  simp only [g, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  ring

private lemma g2_mod2 (x : ℕ) (hx : x % 2 = 1) : g x % 2 = 0 ∧ g^[2] x % 2 = 1 := by
  have h1 : g x % 2 = 0 := by
    rw [g, Nat.add_mod, Nat.pow_mod, hx]
  have h2 : g^[2] x % 2 = 1 := by
    change g (g x) % 2 = 1
    rw [g, Nat.add_mod, Nat.pow_mod, h1]
  exact ⟨h1, h2⟩

private lemma g2_dvd (m x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : (2 : ℤ) ^ m ∣ (x : ℤ) - y) :
    (2 : ℤ) ^ (m + 2) ∣ (g^[2] x : ℤ) - g^[2] y := by
  have hsum1 : (2 : ℤ) ∣ (x : ℤ) + y := by omega
  have h1 : (2 : ℤ) ^ (m + 1) ∣ (g x : ℤ) - g y := by
    rw [g_sub_g, pow_succ]
    exact mul_dvd_mul hxy hsum1
  have hg_x := (g2_mod2 x hx).1
  have hg_y := (g2_mod2 y hy).1
  have hsum2 : (2 : ℤ) ∣ (g x : ℤ) + g y := by omega
  change (2 : ℤ) ^ (m + 2) ∣ (g (g x) : ℤ) - g (g y)
  rw [g_sub_g, pow_succ]
  exact mul_dvd_mul h1 hsum2

private lemma g6_dvd_2 (m x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : (2 : ℤ) ^ m ∣ (x : ℤ) - y) :
    (2 : ℤ) ^ (m + 6) ∣ (g^[6] x : ℤ) - g^[6] y := by
  have hx2 : g^[2] x % 2 = 1 := (g2_mod2 x hx).2
  have hy2 : g^[2] y % 2 = 1 := (g2_mod2 y hy).2
  have hx4 : g^[2] (g^[2] x) % 2 = 1 := (g2_mod2 _ hx2).2
  have hy4 : g^[2] (g^[2] y) % 2 = 1 := (g2_mod2 _ hy2).2
  have h2 := g2_dvd m x y hx hy hxy
  have h4 := g2_dvd (m + 2) (g^[2] x) (g^[2] y) hx2 hy2 h2
  have h6 := g2_dvd (m + 4) (g^[2] (g^[2] x)) (g^[2] (g^[2] y)) hx4 hy4 h4
  have heq : ∀ z, g^[6] z = g^[2] (g^[2] (g^[2] z)) := by
    intro z
    simp only [← Function.iterate_add_apply]
  rw [heq x, heq y]
  exact h6

private lemma g3_mod5 (x : ℕ) (hx : x % 5 = 1) :
    g^[2] x % 5 = 0 ∧ g^[3] x % 5 = 1 := by
  have h1 : g x % 5 = 2 := by
    rw [g, Nat.add_mod, Nat.pow_mod, hx]
  have h2 : g^[2] x % 5 = 0 := by
    change g (g x) % 5 = 0
    rw [g, Nat.add_mod, Nat.pow_mod, h1]
  have h3 : g^[3] x % 5 = 1 := by
    change g (g^[2] x) % 5 = 1
    rw [g, Nat.add_mod, Nat.pow_mod, h2]
  exact ⟨h2, h3⟩

private lemma g3_dvd_5 (m x y : ℕ) (hx : x % 5 = 1) (hy : y % 5 = 1)
    (hxy : (5 : ℤ) ^ m ∣ (x : ℤ) - y) :
    (5 : ℤ) ^ (m + 1) ∣ (g^[3] x : ℤ) - g^[3] y := by
  have h1 : (5 : ℤ) ^ m ∣ (g x : ℤ) - g y := by
    rw [g_sub_g]
    exact dvd_mul_of_dvd_left hxy _
  have h2 : (5 : ℤ) ^ m ∣ (g^[2] x : ℤ) - g^[2] y := by
    change (5 : ℤ) ^ m ∣ (g (g x) : ℤ) - g (g y)
    rw [g_sub_g]
    exact dvd_mul_of_dvd_left h1 _
  have hx2 := (g3_mod5 x hx).1
  have hy2 := (g3_mod5 y hy).1
  have hsum : (5 : ℤ) ∣ (g^[2] x : ℤ) + g^[2] y := by omega
  change (5 : ℤ) ^ (m + 1) ∣ (g (g^[2] x) : ℤ) - g (g^[2] y)
  rw [g_sub_g, pow_succ]
  exact mul_dvd_mul h2 hsum

private lemma g6_dvd_5 (m x y : ℕ) (hx : x % 5 = 1) (hy : y % 5 = 1)
    (hxy : (5 : ℤ) ^ m ∣ (x : ℤ) - y) :
    (5 : ℤ) ^ (m + 2) ∣ (g^[6] x : ℤ) - g^[6] y := by
  have hx3 : g^[3] x % 5 = 1 := (g3_mod5 x hx).2
  have hy3 : g^[3] y % 5 = 1 := (g3_mod5 y hy).2
  have h3 := g3_dvd_5 m x y hx hy hxy
  have h6 := g3_dvd_5 (m + 1) (g^[3] x) (g^[3] y) hx3 hy3 h3
  have heq : ∀ z, g^[6] z = g^[3] (g^[3] z) := by
    intro z
    simp only [← Function.iterate_add_apply]
  rw [heq x, heq y]
  exact h6

private lemma dvd_ten_pow_of_2_5 (r x y : ℕ)
    (h2 : (2 : ℤ) ^ r ∣ (x : ℤ) - y) (h5 : (5 : ℤ) ^ r ∣ (x : ℤ) - y) :
    (10 : ℤ) ^ r ∣ (x : ℤ) - y := by
  have hcop_nat : (2 ^ r).Coprime (5 ^ r) := Nat.Coprime.pow r r (by decide)
  have hcop : IsCoprime ((2 : ℤ) ^ r) ((5 : ℤ) ^ r) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
  have h10 : (10 : ℤ) ^ r = (2 : ℤ) ^ r * (5 : ℤ) ^ r := by
    rw [← mul_pow]
    norm_num
  rw [h10]
  exact hcop.mul_dvd h2 h5

private lemma dvd_2_of_10 {m x y : ℕ} (h : (10 : ℤ) ^ m ∣ (x : ℤ) - y) :
    (2 : ℤ) ^ m ∣ (x : ℤ) - y := by
  have h210 : (2 : ℤ) ^ m ∣ (10 : ℤ) ^ m := pow_dvd_pow_of_dvd (by decide) m
  exact dvd_trans h210 h

private lemma dvd_5_of_10 {m x y : ℕ} (h : (10 : ℤ) ^ m ∣ (x : ℤ) - y) :
    (5 : ℤ) ^ m ∣ (x : ℤ) - y := by
  have h510 : (5 : ℤ) ^ m ∣ (10 : ℤ) ^ m := pow_dvd_pow_of_dvd (by decide) m
  exact dvd_trans h510 h

private lemma mod10_of_dvd {r x y : ℕ} (h : (10 : ℤ) ^ r ∣ (x : ℤ) - y) (hy : y < 10 ^ r) :
    x % 10 ^ r = y := by
  have hmod : Int.ModEq ((10 : ℤ) ^ r) y x := Int.modEq_iff_dvd.mpr h
  have hnat : y ≡ x [MOD 10 ^ r] := Int.natCast_modEq_iff.mp (by exact_mod_cast hmod)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hy] using hnat.symm

private lemma ten_pow_dvd_of_mod {r x y : ℕ} (h : x % 10 ^ r = y % 10 ^ r) :
    (10 : ℤ) ^ r ∣ (x : ℤ) - y := by
  have hnat : y ≡ x [MOD 10 ^ r] := h.symm
  have hint : Int.ModEq (((10 ^ r : ℕ) : ℤ)) (y : ℤ) (x : ℤ) := Int.natCast_modEq_iff.mpr hnat
  have hdvd := Int.modEq_iff_dvd.mp hint
  simpa using hdvd

theorem OMA.solution : type_of% @OMA.S_oeis_a318135.main := by
  intro A hA0 hA1 hA_one hAfix k
  have hcomp : ∀ m, 1 ≤ m → A m % 10 = 1 := by
    intro m hm
    have heq : A (1 + (m - 1)) % 10 ^ 1 = A 1 := A_compat A hA0 hA1 (m - 1) 1
    rw [show 1 + (m - 1) = m by omega, pow_one, hA_one] at heq
    exact heq
  have hfix_dvd : ∀ m, (10 : ℤ) ^ m ∣ (g^[6] (A m) : ℤ) - A m := by
    intro m
    apply ten_pow_dvd_of_mod
    rw [hAfix m, Nat.mod_eq_of_lt (hA0 m)]
  induction k with
  | zero =>
    have hA2_10 : A 2 % 10 = 1 := hcomp 2 (by omega)
    have hA2_2 : A 2 % 2 = 1 := by omega
    have hA2_5 : A 2 % 5 = 1 := by omega
    have h1_2 : (2 : ℤ) ^ 1 ∣ (1 : ℤ) - A 2 := by omega
    have h1_5 : (5 : ℤ) ^ 1 ∣ (1 : ℤ) - A 2 := by omega
    have hg2 : (2 : ℤ) ^ 7 ∣ (g^[6] 1 : ℤ) - g^[6] (A 2) :=
      g6_dvd_2 1 1 (A 2) (by decide) hA2_2 h1_2
    have hg5 : (5 : ℤ) ^ 3 ∣ (g^[6] 1 : ℤ) - g^[6] (A 2) :=
      g6_dvd_5 1 1 (A 2) (by decide) hA2_5 h1_5
    have hfix2 := dvd_2_of_10 (hfix_dvd 2)
    have hfix5 := dvd_5_of_10 (hfix_dvd 2)
    have hpow2 : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ 7 := pow_dvd_pow 2 (by decide)
    have hpow5 : (5 : ℤ) ^ 2 ∣ (5 : ℤ) ^ 3 := pow_dvd_pow 5 (by decide)
    have hs1 : s (6 * 0 + 1) = 1 := by simp [s]
    have hg1_2 : (2 : ℤ) ^ 2 ∣ (1 : ℤ) - g^[6] 1 := by decide
    have hg1_5 : (5 : ℤ) ^ 2 ∣ (1 : ℤ) - g^[6] 1 := by decide
    have hdvd2 : (2 : ℤ) ^ 2 ∣ (1 : ℤ) - A 2 := by
      have heq : (1 : ℤ) - A 2 = ((1 : ℤ) - g^[6] 1) + ((g^[6] 1 : ℤ) - g^[6] (A 2)) +
          ((g^[6] (A 2) : ℤ) - A 2) := by ring
      rw [heq]
      exact dvd_add (dvd_add hg1_2 (dvd_trans hpow2 hg2)) hfix2
    have hdvd5 : (5 : ℤ) ^ 2 ∣ (1 : ℤ) - A 2 := by
      have heq : (1 : ℤ) - A 2 = ((1 : ℤ) - g^[6] 1) + ((g^[6] 1 : ℤ) - g^[6] (A 2)) +
          ((g^[6] (A 2) : ℤ) - A 2) := by ring
      rw [heq]
      exact dvd_add (dvd_add hg1_5 (dvd_trans hpow5 hg5)) hfix5
    rw [hs1]
    exact mod10_of_dvd (dvd_ten_pow_of_2_5 2 1 (A 2) hdvd2 hdvd5) (hA0 2)
  | succ k ih =>
    have hs_next : s (6 * (k + 1) + 1) = g^[6] (s (6 * k + 1)) := by
      rw [show 6 * (k + 1) + 1 = (6 * k + 1) + 6 by omega, s_add_six]
    have hA_diff : (10 : ℤ) ^ (2 * k + 2) ∣ (A (2 * k + 2) : ℤ) - A (2 * k + 4) := by
      apply ten_pow_dvd_of_mod
      have hcompat : A (2 * k + 4) % 10 ^ (2 * k + 2) = A (2 * k + 2) := by
        simpa [Nat.add_assoc] using A_compat A hA0 hA1 2 (2 * k + 2)
      rw [hcompat, Nat.mod_eq_of_lt (hA0 (2 * k + 2))]
    have hIH_dvd : (10 : ℤ) ^ (2 * k + 2) ∣ (s (6 * k + 1) : ℤ) - A (2 * k + 2) := by
      apply ten_pow_dvd_of_mod
      rw [ih, Nat.mod_eq_of_lt (hA0 (2 * k + 2))]
    have hstep_dvd : (10 : ℤ) ^ (2 * k + 2) ∣ (s (6 * k + 1) : ℤ) - A (2 * k + 4) := by
      have heq : (s (6 * k + 1) : ℤ) - A (2 * k + 4) =
          ((s (6 * k + 1) : ℤ) - A (2 * k + 2)) + ((A (2 * k + 2) : ℤ) - A (2 * k + 4)) := by
        ring
      rw [heq]
      exact dvd_add hIH_dvd hA_diff
    have hs_mod10 : s (6 * k + 1) % 10 = 1 := by
      have h10dvd : 10 ∣ 10 ^ (2 * k + 2) := dvd_pow_self 10 (by omega)
      have hmod : s (6 * k + 1) % 10 = A (2 * k + 2) % 10 := by
        rw [← Nat.mod_mod_of_dvd (s (6 * k + 1)) h10dvd, ih]
      rw [hmod, hcomp (2 * k + 2) (by omega)]
    have hA4_mod10 : A (2 * k + 4) % 10 = 1 := hcomp (2 * k + 4) (by omega)
    have hs_2 : s (6 * k + 1) % 2 = 1 := by omega
    have hs_5 : s (6 * k + 1) % 5 = 1 := by omega
    have hA4_2 : A (2 * k + 4) % 2 = 1 := by omega
    have hA4_5 : A (2 * k + 4) % 5 = 1 := by omega
    have hg2 : (2 : ℤ) ^ (2 * k + 2 + 6) ∣ (g^[6] (s (6 * k + 1)) : ℤ) - g^[6] (A (2 * k + 4)) :=
      g6_dvd_2 (2 * k + 2) (s (6 * k + 1)) (A (2 * k + 4)) hs_2 hA4_2 (dvd_2_of_10 hstep_dvd)
    have hg5 : (5 : ℤ) ^ (2 * k + 2 + 2) ∣ (g^[6] (s (6 * k + 1)) : ℤ) - g^[6] (A (2 * k + 4)) :=
      g6_dvd_5 (2 * k + 2) (s (6 * k + 1)) (A (2 * k + 4)) hs_5 hA4_5 (dvd_5_of_10 hstep_dvd)
    have hpow2 : (2 : ℤ) ^ (2 * k + 4) ∣ (2 : ℤ) ^ (2 * k + 2 + 6) := pow_dvd_pow 2 (by omega)
    have hfix_next := hfix_dvd (2 * k + 4)
    have hdvd2 : (2 : ℤ) ^ (2 * k + 4) ∣ (s (6 * (k + 1) + 1) : ℤ) - A (2 * k + 4) := by
      rw [hs_next]
      have heq : (g^[6] (s (6 * k + 1)) : ℤ) - A (2 * k + 4) =
          ((g^[6] (s (6 * k + 1)) : ℤ) - g^[6] (A (2 * k + 4))) +
          ((g^[6] (A (2 * k + 4)) : ℤ) - A (2 * k + 4)) := by ring
      rw [heq]
      exact dvd_add (dvd_trans hpow2 hg2) (dvd_2_of_10 hfix_next)
    have hdvd5 : (5 : ℤ) ^ (2 * k + 4) ∣ (s (6 * (k + 1) + 1) : ℤ) - A (2 * k + 4) := by
      rw [hs_next]
      have heq : (g^[6] (s (6 * k + 1)) : ℤ) - A (2 * k + 4) =
          ((g^[6] (s (6 * k + 1)) : ℤ) - g^[6] (A (2 * k + 4))) +
          ((g^[6] (A (2 * k + 4)) : ℤ) - A (2 * k + 4)) := by ring
      rw [heq]
      exact dvd_add hg5 (dvd_5_of_10 hfix_next)
    have hgoal := mod10_of_dvd (dvd_ten_pow_of_2_5 (2 * k + 4) (s (6 * (k + 1) + 1))
      (A (2 * k + 4)) hdvd2 hdvd5) (hA0 (2 * k + 4))
    simpa [Nat.mul_add, Nat.add_assoc] using hgoal
