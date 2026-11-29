import OMAStatements.S_oeis_a318135
import Mathlib

/-!
# Proof of OEIS A318135

We prove that for the sequence `s 0 = 0`, `s (n + 1) = s n ^ 2 + 1` and any compatible
10-adic fixed point `A` of `g^[6]` (where `g x = x ^ 2 + 1`) with `A 1 = 1`,
`s (6 * k + 1) % 10 ^ (2 * k + 2) = A (2 * k + 2)` for all `k : ℕ`.

The proof splits 10-adic contraction into 2-adic and 5-adic contraction via the identity
`g x - g y = (x - y) * (x + y)` and Chinese Remainder Theorem (coprimality of `2 ^ n` and `5 ^ n`),
then concludes by induction on `k`.
-/

namespace OMA.A318135Proof

open OMA.S_oeis_a318135

private lemma g_dvd_pres {d x y : ℤ} (h : d ∣ x - y) :
    d ∣ (x ^ 2 + 1) - (y ^ 2 + 1) := by
  have hfactor : (x ^ 2 + 1) - (y ^ 2 + 1) = (x - y) * (x + y) := by ring
  rw [hfactor]
  exact dvd_mul_of_dvd_left h _

private lemma g_dvd_two {e x y : ℕ} (he : 1 ≤ e) (h : (2 ^ e : ℤ) ∣ (x : ℤ) - y) :
    (2 ^ (e + 1) : ℤ) ∣ (g x : ℤ) - g y := by
  have h2 : (2 : ℤ) ∣ (x : ℤ) - y := dvd_trans (dvd_pow_self 2 (by omega)) h
  have hsum : (2 : ℤ) ∣ (x : ℤ) + y := by
    obtain ⟨q, hq⟩ := h2
    exact ⟨q + y, by linarith⟩
  have hfactor : (g x : ℤ) - g y = ((x : ℤ) - y) * ((x : ℤ) + y) := by simp [g]; ring
  rw [pow_succ, hfactor]
  exact mul_dvd_mul h hsum

private lemma g6_dvd_two {e x y : ℕ} (he : 1 ≤ e) (h : (2 ^ e : ℤ) ∣ (x : ℤ) - y) :
    (2 ^ (e + 2) : ℤ) ∣ (g^[6] x : ℤ) - g^[6] y := by
  have h1 := g_dvd_two he h
  have h2 := g_dvd_two (by omega) h1
  have h3 := g_dvd_two (by omega) h2
  have h4 := g_dvd_two (by omega) h3
  have h5 := g_dvd_two (by omega) h4
  have h6 := g_dvd_two (by omega) h5
  exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h6

private lemma g3_mod_five {x : ℕ} (hx : x % 5 = 1) : g (g (g x)) % 5 = 1 := by
  simp [g, Nat.add_mod, Nat.pow_mod, hx]

private lemma g3_dvd_five {e x y : ℕ} (hx : x % 5 = 1) (hy : y % 5 = 1)
    (h : (5 ^ e : ℤ) ∣ (x : ℤ) - y) :
    (5 ^ (e + 1) : ℤ) ∣ (g (g (g x)) : ℤ) - g (g (g y)) := by
  have h1 : (5 ^ e : ℤ) ∣ (g x : ℤ) - g y := by
    simpa [g] using g_dvd_pres h
  have h2 : (5 ^ e : ℤ) ∣ (g (g x) : ℤ) - g (g y) := by
    simpa [g] using g_dvd_pres h1
  have hgx : g (g x) % 5 = 0 := by simp [g, Nat.add_mod, Nat.pow_mod, hx]
  have hgy : g (g y) % 5 = 0 := by simp [g, Nat.add_mod, Nat.pow_mod, hy]
  have hsum : (5 : ℤ) ∣ (g (g x) : ℤ) + g (g y) := by omega
  have hfactor : (g (g (g x)) : ℤ) - g (g (g y)) =
      ((g (g x) : ℤ) - g (g y)) * ((g (g x) : ℤ) + g (g y)) := by simp [g]; ring
  rw [pow_succ, hfactor]
  exact mul_dvd_mul h2 hsum

private lemma g6_dvd_five {e x y : ℕ} (hx : x % 5 = 1) (hy : y % 5 = 1)
    (h : (5 ^ e : ℤ) ∣ (x : ℤ) - y) :
    (5 ^ (e + 2) : ℤ) ∣ (g^[6] x : ℤ) - g^[6] y :=
  g3_dvd_five (g3_mod_five hx) (g3_mod_five hy) (g3_dvd_five hx hy h)

private lemma g6_dvd_ten {e x y : ℕ} (he : 1 ≤ e) (hx : x % 5 = 1) (hy : y % 5 = 1)
    (h : (10 ^ e : ℤ) ∣ (x : ℤ) - y) :
    (10 ^ (e + 2) : ℤ) ∣ (g^[6] x : ℤ) - g^[6] y := by
  have h10 : (10 ^ e : ℤ) = (2 ^ e : ℤ) * (5 ^ e : ℤ) := by rw [← mul_pow]; norm_num
  have h2 : (2 ^ e : ℤ) ∣ (x : ℤ) - y := dvd_trans (by rw [h10]; exact dvd_mul_right _ _) h
  have h5 : (5 ^ e : ℤ) ∣ (x : ℤ) - y := dvd_trans (by rw [h10]; exact dvd_mul_left _ _) h
  have hg2 := g6_dvd_two he h2
  have hg5 := g6_dvd_five hx hy h5
  have hcop : IsCoprime (2 ^ (e + 2) : ℤ) (5 ^ (e + 2) : ℤ) :=
    IsCoprime.pow ⟨-2, 1, by norm_num⟩
  have hmul : (2 ^ (e + 2) : ℤ) * (5 ^ (e + 2) : ℤ) ∣ (g^[6] x : ℤ) - g^[6] y :=
    hcop.mul_dvd hg2 hg5
  rwa [← mul_pow, show (2 : ℤ) * 5 = 10 by norm_num] at hmul

private lemma s_step_six (k : ℕ) : s (6 * (k + 1) + 1) = g^[6] (s (6 * k + 1)) := by
  have h : 6 * (k + 1) + 1 = 6 * k + 1 + 6 := by omega
  rw [h]
  rfl

private lemma s_mod_five (k : ℕ) : s (6 * k + 1) % 5 = 1 := by
  induction k with
  | zero => simp [s]
  | succ k ih =>
    rw [s_step_six]
    exact g3_mod_five (g3_mod_five ih)

private lemma mod_eq_of_dvd {m x y : ℕ} (hy : y < m) (h : (m : ℤ) ∣ (x : ℤ) - y) :
    x % m = y := by
  have hmod : (x : ℤ) % m = (y : ℤ) % m := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd h)
  have hnat : x % m = y % m := by exact_mod_cast hmod
  rwa [Nat.mod_eq_of_lt hy] at hnat

private lemma dvd_of_mod_eq {m x y : ℕ} (h : x % m = y % m) :
    (m : ℤ) ∣ (x : ℤ) - y := by
  have hmod : (x : ℤ) % m = (y : ℤ) % m := by exact_mod_cast h
  exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)

private lemma A_mod_ten {A : ℕ → ℕ} (hcompat : ∀ m, A (m + 1) % 10 ^ m = A m) (hA1 : A 1 = 1) :
    ∀ m, 1 ≤ m → A m % 10 = 1 := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [hA1]
    | succ n =>
      have hdiv : 10 ∣ 10 ^ (n + 1) := dvd_pow_self 10 (by omega)
      have h1 : A (n + 2) % 10 = (A (n + 2) % 10 ^ (n + 1)) % 10 :=
        (Nat.mod_mod_of_dvd _ hdiv).symm
      rw [h1, hcompat (n + 1)]
      exact ih (by omega)

private lemma A_compat_two {A : ℕ → ℕ} (hcompat : ∀ m, A (m + 1) % 10 ^ m = A m) (m : ℕ) :
    A (m + 2) % 10 ^ m = A m := by
  have hdiv : 10 ^ m ∣ 10 ^ (m + 1) := pow_dvd_pow 10 (by omega)
  calc
    A (m + 2) % 10 ^ m = (A (m + 2) % 10 ^ (m + 1)) % 10 ^ m :=
      (Nat.mod_mod_of_dvd _ hdiv).symm
    _ = A (m + 1) % 10 ^ m := by rw [hcompat (m + 1)]
    _ = A m := hcompat m

end OMA.A318135Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a318135.main := by
  intro A hAlt hAcompat hA1 hAfix k
  open OMA.S_oeis_a318135 OMA.A318135Proof in
  induction k with
  | zero =>
    have hA2_mod10 : A 2 % 10 = 1 := A_mod_ten hAcompat hA1 2 (by omega)
    have hA2_mod5 : A 2 % 5 = 1 := by omega
    have h10 : (10 ^ 1 : ℤ) ∣ (1 : ℤ) - A 2 := by
      have : (1 : ℕ) % 10 = A 2 % 10 := by omega
      simpa using dvd_of_mod_eq this
    have hg6 : (10 ^ 3 : ℤ) ∣ (g^[6] 1 : ℤ) - g^[6] (A 2) :=
      g6_dvd_ten (by omega) (by decide) hA2_mod5 h10
    have hg6_100 : (10 ^ 2 : ℤ) ∣ (g^[6] 1 : ℤ) - g^[6] (A 2) :=
      dvd_trans (pow_dvd_pow (10 : ℤ) (by omega)) hg6
    have hg6_one : (10 ^ 2 : ℤ) ∣ (1 : ℤ) - g^[6] 1 := by
      norm_num [g]
    have hfix2 : (10 ^ 2 : ℤ) ∣ (g^[6] (A 2) : ℤ) - A 2 := by
      have h := hAfix 2
      have hmod : g^[6] (A 2) % 10 ^ 2 = A 2 % 10 ^ 2 := by
        rw [h, Nat.mod_eq_of_lt (hAlt 2)]
      simpa using dvd_of_mod_eq hmod
    have hdiff : (10 ^ 2 : ℤ) ∣ (1 : ℤ) - A 2 := by
      have heq : (1 : ℤ) - A 2 = ((1 : ℤ) - g^[6] 1) +
          ((g^[6] 1 : ℤ) - g^[6] (A 2)) + ((g^[6] (A 2) : ℤ) - A 2) := by ring
      rw [heq]
      exact dvd_add (dvd_add hg6_one hg6_100) hfix2
    have hgoal : (1 : ℕ) % 10 ^ 2 = A 2 :=
      mod_eq_of_dvd (hAlt 2) (by push_cast; exact hdiff)
    simpa [s] using hgoal
  | succ k ih =>
    have hA_mod10 : A (2 * k + 4) % 10 = 1 := A_mod_ten hAcompat hA1 (2 * k + 4) (by omega)
    have hA_mod5 : A (2 * k + 4) % 5 = 1 := by omega
    have hcompat2 : A (2 * k + 4) % 10 ^ (2 * k + 2) = A (2 * k + 2) :=
      A_compat_two hAcompat (2 * k + 2)
    have hstep : (10 ^ (2 * k + 2) : ℤ) ∣ (s (6 * k + 1) : ℤ) - A (2 * k + 4) := by
      have hmod : s (6 * k + 1) % 10 ^ (2 * k + 2) = A (2 * k + 4) % 10 ^ (2 * k + 2) := by
        rw [ih, hcompat2]
      simpa using dvd_of_mod_eq hmod
    have hg6 : (10 ^ (2 * k + 4) : ℤ) ∣ (g^[6] (s (6 * k + 1)) : ℤ) - g^[6] (A (2 * k + 4)) := by
      simpa [show 2 * k + 2 + 2 = 2 * k + 4 by omega] using
        g6_dvd_ten (by omega) (s_mod_five k) hA_mod5 hstep
    have hfix : (10 ^ (2 * k + 4) : ℤ) ∣ (g^[6] (A (2 * k + 4)) : ℤ) - A (2 * k + 4) := by
      have hmod : g^[6] (A (2 * k + 4)) % 10 ^ (2 * k + 4) = A (2 * k + 4) % 10 ^ (2 * k + 4) := by
        rw [hAfix (2 * k + 4), Nat.mod_eq_of_lt (hAlt (2 * k + 4))]
      simpa using dvd_of_mod_eq hmod
    have hdiff : (10 ^ (2 * k + 4) : ℤ) ∣ (s (6 * (k + 1) + 1) : ℤ) - A (2 * k + 4) := by
      rw [s_step_six k]
      have heq : (g^[6] (s (6 * k + 1)) : ℤ) - A (2 * k + 4) =
          ((g^[6] (s (6 * k + 1)) : ℤ) - g^[6] (A (2 * k + 4))) +
          ((g^[6] (A (2 * k + 4)) : ℤ) - A (2 * k + 4)) := by ring
      rw [heq]
      exact dvd_add hg6 hfix
    have hgoal : s (6 * (k + 1) + 1) % 10 ^ (2 * k + 4) = A (2 * k + 4) :=
      mod_eq_of_dvd (hAlt (2 * k + 4)) (by simpa using hdiff)
    simpa [show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using hgoal
