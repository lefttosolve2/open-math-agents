import OMAStatements.S_oeis_a396807
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic

/-!
# Proof of OEIS A396807

We reduce the functional equation `A(x) = x + A^{[5]}(x) * A^{[6]}(x)` modulo `10`
in `PowerSeries (ZMod 10)`. Defining `B_iter k = ∑_{n≥1} k^{n-1} x^n`, we show
`(1 - k x) * B_iter k = x`, `B_iter 1 ∘ B_iter k = B_iter (k + 1)`, and
`x + B_iter 5 * B_iter 6 = B_iter 1` (using `5 + 6 = 1` and `5 * 6 = 0` in `ZMod 10`).
Strong induction on the coefficient index `n` then yields `red A = B_iter 1`,
whence `red (psIter A k) = B_iter k` for all `k : ℕ`, giving both congruences.
-/

namespace OMA.A396807Proof

open OMA.S_oeis_a396807

private noncomputable def psComp10 (F G : PowerSeries (ZMod 10)) : PowerSeries (ZMod 10) :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (G ^ k)

private noncomputable def psIter10 (A : PowerSeries (ZMod 10)) : ℕ → PowerSeries (ZMod 10)
  | 0 => PowerSeries.X
  | k + 1 => psComp10 A (psIter10 A k)

private noncomputable def red : PowerSeries ℤ →+* PowerSeries (ZMod 10) :=
  PowerSeries.map (Int.castRingHom (ZMod 10))

private lemma red_psComp (F G : PowerSeries ℤ) :
    red (psComp F G) = psComp10 (red F) (red G) := by
  ext n
  simp only [psComp, psComp10, red, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hpow : (PowerSeries.map (Int.castRingHom (ZMod 10))) (G ^ k) =
      (PowerSeries.map (Int.castRingHom (ZMod 10))) G ^ k := map_pow _ G k
  rw [← hpow, PowerSeries.coeff_map]

private lemma red_psIter (A : PowerSeries ℤ) (k : ℕ) :
    red (psIter A k) = psIter10 (red A) k := by
  induction k with
  | zero => simp [psIter, psIter10, red]
  | succ k ih => simp [psIter, psIter10, red_psComp, ih]

private noncomputable def B_iter (k : ℕ) : PowerSeries (ZMod 10) :=
  PowerSeries.mk fun n => if n = 0 then 0 else (k : ZMod 10) ^ (n - 1)

private lemma B_iter_zero : B_iter 0 = PowerSeries.X := by
  ext n
  cases n with
  | zero => simp [B_iter]
  | succ m =>
    cases m with
    | zero => simp [B_iter]
    | succ m => simp [B_iter, PowerSeries.coeff_X]

private lemma coeff_zero_B_iter (k : ℕ) : PowerSeries.coeff 0 (B_iter k) = 0 := by
  simp [B_iter]

private lemma coeff_zero_one_sub_CX_mul (c : ZMod 10) (P : PowerSeries (ZMod 10)) :
    PowerSeries.coeff 0 ((1 - PowerSeries.C c * PowerSeries.X) * P) = PowerSeries.coeff 0 P := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  simp [PowerSeries.coeff_mul]

private lemma coeff_succ_one_sub_CX_mul (c : ZMod 10) (P : PowerSeries (ZMod 10)) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.C c * PowerSeries.X) * P) =
      PowerSeries.coeff (n + 1) P - c * PowerSeries.coeff n P := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private lemma one_sub_CX_mul_left_cancel (c : ZMod 10) {P Q : PowerSeries (ZMod 10)}
    (h : (1 - PowerSeries.C c * PowerSeries.X) * P =
      (1 - PowerSeries.C c * PowerSeries.X) * Q) : P = Q := by
  ext n
  induction n with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) h
    simpa [coeff_zero_one_sub_CX_mul] using h0
  | succ n ih =>
    have hs := congrArg (PowerSeries.coeff (n + 1)) h
    rw [coeff_succ_one_sub_CX_mul, coeff_succ_one_sub_CX_mul, ih] at hs
    exact sub_left_inj.mp hs

private lemma one_sub_CX_mul_B_iter (k : ℕ) :
    (1 - PowerSeries.C (k : ZMod 10) * PowerSeries.X) * B_iter k = PowerSeries.X := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_one_sub_CX_mul]
    simp [B_iter]
  | succ m =>
    rw [coeff_succ_one_sub_CX_mul]
    cases m with
    | zero => simp [B_iter]
    | succ m =>
      simp [B_iter, PowerSeries.coeff_X, pow_succ']

private lemma coeff_pow_eq_zero_of_lt {G : PowerSeries (ZMod 10)}
    (hG : PowerSeries.coeff 0 G = 0) :
    ∀ m n : ℕ, n < m → PowerSeries.coeff n (G ^ m) = 0 := by
  intro m
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · simp [hp2, hG]
    · have hp1 : p.1 < m := by omega
      simp [ih p.1 hp1]

private lemma one_sub_mul_psComp10_B1 {G : PowerSeries (ZMod 10)}
    (hG : PowerSeries.coeff 0 G = 0) :
    (1 - G) * psComp10 (B_iter 1) G = G := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  have h1 : PowerSeries.coeff n (psComp10 (B_iter 1) G) =
      ∑ k ∈ Finset.range n, PowerSeries.coeff n (G ^ (k + 1)) := by
    simp only [psComp10, PowerSeries.coeff_mk, B_iter]
    rw [Finset.sum_range_succ']
    simp
  have h2 : PowerSeries.coeff n (G * psComp10 (B_iter 1) G) =
      ∑ k ∈ Finset.range n, PowerSeries.coeff n (G ^ (k + 2)) := by
    rw [PowerSeries.coeff_mul]
    have hswap :
        ∑ p ∈ Finset.antidiagonal n,
            PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 (psComp10 (B_iter 1) G) =
          ∑ p ∈ Finset.antidiagonal n,
            ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k (B_iter 1) *
                (PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 (G ^ k)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      simp only [psComp10, PowerSeries.coeff_mk]
      rw [Finset.mul_sum]
      have hsub : Finset.range (p.2 + 1) ⊆ Finset.range (n + 1) := by
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro k _
        ring
      · intro k _ hk
        rw [Finset.mem_range] at hk
        have hlt : p.2 < k := by omega
        rw [coeff_pow_eq_zero_of_lt hG k p.2 hlt, mul_zero, mul_zero]
    rw [hswap, Finset.sum_comm]
    have hmul :
        ∀ k, ∑ p ∈ Finset.antidiagonal n,
            PowerSeries.coeff k (B_iter 1) *
              (PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 (G ^ k)) =
          PowerSeries.coeff k (B_iter 1) * PowerSeries.coeff n (G ^ (k + 1)) := by
      intro k
      rw [← Finset.mul_sum, ← PowerSeries.coeff_mul, ← pow_succ']
    simp_rw [hmul]
    rw [Finset.sum_range_succ']
    simp [B_iter]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have htel :
      ∑ k ∈ Finset.range n,
          (PowerSeries.coeff n (G ^ (k + 1)) - PowerSeries.coeff n (G ^ (k + 2))) =
        PowerSeries.coeff n (G ^ 1) - PowerSeries.coeff n (G ^ (n + 1)) := by
    have := Finset.sum_range_sub' (fun k => PowerSeries.coeff n (G ^ (k + 1))) n
    simpa [Nat.add_assoc] using this
  rw [htel, pow_one, coeff_pow_eq_zero_of_lt hG (n + 1) n (Nat.lt_succ_self n), sub_zero]

private lemma psComp10_B1_B_iter (k : ℕ) :
    psComp10 (B_iter 1) (B_iter k) = B_iter (k + 1) := by
  apply one_sub_CX_mul_left_cancel ((k + 1 : ℕ) : ZMod 10)
  rw [one_sub_CX_mul_B_iter]
  have h1 := congrArg (fun P => (1 - PowerSeries.C (k : ZMod 10) * PowerSeries.X) * P)
    (one_sub_mul_psComp10_B1 (coeff_zero_B_iter k))
  rw [one_sub_CX_mul_B_iter] at h1
  have hfactor :
      (1 - PowerSeries.C (k : ZMod 10) * PowerSeries.X) * (1 - B_iter k) =
        1 - PowerSeries.C ((k + 1 : ℕ) : ZMod 10) * PowerSeries.X := by
    rw [mul_sub, mul_one, one_sub_CX_mul_B_iter, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  rw [← mul_assoc, hfactor] at h1
  exact h1

private lemma psIter10_B1 (k : ℕ) : psIter10 (B_iter 1) k = B_iter k := by
  induction k with
  | zero => exact B_iter_zero.symm
  | succ k ih => simp [psIter10, ih, psComp10_B1_B_iter]

private lemma X_add_B5_mul_B6 :
    PowerSeries.X + B_iter 5 * B_iter 6 = B_iter 1 := by
  apply one_sub_CX_mul_left_cancel (1 : ZMod 10)
  have hfactor :
      (1 - PowerSeries.C (5 : ZMod 10) * PowerSeries.X) *
          (1 - PowerSeries.C (6 : ZMod 10) * PowerSeries.X) =
        1 - PowerSeries.C (1 : ZMod 10) * PowerSeries.X := by
    have hadd : (5 : ZMod 10) + 6 = 1 := by decide
    have hmul : (5 : ZMod 10) * 6 = 0 := by decide
    calc
      (1 - PowerSeries.C (5 : ZMod 10) * PowerSeries.X) *
          (1 - PowerSeries.C (6 : ZMod 10) * PowerSeries.X)
        = 1 - PowerSeries.C ((5 : ZMod 10) + 6) * PowerSeries.X +
            PowerSeries.C ((5 : ZMod 10) * 6) * PowerSeries.X ^ 2 := by
          rw [map_add, map_mul]
          ring
      _ = 1 - PowerSeries.C (1 : ZMod 10) * PowerSeries.X := by
          rw [hadd, hmul, map_zero, zero_mul, add_zero]
  have h5 := one_sub_CX_mul_B_iter 5
  have h6 := one_sub_CX_mul_B_iter 6
  have h1 := one_sub_CX_mul_B_iter 1
  simp only [Nat.cast_ofNat, Nat.cast_one] at h5 h6 h1
  rw [h1, mul_add]
  have hprod :
      (1 - PowerSeries.C (1 : ZMod 10) * PowerSeries.X) * (B_iter 5 * B_iter 6) =
        PowerSeries.X * PowerSeries.X := by
    rw [← hfactor]
    calc
      (1 - PowerSeries.C (5 : ZMod 10) * PowerSeries.X) *
          (1 - PowerSeries.C (6 : ZMod 10) * PowerSeries.X) * (B_iter 5 * B_iter 6)
        = ((1 - PowerSeries.C (5 : ZMod 10) * PowerSeries.X) * B_iter 5) *
            ((1 - PowerSeries.C (6 : ZMod 10) * PowerSeries.X) * B_iter 6) := by ring
      _ = PowerSeries.X * PowerSeries.X := by rw [h5, h6]
  rw [hprod, map_one]
  ring

private lemma coeff_zero_psIter10 {F : PowerSeries (ZMod 10)}
    (hF : PowerSeries.coeff 0 F = 0) (k : ℕ) :
    PowerSeries.coeff 0 (psIter10 F k) = 0 := by
  induction k with
  | zero => simp [psIter10]
  | succ k _ => simp [psIter10, psComp10, hF]

private lemma coeff_mul_eq_of_lt {P₁ P₂ Q₁ Q₂ : PowerSeries (ZMod 10)} {n : ℕ}
    (hP : ∀ j < n, PowerSeries.coeff j P₁ = PowerSeries.coeff j P₂)
    (hQ : ∀ j < n, PowerSeries.coeff j Q₁ = PowerSeries.coeff j Q₂) :
    ∀ j < n, PowerSeries.coeff j (P₁ * Q₁) = PowerSeries.coeff j (P₂ * Q₂) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [hP p.1 (by omega), hQ p.2 (by omega)]

private lemma coeff_pow_eq_of_lt {G₁ G₂ : PowerSeries (ZMod 10)} {n : ℕ}
    (hG : ∀ j < n, PowerSeries.coeff j G₁ = PowerSeries.coeff j G₂) (m : ℕ) :
    ∀ j < n, PowerSeries.coeff j (G₁ ^ m) = PowerSeries.coeff j (G₂ ^ m) := by
  induction m with
  | zero => intro j _; rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_lt ih hG

private lemma coeff_psComp10_eq_of_lt {F₁ F₂ G₁ G₂ : PowerSeries (ZMod 10)} {n : ℕ}
    (hF : ∀ j < n, PowerSeries.coeff j F₁ = PowerSeries.coeff j F₂)
    (hG : ∀ j < n, PowerSeries.coeff j G₁ = PowerSeries.coeff j G₂) :
    ∀ j < n, PowerSeries.coeff j (psComp10 F₁ G₁) = PowerSeries.coeff j (psComp10 F₂ G₂) := by
  intro j hj
  simp only [psComp10, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [hF k (by omega), coeff_pow_eq_of_lt hG k j hj]

private lemma coeff_psIter10_eq_of_lt {F₁ F₂ : PowerSeries (ZMod 10)} {n : ℕ}
    (hF : ∀ j < n, PowerSeries.coeff j F₁ = PowerSeries.coeff j F₂) (k : ℕ) :
    ∀ j < n, PowerSeries.coeff j (psIter10 F₁ k) = PowerSeries.coeff j (psIter10 F₂ k) := by
  induction k with
  | zero => intro j _; rfl
  | succ k ih => exact coeff_psComp10_eq_of_lt hF ih

private lemma coeff_mul_eq_at_of_zero {P₁ P₂ Q₁ Q₂ : PowerSeries (ZMod 10)} {n : ℕ}
    (hP₁ : PowerSeries.coeff 0 P₁ = 0) (hP₂ : PowerSeries.coeff 0 P₂ = 0)
    (hQ₁ : PowerSeries.coeff 0 Q₁ = 0) (hQ₂ : PowerSeries.coeff 0 Q₂ = 0)
    (hP : ∀ j < n, PowerSeries.coeff j P₁ = PowerSeries.coeff j P₂)
    (hQ : ∀ j < n, PowerSeries.coeff j Q₁ = PowerSeries.coeff j Q₂) :
    PowerSeries.coeff n (P₁ * Q₁) = PowerSeries.coeff n (P₂ * Q₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  by_cases hp1 : p.1 = 0
  · simp [hp1, hP₁, hP₂]
  · by_cases hp2 : p.2 = 0
    · simp [hp2, hQ₁, hQ₂]
    · rw [hP p.1 (by omega), hQ p.2 (by omega)]

private lemma red_eq_B1 {A : PowerSeries ℤ} (hA : IsA396807 A) :
    red A = B_iter 1 := by
  have h0 : PowerSeries.coeff 0 (red A) = 0 := by
    simp [red, PowerSeries.coeff_map, hA.1]
  have heq : red A = PowerSeries.X + psIter10 (red A) 5 * psIter10 (red A) 6 := by
    have h := congrArg red hA.2
    simp only [map_add, map_mul, red_psIter] at h
    simpa [red] using h
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [heq, map_add]
    have hmul :
        PowerSeries.coeff n (psIter10 (red A) 5 * psIter10 (red A) 6) =
          PowerSeries.coeff n (psIter10 (B_iter 1) 5 * psIter10 (B_iter 1) 6) :=
      coeff_mul_eq_at_of_zero
        (coeff_zero_psIter10 h0 5) (coeff_zero_psIter10 (coeff_zero_B_iter 1) 5)
        (coeff_zero_psIter10 h0 6) (coeff_zero_psIter10 (coeff_zero_B_iter 1) 6)
        (coeff_psIter10_eq_of_lt ih 5) (coeff_psIter10_eq_of_lt ih 6)
    rw [hmul, psIter10_B1 5, psIter10_B1 6, ← map_add, X_add_B5_mul_B6]

theorem proof_main :
    ∀ A : PowerSeries ℤ, IsA396807 A →
      (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n A ≡ 1 [ZMOD 10]) ∧
      (∀ k n : ℕ, 1 ≤ n → PowerSeries.coeff n (psIter A k) ≡ (k : ℤ) ^ (n - 1) [ZMOD 10]) := by
  intro A hA
  have hred : red A = B_iter 1 := red_eq_B1 hA
  constructor
  · intro n hn
    apply (ZMod.intCast_eq_intCast_iff (PowerSeries.coeff n A) 1 10).mp
    have h := congrArg (PowerSeries.coeff n) hred
    simp only [red, PowerSeries.coeff_map, eq_intCast, B_iter, PowerSeries.coeff_mk] at h
    have hn0 : n ≠ 0 := by omega
    simpa [hn0] using h
  · intro k n hn
    apply (ZMod.intCast_eq_intCast_iff (PowerSeries.coeff n (psIter A k)) ((k : ℤ) ^ (n - 1)) 10).mp
    have hiter : red (psIter A k) = B_iter k := by
      rw [red_psIter, hred, psIter10_B1]
    have h := congrArg (PowerSeries.coeff n) hiter
    simp only [red, PowerSeries.coeff_map, eq_intCast, B_iter, PowerSeries.coeff_mk] at h
    have hn0 : n ≠ 0 := by omega
    simpa [hn0] using h

end OMA.A396807Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a396807.main :=
  OMA.A396807Proof.proof_main
