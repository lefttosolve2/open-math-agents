import OMAStatements.S_oeis_a372577
import Mathlib

/-!
Proof of OEIS A372577 (`OMA.S_oeis_a372577.main`):

Given `A : PowerSeries ℤ` with `A(0) = 0`, `A'(0) = 1`, and
`A^2 = compPS A (compPS A (X * A + X * A^2))`, we prove that for all `n ≥ 1`,
`coeff (6*n - 3) A % 4 = 3` and `coeff (6*n - k) A % 4 = 1` for `k ∈ {0, 1, 2, 4, 5}`.

Strategy:
1. Reduce the functional equation modulo 4 via `PowerSeries.map (Int.castRingHom (ZMod 4))`.
2. Prove uniqueness of solutions over any commutative ring (in particular `ZMod 4`) by
   strong induction on the coefficient index `n`: at degree `n + 1`, the coefficient of
   `coeff n H` is `2` in `H^2` and `1` in `compPS H (compPS H (X * H + X * H^2))`.
3. Define the explicit periodic series `B : PowerSeries (ZMod 4)` with `B = s + 2 * t`,
   where `(1 - X) * s = X` and `(1 - X^6) * t = X^3`, and verify that `B` satisfies
   the functional equation in `PowerSeries (ZMod 4)` using polynomial identities modulo 4
   and unit cancellation.
4. Conclude `PowerSeries.map (Int.castRingHom (ZMod 4)) A = B` and read off the
   residues of `coeff m A` modulo 4.
-/

namespace OMA.A372577Proof

open OMA.S_oeis_a372577
open PowerSeries

section CompPSBasics

variable {R S : Type*} [CommRing R] [CommRing S]

lemma coeff_compPS (F G : PowerSeries R) (n : ℕ) :
    coeff n (compPS F G) = ∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (G ^ k) := by
  simp [compPS]

lemma map_compPS (f : R →+* S) (F G : PowerSeries R) :
    PowerSeries.map f (compPS F G) = compPS (PowerSeries.map f F) (PowerSeries.map f G) := by
  ext n
  simp only [coeff_map, coeff_compPS, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← map_pow, coeff_map]

lemma coeff_pow_eq_zero_of_lt {G : PowerSeries R} (hG : constantCoeff G = 0) :
    ∀ {k n : ℕ}, n < k → coeff n (G ^ k) = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, n, h => by
    rw [pow_succ', coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff, hG, zero_mul]
    · have hlt : p.2 < k := by omega
      rw [coeff_pow_eq_zero_of_lt hG hlt, mul_zero]

lemma coeff_pow_eq_zero_of_order_two {G : PowerSeries R}
    (h0 : constantCoeff G = 0) (h1 : coeff 1 G = 0) :
    ∀ {k n : ℕ}, n < 2 * k → coeff n (G ^ k) = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, n, h => by
    rw [pow_succ', coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp0 : p.1 = 0
    · rw [hp0, coeff_zero_eq_constantCoeff, h0, zero_mul]
    · by_cases hp1 : p.1 = 1
      · rw [hp1, h1, zero_mul]
      · have hlt : p.2 < 2 * k := by omega
        rw [coeff_pow_eq_zero_of_order_two h0 h1 hlt, mul_zero]

lemma compPS_add (F₁ F₂ G : PowerSeries R) :
    compPS (F₁ + F₂) G = compPS F₁ G + compPS F₂ G := by
  ext n
  simp [compPS, add_mul, Finset.sum_add_distrib]

lemma compPS_sub (F₁ F₂ G : PowerSeries R) :
    compPS (F₁ - F₂) G = compPS F₁ G - compPS F₂ G := by
  ext n
  simp [compPS, sub_mul, Finset.sum_sub_distrib]

lemma compPS_two_mul (F G : PowerSeries R) :
    compPS (2 * F) G = 2 * compPS F G := by
  rw [two_mul, compPS_add, two_mul]

lemma compPS_X_mul (F G : PowerSeries R) (hG : constantCoeff G = 0) :
    compPS (X * F) G = G * compPS F G := by
  ext n
  rw [coeff_compPS, Finset.sum_range_succ']
  simp only [coeff_zero_X_mul, zero_mul, add_zero, coeff_succ_X_mul]
  rw [coeff_mul]
  have hinner :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 G * coeff p.2 (compPS F G) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ k ∈ Finset.range n, coeff p.1 G * (coeff k F * coeff p.2 (G ^ k)) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff, hG]
      simp
    · rw [coeff_compPS, Finset.mul_sum]
      have hle : p.2 + 1 ≤ n := by omega
      apply Finset.sum_subset (Finset.range_mono hle)
      intro k hk hkn
      rw [Finset.mem_range] at hk hkn
      have hlt : p.2 < k := by omega
      rw [coeff_pow_eq_zero_of_lt hG hlt, mul_zero, mul_zero]
  rw [hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hmul :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 G * (coeff k F * coeff p.2 (G ^ k)) =
      coeff k F * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 G * coeff p.2 (G ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hmul, ← coeff_mul, ← pow_succ']

lemma compPS_X_pow_mul :
    ∀ (m : ℕ) (F G : PowerSeries R), constantCoeff G = 0 →
      compPS (X ^ m * F) G = G ^ m * compPS F G
  | 0, F, G, _ => by simp
  | m + 1, F, G, hG => by
    rw [pow_succ', mul_assoc, compPS_X_mul _ G hG, compPS_X_pow_mul m F G hG, pow_succ', mul_assoc]

lemma compPS_X_pow (m : ℕ) (G : PowerSeries R) (hG : constantCoeff G = 0) :
    compPS (X ^ m) G = G ^ m := by
  ext n
  rw [coeff_compPS]
  by_cases hmn : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp [coeff_X_pow]
    · intro k _ hkm
      simp [coeff_X_pow, hkm]
    · intro hm
      exact (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))).elim
  · have hlt : n < m := by omega
    rw [coeff_pow_eq_zero_of_lt hG hlt]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hkm : k ≠ m := by omega
    simp [coeff_X_pow, hkm]

end CompPSBasics

section Uniqueness

variable {R : Type*} [CommRing R]

lemma coeff_mul_congr {A₁ A₂ B₁ B₂ : PowerSeries R} {m : ℕ}
    (hA : ∀ i ≤ m, coeff i A₁ = coeff i A₂)
    (hB : ∀ j ≤ m, coeff j B₁ = coeff j B₂) :
    coeff m (A₁ * B₁) = coeff m (A₂ * B₂) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

lemma coeff_mul_congr_of_zero {A₁ A₂ B₁ B₂ : PowerSeries R} {m : ℕ}
    (hA1 : constantCoeff A₁ = 0) (hA2 : constantCoeff A₂ = 0)
    (hB1 : constantCoeff B₁ = 0) (hB2 : constantCoeff B₂ = 0)
    (hA : ∀ i < m, coeff i A₁ = coeff i A₂)
    (hB : ∀ j < m, coeff j B₁ = coeff j B₂) :
    coeff m (A₁ * B₁) = coeff m (A₂ * B₂) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases hp1 : p.1 = 0
  · rw [hp1, coeff_zero_eq_constantCoeff, hA1, hA2, zero_mul, zero_mul]
  · by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, hB1, hB2, mul_zero, mul_zero]
    · rw [hA p.1 (by omega), hB p.2 (by omega)]

lemma coeff_pow_congr {U₁ U₂ : PowerSeries R} {n : ℕ}
    (hU : ∀ m ≤ n, coeff m U₁ = coeff m U₂) :
    ∀ k m, m ≤ n → coeff m (U₁ ^ k) = coeff m (U₂ ^ k)
  | 0, m, _ => by simp
  | k + 1, m, hm => by
    rw [pow_succ' U₁, pow_succ' U₂]
    exact coeff_mul_congr (fun i hi => hU i (le_trans hi hm))
      (fun j hj => coeff_pow_congr hU k j (le_trans hj hm))

lemma coeff_pow_congr_succ_of_zero {U₁ U₂ : PowerSeries R} {n k : ℕ}
    (h0₁ : constantCoeff U₁ = 0) (h0₂ : constantCoeff U₂ = 0)
    (hU : ∀ m ≤ n, coeff m U₁ = coeff m U₂) (hk : 2 ≤ k) :
    coeff (n + 1) (U₁ ^ k) = coeff (n + 1) (U₂ ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [pow_succ' U₁, pow_succ' U₂]
  have hpow0₁ : constantCoeff (U₁ ^ (j + 1)) = 0 := by
    rw [map_pow, h0₁, zero_pow (Nat.succ_ne_zero j)]
  have hpow0₂ : constantCoeff (U₂ ^ (j + 1)) = 0 := by
    rw [map_pow, h0₂, zero_pow (Nat.succ_ne_zero j)]
  exact coeff_mul_congr_of_zero h0₁ h0₂ hpow0₁ hpow0₂
    (fun i hi => hU i (Nat.lt_succ_iff.mp hi))
    (fun m hm => coeff_pow_congr hU (j + 1) m (Nat.lt_succ_iff.mp hm))

lemma coeff_sq_diff {F G : PowerSeries R} {n : ℕ} (hn : 2 ≤ n)
    (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = 1)
    (hG0 : constantCoeff G = 0) (hG1 : coeff 1 G = 1)
    (hFG : ∀ k < n, coeff k F = coeff k G) :
    coeff (n + 1) (F ^ 2) - coeff (n + 1) (G ^ 2) = 2 * (coeff n F - coeff n G) := by
  rw [sq, sq, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  have hmem1 : (1, n) ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  have hmem2 : (n, 1) ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
  have hne : (1, n) ≠ (n, 1) := by
    intro h
    have : 1 = n := congrArg Prod.fst h
    omega
  have hzero : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
      p ∉ ({(1, n), (n, 1)} : Finset (ℕ × ℕ)) →
      coeff p.1 F * coeff p.2 F - coeff p.1 G * coeff p.2 G = 0 := by
    intro p hp hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_cases hp0 : p.1 = 0
    · rw [hp0, coeff_zero_eq_constantCoeff, hF0, hG0]; simp
    · by_cases hp2 : p.2 = 0
      · rw [hp2, coeff_zero_eq_constantCoeff, hF0, hG0]; simp
      · have hp1_ne : p.1 ≠ 1 := by
          intro h1
          exact hnot.1 (Prod.ext h1 (by omega))
        have hp2_ne : p.2 ≠ 1 := by
          intro h1
          exact hnot.2 (Prod.ext (by omega) h1)
        have hlt1 : p.1 < n := by omega
        have hlt2 : p.2 < n := by omega
        rw [hFG p.1 hlt1, hFG p.2 hlt2, sub_self]
  rw [← Finset.sum_subset (s₁ := {(1, n), (n, 1)})
    (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption) hzero]
  rw [Finset.sum_pair hne, hF1, hG1]
  ring

lemma compPS_order_two_step {H₁ H₂ U₁ U₂ : PowerSeries R} {n : ℕ}
    (hH₁0 : constantCoeff H₁ = 0) (hH₁1 : coeff 1 H₁ = 1)
    (hH₂0 : constantCoeff H₂ = 0) (hH₂1 : coeff 1 H₂ = 1)
    (hU₁0 : constantCoeff U₁ = 0) (hU₁1 : coeff 1 U₁ = 0)
    (hU₂0 : constantCoeff U₂ = 0) (hU₂1 : coeff 1 U₂ = 0)
    (hH : ∀ k < n, coeff k H₁ = coeff k H₂)
    (hU : ∀ m ≤ n, coeff m U₁ = coeff m U₂) :
    constantCoeff (compPS H₁ U₁) = 0 ∧
    coeff 1 (compPS H₁ U₁) = 0 ∧
    constantCoeff (compPS H₂ U₂) = 0 ∧
    coeff 1 (compPS H₂ U₂) = 0 ∧
    (∀ m ≤ n, coeff m (compPS H₁ U₁) = coeff m (compPS H₂ U₂)) ∧
    coeff (n + 1) (compPS H₁ U₁) - coeff (n + 1) (compPS H₂ U₂) =
      coeff (n + 1) U₁ - coeff (n + 1) U₂ := by
  have h0₁ : constantCoeff (compPS H₁ U₁) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_compPS]
    simp [hH₁0]
  have h1₁ : coeff 1 (compPS H₁ U₁) = 0 := by
    rw [coeff_compPS, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hH₁0, hU₁1]
  have h0₂ : constantCoeff (compPS H₂ U₂) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_compPS]
    simp [hH₂0]
  have h1₂ : coeff 1 (compPS H₂ U₂) = 0 := by
    rw [coeff_compPS, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hH₂0, hU₂1]
  refine ⟨h0₁, h1₁, h0₂, h1₂, ?_, ?_⟩
  · intro m hm
    rw [coeff_compPS, coeff_compPS]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    match k with
    | 0 => simp [hH₁0, hH₂0]
    | 1 => simp [hH₁1, hH₂1, hU m hm]
    | k + 2 =>
      by_cases hlt : m < 2 * (k + 2)
      · rw [coeff_pow_eq_zero_of_order_two hU₁0 hU₁1 hlt,
            coeff_pow_eq_zero_of_order_two hU₂0 hU₂1 hlt, mul_zero, mul_zero]
      · have hklt : k + 2 < n := by omega
        rw [hH (k + 2) hklt, coeff_pow_congr hU (k + 2) m hm]
  · rw [coeff_compPS, coeff_compPS, ← Finset.sum_sub_distrib]
    have hmem : 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · simp [hH₁1, hH₂1]
    · intro k hk hk1
      rw [Finset.mem_range] at hk
      match k with
      | 0 => simp [hH₁0, hH₂0]
      | 1 => exact (hk1 rfl).elim
      | k + 2 =>
        by_cases hlt : n + 1 < 2 * (k + 2)
        · rw [coeff_pow_eq_zero_of_order_two hU₁0 hU₁1 hlt,
              coeff_pow_eq_zero_of_order_two hU₂0 hU₂1 hlt]
          ring
        · have hklt : k + 2 < n := by omega
          rw [hH (k + 2) hklt,
              coeff_pow_congr_succ_of_zero hU₁0 hU₂0 hU (by omega), sub_self]
    · intro hnot; exact (hnot hmem).elim

theorem unique_solution {F G : PowerSeries R}
    (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = 1)
    (hFeq : F ^ 2 = compPS F (compPS F (X * F + X * F ^ 2)))
    (hG0 : constantCoeff G = 0) (hG1 : coeff 1 G = 1)
    (hGeq : G ^ 2 = compPS G (compPS G (X * G + X * G ^ 2))) :
    F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hF0, hG0]
    | 1 => rw [hF1, hG1]
    | n + 2 =>
      set m := n + 2
      have hm2 : 2 ≤ m := by omega
      set U_F := X * F + X * F ^ 2
      set U_G := X * G + X * G ^ 2
      have hUF0 : constantCoeff U_F = 0 := by simp [U_F]
      have hUG0 : constantCoeff U_G = 0 := by simp [U_G]
      have hUF1 : coeff 1 U_F = 0 := by
        simp [U_F, coeff_succ_X_mul, hF0]
      have hUG1 : coeff 1 U_G = 0 := by
        simp [U_G, coeff_succ_X_mul, hG0]
      have hU_le : ∀ k ≤ m, coeff k U_F = coeff k U_G := by
        intro k hk
        match k with
        | 0 => simp [hUF0, hUG0]
        | k + 1 =>
          simp only [U_F, U_G, map_add, coeff_succ_X_mul]
          have hlt : k < m := by omega
          rw [ih k hlt, sq, sq, coeff_mul_congr_of_zero hF0 hG0 hF0 hG0
            (fun i hi => ih i (lt_trans hi hlt)) (fun j hj => ih j (lt_trans hj hlt))]
      have hU_succ : coeff (m + 1) U_F - coeff (m + 1) U_G = coeff m F - coeff m G := by
        simp only [U_F, U_G, map_add, coeff_succ_X_mul]
        have hsq : coeff m (F ^ 2) = coeff m (G ^ 2) := by
          rw [sq, sq]
          exact coeff_mul_congr_of_zero hF0 hG0 hF0 hG0 ih ih
        rw [hsq]
        ring
      have hV := compPS_order_two_step hF0 hF1 hG0 hG1 hUF0 hUF1 hUG0 hUG1 ih hU_le
      obtain ⟨hVF0, hVF1, hVG0, hVG1, hV_le, hV_succ⟩ := hV
      have hW := compPS_order_two_step hF0 hF1 hG0 hG1 hVF0 hVF1 hVG0 hVG1 ih hV_le
      obtain ⟨_, _, _, _, _, hW_succ⟩ := hW
      have hsq_diff := coeff_sq_diff hm2 hF0 hF1 hG0 hG1 ih
      have hlhs : coeff (m + 1) (F ^ 2) - coeff (m + 1) (G ^ 2) =
          coeff (m + 1) (compPS F (compPS F U_F)) -
          coeff (m + 1) (compPS G (compPS G U_G)) := by
        rw [hFeq, hGeq]
      have hkey : 2 * (coeff m F - coeff m G) = coeff m F - coeff m G := by
        calc 2 * (coeff m F - coeff m G)
            = coeff (m + 1) (F ^ 2) - coeff (m + 1) (G ^ 2) := hsq_diff.symm
          _ = coeff (m + 1) (compPS F (compPS F U_F)) -
              coeff (m + 1) (compPS G (compPS G U_G)) := hlhs
          _ = coeff (m + 1) (compPS F U_F) - coeff (m + 1) (compPS G U_G) := hW_succ
          _ = coeff (m + 1) U_F - coeff (m + 1) U_G := hV_succ
          _ = coeff m F - coeff m G := hU_succ
      linear_combination hkey

end Uniqueness

section Mod4Solution

abbrev PS4 := PowerSeries (ZMod 4)

lemma four_eq_zero : (4 : PS4) = 0 := by
  have h : (4 : ZMod 4) = 0 := by decide
  have hC := congrArg (PowerSeries.C (R := ZMod 4)) h
  simpa [map_ofNat] using hC

lemma unit_cancel {u a b : PS4} (hu : constantCoeff u = 1) (h : u * a = u * b) : a = b := by
  have hunit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  exact hunit.mul_left_cancel h

lemma two_mul_pow_eq {a b : PS4} (h : 2 * a = 2 * b) : ∀ k, 1 ≤ k → 2 * a ^ k = 2 * b ^ k
  | 0, hk => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _ => by simpa using h
  | k + 2, _ => by
    have ih := two_mul_pow_eq h (k + 1) (by omega)
    calc 2 * a ^ (k + 2) = (2 * a ^ (k + 1)) * a := by ring
      _ = (2 * b ^ (k + 1)) * a := by rw [ih]
      _ = b ^ (k + 1) * (2 * a) := by ring
      _ = b ^ (k + 1) * (2 * b) := by rw [h]
      _ = 2 * b ^ (k + 2) := by ring

noncomputable def sSeries : PS4 :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1

noncomputable def tSeries : PS4 :=
  PowerSeries.mk fun n => if n % 6 = 3 then 1 else 0

noncomputable def BSeries : PS4 := sSeries + 2 * tSeries

lemma sSeries_eq : (1 - (X : PS4)) * sSeries = X := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  match n with
  | 0 => simp [sSeries]
  | 1 => simp [sSeries, coeff_succ_X_mul]
  | n + 2 => simp [sSeries, coeff_succ_X_mul, coeff_X]

lemma tSeries_eq : (1 - (X : PS4) ^ 6) * tSeries = X ^ 3 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  have hpow : coeff n ((X : PS4) ^ 6 * tSeries) =
      if 6 ≤ n then coeff (n - 6) tSeries else 0 := by
    rw [coeff_mul]
    by_cases h6 : 6 ≤ n
    · rw [if_pos h6, Finset.sum_eq_single (6, n - 6)]
      · simp [coeff_X_pow]
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp1 : p.1 ≠ 6 := by
          intro h1
          exact hne (Prod.ext h1 (by omega))
        simp [coeff_X_pow, hp1]
      · intro hnot
        exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
    · rw [if_neg h6]
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ 6 := by omega
      simp [coeff_X_pow, hp1]
  rw [hpow, coeff_X_pow]
  by_cases h6 : 6 ≤ n
  · rw [if_pos h6]
    have hne3 : n ≠ 3 := by omega
    rw [if_neg hne3]
    simp only [tSeries, coeff_mk]
    have hmod : (n - 6) % 6 = n % 6 := by omega
    rw [hmod, sub_self]
  · rw [if_neg h6, sub_zero]
    simp only [tSeries, coeff_mk]
    have hiff : n % 6 = 3 ↔ n = 3 := by omega
    by_cases h3 : n = 3
    · rw [if_pos (hiff.mpr h3), if_pos h3]
    · rw [if_neg (fun h => h3 (hiff.mp h)), if_neg h3]

lemma constantCoeff_BSeries : constantCoeff BSeries = 0 := by
  simp [BSeries, sSeries, tSeries]

lemma coeff_one_BSeries : coeff 1 BSeries = 1 := by
  simp [BSeries, sSeries, tSeries, two_mul]

lemma coeff_BSeries (n : ℕ) (hn : 1 ≤ n) :
    coeff n BSeries = if n % 6 = 3 then 3 else 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [BSeries, sSeries, tSeries, two_mul, map_add, coeff_mk, hn0, ↓reduceIte]
  by_cases h3 : n % 6 = 3
  · simp only [h3, ↓reduceIte]
    decide
  · simp only [h3, ↓reduceIte]
    decide

lemma compPS_sSeries_eq (G : PS4) (hG : constantCoeff G = 0) :
    (1 - G) * compPS sSeries G = G := by
  calc (1 - G) * compPS sSeries G
      = compPS sSeries G - G * compPS sSeries G := by ring
    _ = compPS sSeries G - compPS (X * sSeries) G := by rw [compPS_X_mul sSeries G hG]
    _ = compPS (sSeries - X * sSeries) G := by rw [compPS_sub]
    _ = compPS ((1 - X) * sSeries) G := by ring_nf
    _ = compPS X G := by rw [sSeries_eq]
    _ = compPS (X ^ 1) G := by simp
    _ = G ^ 1 := compPS_X_pow 1 G hG
    _ = G := pow_one G

lemma compPS_tSeries_eq (G : PS4) (hG : constantCoeff G = 0) :
    (1 - G ^ 6) * compPS tSeries G = G ^ 3 := by
  calc (1 - G ^ 6) * compPS tSeries G
      = compPS tSeries G - G ^ 6 * compPS tSeries G := by ring
    _ = compPS tSeries G - compPS (X ^ 6 * tSeries) G := by rw [compPS_X_pow_mul 6 tSeries G hG]
    _ = compPS (tSeries - X ^ 6 * tSeries) G := by rw [compPS_sub]
    _ = compPS ((1 - X ^ 6) * tSeries) G := by ring_nf
    _ = compPS (X ^ 3) G := by rw [tSeries_eq]
    _ = G ^ 3 := compPS_X_pow 3 G hG

lemma BSeries_sq_eq : (1 - (X : PS4)) ^ 2 * BSeries ^ 2 = X ^ 2 := by
  have hB2 : BSeries ^ 2 = sSeries ^ 2 := by
    rw [BSeries]
    linear_combination (sSeries * tSeries + tSeries ^ 2) * four_eq_zero
  rw [hB2]
  calc (1 - (X : PS4)) ^ 2 * sSeries ^ 2
      = ((1 - (X : PS4)) * sSeries) ^ 2 := by ring
    _ = X ^ 2 := by rw [sSeries_eq]

private lemma poly_hsU (x : PS4) :
    (1 - x ^ 6) * (x ^ 2 * (1 - x ^ 6) + 2 * x ^ 4 * (1 - x) ^ 2) =
    ((1 - x) ^ 2 * (1 - x ^ 6) - (x ^ 2 * (1 - x ^ 6) + 2 * x ^ 4 * (1 - x) ^ 2)) *
      ((1 - x ^ 6) * (x ^ 2 + 2 * x ^ 3) + 2 * x ^ 4 * (1 + x ^ 4)) := by
  linear_combination
    (x ^ 4 + x ^ 6 - x ^ 8 - x ^ 10 - 2 * x ^ 13 + 3 * x ^ 14 - 2 * x ^ 15 + x ^ 16) *
      four_eq_zero

private lemma poly_htU (y : PS4) :
    2 * (1 - y ^ 6) * (1 - y) ^ 3 =
    2 * ((1 - y) ^ 6 - y ^ 6) * (1 - y) * (1 - y ^ 2) ^ 2 := by
  linear_combination
    (2 * y - 8 * y ^ 2 + 10 * y ^ 3 + 3 * y ^ 4 - 21 * y ^ 5 + 21 * y ^ 6 -
      2 * y ^ 7 - 13 * y ^ 8 + 11 * y ^ 9 - 3 * y ^ 10) * four_eq_zero

private lemma poly_NV (x : PS4) :
    (1 + x ^ 6) * ((1 - x ^ 6) * (x ^ 2 + 2 * x ^ 3) + 2 * x ^ 4 * (1 + x ^ 4)) +
      2 * x ^ 6 * (1 - x ^ 2) * (1 - x ^ 4) ^ 2 =
    (1 - x ^ 12) * (x ^ 2 + 2 * x ^ 3) + 2 * (x ^ 4 + x ^ 6 + x ^ 10 + x ^ 16) := by
  linear_combination (-x ^ 10 + x ^ 12 + x ^ 14 - x ^ 16) * four_eq_zero

private lemma poly_hsV (x : PS4) :
    (1 - x) ^ 2 * (1 - x ^ 12) *
      ((1 - x ^ 12) * (x ^ 2 + 2 * x ^ 3) + 2 * (x ^ 4 + x ^ 6 + x ^ 10 + x ^ 16)) =
    ((1 - x ^ 12) -
      ((1 - x ^ 12) * (x ^ 2 + 2 * x ^ 3) + 2 * (x ^ 4 + x ^ 6 + x ^ 10 + x ^ 16))) *
      ((1 - x ^ 12) * x ^ 2 + 2 * (1 - x) ^ 2 * x ^ 6) := by
  linear_combination
    (x ^ 6 + x ^ 8 - 2 * x ^ 11 + 3 * x ^ 12 - 2 * x ^ 13 + x ^ 14 + 2 * x ^ 16 -
      4 * x ^ 17 + x ^ 18 - x ^ 20 + 2 * x ^ 22 - 2 * x ^ 23 - x ^ 28 + 2 * x ^ 29 -
      x ^ 30) * four_eq_zero

noncomputable def USeries : PS4 := X * BSeries + X * BSeries ^ 2

noncomputable def VSeries : PS4 := compPS BSeries USeries

lemma constantCoeff_USeries : constantCoeff USeries = 0 := by
  simp [USeries]

lemma constantCoeff_VSeries : constantCoeff VSeries = 0 := by
  rw [VSeries, ← coeff_zero_eq_constantCoeff, coeff_compPS]
  simp [constantCoeff_BSeries]

lemma USeries_rat :
    ((1 - (X : PS4)) ^ 2 * (1 - X ^ 6)) * USeries =
    X ^ 2 * (1 - X ^ 6) + 2 * X ^ 4 * (1 - X) ^ 2 := by
  set x : PS4 := X
  have hB2 : BSeries ^ 2 = sSeries ^ 2 := by
    rw [BSeries]
    linear_combination (sSeries * tSeries + tSeries ^ 2) * four_eq_zero
  have hs : (1 - x) * sSeries = x := sSeries_eq
  have ht : (1 - x ^ 6) * tSeries = x ^ 3 := tSeries_eq
  calc ((1 - x) ^ 2 * (1 - x ^ 6)) * USeries
      = (1 - x ^ 6) * x * ((1 - x) * ((1 - x) * sSeries) + ((1 - x) * sSeries) ^ 2)
        + 2 * x * (1 - x) ^ 2 * ((1 - x ^ 6) * tSeries) := by
          dsimp only [USeries]
          rw [hB2, BSeries]; ring
    _ = (1 - x ^ 6) * x * ((1 - x) * x + x ^ 2) + 2 * x * (1 - x) ^ 2 * x ^ 3 := by
          rw [hs, ht]
    _ = x ^ 2 * (1 - x ^ 6) + 2 * x ^ 4 * (1 - x) ^ 2 := by ring

lemma VSeries_rat :
    (1 - (X : PS4) ^ 12) * VSeries =
    (1 - X ^ 12) * (X ^ 2 + 2 * X ^ 3) + 2 * (X ^ 4 + X ^ 6 + X ^ 10 + X ^ 16) := by
  set x : PS4 := X
  set U : PS4 := USeries
  have hU0 : constantCoeff U = 0 := constantCoeff_USeries
  set D_U : PS4 := (1 - x) ^ 2 * (1 - x ^ 6)
  set N_U : PS4 := x ^ 2 * (1 - x ^ 6) + 2 * x ^ 4 * (1 - x) ^ 2
  have hDU0 : constantCoeff D_U = 1 := by simp [D_U, x]
  have hU_rat : D_U * U = N_U := USeries_rat
  set M_1 : PS4 := (1 - x ^ 6) * (x ^ 2 + 2 * x ^ 3) + 2 * x ^ 4 * (1 + x ^ 4)
  have hsU : (1 - x ^ 6) * compPS sSeries U = M_1 := by
    have hunit : constantCoeff (D_U * (1 - U)) = 1 := by simp [hDU0, hU0]
    apply unit_cancel hunit
    have hL : D_U * (1 - U) * ((1 - x ^ 6) * compPS sSeries U) = (1 - x ^ 6) * N_U := by
      calc D_U * (1 - U) * ((1 - x ^ 6) * compPS sSeries U)
          = (1 - x ^ 6) * D_U * ((1 - U) * compPS sSeries U) := by ring
        _ = (1 - x ^ 6) * (D_U * U) := by rw [compPS_sSeries_eq U hU0]; ring
        _ = (1 - x ^ 6) * N_U := by rw [hU_rat]
    have hR : D_U * (1 - U) * M_1 = (D_U - N_U) * M_1 := by
      calc D_U * (1 - U) * M_1 = (D_U - D_U * U) * M_1 := by ring
        _ = (D_U - N_U) * M_1 := by rw [hU_rat]
    rw [hL, hR]
    exact poly_hsU x
  set M_2 : PS4 := 2 * x ^ 6 * (1 - x ^ 2) * (1 - x ^ 4) ^ 2
  have htU : (1 - x ^ 12) * (2 * compPS tSeries U) = M_2 := by
    have hunit : constantCoeff (D_U ^ 6 * (1 - U ^ 6)) = 1 := by simp [hDU0, hU0]
    apply unit_cancel hunit
    have hL : D_U ^ 6 * (1 - U ^ 6) * ((1 - x ^ 12) * (2 * compPS tSeries U)) =
        (1 - x ^ 12) * (2 * D_U ^ 3 * N_U ^ 3) := by
      calc D_U ^ 6 * (1 - U ^ 6) * ((1 - x ^ 12) * (2 * compPS tSeries U))
          = (1 - x ^ 12) * 2 * D_U ^ 6 * ((1 - U ^ 6) * compPS tSeries U) := by ring
        _ = (1 - x ^ 12) * 2 * D_U ^ 3 * (D_U * U) ^ 3 := by
            rw [compPS_tSeries_eq U hU0]; ring
        _ = (1 - x ^ 12) * (2 * D_U ^ 3 * N_U ^ 3) := by rw [hU_rat]; ring
    have hR : D_U ^ 6 * (1 - U ^ 6) * M_2 = (D_U ^ 6 - N_U ^ 6) * M_2 := by
      calc D_U ^ 6 * (1 - U ^ 6) * M_2 = (D_U ^ 6 - (D_U * U) ^ 6) * M_2 := by ring
        _ = (D_U ^ 6 - N_U ^ 6) * M_2 := by rw [hU_rat]
    rw [hL, hR]
    have h2DU : 2 * D_U = 2 * ((1 - x ^ 2) * (1 - x ^ 6)) := by
      dsimp only [D_U]
      linear_combination (x ^ 2 - x - x ^ 8 + x ^ 7) * four_eq_zero
    have h2NU : 2 * N_U = 2 * (x ^ 2 * (1 - x ^ 6)) := by
      dsimp only [N_U]
      linear_combination (x ^ 4 * (1 - x) ^ 2) * four_eq_zero
    have h2DU6 : 2 * D_U ^ 6 = 2 * ((1 - x ^ 2) * (1 - x ^ 6)) ^ 6 :=
      two_mul_pow_eq h2DU 6 (by omega)
    have h2NU6 : 2 * N_U ^ 6 = 2 * (x ^ 2 * (1 - x ^ 6)) ^ 6 :=
      two_mul_pow_eq h2NU 6 (by omega)
    have h2DU3 : 2 * D_U ^ 3 = 2 * ((1 - x ^ 2) * (1 - x ^ 6)) ^ 3 :=
      two_mul_pow_eq h2DU 3 (by omega)
    have h2NU3 : 2 * N_U ^ 3 = 2 * (x ^ 2 * (1 - x ^ 6)) ^ 3 :=
      two_mul_pow_eq h2NU 3 (by omega)
    have h2prod : 2 * D_U ^ 3 * N_U ^ 3 =
        2 * ((1 - x ^ 2) * (1 - x ^ 6)) ^ 3 * (x ^ 2 * (1 - x ^ 6)) ^ 3 := by
      calc 2 * D_U ^ 3 * N_U ^ 3
          = (2 * D_U ^ 3) * N_U ^ 3 := rfl
        _ = (2 * ((1 - x ^ 2) * (1 - x ^ 6)) ^ 3) * N_U ^ 3 := by rw [h2DU3]
        _ = ((1 - x ^ 2) * (1 - x ^ 6)) ^ 3 * (2 * N_U ^ 3) := by ring
        _ = ((1 - x ^ 2) * (1 - x ^ 6)) ^ 3 * (2 * (x ^ 2 * (1 - x ^ 6)) ^ 3) := by rw [h2NU3]
        _ = 2 * ((1 - x ^ 2) * (1 - x ^ 6)) ^ 3 * (x ^ 2 * (1 - x ^ 6)) ^ 3 := by ring
    have hR' : (D_U ^ 6 - N_U ^ 6) * M_2 =
        (1 - x ^ 6) ^ 6 * x ^ 6 *
          (2 * ((1 - x ^ 2) ^ 6 - x ^ 12) * (1 - x ^ 2) * (1 - x ^ 4) ^ 2) := by
      have h1 : (D_U ^ 6 - N_U ^ 6) * M_2 =
          (2 * D_U ^ 6 - 2 * N_U ^ 6) * (x ^ 6 * (1 - x ^ 2) * (1 - x ^ 4) ^ 2) := by
        dsimp only [M_2]; ring
      rw [h1, h2DU6, h2NU6]
      generalize (1 - x ^ 6) = p6
      generalize (1 - x ^ 2) = p2
      generalize (1 - x ^ 4) = p4
      ring
    have hL' : (1 - x ^ 12) * (2 * D_U ^ 3 * N_U ^ 3) =
        (1 - x ^ 6) ^ 6 * x ^ 6 * (2 * (1 - x ^ 12) * (1 - x ^ 2) ^ 3) := by
      rw [h2prod]
      generalize (1 - x ^ 6) = p6
      generalize (1 - x ^ 2) = p2
      generalize (1 - x ^ 12) = p12
      ring
    rw [hL', hR']
    have hpoly := poly_htU (x ^ 2)
    have h4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
    have h12 : (x ^ 2) ^ 6 = x ^ 12 := by ring
    have hpoly' : 2 * (1 - x ^ 12) * (1 - x ^ 2) ^ 3 =
        2 * ((1 - x ^ 2) ^ 6 - x ^ 12) * (1 - x ^ 2) * (1 - x ^ 4) ^ 2 := by
      simpa only [h4, h12] using hpoly
    exact congrArg ((1 - x ^ 6) ^ 6 * x ^ 6 * ·) hpoly'
  have hV_split : VSeries = compPS sSeries U + 2 * compPS tSeries U := by
    dsimp only [VSeries, U, BSeries]
    rw [compPS_add, compPS_two_mul]
  rw [hV_split]
  calc (1 - x ^ 12) * (compPS sSeries U + 2 * compPS tSeries U)
      = (1 + x ^ 6) * ((1 - x ^ 6) * compPS sSeries U) +
        (1 - x ^ 12) * (2 * compPS tSeries U) := by ring
    _ = (1 + x ^ 6) * M_1 + M_2 := by rw [hsU, htU]
    _ = (1 - x ^ 12) * (x ^ 2 + 2 * x ^ 3) + 2 * (x ^ 4 + x ^ 6 + x ^ 10 + x ^ 16) :=
        poly_NV x

theorem BSeries_satisfies_eq :
    BSeries ^ 2 = compPS BSeries (compPS BSeries (X * BSeries + X * BSeries ^ 2)) := by
  change BSeries ^ 2 = compPS BSeries VSeries
  set x : PS4 := X
  set V : PS4 := VSeries
  have hV0 : constantCoeff V = 0 := constantCoeff_VSeries
  set D_V : PS4 := 1 - x ^ 12
  set N_V : PS4 :=
    (1 - x ^ 12) * (x ^ 2 + 2 * x ^ 3) + 2 * (x ^ 4 + x ^ 6 + x ^ 10 + x ^ 16)
  have hDV0 : constantCoeff D_V = 1 := by simp [D_V, x]
  have hV_rat : D_V * V = N_V := VSeries_rat
  set M_3 : PS4 := (1 - x ^ 12) * x ^ 2 + 2 * (1 - x) ^ 2 * x ^ 6
  have hsV : (1 - x) ^ 2 * (1 - x ^ 12) * compPS sSeries V = M_3 := by
    have hunit : constantCoeff (D_V * (1 - V)) = 1 := by simp [hDV0, hV0]
    apply unit_cancel hunit
    have hL : D_V * (1 - V) * ((1 - x) ^ 2 * (1 - x ^ 12) * compPS sSeries V) =
        (1 - x) ^ 2 * (1 - x ^ 12) * N_V := by
      calc D_V * (1 - V) * ((1 - x) ^ 2 * (1 - x ^ 12) * compPS sSeries V)
          = (1 - x) ^ 2 * (1 - x ^ 12) * D_V * ((1 - V) * compPS sSeries V) := by ring
        _ = (1 - x) ^ 2 * (1 - x ^ 12) * (D_V * V) := by rw [compPS_sSeries_eq V hV0]; ring
        _ = (1 - x) ^ 2 * (1 - x ^ 12) * N_V := by rw [hV_rat]
    have hR : D_V * (1 - V) * M_3 = (D_V - N_V) * M_3 := by
      calc D_V * (1 - V) * M_3 = (D_V - D_V * V) * M_3 := by ring
        _ = (D_V - N_V) * M_3 := by rw [hV_rat]
    rw [hL, hR]
    exact poly_hsV x
  have htV : (1 - x ^ 12) * (2 * compPS tSeries V) = 2 * x ^ 6 := by
    have hunit : constantCoeff (D_V ^ 6 * (1 - V ^ 6)) = 1 := by simp [hDV0, hV0]
    apply unit_cancel hunit
    have hL : D_V ^ 6 * (1 - V ^ 6) * ((1 - x ^ 12) * (2 * compPS tSeries V)) =
        (1 - x ^ 12) * (2 * D_V ^ 3 * N_V ^ 3) := by
      calc D_V ^ 6 * (1 - V ^ 6) * ((1 - x ^ 12) * (2 * compPS tSeries V))
          = (1 - x ^ 12) * 2 * D_V ^ 6 * ((1 - V ^ 6) * compPS tSeries V) := by ring
        _ = (1 - x ^ 12) * 2 * D_V ^ 3 * (D_V * V) ^ 3 := by
            rw [compPS_tSeries_eq V hV0]; ring
        _ = (1 - x ^ 12) * (2 * D_V ^ 3 * N_V ^ 3) := by rw [hV_rat]; ring
    have hR : D_V ^ 6 * (1 - V ^ 6) * (2 * x ^ 6) = (D_V ^ 6 - N_V ^ 6) * (2 * x ^ 6) := by
      calc D_V ^ 6 * (1 - V ^ 6) * (2 * x ^ 6) = (D_V ^ 6 - (D_V * V) ^ 6) * (2 * x ^ 6) := by ring
        _ = (D_V ^ 6 - N_V ^ 6) * (2 * x ^ 6) := by rw [hV_rat]
    rw [hL, hR]
    have h2NV : 2 * N_V = 2 * (D_V * x ^ 2) := by
      dsimp only [D_V, N_V]
      linear_combination ((1 - x ^ 12) * x ^ 3 + (x ^ 4 + x ^ 6 + x ^ 10 + x ^ 16)) * four_eq_zero
    have h2NV6 : 2 * N_V ^ 6 = 2 * (D_V * x ^ 2) ^ 6 := two_mul_pow_eq h2NV 6 (by omega)
    have h2NV3 : 2 * N_V ^ 3 = 2 * (D_V * x ^ 2) ^ 3 := two_mul_pow_eq h2NV 3 (by omega)
    calc (1 - x ^ 12) * (2 * D_V ^ 3 * N_V ^ 3)
        = (1 - x ^ 12) * D_V ^ 3 * (2 * N_V ^ 3) := by ring
      _ = (1 - x ^ 12) * D_V ^ 3 * (2 * (D_V * x ^ 2) ^ 3) := by rw [h2NV3]
      _ = (2 * D_V ^ 6 - 2 * (D_V * x ^ 2) ^ 6) * x ^ 6 := by
            generalize D_V = d
            ring
      _ = (2 * D_V ^ 6 - 2 * N_V ^ 6) * x ^ 6 := by rw [h2NV6]
      _ = (D_V ^ 6 - N_V ^ 6) * (2 * x ^ 6) := by ring
  have hunit : constantCoeff ((1 - x) ^ 2 * (1 - x ^ 12)) = 1 := by simp [x]
  apply unit_cancel hunit
  have hW_split : compPS BSeries V = compPS sSeries V + 2 * compPS tSeries V := by
    dsimp only [BSeries]
    rw [compPS_add, compPS_two_mul]
  rw [hW_split]
  calc (1 - x) ^ 2 * (1 - x ^ 12) * BSeries ^ 2
      = (1 - x ^ 12) * ((1 - x) ^ 2 * BSeries ^ 2) := by ring
    _ = (1 - x ^ 12) * x ^ 2 := by rw [BSeries_sq_eq]
    _ = M_3 + (1 - x) ^ 2 * (2 * x ^ 6) := by
        dsimp only [M_3]
        linear_combination (-((1 - x) ^ 2 * x ^ 6)) * four_eq_zero
    _ = (1 - x) ^ 2 * (1 - x ^ 12) * compPS sSeries V +
        (1 - x) ^ 2 * ((1 - x ^ 12) * (2 * compPS tSeries V)) := by rw [hsV, htV]
    _ = (1 - x) ^ 2 * (1 - x ^ 12) * (compPS sSeries V + 2 * compPS tSeries V) := by ring

end Mod4Solution

section MainTheorem

lemma int_emod_four_eq_of_zmod {a : ℤ} {r : ℤ} (hr0 : 0 ≤ r) (hr4 : r < 4)
    (h : (a : ZMod 4) = (r : ZMod 4)) : a % 4 = r := by
  have hmod : a ≡ r [ZMOD 4] := (ZMod.intCast_eq_intCast_iff a r 4).mp h
  rw [Int.ModEq] at hmod
  rw [hmod, Int.emod_eq_of_lt hr0 hr4]

end MainTheorem

end OMA.A372577Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372577.main := by
  intro A hA0 hA1 hAeq n hn
  let f : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  let Abar : PowerSeries (ZMod 4) := PowerSeries.map f A
  have hAbar0 : PowerSeries.constantCoeff Abar = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hA0, map_zero]
  have hAbar1 : PowerSeries.coeff 1 Abar = 1 := by
    simp [Abar, hA1]
  have hAbareq :
      Abar ^ 2 = OMA.S_oeis_a372577.compPS Abar
        (OMA.S_oeis_a372577.compPS Abar (PowerSeries.X * Abar + PowerSeries.X * Abar ^ 2)) := by
    have hmap := congrArg (PowerSeries.map f) hAeq
    simpa [Abar, OMA.A372577Proof.map_compPS] using hmap
  have hEq : Abar = OMA.A372577Proof.BSeries :=
    OMA.A372577Proof.unique_solution hAbar0 hAbar1 hAbareq
      OMA.A372577Proof.constantCoeff_BSeries
      OMA.A372577Proof.coeff_one_BSeries
      OMA.A372577Proof.BSeries_satisfies_eq
  have hcoeff : ∀ m : ℕ, 1 ≤ m →
      ((PowerSeries.coeff m A : ℤ) : ZMod 4) = if m % 6 = 3 then 3 else 1 := by
    intro m hm
    have h1 : PowerSeries.coeff m Abar = PowerSeries.coeff m OMA.A372577Proof.BSeries :=
      congrArg (PowerSeries.coeff m) hEq
    simpa [Abar, f, OMA.A372577Proof.coeff_BSeries m hm] using h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply OMA.A372577Proof.int_emod_four_eq_of_zmod (by omega) (by omega)
    have h := hcoeff (6 * n - 3) (by omega)
    have hmod : (6 * n - 3) % 6 = 3 := by omega
    rw [hmod, if_pos rfl] at h
    exact h
  · apply OMA.A372577Proof.int_emod_four_eq_of_zmod (by omega) (by omega)
    have h := hcoeff (6 * n) (by omega)
    have hmod : (6 * n) % 6 ≠ 3 := by omega
    rw [if_neg hmod] at h
    exact h
  · apply OMA.A372577Proof.int_emod_four_eq_of_zmod (by omega) (by omega)
    have h := hcoeff (6 * n - 1) (by omega)
    have hmod : (6 * n - 1) % 6 ≠ 3 := by omega
    rw [if_neg hmod] at h
    exact h
  · apply OMA.A372577Proof.int_emod_four_eq_of_zmod (by omega) (by omega)
    have h := hcoeff (6 * n - 2) (by omega)
    have hmod : (6 * n - 2) % 6 ≠ 3 := by omega
    rw [if_neg hmod] at h
    exact h
  · apply OMA.A372577Proof.int_emod_four_eq_of_zmod (by omega) (by omega)
    have h := hcoeff (6 * n - 4) (by omega)
    have hmod : (6 * n - 4) % 6 ≠ 3 := by omega
    rw [if_neg hmod] at h
    exact h
  · apply OMA.A372577Proof.int_emod_four_eq_of_zmod (by omega) (by omega)
    have h := hcoeff (6 * n - 5) (by omega)
    have hmod : (6 * n - 5) % 6 ≠ 3 := by omega
    rw [if_neg hmod] at h
    exact h
