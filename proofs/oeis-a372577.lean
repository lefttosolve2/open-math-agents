import OMAStatements.S_oeis_a372577
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a372577
open OMA.S_oeis_a372577 PowerSeries Finset

private abbrev PS := PowerSeries (ZMod 4)

private lemma h4 : (4 : PS) = 0 := by
  change C (4 : ZMod 4) = 0; rw [show (4 : ZMod 4) = 0 by decide, map_zero]

private lemma mul_cancel {f g : PS} (hf : constantCoeff f = 1) (h : f * g = 0) : g = 0 := by
  ext n; induction n using Nat.strongRecOn with
  | ind n ih =>
    have hc : coeff n (f * g) = 0 := by rw [h, map_zero]
    rw [coeff_mul, sum_eq_single (0, n)
      (fun ⟨a, b⟩ hp hne => by
        rw [mem_antidiagonal] at hp
        rw [ih b (by have : ¬ (a = 0 ∧ b = n) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2); omega), map_zero, mul_zero])
      (fun h => absurd (mem_antidiagonal.2 (zero_add n)) h), coeff_zero_eq_constantCoeff, hf, one_mul] at hc
    rwa [map_zero]

private lemma coeff_pow_lt {R : Type*} [CommRing R] {g : PowerSeries R} (hg0 : constantCoeff g = 0) :
    ∀ k n, n < k → coeff n (g ^ k) = 0
  | 0, _, hn => by omega
  | m + 1, n, hn => by
    rw [pow_succ, coeff_mul]; refine sum_eq_zero fun ⟨a, b⟩ hab => ?_; rw [mem_antidiagonal] at hab
    by_cases hb : b = 0
    · rw [hb, coeff_zero_eq_constantCoeff, hg0, mul_zero]
    · rw [coeff_pow_lt hg0 m a (by omega), zero_mul]

private lemma coeff_pow_lt2 {R : Type*} [CommRing R] {g : PowerSeries R} (hg0 : constantCoeff g = 0) (hg1 : coeff 1 g = 0) :
    ∀ k n, n < 2 * k → coeff n (g ^ k) = 0
  | 0, _, hn => by omega
  | m + 1, n, hn => by
    rw [pow_succ, coeff_mul]; refine sum_eq_zero fun ⟨a, b⟩ hab => ?_; rw [mem_antidiagonal] at hab
    rcases (show b = 0 ∨ b = 1 ∨ 2 ≤ b by omega) with rfl | rfl | hb
    · rw [coeff_zero_eq_constantCoeff, hg0, mul_zero]
    · rw [hg1, mul_zero]
    · rw [coeff_pow_lt2 hg0 hg1 m a (by omega), zero_mul]

private lemma compPS_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : PowerSeries R) :
    map φ (compPS f g) = compPS (map φ f) (map φ g) := by
  ext n; simp only [compPS, coeff_map, coeff_mk, map_sum, map_mul]
  exact sum_congr rfl fun _ _ => by rw [← map_pow, coeff_map]

private lemma compPS_one {R : Type*} [CommRing R] (g : PowerSeries R) : compPS 1 g = 1 := by
  ext n; simp only [compPS, coeff_mk, coeff_one]
  rw [sum_eq_single 0 (fun k _ hk => by simp [hk]) (fun h => absurd (by simp) h)]; simp [coeff_one]

private lemma compPS_X {R : Type*} [CommRing R] {g : PowerSeries R} (hg0 : constantCoeff g = 0) : compPS X g = g := by
  ext n; simp only [compPS, coeff_mk, coeff_X]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, hg0]
  | succ m => rw [sum_eq_single 1 (fun k _ hk => by simp [hk]) (fun h => absurd (by simp) h)]; simp

private lemma compPS_add {R : Type*} [CommRing R] (f h g : PowerSeries R) : compPS (f + h) g = compPS f g + compPS h g := by
  ext n; simp only [compPS, map_add, coeff_mk, add_mul, sum_add_distrib]

private lemma compPS_sub {R : Type*} [CommRing R] (f h g : PowerSeries R) : compPS (f - h) g = compPS f g - compPS h g := by
  ext n; simp only [compPS, map_sub, coeff_mk, sub_mul, sum_sub_distrib]

private lemma compPS_C_mul {R : Type*} [CommRing R] (c : R) (f g : PowerSeries R) : compPS (C c * f) g = C c * compPS f g := by
  ext n; simp only [compPS, coeff_C_mul, coeff_mk, mul_assoc, ← mul_sum]

private lemma compPS_mul {R : Type*} [CommRing R] (f h : PowerSeries R) {g : PowerSeries R} (hg0 : constantCoeff g = 0) :
    compPS (f * h) g = compPS f g * compPS h g := by
  ext n; simp only [compPS, coeff_mk, coeff_mul]
  have hrhs : ∑ p ∈ antidiagonal n, (∑ j ∈ range (p.1 + 1), coeff j f * coeff p.1 (g ^ j)) *
      (∑ l ∈ range (p.2 + 1), coeff l h * coeff p.2 (g ^ l)) =
      ∑ p ∈ antidiagonal n, (∑ j ∈ range (n + 1), coeff j f * coeff p.1 (g ^ j)) *
      (∑ l ∈ range (n + 1), coeff l h * coeff p.2 (g ^ l)) :=
    sum_congr rfl fun p hp => by
      rw [mem_antidiagonal] at hp; congr 1 <;> refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      · rw [mem_range] at hj; rw [coeff_pow_lt hg0 j p.1 (by omega), mul_zero]
      · rw [mem_range] at hj; rw [coeff_pow_lt hg0 j p.2 (by omega), mul_zero]
  rw [hrhs]
  trans ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1), coeff j f * coeff l h * coeff n (g ^ (j + l))
  · simp_rw [sum_mul]; rw [sum_sigma']; symm; rw [← sum_product']
    refine (sum_subset (s₁ := (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 + p.2 ≤ n) (filter_subset _ _) fun p hp hn => by
      simp only [mem_filter, hp, true_and, not_le] at hn; rw [coeff_pow_lt hg0 (p.1 + p.2) n hn, mul_zero]).symm.trans ?_
    refine sum_bij (fun p _ => ⟨p.1 + p.2, p⟩) (fun p hp => by
        simp only [mem_filter, mem_product, mem_range] at hp; simp only [mem_sigma, mem_range, mem_antidiagonal]; exact ⟨by omega, trivial⟩)
      (fun _ _ _ _ h => congrArg Sigma.snd h) (fun ⟨k, p⟩ hq => by
        simp only [mem_sigma, mem_range, mem_antidiagonal] at hq
        exact ⟨p, by simp only [mem_filter, mem_product, mem_range]; omega, by simp [hq.2]⟩) (fun _ _ => rfl)
  · symm; simp_rw [sum_mul, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_; rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_; rw [pow_add, coeff_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring

private lemma compPS_X_pow {R : Type*} [CommRing R] {g : PowerSeries R} (hg0 : constantCoeff g = 0) :
    ∀ k, compPS (X ^ k) g = g ^ k
  | 0 => by simpa using compPS_one g
  | m + 1 => by rw [pow_succ, pow_succ, compPS_mul _ _ hg0, compPS_X_pow hg0 m, compPS_X hg0]

private lemma two_comp_add (F G H : PS) : 2 * compPS F (G + 2 * H) = 2 * compPS F G := by
  have hp : ∀ k, 2 * (G + 2 * H) ^ k = 2 * G ^ k := fun k => by
    induction k with
    | zero => simp
    | succ m ih => linear_combination (G + 2 * H) * ih + (G ^ m * H) * h4
  ext n; change coeff n (C (2 : ZMod 4) * compPS F (G + 2 * H)) = coeff n (C (2 : ZMod 4) * compPS F G)
  rw [coeff_C_mul, coeff_C_mul, compPS, compPS, coeff_mk, coeff_mk, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hk := congrArg (coeff n) (hp k)
  change coeff n (C (2 : ZMod 4) * (G + 2 * H) ^ k) = coeff n (C (2 : ZMod 4) * G ^ k) at hk
  rw [coeff_C_mul, coeff_C_mul] at hk; linear_combination coeff k F * hk

private lemma coeff_X_pow_mul {R : Type*} [CommRing R] (k : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (X ^ k * f) = if k ≤ n then coeff (n - k) f else 0 := by
  rw [coeff_mul]; split_ifs with hk
  · rw [sum_eq_single (k, n - k) (fun p hp hne => by
        rw [mem_antidiagonal] at hp; rw [coeff_X_pow, if_neg (fun h => hne (Prod.ext h (by omega))), zero_mul])
      (fun h => absurd (mem_antidiagonal.2 (by omega)) h), coeff_X_pow, if_pos rfl, one_mul]
  · exact sum_eq_zero fun p hp => by rw [mem_antidiagonal] at hp; rw [coeff_X_pow, if_neg (by omega), zero_mul]

private noncomputable def Useries : PS := mk fun n => if n = 0 then 0 else 1
private noncomputable def Wseries : PS := mk fun n => if n % 6 = 3 then 1 else 0
private noncomputable def Bseries : PS := Useries + 2 * Wseries

private lemma Useries_eq : (1 - (X : PS)) * Useries = X := by
  ext n; rw [sub_mul, one_mul, map_sub, show (X : PS) * Useries = X ^ 1 * Useries by rw [pow_one], coeff_X_pow_mul]
  rcases n with _ | _ | r <;> simp [Useries, coeff_X]

private lemma Wseries_eq : (1 - (X : PS) ^ 6) * Wseries = X ^ 3 := by
  ext n; rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul, coeff_X_pow]
  by_cases h6 : 6 ≤ n
  · rw [if_pos h6, if_neg (by omega)]; simp only [Wseries, coeff_mk, show (n - 6) % 6 = n % 6 by omega, sub_self]
  · rw [if_neg h6, sub_zero]; simp only [Wseries, coeff_mk]
    by_cases h3 : n = 3
    · subst h3; simp
    · rw [if_neg (by omega), if_neg h3]

private lemma Bseries_props :
    constantCoeff Bseries = 0 ∧ coeff 1 Bseries = 1 ∧
    Bseries ^ 2 = compPS Bseries (compPS Bseries (X * Bseries + X * Bseries ^ 2)) := by
  let x : PS := X; let U := Useries; let W := Wseries; let B := Bseries
  have hU0 : constantCoeff U = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp [U, Useries]
  have hW0 : constantCoeff W = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp [W, Wseries]
  have hU1 : coeff 1 U = 1 := by simp [U, Useries]
  have hW1 : coeff 1 W = 0 := by simp [W, Wseries]
  have hB0 : constantCoeff B = 0 := by change constantCoeff (U + 2 * W) = 0; simp [hU0, hW0]
  have hB1 : coeff 1 B = 1 := by
    change coeff 1 (U + 2 * W) = 1
    simp only [map_add, hU1, show (2 : PS) = C (2 : ZMod 4) from rfl, coeff_C_mul, hW1, mul_zero, add_zero]
  refine ⟨hB0, hB1, ?_⟩
  have hXU : (1 - x) * U = x := Useries_eq
  have hXW : (1 - x ^ 6) * W = x ^ 3 := Wseries_eq
  have hB2 : B ^ 2 = U ^ 2 := by change (U + 2 * W) ^ 2 = U ^ 2; linear_combination (U * W + W ^ 2) * h4
  set G : PS := x * B + x * B ^ 2
  have hG_eq : G = U ^ 2 + 2 * (x * W) := by
    have : G = x * (U + 2 * W) + x * U ^ 2 := by rw [← hB2]; rfl
    linear_combination this - U * hXU
  have hG0 : constantCoeff G = 0 := by simp [G, x, hB0]
  have hU_G : (1 - G) * compPS U G = G := by
    have := congrArg (fun f => compPS f G) hXU; rwa [compPS_mul _ _ hG0, compPS_sub, compPS_one, compPS_X hG0] at this
  let t : PS := x * (1 - x) ^ 2 * W
  let Q : PS := (1 + 2 * x) * (1 - x) ^ 2 * (1 + 2 * t)
  have h1U2 : (1 - x) ^ 2 * U ^ 2 = x ^ 2 := by linear_combination ((1 - x) * U + x) * hXU
  have h1G : (1 - x) ^ 2 * G = x ^ 2 + 2 * t := by linear_combination (1 - x) ^ 2 * hG_eq + h1U2
  have hQ_inv : Q * (1 - G) = 1 := by
    dsimp [Q]; linear_combination -(1 + 2 * x) * (1 + 2 * t) * h1G + (x * t * (1 - 2 * x - 2 * t) - (x + t) ^ 2) * h4
  have hcompUG : compPS U G = x ^ 2 + 2 * x ^ 3 + 2 * t * (1 + x ^ 2) := by
    have h1 : compPS U G = Q * G := by linear_combination Q * hU_G - compPS U G * hQ_inv
    rw [h1]; dsimp [Q]
    linear_combination (1 + 2 * x) * (1 + 2 * t) * h1G + (x * t * (1 + x ^ 2) + (1 + 2 * x) * t ^ 2) * h4
  set H : PS := compPS B G
  let K : PS := x ^ 3 + t * (1 + x ^ 2) + compPS W G
  have hH_eq : H = x ^ 2 + 2 * K := by
    have hBG : H = compPS U G + 2 * compPS W G := by
      dsimp [H, B, Bseries]; rw [compPS_add, show (2 : PS) = C (2 : ZMod 4) from rfl, compPS_C_mul]
    rw [hBG, hcompUG]; dsimp [K]; ring
  have hH0 : constantCoeff H = 0 := by
    have hK0 : constantCoeff (compPS W G) = 0 := by rw [← coeff_zero_eq_constantCoeff, compPS, coeff_mk]; simp [W, Wseries]
    rw [hH_eq]; simp [K, t, x, hW0, hK0]
  have hU_H : (1 - H) * compPS U H = H := by
    have := congrArg (fun f => compPS f H) hXU; rwa [compPS_mul _ _ hH0, compPS_sub, compPS_one, compPS_X hH0] at this
  have hBH : compPS B H = compPS U H + 2 * compPS W H := by
    dsimp [B, Bseries]; rw [compPS_add, show (2 : PS) = C (2 : ZMod 4) from rfl, compPS_C_mul]
  have h2WH : 2 * compPS W H = 2 * compPS W (x ^ 2) := by rw [hH_eq, two_comp_add]
  have h2WG : 2 * compPS W G = 2 * compPS W (U ^ 2) := by rw [hG_eq, two_comp_add]
  have hWpow : ∀ F : PS, constantCoeff F = 0 → (1 - F ^ 6) * compPS W F = F ^ 3 := fun F hF => by
    have := congrArg (fun f => compPS f F) hXW
    rwa [compPS_mul _ _ hF, compPS_sub, compPS_one, compPS_X_pow hF, compPS_X_pow hF] at this
  have hWX2 : (1 - x ^ 12) * compPS W (x ^ 2) = x ^ 6 := by
    have := hWpow (x ^ 2) (by simp [x]); rwa [show (x ^ 2) ^ 6 = x ^ 12 by ring, show (x ^ 2) ^ 3 = x ^ 6 by ring] at this
  have hWU2 : (1 - U ^ 12) * compPS W (U ^ 2) = U ^ 6 := by
    have := hWpow (U ^ 2) (by simp [hU0]); rwa [show (U ^ 2) ^ 6 = U ^ 12 by ring, show (U ^ 2) ^ 3 = U ^ 6 by ring] at this
  have h12WG : 2 * ((1 - x) ^ 12 - x ^ 12) * compPS W G = 2 * (1 - x) ^ 6 * x ^ 6 := by
    have h1 : (1 - x) ^ 12 * (1 - U ^ 12) = (1 - x) ^ 12 - x ^ 12 := by
      have : ((1 - x) * U) ^ 12 = x ^ 12 := by rw [hXU]
      linear_combination -this
    have h2 : (1 - x) ^ 12 * U ^ 6 = (1 - x) ^ 6 * x ^ 6 := by
      have : ((1 - x) * U) ^ 6 = x ^ 6 := by rw [hXU]
      linear_combination (1 - x) ^ 6 * this
    calc 2 * ((1 - x) ^ 12 - x ^ 12) * compPS W G
        = ((1 - x) ^ 12 - x ^ 12) * (2 * compPS W (U ^ 2)) := by rw [← h2WG]; ring
      _ = 2 * (1 - x) ^ 12 * ((1 - U ^ 12) * compPS W (U ^ 2)) := by rw [← h1]; ring
      _ = 2 * (1 - x) ^ 6 * x ^ 6 := by rw [hWU2]; linear_combination 2 * h2
  have hmain1 : (1 - x) ^ 2 * (1 - H) * (compPS B H - U ^ 2) =
      2 * (x ^ 4 + t * (1 + x ^ 2) + compPS W G + (1 - x) ^ 2 * (1 - x ^ 2) * compPS W (x ^ 2)) := by
    let w2 := compPS W (x ^ 2)
    have hA : (1 - H) * (compPS B H - U ^ 2) = H * (1 + U ^ 2) - U ^ 2 + 2 * (1 - x ^ 2) * w2 := by
      rw [hBH]; linear_combination hU_H + (1 - H) * h2WH - 2 * w2 * hH_eq - K * w2 * h4
    dsimp only [K] at hH_eq
    linear_combination (1 - x) ^ 2 * hA + (H - 1) * h1U2 + ((1 - x) ^ 2 + x ^ 2) * hH_eq + (x ^ 2 - x) * (x ^ 3 + t * (1 + x ^ 2) + compPS W G) * h4
  let D : PS := (1 - x ^ 6) * (1 - x ^ 12) * ((1 - x) ^ 12 - x ^ 12)
  have hD_zero : D * ((1 - x) ^ 2 * (1 - H) * (compPS B H - U ^ 2)) = 0 := by
    rw [hmain1]
    have e2 : 2 * (1 - x) ^ 2 = 2 * (1 + x ^ 2) := by linear_combination -x * h4
    have e4 : 2 * (1 - x) ^ 4 = 2 * (1 + x ^ 4) := by
      linear_combination (1 - x) ^ 2 * e2 + (x ^ 2 - x - x ^ 3) * h4
    have e6 : 2 * (1 - x) ^ 6 = 2 * (1 + x ^ 2) * (1 + x ^ 4) := by
      linear_combination (1 - x) ^ 4 * e2 + (1 + x ^ 2) * e4
    have e8 : 2 * (1 - x) ^ 8 = 2 * (1 + x ^ 8) := by
      linear_combination (1 - x) ^ 4 * e4 + (1 + x ^ 4) * e4 + x ^ 4 * h4
    have e12 : 2 * ((1 - x) ^ 12 - x ^ 12) = 2 * (1 + x ^ 4 + x ^ 8) := by
      linear_combination (1 - x) ^ 4 * e8 + (1 + x ^ 8) * e4
    let A := 1 + x ^ 4 + x ^ 8
    have hD1 : D * (2 * x ^ 4) = 2 * (1 - x ^ 6) * (1 - x ^ 12) * A * x ^ 4 := by
      dsimp [D]; linear_combination (1 - x ^ 6) * (1 - x ^ 12) * x ^ 4 * e12
    have hD2 : D * (2 * (t * (1 + x ^ 2))) = 2 * (1 - x ^ 12) * A * (1 + x ^ 4) * x ^ 4 := by
      have h1 : D * (2 * (t * (1 + x ^ 2))) = (1 - x ^ 12) * ((1 - x) ^ 12 - x ^ 12) * (1 + x ^ 2) * x ^ 4 * (2 * (1 - x) ^ 2) := by
        dsimp [D, t]; linear_combination 2 * (1 - x ^ 12) * ((1 - x) ^ 12 - x ^ 12) * x * (1 - x) ^ 2 * (1 + x ^ 2) * hXW
      rw [h1, e2]
      linear_combination (1 - x ^ 12) * (1 + x ^ 2) ^ 2 * x ^ 4 * e12 + (1 - x ^ 12) * A * x ^ 6 * h4
    have hD3 : D * (2 * compPS W G) = 2 * (1 - x ^ 6) * (1 - x ^ 12) * (1 + x ^ 2) * (1 + x ^ 4) * x ^ 6 := by
      dsimp [D]; linear_combination (1 - x ^ 6) * (1 - x ^ 12) * h12WG + (1 - x ^ 6) * (1 - x ^ 12) * x ^ 6 * e6
    have hD4 : D * (2 * ((1 - x) ^ 2 * (1 - x ^ 2) * compPS W (x ^ 2))) = 2 * (1 - x ^ 6) * (1 - x ^ 12) * x ^ 6 := by
      have h1 : D * (2 * ((1 - x) ^ 2 * (1 - x ^ 2) * compPS W (x ^ 2))) =
          (1 - x ^ 6) * ((1 - x) ^ 12 - x ^ 12) * (1 - x ^ 2) * x ^ 6 * (2 * (1 - x) ^ 2) := by
        dsimp [D]; linear_combination 2 * (1 - x ^ 6) * ((1 - x) ^ 12 - x ^ 12) * (1 - x) ^ 2 * (1 - x ^ 2) * hWX2
      rw [h1, e2]; linear_combination (1 - x ^ 6) * (1 - x ^ 4) * x ^ 6 * e12
    linear_combination hD1 + hD2 + hD3 + hD4 +
      (1 - x ^ 12) * x ^ 4 * (A + (1 - x ^ 6) * x ^ 2 + x ^ 4 * (1 + x ^ 4 - x ^ 6 - x ^ 10)) * h4
  have hunit : constantCoeff (D * ((1 - x) ^ 2 * (1 - H))) = 1 := by simp [D, x, hH0]
  rw [hB2]; exact (sub_eq_zero.1 (mul_cancel hunit (by linear_combination hD_zero))).symm

private lemma compPS_diff {A B F G : PS}
    (hA0 : constantCoeff A = 0) (hA1 : coeff 1 A = 1) (hB0 : constantCoeff B = 0) (hB1 : coeff 1 B = 1)
    (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = 0) (hG0 : constantCoeff G = 0) (hG1 : coeff 1 G = 0)
    {k : ℕ} (hk : 2 ≤ k) (hAB : ∀ j < k, coeff j A = coeff j B) (hFG : ∀ m ≤ k, coeff m F = coeff m G) :
    (∀ m ≤ k, coeff m (compPS A F) = coeff m (compPS B G)) ∧
    coeff (k + 1) (compPS A F) - coeff (k + 1) (compPS B G) = coeff (k + 1) F - coeff (k + 1) G := by
  have hpow : ∀ r n, 2 ≤ r → n ≤ k + 1 → coeff n (F ^ r) = coeff n (G ^ r) := fun r => by
    induction r with
    | zero => intro _ hr _; omega
    | succ r ihr =>
      intro n hr hn
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]; refine sum_congr rfl fun p hp => ?_; rw [mem_antidiagonal] at hp
      by_cases hp2 : p.2 < 2
      · interval_cases p.2
        · rw [coeff_zero_eq_constantCoeff, hF0, hG0, mul_zero, mul_zero]
        · rw [hF1, hG1, mul_zero, mul_zero]
      · by_cases hr1 : r = 1
        · subst hr1; simp only [pow_one]
          by_cases hp1 : p.1 < 2
          · interval_cases p.1
            · rw [coeff_zero_eq_constantCoeff, hF0, hG0, zero_mul, zero_mul]
            · rw [hF1, hG1, zero_mul, zero_mul]
          · rw [hFG p.1 (by omega), hFG p.2 (by omega)]
        · by_cases hp1 : p.1 < 2 * r
          · rw [coeff_pow_lt2 hF0 hF1 r p.1 hp1, coeff_pow_lt2 hG0 hG1 r p.1 hp1, zero_mul, zero_mul]
          · rw [ihr p.1 (by omega) (by omega), hFG p.2 (by omega)]
  have hterm : ∀ m ≤ k + 1, ∀ r ≥ 2, coeff r A * coeff m (F ^ r) = coeff r B * coeff m (G ^ r) := fun m hm r hr => by
    by_cases hlt : r < k
    · rw [hAB r hlt, hpow r m hr hm]
    · rw [coeff_pow_lt2 hF0 hF1 r m (by omega), coeff_pow_lt2 hG0 hG1 r m (by omega), mul_zero, mul_zero]
  refine ⟨fun m hm => ?_, ?_⟩
  · simp only [compPS, coeff_mk]; refine sum_congr rfl fun r _ => ?_
    match r with
    | 0 => rw [coeff_zero_eq_constantCoeff, hA0, hB0, zero_mul, zero_mul]
    | 1 => rw [hA1, hB1, pow_one, pow_one, hFG m hm]
    | r + 2 => exact hterm m (by omega) (r + 2) (by omega)
  · simp only [compPS, coeff_mk, ← sum_sub_distrib]
    rw [sum_range_succ', sum_range_succ', coeff_zero_eq_constantCoeff, hA0, hB0, zero_mul, zero_mul, sub_self, add_zero,
      hA1, hB1, pow_one, pow_one, one_mul, one_mul,
      sum_eq_zero fun r _ => sub_eq_zero.2 (hterm (k + 1) le_rfl (r + 2) (by omega)), zero_add]

private lemma unique_zmod4 {A B : PS}
    (hA0 : constantCoeff A = 0) (hA1 : coeff 1 A = 1) (hAeq : A ^ 2 = compPS A (compPS A (X * A + X * A ^ 2)))
    (hB0 : constantCoeff B = 0) (hB1 : coeff 1 B = 1) (hBeq : B ^ 2 = compPS B (compPS B (X * B + X * B ^ 2))) :
    A = B := by
  ext n; induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [coeff_zero_eq_constantCoeff, hA0, hB0]
    | 1 => rw [hA1, hB1]
    | m + 2 =>
      let k := m + 2; have hk : 2 ≤ k := by omega
      let GA : PS := X * A + X * A ^ 2; let GB : PS := X * B + X * B ^ 2
      have hX1 (C : PS) (j : ℕ) : coeff j (X * C) = if 1 ≤ j then coeff (j - 1) C else 0 := by
        rw [show (X : PS) * C = X ^ 1 * C by rw [pow_one], coeff_X_pow_mul]
      have hG01 (C : PS) (hC0 : constantCoeff C = 0) : constantCoeff (X * C + X * C ^ 2) = 0 ∧ coeff 1 (X * C + X * C ^ 2) = 0 :=
        ⟨by simp, by rw [map_add, hX1, hX1]; simp [coeff_zero_eq_constantCoeff, hC0]⟩
      have hGA := hG01 A hA0; have hGB := hG01 B hB0
      have hsq : ∀ j ≤ k, coeff j (A ^ 2) = coeff j (B ^ 2) := fun j hj => by
        rw [sq, sq, coeff_mul, coeff_mul]; refine sum_congr rfl fun p hp => ?_; rw [mem_antidiagonal] at hp
        by_cases h1 : p.1 = 0
        · rw [h1, coeff_zero_eq_constantCoeff, hA0, hB0, zero_mul, zero_mul]
        · by_cases h2 : p.2 = 0
          · rw [h2, coeff_zero_eq_constantCoeff, hA0, hB0, mul_zero, mul_zero]
          · rw [ih p.1 (by omega), ih p.2 (by omega)]
      have hGg : ∀ j ≤ k, coeff j GA = coeff j GB := fun j hj => by
        dsimp [GA, GB]; rw [map_add, map_add, hX1, hX1, hX1, hX1]
        split_ifs with h1; rw [ih (j - 1) (by omega), hsq (j - 1) (by omega)]; rfl
      have hGd : coeff (k + 1) GA - coeff (k + 1) GB = coeff k A - coeff k B := by
        dsimp [GA, GB]; rw [map_add, map_add, hX1, hX1, hX1, hX1]
        simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, show k + 1 - 1 = k by omega, hsq k le_rfl]; ring
      have hHp := compPS_diff hA0 hA1 hB0 hB1 hGA.1 hGA.2 hGB.1 hGB.2 hk ih hGg
      have hH01 (C D : PS) (hC0 : constantCoeff C = 0) (hD1 : coeff 1 D = 0) :
          constantCoeff (compPS C D) = 0 ∧ coeff 1 (compPS C D) = 0 :=
        ⟨by rw [← coeff_zero_eq_constantCoeff, compPS, coeff_mk]; simp [coeff_zero_eq_constantCoeff, hC0],
         by simp only [compPS, coeff_mk, show range 2 = {0, 1} by decide, sum_pair (by decide : (0 : ℕ) ≠ 1),
              coeff_zero_eq_constantCoeff, hC0, zero_mul, zero_add, pow_one, hD1, mul_zero]⟩
      have hHA := hH01 A GA hA0 hGA.2; have hHB := hH01 B GB hB0 hGB.2
      have hRp := compPS_diff hA0 hA1 hB0 hB1 hHA.1 hHA.2 hHB.1 hHB.2 hk ih hHp.1
      have hLd : coeff (k + 1) (A ^ 2) - coeff (k + 1) (B ^ 2) = 2 * (coeff k A - coeff k B) := by
        rw [← map_sub, show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, coeff_mul,
          sum_eq_single (k, 1) (fun ⟨a, b⟩ hab hne => by
            rw [mem_antidiagonal] at hab
            by_cases h1 : a < k
            · rw [map_sub, ih a h1, sub_self, zero_mul]
            · have hb : b = 0 := by have : a ≠ k := fun h => hne (Prod.ext h (by omega)); omega
              rw [hb, coeff_zero_eq_constantCoeff, map_add, hA0, hB0, add_zero, mul_zero])
          (fun h => absurd (mem_antidiagonal.2 rfl) h), map_sub, map_add, hA1, hB1]; ring
      have heq : coeff (k + 1) (A ^ 2) - coeff (k + 1) (B ^ 2) =
          coeff (k + 1) (compPS A (compPS A GA)) - coeff (k + 1) (compPS B (compPS B GB)) := by rw [← hAeq, ← hBeq]
      rw [hLd, hRp.2, hHp.2, hGd] at heq; linear_combination heq

end OMA.P_oeis_a372577

theorem OMA.solution : type_of% @OMA.S_oeis_a372577.main := by
  intro A hA0 hA1 hAeq n hn
  let φ : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  let Am := PowerSeries.map φ A
  have hAm0 : PowerSeries.constantCoeff Am = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hA0, map_zero]
  have hAm1 : PowerSeries.coeff 1 Am = 1 := by rw [PowerSeries.coeff_map, hA1, map_one]
  have hAmeq : Am ^ 2 = OMA.S_oeis_a372577.compPS Am (OMA.S_oeis_a372577.compPS Am (PowerSeries.X * Am + PowerSeries.X * Am ^ 2)) := by
    simpa only [map_pow, OMA.P_oeis_a372577.compPS_map, map_add, map_mul, PowerSeries.map_X] using congrArg (PowerSeries.map φ) hAeq
  have hB := OMA.P_oeis_a372577.Bseries_props
  have hEq : Am = OMA.P_oeis_a372577.Bseries := OMA.P_oeis_a372577.unique_zmod4 hAm0 hAm1 hAmeq hB.1 hB.2.1 hB.2.2
  have hc (m : ℕ) (hm : 1 ≤ m) (r : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4)
      (h : (if m % 6 = 3 then (3 : ZMod 4) else 1) = (r : ZMod 4)) : PowerSeries.coeff m A % 4 = r := by
    have hz : ((PowerSeries.coeff m A : ℤ) : ZMod 4) = (r : ZMod 4) := by
      have h1 : ((PowerSeries.coeff m A : ℤ) : ZMod 4) = PowerSeries.coeff m Am := by rw [PowerSeries.coeff_map]; rfl
      rw [h1, hEq]; dsimp [OMA.P_oeis_a372577.Bseries, OMA.P_oeis_a372577.Useries, OMA.P_oeis_a372577.Wseries]
      rw [map_add, show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (by omega)]
      rw [← h]; split_ifs <;> decide
    obtain ⟨q, hq⟩ : ((4 : ℕ) : ℤ) ∣ (PowerSeries.coeff m A - r) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.2 hz
    push_cast at hq; omega
  exact ⟨hc (6 * n - 3) (by omega) 3 (by omega) (by omega) (by rw [if_pos (by omega)]; rfl),
    hc (6 * n) (by omega) 1 (by omega) (by omega) (by rw [if_neg (by omega)]; rfl),
    hc (6 * n - 1) (by omega) 1 (by omega) (by omega) (by rw [if_neg (by omega)]; rfl),
    hc (6 * n - 2) (by omega) 1 (by omega) (by omega) (by rw [if_neg (by omega)]; rfl),
    hc (6 * n - 4) (by omega) 1 (by omega) (by omega) (by rw [if_neg (by omega)]; rfl),
    hc (6 * n - 5) (by omega) 1 (by omega) (by omega) (by rw [if_neg (by omega)]; rfl)⟩
