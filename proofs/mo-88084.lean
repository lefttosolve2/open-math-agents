import OMAStatements.S_mo_88084
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace OMA.Mo88084

open OMA.S_mo_88084 Finset Polynomial

private lemma finSum_eq_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    finSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp [finSum, ih, sum_range_succ]

private lemma fpsMul_eq_sum {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    fpsMul f g n = ∑ i ∈ range (n + 1), f i * g (n - i) :=
  finSum_eq_sum _ (n + 1)

private lemma fpsMul_comm {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    fpsMul f g n = fpsMul g f n := by
  simp only [fpsMul_eq_sum]
  rw [← sum_range_reflect (fun i => g i * f (n - i)) (n + 1)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hi', mul_comm]

private lemma fpsMul_assoc {R : Type*} [CommRing R] (f g h : ℕ → R) (n : ℕ) :
    fpsMul (fpsMul f g) h n = fpsMul f (fpsMul g h) n := by
  simp only [fpsMul_eq_sum, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun z => ⟨z.2, z.1 - z.2⟩) (fun z => ⟨z.1 + z.2, z.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_sigma, mem_range] at hz ⊢
    omega
  · intro z hz
    simp only [mem_sigma, mem_range] at hz ⊢
    omega
  · intro z hz
    rcases z with ⟨a, b⟩
    simp only [mem_sigma, mem_range] at hz
    show (⟨b + (a - b), b⟩ : (_ : ℕ) × ℕ) = ⟨a, b⟩
    rw [show b + (a - b) = a by omega]
  · intro z hz
    rcases z with ⟨a, b⟩
    show (⟨a, a + b - a⟩ : (_ : ℕ) × ℕ) = ⟨a, b⟩
    rw [Nat.add_sub_cancel_left]
  · intro z hz
    rcases z with ⟨a, b⟩
    simp only [mem_sigma, mem_range] at hz
    dsimp only
    rw [show n - b - (a - b) = n - a by omega]
    ring

private lemma fpsMul_sub_left {R : Type*} [CommRing R] (f₁ f₂ g : ℕ → R) (n : ℕ) :
    fpsMul (fun k => f₁ k - f₂ k) g n = fpsMul f₁ g n - fpsMul f₂ g n := by
  simp only [fpsMul_eq_sum, sub_mul, sum_sub_distrib]

private lemma fpsMul_add_right {R : Type*} [CommRing R] (f g₁ g₂ : ℕ → R) (n : ℕ) :
    fpsMul f (fun k => g₁ k + g₂ k) n = fpsMul f g₁ n + fpsMul f g₂ n := by
  simp only [fpsMul_eq_sum, mul_add, sum_add_distrib]

private lemma fpsMul_congr_left {R : Type*} [CommRing R] {f₁ f₂ : ℕ → R} (g : ℕ → R)
    (h : ∀ k, f₁ k = f₂ k) (n : ℕ) : fpsMul f₁ g n = fpsMul f₂ g n := by
  simp only [fpsMul_eq_sum]
  refine sum_congr rfl fun i _ => by rw [h i]

private lemma fpsMul_congr_right {R : Type*} [CommRing R] (f : ℕ → R) {g₁ g₂ : ℕ → R}
    (h : ∀ k, g₁ k = g₂ k) (n : ℕ) : fpsMul f g₁ n = fpsMul f g₂ n := by
  simp only [fpsMul_eq_sum]
  refine sum_congr rfl fun i _ => by rw [h (n - i)]

private lemma altSeries_altSeries {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    altSeries (altSeries f) n = f n := by
  simp only [altSeries, ← mul_assoc, ← mul_pow]
  norm_num

private lemma altSeries_fpsMul {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    altSeries (fpsMul f g) n = fpsMul (altSeries f) (altSeries g) n := by
  simp only [altSeries, fpsMul_eq_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpow : (-1 : R) ^ n = (-1 : R) ^ i * (-1 : R) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hpow]
  ring

private lemma fpsMul_eq_zero_of_unit {R : Type*} [CommRing R] {f g : ℕ → R}
    (hg0 : g 0 = 1) (h : ∀ n, fpsMul f g n = 0) (n : ℕ) : f n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := h n
    rw [fpsMul_eq_sum, sum_range_succ, Nat.sub_self, hg0, mul_one] at hn
    have hsum : ∑ i ∈ range n, f i * g (n - i) = 0 :=
      sum_eq_zero fun i hi => by rw [ih i (mem_range.mp hi), zero_mul]
    rw [hsum, zero_add] at hn
    exact hn

private lemma fact_eq_factorial (n : ℕ) : fact n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, ih, Nat.factorial_succ]

private lemma fpsMul_expSeries_altSeries (n : ℕ) :
    fpsMul expSeries (altSeries expSeries) n = if n = 0 then (1 : ℚ) else 0 := by
  rcases n with _ | n
  · simp [fpsMul_eq_sum, expSeries, altSeries, fact]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    simp only [fpsMul_eq_sum, expSeries, altSeries, fact_eq_factorial]
    have hfac : ∀ i ∈ range (n + 2),
        (1 : ℚ) / (Nat.factorial i : ℚ) *
          ((-1 : ℚ) ^ (n + 1 - i) * (1 / (Nat.factorial (n + 1 - i) : ℚ))) =
        (1 / (Nat.factorial (n + 1) : ℚ)) *
          ((Nat.choose (n + 1) i : ℚ) * (-1 : ℚ) ^ (n + 1 - i)) := by
      intro i hi
      have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hc := Nat.choose_mul_factorial_mul_factorial hi'
      have hcast : ((Nat.choose (n + 1) i : ℚ) * (Nat.factorial i : ℚ) *
          (Nat.factorial (n + 1 - i) : ℚ)) = (Nat.factorial (n + 1) : ℚ) := by exact_mod_cast hc
      have hfi : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfn : (Nat.factorial (n + 1 - i) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - i))
      have hfN : (Nat.factorial (n + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      field_simp
      linarith [hcast]
    rw [sum_congr rfl hfac, ← mul_sum]
    have hbin : (0 : ℚ) = (1 + (-1 : ℚ)) ^ (n + 1) := by simp
    rw [add_pow] at hbin
    have hbin' : ∑ i ∈ range (n + 2), (Nat.choose (n + 1) i : ℚ) * (-1 : ℚ) ^ (n + 1 - i) = 0 := by
      calc _ = ∑ m ∈ range (n + 1 + 1), (1 : ℚ) ^ m * (-1 : ℚ) ^ (n + 1 - m) *
            (Nat.choose (n + 1) m : ℚ) := sum_congr rfl fun i _ => by ring
        _ = 0 := hbin.symm
    rw [hbin', mul_zero]

private lemma fpsMul_toddDenom_altSeries_expSeries (n : ℕ) :
    fpsMul toddDenom (altSeries expSeries) n = altSeries toddDenom n := by
  simp only [fpsMul_eq_sum, toddDenom, expSeries, altSeries, fact_eq_factorial]
  have hfac : ∀ i ∈ range (n + 1),
      (1 : ℚ) / (Nat.factorial (i + 1) : ℚ) *
        ((-1 : ℚ) ^ (n - i) * (1 / (Nat.factorial (n - i) : ℚ))) =
      (1 / (Nat.factorial (n + 1) : ℚ)) *
        ((Nat.choose (n + 1) (i + 1) : ℚ) * (-1 : ℚ) ^ (n - i)) := by
    intro i hi
    have hi' : i + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have hsub : n + 1 - (i + 1) = n - i := Nat.succ_sub_succ n i
    have hc := Nat.choose_mul_factorial_mul_factorial hi'
    rw [hsub] at hc
    have hcast : ((Nat.choose (n + 1) (i + 1) : ℚ) * (Nat.factorial (i + 1) : ℚ) *
        (Nat.factorial (n - i) : ℚ)) = (Nat.factorial (n + 1) : ℚ) := by exact_mod_cast hc
    have hfi : (Nat.factorial (i + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))
    have hfn : (Nat.factorial (n - i) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have hfN : (Nat.factorial (n + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp
    linarith [hcast]
  rw [sum_congr rfl hfac, ← mul_sum]
  have hbin : (0 : ℚ) = (1 + (-1 : ℚ)) ^ (n + 1) := by simp
  rw [add_pow, sum_range_succ'] at hbin
  simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, one_mul, Nat.cast_one] at hbin
  have hsum : ∑ i ∈ range (n + 1), (Nat.choose (n + 1) (i + 1) : ℚ) * (-1 : ℚ) ^ (n - i) =
      (-1 : ℚ) ^ n := by
    have h1 : ∑ x ∈ range (n + 1), (1 : ℚ) ^ (x + 1) * (-1 : ℚ) ^ (n + 1 - (x + 1)) *
        (Nat.choose (n + 1) (x + 1) : ℚ) =
        ∑ i ∈ range (n + 1), (Nat.choose (n + 1) (i + 1) : ℚ) * (-1 : ℚ) ^ (n - i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.succ_sub_succ]
      ring
    rw [h1] at hbin
    have hpow : (-1 : ℚ) ^ (n + 1) = -(-1 : ℚ) ^ n := by rw [pow_succ]; ring
    linarith [hbin, hpow]
  rw [hsum]
  ring

private lemma fpsMul_altSeries_toddDenom_expSeries (n : ℕ) :
    fpsMul (altSeries toddDenom) expSeries n = toddDenom n := by
  have h1 := congr_arg (fun x => (-1 : ℚ) ^ n * x) (fpsMul_toddDenom_altSeries_expSeries n)
  change altSeries (fpsMul toddDenom (altSeries expSeries)) n = altSeries (altSeries toddDenom) n at h1
  rw [altSeries_fpsMul, altSeries_altSeries] at h1
  simpa only [fpsMul_congr_right _ (altSeries_altSeries expSeries) n] using h1

private lemma part1_proof : Part1 := by
  intro F hF
  have haltF : ∀ n, fpsMul (altSeries F) toddDenom n = if n = 0 then (1 : ℚ) else 0 := by
    intro n
    have h1 : fpsMul (fpsMul (altSeries F) (altSeries toddDenom)) expSeries n =
        fpsMul (altSeries expSeries) expSeries n := by
      refine fpsMul_congr_left expSeries (fun k => ?_) n
      rw [← altSeries_fpsMul]
      simp only [altSeries]
      rw [hF k]
    rw [fpsMul_assoc] at h1
    have hL : fpsMul (altSeries F) (fpsMul (altSeries toddDenom) expSeries) n =
        fpsMul (altSeries F) toddDenom n :=
      fpsMul_congr_right (altSeries F) fpsMul_altSeries_toddDenom_expSeries n
    have hR : fpsMul (altSeries expSeries) expSeries n = if n = 0 then (1 : ℚ) else 0 := by
      rw [fpsMul_comm]
      exact fpsMul_expSeries_altSeries n
    rw [hL, hR] at h1
    exact h1
  let fpsX : ℕ → ℚ := fun k => if k = 1 then 1 else 0
  have hX : ∀ n, fpsMul fpsX toddDenom n = expSeries n - (if n = 0 then (1 : ℚ) else 0) := by
    intro n
    rcases n with _ | n
    · simp [fpsMul_eq_sum, fpsX, expSeries, fact]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
      rw [fpsMul_eq_sum, sum_eq_single 1]
      · simp [fpsX, toddDenom, expSeries, fact]
      · intro b _ hb
        simp [fpsX, hb]
      · intro hmem
        simp [mem_range] at hmem
  have hdiff : ∀ n, fpsMul (fun k => F k - altSeries F k - fpsX k) toddDenom n = 0 := by
    intro n
    rw [fpsMul_sub_left, fpsMul_sub_left, hF n, haltF n, hX n]
    ring
  have htd0 : toddDenom 0 = 1 := by simp [toddDenom, fact]
  have hsub : ∀ k, F k - altSeries F k - fpsX k = 0 :=
    fpsMul_eq_zero_of_unit htd0 hdiff
  have hF0 : F 0 = 1 := by
    have h0 := hF 0
    simp [fpsMul_eq_sum, toddDenom, expSeries, fact] at h0
    exact h0
  have hF1 : F 1 = 1 / 2 := by
    have h1 := hsub 1
    simp [altSeries, fpsX] at h1
    linarith
  have hF2 : F 2 = 1 / 12 := by
    have h2 := hF 2
    simp only [fpsMul_eq_sum, sum_range_succ, sum_range_zero, zero_add,
      toddDenom, expSeries, fact] at h2
    norm_num [hF0, hF1, fact] at h2
    linarith
  have hF_odd : ∀ m : ℕ, 1 ≤ m → F (2 * m + 1) = 0 := by
    intro m hm
    have hm' := hsub (2 * m + 1)
    have hpow : (-1 : ℚ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    simp [altSeries, fpsX, hpow, show m ≠ 0 by omega] at hm'
    linarith
  exact ⟨hF0, hF1, hF2, hF_odd 1 le_rfl, hF_odd⟩

private lemma mumfordRel_odd {R : Type*} [CommRing R] (lam : ℕ → R) (m : ℕ) :
    mumfordRel lam (2 * m + 1) = 0 := by
  simp only [mumfordRel, fpsMul_eq_sum, altSeries]
  have hlen : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by omega
  rw [hlen, sum_range_add]
  have href : ∑ x ∈ range (m + 1),
      (-1 : R) ^ (m + 1 + x) * lam (m + 1 + x) * lam (2 * m + 1 - (m + 1 + x)) =
      ∑ i ∈ range (m + 1),
        (-1 : R) ^ (2 * m + 1 - i) * lam (2 * m + 1 - i) * lam i := by
    rw [← sum_range_reflect (fun x =>
      (-1 : R) ^ (m + 1 + x) * lam (m + 1 + x) * lam (2 * m + 1 - (m + 1 + x))) (m + 1)]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 : m + 1 + (m + 1 - 1 - i) = 2 * m + 1 - i := by omega
    have h2 : 2 * m + 1 - (2 * m + 1 - i) = i := by omega
    rw [h1, h2]
  rw [href, ← sum_add_distrib]
  refine sum_eq_zero fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpow : (-1 : R) ^ (2 * m + 1 - i) = -(-1 : R) ^ i := by
    have hadd : 2 * m + 1 - i + i = 2 * m + 1 := by omega
    have h1 : (-1 : R) ^ (2 * m + 1 - i) * ((-1 : R) ^ i * (-1 : R) ^ i) =
        (-1 : R) ^ (2 * m + 1) * (-1 : R) ^ i := by
      rw [← mul_assoc, ← pow_add, hadd]
    have hsq : (-1 : R) ^ i * (-1 : R) ^ i = 1 := by
      rw [← mul_pow]; norm_num
    have hodd : (-1 : R) ^ (2 * m + 1) = -1 := by
      simp [pow_add, pow_mul]
    rw [hsq, mul_one, hodd, neg_one_mul] at h1
    exact h1
  rw [hpow]
  ring

private lemma xD_fpsMul {R : Type*} [CommRing R] (f g : ℕ → R) (k : ℕ) :
    (k : R) * fpsMul f g k =
      fpsMul (fun i => (i : R) * f i) g k + fpsMul f (fun i => (i : R) * g i) k := by
  simp only [fpsMul_eq_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hcast : (k : R) = (i : R) + ((k - i : ℕ) : R) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hi']
  rw [hcast]
  ring

private lemma altSeries_newtonCoeff_add {R : Type*} [CommRing R] (p : ℕ → R) (n : ℕ) :
    altSeries (newtonCoeff p) n + newtonCoeff p n = evenNegTwo p n := by
  rcases n with _ | k
  · simp [altSeries, newtonCoeff, evenNegTwo]
  · have h1 : (-1 : R) ^ (k + 1) * ((-1 : R) ^ k * p (k + 1)) = -p (k + 1) := by
      rw [pow_succ', ← mul_assoc, mul_assoc (-1 : R)]
      have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [hsq, mul_one, neg_one_mul]
    simp only [altSeries, newtonCoeff, h1, evenNegTwo, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hpow : (-1 : R) ^ k = -1 := by
        have hk2 : k = 2 * (m - 1) + 1 := by omega
        rw [hk2]
        simp [pow_add, pow_mul]
      have hmod : (k + 1) % 2 = 0 := by omega
      rw [hmod, if_pos rfl, hpow]
      ring
    · have hk : k = 2 * m := by omega
      have hpow : (-1 : R) ^ k = 1 := by rw [hk]; simp [pow_mul]
      have hmod : (k + 1) % 2 ≠ 0 := by omega
      rw [if_neg hmod, hpow]
      ring

private lemma part2_proof : Part2 := by
  intro R _ lam p htf hlam0 hnew
  have hM_odd : ∀ m : ℕ, mumfordRel lam (2 * m + 1) = 0 := mumfordRel_odd lam
  have hlog : ∀ k : ℕ, (k : R) * mumfordRel lam k = fpsMul (mumfordRel lam) (evenNegTwo p) k := by
    intro k
    change (k : R) * fpsMul (altSeries lam) lam k = _
    rw [xD_fpsMul]
    have hL1 : fpsMul (fun i => (i : R) * altSeries lam i) lam k =
        fpsMul (altSeries (fun i => (i : R) * lam i)) lam k := by
      refine fpsMul_congr_left lam (fun i => ?_) k
      simp only [altSeries]
      ring
    have hL2 : fpsMul (altSeries (fun i => (i : R) * lam i)) lam k =
        fpsMul (fpsMul (altSeries lam) (altSeries (newtonCoeff p))) lam k := by
      refine fpsMul_congr_left lam (fun i => ?_) k
      rw [← altSeries_fpsMul]
      simp only [altSeries]
      rw [hnew i]
    have hL3 : fpsMul (fpsMul (altSeries lam) (altSeries (newtonCoeff p))) lam k =
        fpsMul (mumfordRel lam) (altSeries (newtonCoeff p)) k := by
      rw [fpsMul_assoc, fpsMul_congr_right (altSeries lam)
        (fpsMul_comm (altSeries (newtonCoeff p)) lam), ← fpsMul_assoc]
      rfl
    have hR : fpsMul (altSeries lam) (fun i => (i : R) * lam i) k =
        fpsMul (mumfordRel lam) (newtonCoeff p) k := by
      have h1 : fpsMul (altSeries lam) (fun i => (i : R) * lam i) k =
          fpsMul (altSeries lam) (fpsMul lam (newtonCoeff p)) k :=
        fpsMul_congr_right (altSeries lam) hnew k
      rw [h1, ← fpsMul_assoc]
      rfl
    rw [hL1, hL2, hL3, hR, ← fpsMul_add_right]
    exact fpsMul_congr_right (mumfordRel lam) (altSeries_newtonCoeff_add p) k
  have hM0 : mumfordRel lam 0 = 1 := by
    simp [mumfordRel, fpsMul_eq_sum, altSeries, hlam0]
  have h1 : (∀ m : ℕ, 1 ≤ m → p (2 * m) = 0) ↔ (∀ k : ℕ, 1 ≤ k → mumfordRel lam k = 0) := by
    constructor
    · intro hp k hk
      have heven : ∀ n, evenNegTwo p n = 0 := by
        intro n
        simp only [evenNegTwo]
        split_ifs with h0 hm
        · rfl
        · have hn : n = 2 * (n / 2) := by omega
          have hm' : 1 ≤ n / 2 := by omega
          rw [hn, hp (n / 2) hm', mul_zero]
        · rfl
      have hlk := hlog k
      have hrhs : fpsMul (mumfordRel lam) (evenNegTwo p) k = 0 := by
        simp only [fpsMul_eq_sum]
        exact sum_eq_zero fun i _ => by rw [heven (k - i), mul_zero]
      rw [hrhs] at hlk
      exact htf k (by omega) (mumfordRel lam k) hlk
    · intro hM m hm
      have hlk := hlog (2 * m)
      have hlhs : ((2 * m : ℕ) : R) * mumfordRel lam (2 * m) = 0 := by
        rw [hM (2 * m) (by omega), mul_zero]
      rw [hlhs] at hlk
      have hrhs : fpsMul (mumfordRel lam) (evenNegTwo p) (2 * m) =
          -(2 : R) * p (2 * m) := by
        rw [fpsMul_eq_sum, sum_range_succ']
        have hsum : ∑ x ∈ range (2 * m), mumfordRel lam (x + 1) * evenNegTwo p (2 * m - (x + 1)) = 0 :=
          sum_eq_zero fun x _ => by rw [hM (x + 1) (by omega), zero_mul]
        rw [hsum, zero_add, Nat.sub_zero, hM0, one_mul]
        simp [evenNegTwo, show 2 * m ≠ 0 by omega]
      rw [hrhs] at hlk
      have h2p : (2 : R) * p (2 * m) = 0 := by
        have h := congr_arg Neg.neg hlk.symm
        simpa using h
      exact htf 2 (by norm_num) (p (2 * m)) (by simpa using h2p)
  have h2 : (∀ m : ℕ, 1 ≤ m → p (2 * m) = 0) ↔ (∀ m : ℕ, 1 ≤ m → mumfordRel lam (2 * m) = 0) := by
    rw [h1]
    constructor
    · intro hM m hm
      exact hM (2 * m) (by omega)
    · intro hMeven k hk
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm' : 1 ≤ m := by omega
        rw [show k = 2 * m by omega]
        exact hMeven m hm'
      · rw [hm]
        exact hM_odd m
  exact ⟨hM_odd, hlog, h1, h2⟩

private lemma inOddGen_mono {R : Type*} [CommRing R] (lam : ℕ → R) (half : R)
    {a b : ℕ} (hab : a ≤ b) {x : R} (hx : InOddGen lam half a x) :
    InOddGen lam half b x := by
  induction hx with
  | of_zero => exact InOddGen.of_zero
  | of_one => exact InOddGen.of_one
  | of_half => exact InOddGen.of_half
  | of_odd j hj => exact InOddGen.of_odd j (le_trans hj hab)
  | neg _ ih => exact InOddGen.neg ih
  | add _ _ ih1 ih2 => exact InOddGen.add ih1 ih2
  | mul _ _ ih1 ih2 => exact InOddGen.mul ih1 ih2

private lemma inOddGen_sum {R : Type*} [CommRing R] (lam : ℕ → R) (half : R) (bound : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, InOddGen lam half bound (f i)) :
    InOddGen lam half bound (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [InOddGen.of_zero]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact InOddGen.add (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma inOddGen_neg_one_pow {R : Type*} [CommRing R] (lam : ℕ → R) (half : R)
    (bound k : ℕ) : InOddGen lam half bound ((-1 : R) ^ k) := by
  induction k with
  | zero => simpa using InOddGen.of_one
  | succ k ih =>
    rw [pow_succ, mul_neg_one]
    exact InOddGen.neg ih

private lemma part3_proof : Part3 := by
  intro R _ lam half hhalf hlam0 hM
  have hM2 : mumfordRel lam 2 = 0 := hM 1 le_rfl
  have hM4 : mumfordRel lam 4 = 0 := hM 2 (by norm_num)
  have hM6 : mumfordRel lam 6 = 0 := hM 3 (by norm_num)
  simp only [mumfordRel, fpsMul, finSum, altSeries] at hM2 hM4 hM6
  norm_num [hlam0] at hM2 hM4 hM6
  have rel1 : lam 1 ^ 2 = 2 * lam 2 := by linear_combination -hM2
  have rel2 : lam 2 ^ 2 - 2 * lam 1 * lam 3 + 2 * lam 4 = 0 := by linear_combination hM4
  have rel3 : 8 * lam 4 = 8 * lam 1 * lam 3 - lam 1 ^ 4 := by
    linear_combination 4 * rel2 + (lam 1 ^ 2 + 2 * lam 2) * rel1
  have rel4 : lam 3 ^ 2 - 2 * lam 2 * lam 4 + 2 * lam 1 * lam 5 - 2 * lam 6 = 0 := by
    linear_combination -hM6
  have hgen : ∀ k : ℕ, InOddGen lam half k (lam k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k
      · rw [hlam0]; exact InOddGen.of_one
      · rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm1 : 1 ≤ m := by omega
          have hk_eq : k + 1 = 2 * m := by omega
          have hMm := hM m hm1
          rw [← hk_eq, mumfordRel, fpsMul_eq_sum, sum_range_succ, sum_range_succ'] at hMm
          have hpow : (-1 : R) ^ (k + 1) = 1 := by rw [hk_eq, pow_mul]; simp
          have e1 : altSeries lam 0 * lam (k + 1 - 0) = lam (k + 1) := by
            simp [altSeries, hlam0]
          have e2 : altSeries lam (k + 1) * lam (k + 1 - (k + 1)) = lam (k + 1) := by
            simp only [altSeries, Nat.sub_self, hlam0, hpow, one_mul, mul_one]
          rw [e1, e2] at hMm
          have hlam_eq : lam (k + 1) = half * (-∑ x ∈ range k,
              altSeries lam (x + 1) * lam (k + 1 - (x + 1))) := by
            linear_combination half * hMm - lam (k + 1) * hhalf
          rw [hlam_eq]
          refine InOddGen.mul InOddGen.of_half (InOddGen.neg (inOddGen_sum _ _ _ _ _ fun x hx => ?_))
          have hx' : x < k := mem_range.mp hx
          show InOddGen lam half (k + 1) ((-1 : R) ^ (x + 1) * lam (x + 1) * lam (k + 1 - (x + 1)))
          refine InOddGen.mul (InOddGen.mul (inOddGen_neg_one_pow _ _ _ _) ?_) ?_
          · exact inOddGen_mono lam half (by omega) (ih (x + 1) (by omega))
          · exact inOddGen_mono lam half (by omega) (ih (k + 1 - (x + 1)) (by omega))
        · rw [hm]
          exact InOddGen.of_odd m (le_refl _)
  exact ⟨rel1, rel2, rel3, rel4, hgen⟩

private lemma polySum_coeff {R : Type*} [CommRing R] (f : ℕ → R) (g : ℕ)
    (hcut : ∀ k, g < k → f k = 0) (i : ℕ) :
    (∑ j ∈ range (g + 1), Polynomial.monomial j (f j)).coeff i = f i := by
  simp only [finsetSum_coeff, coeff_monomial]
  by_cases hi : i < g + 1
  · rw [sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact absurd (mem_range.mpr hi) hmem
  · rw [sum_eq_zero]
    · exact (hcut i (by omega)).symm
    · intro b hb
      have hb' := mem_range.mp hb
      simp [show b ≠ i by omega]

private lemma part4_proof : Part4 := by
  intro R _ g lam hlam0 hM hcut
  have hg_sq : 1 ≤ g → lam g ^ 2 = 0 := by
    intro hg
    have hMg := hM g hg
    rw [mumfordRel, fpsMul_eq_sum] at hMg
    rw [sum_eq_single g] at hMg
    · have hsq : (-1 : R) ^ g * lam g ^ 2 = 0 := by
        rw [show 2 * g - g = g by omega] at hMg
        simp only [altSeries] at hMg
        linear_combination hMg
      calc lam g ^ 2 = ((-1 : R) ^ g * (-1 : R) ^ g) * lam g ^ 2 := by
            have : (-1 : R) ^ g * (-1 : R) ^ g = 1 := by rw [← mul_pow]; norm_num
            rw [this, one_mul]
        _ = (-1 : R) ^ g * ((-1 : R) ^ g * lam g ^ 2) := by ring
        _ = 0 := by rw [hsq, mul_zero]
    · intro i hi hig
      have hi' : i ≤ 2 * g := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rcases lt_or_gt_of_ne hig with hlt | hgt
      · simp [altSeries, hcut (2 * g - i) (by omega)]
      · simp [altSeries, hcut i hgt]
    · intro hmem
      simp [mem_range] at hmem
      omega
  have hg1 : g = 1 → lam 1 ^ 2 = 0 := fun h => h ▸ hg_sq (by omega)
  have hg2 : g = 2 → lam 2 ^ 2 = 0 ∧ lam 1 ^ 4 = 0 := by
    intro hg
    have h2 : lam 2 ^ 2 = 0 := hg ▸ hg_sq (by omega)
    have hM2 := hM 1 le_rfl
    simp only [mumfordRel, fpsMul, finSum, altSeries] at hM2
    norm_num [hlam0] at hM2
    have hsq1 : lam 1 ^ 2 = 2 * lam 2 := by linear_combination -hM2
    have h4 : lam 1 ^ 4 = 0 := by
      calc lam 1 ^ 4 = (lam 1 ^ 2) ^ 2 := by ring
        _ = (2 * lam 2) ^ 2 := by rw [hsq1]
        _ = 4 * lam 2 ^ 2 := by ring
        _ = 0 := by rw [h2, mul_zero]
    exact ⟨h2, h4⟩
  have hnil : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, lam k ^ N = 0 := by
    intro k hk
    by_cases hkg : g < k
    · exact ⟨1, by simp [hcut k hkg]⟩
    · let P : R[X] := ∑ i ∈ range (g + 1), Polynomial.monomial i (lam i)
      let Q : R[X] := ∑ i ∈ range (g + 1), Polynomial.monomial i (altSeries lam i)
      have hPcoeff : ∀ i, P.coeff i = lam i := polySum_coeff lam g hcut
      have hQcoeff : ∀ i, Q.coeff i = altSeries lam i :=
        polySum_coeff (altSeries lam) g fun i hi => by simp [altSeries, hcut i hi]
      have hQP : Q * P = 1 := by
        ext n
        rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * P.coeff j)]
        have hsum : ∑ i ∈ range (n + 1), Q.coeff i * P.coeff (n - i) = mumfordRel lam n := by
          rw [mumfordRel, fpsMul_eq_sum]
          refine sum_congr rfl fun i _ => by rw [hQcoeff i, hPcoeff (n - i)]
        rw [hsum]
        rcases n with _ | n
        · simp [mumfordRel, fpsMul_eq_sum, altSeries, hlam0]
        · rw [coeff_one, if_neg (Nat.succ_ne_zero n)]
          rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hm1 : 1 ≤ m := by omega
            rw [show n + 1 = 2 * m by omega]
            exact hM m hm1
          · rw [hm]
            exact mumfordRel_odd lam m
      have hPQ : P * Q = 1 := by rw [mul_comm]; exact hQP
      have hunit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
      have hnilP := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hunit).2 k (by omega)
      rw [hPcoeff k] at hnilP
      exact hnilP
  exact ⟨hg_sq, hg1, hg2, hnil⟩

end OMA.Mo88084

theorem OMA.solution : type_of% @OMA.S_mo_88084.main :=
  ⟨OMA.Mo88084.part1_proof, OMA.Mo88084.part2_proof,
   OMA.Mo88084.part3_proof, OMA.Mo88084.part4_proof⟩
