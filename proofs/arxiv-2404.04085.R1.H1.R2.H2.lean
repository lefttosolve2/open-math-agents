import OMAReductions.R_arxiv_2404_04085_R1_H1_R2
import Mathlib

/-!
# Formal q-series bridge for weight-four magneticity (`arxiv-2404.04085.R1.H1.R2.H2`)

Credits:
- Problem & conjectures: Kilian Bönisch, Claude Duhr, and Sara Maggio (arXiv:2404.04085).
- Weight-four magneticity strategy: Alex Shvets (arXiv:2607.19427, Sections 2-3).
- Reduction `R1.H1.R2`: `@theopavlove`.
- Proved sibling `R1.H1.R2.H1`: Kummer carry proof of Shvets Lemma 3.2.
- Elementary divisor-convolution identity: J. G. Huard, Z. M. Ou, B. K. Spearman, and
  K. S. Williams (2002), Theorem 1.

## Proof outline (100% formal power series & finite-sum algebra)
1. Prove the Huard-Ou-Spearman-Williams finite-sum bijection identity (`hosw_master`) for any
   `f : ℤ → ℤ → ℚ` with `f (-a) (-b) = f a b`.
2. Instantiate `hosw_master` four times to obtain the four formal `PowerSeries ℚ` identities:
   - `12 * Dq e2Series = e2Series ^ 2 - eisensteinFour`
   - `3 * Dq eisensteinFour = e2Series * eisensteinFour - eisensteinSix`
   - `2 * Dq eisensteinSix = e2Series * eisensteinSix - eisensteinFour ^ 2`
   - `4 * eisensteinFour.subst (X ^ 2) = 5 * phiZero ^ 2 - eisensteinFour`
3. Establish the logarithmic derivatives `Dq hauptmodul = hauptmodul * phiZero` and
   `Dq deltaSeries = deltaSeries * e2Series`, together with the product identity
   `deltaSeries.subst (X ^ 2) = hauptmodul * deltaSeries`.
4. Deduce `1728 * deltaSeries = eisensteinFour ^ 3 - eisensteinSix ^ 2`, the level-two
   algebraic relations `(1 + 64 * hauptmodul) * eisensteinFour = (1 + 256 * hauptmodul) * phiZero ^ 2`
   and `(1 + 64 * hauptmodul) * eisensteinSix = (1 - 512 * hauptmodul) * phiZero ^ 3`, and the
   second-order ODE `2 * J * Dq (Dq J) - 3 * (Dq J) ^ 2 = 48 * x * (1 - 64 * x) * J ^ 4` for
   `J = phiZero` and `x = hauptmodul * (1 + 64 * hauptmodul)⁻¹`.
5. Show that both `hyperF.subst x` (where `hyperF = ∑ u_m X^m`, `u_m = C(4m, 2m) C(2m, m)`) and
   `√J = (binomialSeries ℚ (1 / 2)).subst (J - 1)` satisfy the same linear second-order ODE
   `Dq (J⁻¹ * Dq y) = 12 * x * (1 - 64 * x) * J * y` with constant term `1`, hence coincide by
   strong induction on coefficients; thus `(hyperF.subst x) ^ 2 = phiZero`.
6. Use hypothesis `H1` to build the integral primitive `primInt : PowerSeries ℤ` with
   `derivative ℚ (map primInt) = hyperF ^ 2`, compose with the integral series `xInt : PowerSeries ℤ`,
   and verify `Dq (map (primInt.subst xInt)) = candidateFour`, yielding `HasMagneticDepth 1 candidateFour`
   with global denominator `D = 1`.
-/

namespace ShvetsBridge

open OMA.S_arxiv_2404_04085

/-! ### Section 1: Faulhaber power sums and divisor-sum helpers -/

lemma sum_Ico_one_eq_sum_range {g : ℕ → ℚ} (h0 : g 0 = 0) (d : ℕ) :
    ∑ r ∈ Finset.Ico 1 d, g r = ∑ r ∈ Finset.range d, g r := by
  cases d with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', h0, add_zero]
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
    · intro b hb; simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
    · intro a ha; simp only [Finset.mem_Ico] at ha; omega
    · intro b _; omega
    · intro a ha; simp only [Finset.mem_Ico] at ha; congr 1; omega

lemma sum_range_pow1 (d : ℕ) :
    ∑ r ∈ Finset.range d, (r : ℚ) = ((d : ℚ) ^ 2 - (d : ℚ)) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_range_pow2 (d : ℕ) :
    ∑ r ∈ Finset.range d, (r : ℚ) ^ 2 =
      (2 * (d : ℚ) ^ 3 - 3 * (d : ℚ) ^ 2 + (d : ℚ)) / 6 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_range_pow3 (d : ℕ) :
    ∑ r ∈ Finset.range d, (r : ℚ) ^ 3 =
      ((d : ℚ) ^ 4 - 2 * (d : ℚ) ^ 3 + (d : ℚ) ^ 2) / 4 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_range_pow4 (d : ℕ) :
    ∑ r ∈ Finset.range d, (r : ℚ) ^ 4 =
      (6 * (d : ℚ) ^ 5 - 15 * (d : ℚ) ^ 4 + 10 * (d : ℚ) ^ 3 - (d : ℚ)) / 30 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_range_pow5 (d : ℕ) :
    ∑ r ∈ Finset.range d, (r : ℚ) ^ 5 =
      (2 * (d : ℚ) ^ 6 - 6 * (d : ℚ) ^ 5 + 5 * (d : ℚ) ^ 4 - (d : ℚ) ^ 2) / 12 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_range_pow6 (d : ℕ) :
    ∑ r ∈ Finset.range d, (r : ℚ) ^ 6 =
      (6 * (d : ℚ) ^ 7 - 21 * (d : ℚ) ^ 6 + 21 * (d : ℚ) ^ 5 - 7 * (d : ℚ) ^ 3 + (d : ℚ)) / 42 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_Ico_pow1 (d : ℕ) :
    ∑ r ∈ Finset.Ico 1 d, (r : ℚ) = ((d : ℚ) ^ 2 - (d : ℚ)) / 2 := by
  rw [sum_Ico_one_eq_sum_range (by simp), sum_range_pow1]

lemma sum_Ico_pow2 (d : ℕ) :
    ∑ r ∈ Finset.Ico 1 d, (r : ℚ) ^ 2 =
      (2 * (d : ℚ) ^ 3 - 3 * (d : ℚ) ^ 2 + (d : ℚ)) / 6 := by
  rw [sum_Ico_one_eq_sum_range (by simp), sum_range_pow2]

lemma sum_Ico_pow3 (d : ℕ) :
    ∑ r ∈ Finset.Ico 1 d, (r : ℚ) ^ 3 =
      ((d : ℚ) ^ 4 - 2 * (d : ℚ) ^ 3 + (d : ℚ) ^ 2) / 4 := by
  rw [sum_Ico_one_eq_sum_range (by simp), sum_range_pow3]

lemma sum_Ico_pow4 (d : ℕ) :
    ∑ r ∈ Finset.Ico 1 d, (r : ℚ) ^ 4 =
      (6 * (d : ℚ) ^ 5 - 15 * (d : ℚ) ^ 4 + 10 * (d : ℚ) ^ 3 - (d : ℚ)) / 30 := by
  rw [sum_Ico_one_eq_sum_range (by simp), sum_range_pow4]

lemma sum_Ico_pow5 (d : ℕ) :
    ∑ r ∈ Finset.Ico 1 d, (r : ℚ) ^ 5 =
      (2 * (d : ℚ) ^ 6 - 6 * (d : ℚ) ^ 5 + 5 * (d : ℚ) ^ 4 - (d : ℚ) ^ 2) / 12 := by
  rw [sum_Ico_one_eq_sum_range (by simp), sum_range_pow5]

lemma sum_Ico_pow6 (d : ℕ) :
    ∑ r ∈ Finset.Ico 1 d, (r : ℚ) ^ 6 =
      (6 * (d : ℚ) ^ 7 - 21 * (d : ℚ) ^ 6 + 21 * (d : ℚ) ^ 5 - 7 * (d : ℚ) ^ 3 + (d : ℚ)) / 42 := by
  rw [sum_Ico_one_eq_sum_range (by simp), sum_range_pow6]

lemma sum_range_two_mul_odd (k : ℕ) :
    ∑ r ∈ Finset.range (2 * k), (if r % 2 ≠ 0 then (r : ℚ) else 0) = (k : ℚ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_pos (show (2 * k + 1) % 2 ≠ 0 by omega),
      if_neg (show ¬ (2 * k) % 2 ≠ 0 by omega)]
    push_cast
    ring

lemma sum_range_two_mul_succ_even (k : ℕ) :
    ∑ r ∈ Finset.range (2 * k + 1), (if r % 2 = 0 then (r : ℚ) else 0) =
      (k : ℚ) * ((k : ℚ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_pos (show (2 * k + 1 + 1) % 2 = 0 by omega),
      if_neg (show ¬ (2 * k + 1) % 2 = 0 by omega)]
    push_cast
    ring

lemma sum_Ico_parity_add (d : ℕ) :
    ∑ r ∈ Finset.Ico 1 d, (if (r + d) % 2 ≠ 0 then (r : ℚ) else 0) =
      if d % 2 = 0 then (d : ℚ) ^ 2 / 4 else ((d : ℚ) ^ 2 - 1) / 4 := by
  rw [sum_Ico_one_eq_sum_range (by simp)]
  by_cases hd : d % 2 = 0
  · set k := d / 2
    have hdk : d = 2 * k := by omega
    rw [if_pos hd, hdk]
    have hcongr : ∀ r ∈ Finset.range (2 * k),
        (if (r + 2 * k) % 2 ≠ 0 then (r : ℚ) else 0) =
          (if r % 2 ≠ 0 then (r : ℚ) else 0) := by
      intro r _
      have : (r + 2 * k) % 2 = r % 2 := by omega
      rw [this]
    rw [Finset.sum_congr rfl hcongr, sum_range_two_mul_odd]
    push_cast
    ring
  · set k := d / 2
    have hdk : d = 2 * k + 1 := by omega
    rw [if_neg hd, hdk]
    have hcongr : ∀ r ∈ Finset.range (2 * k + 1),
        (if (r + (2 * k + 1)) % 2 ≠ 0 then (r : ℚ) else 0) =
          (if r % 2 = 0 then (r : ℚ) else 0) := by
      intro r _
      have : ((r + (2 * k + 1)) % 2 ≠ 0) ↔ (r % 2 = 0) := by omega
      simp only [this]
    rw [Finset.sum_congr rfl hcongr, sum_range_two_mul_succ_even]
    push_cast
    ring

lemma sum_divisors_div_self (n : ℕ) (g : ℕ → ℚ) :
    ∑ d ∈ n.divisors, g (n / d) = ∑ d ∈ n.divisors, g d := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun x _ => g x),
    Nat.sum_divisorsAntidiagonal (fun x _ => g x)]

lemma divisorPowerSum_one (r : ℕ) : divisorPowerSum r 1 = 1 := by
  simp [divisorPowerSum, Nat.divisors_one]

def divisorOddSum (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, if d % 2 ≠ 0 then (d : ℚ) else 0

lemma sum_divisors_even (n r : ℕ) :
    ∑ d ∈ n.divisors.filter (fun d => d % 2 = 0), (d : ℚ) ^ r =
      if n % 2 = 0 then (2 : ℚ) ^ r * divisorPowerSum r (n / 2) else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [divisorPowerSum]
  by_cases h2 : n % 2 = 0
  · rw [if_pos h2, divisorPowerSum, Finset.mul_sum]
    refine Finset.sum_nbij' (· / 2) (2 * ·) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      have hdvd : d / 2 ∣ n / 2 := by
        rcases hd.1.1 with ⟨q, hq⟩
        set e := d / 2
        have hd2 : d = 2 * e := by omega
        have hn2 : n = 2 * (n / 2) := by omega
        have hmul : 2 * (n / 2) = 2 * (e * q) := by
          calc 2 * (n / 2) = n := hn2.symm
            _ = d * q := hq
            _ = 2 * e * q := by rw [hd2]
            _ = 2 * (e * q) := by ring
        exact ⟨q, by omega⟩
      exact ⟨hdvd, by omega⟩
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
      have hdvd : 2 * e ∣ n := by
        rcases he.1 with ⟨q, hq⟩
        have hn2 : n = 2 * (n / 2) := by omega
        exact ⟨q, by rw [hn2, hq]; ring⟩
      exact ⟨⟨hdvd, hn0⟩, by omega⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      omega
    · intro e _; omega
    · intro d hd
      simp only [Finset.mem_filter] at hd
      have hde : (d : ℚ) = 2 * ((d / 2 : ℕ) : ℚ) := by
        have : d = 2 * (d / 2) := by omega
        exact_mod_cast this
      rw [hde, mul_pow]
  · rw [if_neg h2]
    refine Finset.sum_eq_zero fun d hd => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd.1.1 with ⟨q, hq⟩
    set e := d / 2
    have hd2 : d = 2 * e := by omega
    have hn_even : n = 2 * (e * q) := by rw [hq, hd2]; ring
    exfalso
    omega

lemma divisorOddSum_eq (n : ℕ) :
    divisorOddSum n =
      divisorPowerSum 1 n - if n % 2 = 0 then 2 * divisorPowerSum 1 (n / 2) else 0 := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d % 2 = 0)
    (fun d => (d : ℚ))).symm
  have heven : ∑ d ∈ n.divisors.filter (fun d => d % 2 = 0), (d : ℚ) =
      if n % 2 = 0 then 2 * divisorPowerSum 1 (n / 2) else 0 := by
    simpa [pow_one] using sum_divisors_even n 1
  have hodd : ∑ d ∈ n.divisors.filter (fun d => ¬ d % 2 = 0), (d : ℚ) = divisorOddSum n := by
    rw [divisorOddSum, Finset.sum_filter]
  have hdp : divisorPowerSum 1 n = ∑ d ∈ n.divisors, (d : ℚ) := by
    simp [divisorPowerSum]
  rw [hdp, hsplit, heven, hodd]
  ring

/-! ### Section 2: Master Huard-Ou-Spearman-Williams identity -/

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def QSet (n : ℕ) : Finset Quad :=
  (Finset.Icc 1 n ×ˢ (Finset.Icc 1 n ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n))).filter
    (fun q => q.1 * q.2.2.1 + q.2.1 * q.2.2.2 = n)

lemma mem_QSet {n a b x y : ℕ} :
    (a, b, x, y) ∈ QSet n ↔ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ x ∧ 1 ≤ y ∧ a * x + b * y = n := by
  simp only [QSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hx1, _⟩, ⟨hy1, _⟩⟩, h⟩
    exact ⟨ha1, hb1, hx1, hy1, h⟩
  · rintro ⟨ha1, hb1, hx1, hy1, h⟩
    have ha_le : a ≤ n :=
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * x := Nat.mul_le_mul_left a hx1
        _ ≤ a * x + b * y := Nat.le_add_right _ _
        _ = n := h
    have hb_le : b ≤ n :=
      calc b = b * 1 := (mul_one b).symm
        _ ≤ b * y := Nat.mul_le_mul_left b hy1
        _ ≤ a * x + b * y := Nat.le_add_left _ _
        _ = n := h
    have hx_le : x ≤ n :=
      calc x = 1 * x := (one_mul x).symm
        _ ≤ a * x := Nat.mul_le_mul_right x ha1
        _ ≤ a * x + b * y := Nat.le_add_right _ _
        _ = n := h
    have hy_le : y ≤ n :=
      calc y = 1 * y := (one_mul y).symm
        _ ≤ b * y := Nat.mul_le_mul_right y hb1
        _ ≤ a * x + b * y := Nat.le_add_left _ _
        _ = n := h
    exact ⟨⟨⟨ha1, ha_le⟩, ⟨hb1, hb_le⟩, ⟨hx1, hx_le⟩, ⟨hy1, hy_le⟩⟩, h⟩

lemma sum_trichotomy {α : Type*} [DecidableEq α] (s : Finset α) (p₁ p₂ : α → ℕ) (g : α → ℚ) :
    ∑ q ∈ s, g q =
      (∑ q ∈ s.filter (fun q => p₂ q < p₁ q), g q) +
      (∑ q ∈ s.filter (fun q => p₁ q < p₂ q), g q) +
      (∑ q ∈ s.filter (fun q => p₁ q = p₂ q), g q) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun q => p₁ q = p₂ q) g]
  have hsplit : s.filter (fun q => ¬ p₁ q = p₂ q) =
      s.filter (fun q => p₂ q < p₁ q) ∪ s.filter (fun q => p₁ q < p₂ q) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hq, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hq, h⟩
      · exact Or.inl ⟨hq, h⟩
    · rintro (⟨hq, h⟩ | ⟨hq, h⟩) <;> exact ⟨hq, by omega⟩
  have hdisj : Disjoint (s.filter (fun q => p₂ q < p₁ q))
      (s.filter (fun q => p₁ q < p₂ q)) := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  ring

lemma sum_QSet_swap (n : ℕ) (g : ℕ → ℕ → ℚ) :
    ∑ q ∈ QSet n, g q.1 q.2.1 = ∑ q ∈ QSet n, g q.2.1 q.1 := by
  refine Finset.sum_nbij' (fun q => (q.2.1, q.1, q.2.2.2, q.2.2.1))
    (fun q => (q.2.1, q.1, q.2.2.2, q.2.2.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hq
    rw [mem_QSet] at hq ⊢
    exact ⟨hq.2.1, hq.1, hq.2.2.2.1, hq.2.2.1, by linarith⟩
  · rintro ⟨a, b, x, y⟩ hq
    rw [mem_QSet] at hq ⊢
    exact ⟨hq.2.1, hq.1, hq.2.2.2.1, hq.2.2.1, by linarith⟩
  · rintro ⟨a, b, x, y⟩ _; rfl
  · rintro ⟨a, b, x, y⟩ _; rfl
  · rintro ⟨a, b, x, y⟩ _; rfl

lemma sum_QSet_mul (h₁ h₂ : ℕ → ℚ) (n : ℕ) :
    ∑ q ∈ QSet n, h₁ q.1 * h₂ q.2.1 =
      ∑ k ∈ Finset.Ico 1 n,
        (∑ a ∈ k.divisors, h₁ a) * (∑ b ∈ (n - k).divisors, h₂ b) := by
  have hrhs : ∑ k ∈ Finset.Ico 1 n,
        (∑ a ∈ k.divisors, h₁ a) * (∑ b ∈ (n - k).divisors, h₂ b) =
      ∑ p ∈ (Finset.Ico 1 n).sigma (fun k => k.divisors ×ˢ (n - k).divisors),
        h₁ p.2.1 * h₂ p.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_product, Finset.sum_mul_sum]
  rw [hrhs]
  refine Finset.sum_nbij'
    (fun q => ⟨q.1 * q.2.2.1, (q.1, q.2.1)⟩)
    (fun p => (p.2.1, p.2.2, p.1 / p.2.1, (n - p.1) / p.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hq
    rw [mem_QSet] at hq
    rcases hq with ⟨ha, hb, hx, hy, hsum⟩
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors]
    have hax_pos : 1 ≤ a * x := Nat.mul_pos ha hx
    have hby_pos : 1 ≤ b * y := Nat.mul_pos hb hy
    have hsub : n - a * x = b * y := by omega
    refine ⟨⟨hax_pos, by omega⟩, ⟨⟨x, rfl⟩, by omega⟩, ?_⟩
    rw [hsub]
    exact ⟨⟨y, rfl⟩, by omega⟩
  · rintro ⟨k, a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨hk1, hkn⟩, ⟨hak, _⟩, ⟨hbnk, _⟩⟩
    dsimp only
    rw [mem_QSet]
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos hak (by omega)
    have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hbnk (by omega)
    have hx_eq : a * (k / a) = k := Nat.mul_div_cancel' hak
    have hy_eq : b * ((n - k) / b) = n - k := Nat.mul_div_cancel' hbnk
    have hx_pos : 1 ≤ k / a := by
      rcases Nat.eq_zero_or_pos (k / a) with h0 | hpos
      · rw [h0, mul_zero] at hx_eq; omega
      · exact hpos
    have hy_pos : 1 ≤ (n - k) / b := by
      rcases Nat.eq_zero_or_pos ((n - k) / b) with h0 | hpos
      · rw [h0, mul_zero] at hy_eq; omega
      · exact hpos
    exact ⟨ha_pos, hb_pos, hx_pos, hy_pos, by omega⟩
  · rintro ⟨a, b, x, y⟩ hq
    rw [mem_QSet] at hq
    rcases hq with ⟨ha, hb, hx, hy, hsum⟩
    have hsub : n - a * x = b * y := by omega
    simp only [Prod.mk.injEq]
    rw [hsub, Nat.mul_div_cancel_left x (by omega), Nat.mul_div_cancel_left y (by omega)]
    exact ⟨trivial, trivial, rfl, rfl⟩
  · rintro ⟨k, a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors] at hp
    have hx_eq : a * (k / a) = k := Nat.mul_div_cancel' hp.2.1.1
    exact Sigma.ext hx_eq HEq.rfl
  · rintro ⟨a, b, x, y⟩ _; rfl

theorem hosw_master (f : ℤ → ℤ → ℚ) (hf : ∀ a b : ℤ, f (-a) (-b) = f a b)
    (n : ℕ) (hn : 0 < n) :
    ∑ q ∈ QSet n,
      (f (q.1 : ℤ) (q.2.1 : ℤ)
        - f (q.1 : ℤ) (-(q.2.1 : ℤ))
        + f (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
        - f (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
        + f ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
        - f ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
    ∑ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
      (f 0 ((n / d : ℕ) : ℤ)
        + f ((n / d : ℕ) : ℤ) 0
        + f ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
        - f (r : ℤ) ((r : ℤ) - (d : ℤ))
        - f (r : ℤ) (d : ℤ)
        - f (d : ℤ) (r : ℤ)) := by
  set Agt := (QSet n).filter (fun q => q.2.1 < q.1)
  set Alt := (QSet n).filter (fun q => q.1 < q.2.1)
  set Aeq := (QSet n).filter (fun q => q.1 = q.2.1)
  set Xgt := (QSet n).filter (fun q => q.2.2.2 < q.2.2.1)
  set Xlt := (QSet n).filter (fun q => q.2.2.1 < q.2.2.2)
  set Xeq := (QSet n).filter (fun q => q.2.2.1 = q.2.2.2)
  -- Off-diagonal bijection 1: Agt ≃ Xlt via (a, b, x, y) ↦ (a - b, b, x, x + y)
  have hPairA : ∑ q ∈ Agt, f (q.1 : ℤ) (q.2.1 : ℤ) =
      ∑ q ∈ Xlt, f ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ) := by
    refine Finset.sum_nbij'
      (fun q => (q.1 - q.2.1, q.2.1, q.2.2.1, q.2.2.1 + q.2.2.2))
      (fun q => (q.1 + q.2.1, q.2.1, q.2.2.1, q.2.2.2 - q.2.2.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Xlt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hab : a - b + b = a := by omega
      have hnew : (a - b) * x + b * (x + y) = n := by
        calc (a - b) * x + b * (x + y) = (a - b + b) * x + b * y := by ring
          _ = a * x + b * y := by rw [hab]
          _ = n := hsum
      exact ⟨⟨by omega, hb, hx, by omega, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Xlt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hxy : y - x + x = y := by omega
      have hnew : (a + b) * x + b * (y - x) = n := by
        calc (a + b) * x + b * (y - x) = a * x + b * (y - x + x) := by ring
          _ = a * x + b * y := by rw [hxy]
          _ = n := hsum
      exact ⟨⟨by omega, hb, hx, by omega, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xlt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Finset.mem_filter, mem_QSet] at hq
      have hcast : ((a - b : ℕ) : ℤ) + (b : ℤ) = (a : ℤ) := by omega
      dsimp only
      rw [hcast]
  have hPairD : ∑ q ∈ Agt, f ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ) =
      ∑ q ∈ Xlt, f (q.1 : ℤ) (-(q.2.1 : ℤ)) := by
    refine Finset.sum_nbij'
      (fun q => (q.1 - q.2.1, q.2.1, q.2.2.1, q.2.2.1 + q.2.2.2))
      (fun q => (q.1 + q.2.1, q.2.1, q.2.2.1, q.2.2.2 - q.2.2.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Xlt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hab : a - b + b = a := by omega
      have hnew : (a - b) * x + b * (x + y) = n := by
        calc (a - b) * x + b * (x + y) = (a - b + b) * x + b * y := by ring
          _ = a * x + b * y := by rw [hab]
          _ = n := hsum
      exact ⟨⟨by omega, hb, hx, by omega, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Xlt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hxy : y - x + x = y := by omega
      have hnew : (a + b) * x + b * (y - x) = n := by
        calc (a + b) * x + b * (y - x) = a * x + b * (y - x + x) := by ring
          _ = a * x + b * y := by rw [hxy]
          _ = n := hsum
      exact ⟨⟨by omega, hb, hx, by omega, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xlt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Finset.mem_filter, mem_QSet] at hq
      dsimp only
      rw [← hf ((a - b : ℕ) : ℤ) (-(b : ℤ))]
      have hcast : -((a - b : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by omega
      rw [hcast, neg_neg]
  -- Off-diagonal bijection 2: Alt ≃ Xgt via (a, b, x, y) ↦ (a, b - a, x + y, y)
  have hPairB : ∑ q ∈ Alt, f (q.1 : ℤ) (q.2.1 : ℤ) =
      ∑ q ∈ Xgt, f (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ)) := by
    refine Finset.sum_nbij'
      (fun q => (q.1, q.2.1 - q.1, q.2.2.1 + q.2.2.2, q.2.2.2))
      (fun q => (q.1, q.1 + q.2.1, q.2.2.1 - q.2.2.2, q.2.2.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Xgt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hba : b - a + a = b := by omega
      have hnew : a * (x + y) + (b - a) * y = n := by
        calc a * (x + y) + (b - a) * y = a * x + (b - a + a) * y := by ring
          _ = a * x + b * y := by rw [hba]
          _ = n := hsum
      exact ⟨⟨ha, by omega, by omega, hy, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Xgt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hxy : x - y + y = x := by omega
      have hnew : a * (x - y) + (a + b) * y = n := by
        calc a * (x - y) + (a + b) * y = a * (x - y + y) + b * y := by ring
          _ = a * x + b * y := by rw [hxy]
          _ = n := hsum
      exact ⟨⟨ha, by omega, by omega, hy, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xgt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Finset.mem_filter, mem_QSet] at hq
      have hcast : (a : ℤ) + ((b - a : ℕ) : ℤ) = (b : ℤ) := by omega
      dsimp only
      rw [hcast]
  have hPairC : ∑ q ∈ Alt, f (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ)) =
      ∑ q ∈ Xgt, f (q.1 : ℤ) (-(q.2.1 : ℤ)) := by
    refine Finset.sum_nbij'
      (fun q => (q.1, q.2.1 - q.1, q.2.2.1 + q.2.2.2, q.2.2.2))
      (fun q => (q.1, q.1 + q.2.1, q.2.2.1 - q.2.2.2, q.2.2.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Xgt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hba : b - a + a = b := by omega
      have hnew : a * (x + y) + (b - a) * y = n := by
        calc a * (x + y) + (b - a) * y = a * x + (b - a + a) * y := by ring
          _ = a * x + b * y := by rw [hba]
          _ = n := hsum
      exact ⟨⟨ha, by omega, by omega, hy, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Xgt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hxy : x - y + y = x := by omega
      have hnew : a * (x - y) + (a + b) * y = n := by
        calc a * (x - y) + (a + b) * y = a * (x - y + y) + b * y := by ring
          _ = a * x + b * y := by rw [hxy]
          _ = n := hsum
      exact ⟨⟨ha, by omega, by omega, hy, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xgt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Finset.mem_filter, mem_QSet] at hq
      have hcast : -((b - a : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
      dsimp only
      rw [hcast]
  -- Off-diagonal bijection 3: Agt ≃ Xgt via (a, b, x, y) ↦ (b, a - b, x + y, x)
  have hPairE : ∑ q ∈ Agt, f (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ)) =
      ∑ q ∈ Xgt, f ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ) := by
    refine Finset.sum_nbij'
      (fun q => (q.2.1, q.1 - q.2.1, q.2.2.1 + q.2.2.2, q.2.2.1))
      (fun q => (q.1 + q.2.1, q.1, q.2.2.2, q.2.2.1 - q.2.2.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Xgt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hab : a - b + b = a := by omega
      have hnew : b * (x + y) + (a - b) * x = n := by
        calc b * (x + y) + (a - b) * x = (a - b + b) * x + b * y := by ring
          _ = a * x + b * y := by rw [hab]
          _ = n := hsum
      exact ⟨⟨hb, by omega, by omega, hx, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Xgt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hxy : x - y + y = x := by omega
      have hnew : (a + b) * y + a * (x - y) = n := by
        calc (a + b) * y + a * (x - y) = a * (x - y + y) + b * y := by ring
          _ = a * x + b * y := by rw [hxy]
          _ = n := hsum
      exact ⟨⟨by omega, ha, hy, by omega, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xgt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Agt, Finset.mem_filter, mem_QSet] at hq
      have h1 : (b : ℤ) + ((a - b : ℕ) : ℤ) = (a : ℤ) := by omega
      have h2 : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
      dsimp only
      rw [h1, h2]
  -- Off-diagonal bijection 4: Alt ≃ Xlt via (a, b, x, y) ↦ (b - a, a, y, x + y)
  have hPairF : ∑ q ∈ Alt, f ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ) =
      ∑ q ∈ Xlt, f (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ)) := by
    refine Finset.sum_nbij'
      (fun q => (q.2.1 - q.1, q.1, q.2.2.2, q.2.2.1 + q.2.2.2))
      (fun q => (q.2.1, q.1 + q.2.1, q.2.2.2 - q.2.2.1, q.2.2.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Xlt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hba : b - a + a = b := by omega
      have hnew : (b - a) * y + a * (x + y) = n := by
        calc (b - a) * y + a * (x + y) = a * x + (b - a + a) * y := by ring
          _ = a * x + b * y := by rw [hba]
          _ = n := hsum
      exact ⟨⟨by omega, ha, hy, by omega, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Xlt, Finset.mem_filter, mem_QSet] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, hlt⟩
      have hxy : y - x + x = y := by omega
      have hnew : b * (y - x) + (a + b) * x = n := by
        calc b * (y - x) + (a + b) * x = a * x + b * (y - x + x) := by ring
          _ = a * x + b * y := by rw [hxy]
          _ = n := hsum
      exact ⟨⟨hb, by omega, by omega, hx, hnew⟩, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xlt, Finset.mem_filter, mem_QSet] at hq
      simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Alt, Finset.mem_filter, mem_QSet] at hq
      have h1 : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by omega
      dsimp only
      rw [h1, sub_add_cancel]
  -- Diagonal reindexings: Aeq and Xeq onto n.divisors.sigma (fun d => Finset.Ico 1 d)
  have hDiagA : ∑ q ∈ Aeq,
        (f (q.1 : ℤ) (q.2.1 : ℤ) + f (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
          + f ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)) =
      ∑ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
        (f 0 ((n / d : ℕ) : ℤ) + f ((n / d : ℕ) : ℤ) 0
          + f ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun q => ⟨q.2.2.1 + q.2.2.2, q.2.2.1⟩)
      (fun p => (n / p.1, n / p.1, p.2, p.1 - p.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Aeq, Finset.mem_filter, mem_QSet, Finset.mem_sigma,
        Nat.mem_divisors, Finset.mem_Ico] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, heq⟩
      subst heq
      have hmul : (x + y) * a = n := by
        rw [add_mul, mul_comm x a, mul_comm y a]; exact hsum
      exact ⟨⟨⟨a, hmul.symm⟩, by omega⟩, hx, by omega⟩
    · rintro ⟨d, r⟩ hp
      simp only [Aeq, Finset.mem_filter, mem_QSet, Finset.mem_sigma,
        Nat.mem_divisors, Finset.mem_Ico] at hp ⊢
      rcases hp with ⟨⟨hdvd, _⟩, hr1, hrd⟩
      have hmd : n / d * d = n := Nat.div_mul_cancel hdvd
      have hm1 : 1 ≤ n / d := by
        rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
        · rw [h0, zero_mul] at hmd; omega
        · exact hpos
      have hrsub : r + (d - r) = d := by omega
      have hnew : n / d * r + n / d * (d - r) = n := by
        calc n / d * r + n / d * (d - r) = n / d * (r + (d - r)) := by ring
          _ = n / d * d := by rw [hrsub]
          _ = n := hmd
      exact ⟨⟨hm1, hm1, hr1, by omega, hnew⟩, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Aeq, Finset.mem_filter, mem_QSet] at hq
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, heq⟩
      subst heq
      have hdiv : n / (x + y) = a := by
        have : n = (x + y) * a := by
          rw [add_mul, mul_comm x a, mul_comm y a]; exact hsum.symm
        rw [this, Nat.mul_div_cancel_left a (by omega)]
      simp only [Prod.mk.injEq]
      exact ⟨hdiv, hdiv, trivial, by omega⟩
    · rintro ⟨d, r⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico] at hp
      have hsum : r + (d - r) = d := by omega
      exact Sigma.ext hsum HEq.rfl
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Aeq, Finset.mem_filter, mem_QSet] at hq
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, heq⟩
      subst heq
      have hdiv : n / (x + y) = a := by
        have : n = (x + y) * a := by
          rw [add_mul, mul_comm x a, mul_comm y a]; exact hsum.symm
        rw [this, Nat.mul_div_cancel_left a (by omega)]
      dsimp only
      rw [hdiv, sub_self]
      ring
  have hDiagX1 : ∑ q ∈ Xeq,
        (f (q.1 : ℤ) (-(q.2.1 : ℤ)) + f (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))) =
      ∑ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
        (f (r : ℤ) ((r : ℤ) - (d : ℤ)) + f (r : ℤ) (d : ℤ)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun q => ⟨q.1 + q.2.1, q.1⟩)
      (fun p => (p.2, p.1 - p.2, n / p.1, n / p.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xeq, Finset.mem_filter, mem_QSet, Finset.mem_sigma,
        Nat.mem_divisors, Finset.mem_Ico] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, heq⟩
      subst heq
      have hmul : (a + b) * x = n := by rw [add_mul]; exact hsum
      exact ⟨⟨⟨x, hmul.symm⟩, by omega⟩, ha, by omega⟩
    · rintro ⟨d, r⟩ hp
      simp only [Xeq, Finset.mem_filter, mem_QSet, Finset.mem_sigma,
        Nat.mem_divisors, Finset.mem_Ico] at hp ⊢
      rcases hp with ⟨⟨hdvd, _⟩, hr1, hrd⟩
      have hmd : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ n / d := by
        rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
        · rw [h0, mul_zero] at hmd; omega
        · exact hpos
      have hrsub : r + (d - r) = d := by omega
      have hnew : r * (n / d) + (d - r) * (n / d) = n := by
        calc r * (n / d) + (d - r) * (n / d) = (r + (d - r)) * (n / d) := by ring
          _ = d * (n / d) := by rw [hrsub]
          _ = n := hmd
      exact ⟨⟨hr1, by omega, hm1, hm1, hnew⟩, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xeq, Finset.mem_filter, mem_QSet] at hq
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, heq⟩
      subst heq
      have hdiv : n / (a + b) = x := by
        have : n = (a + b) * x := by rw [add_mul]; exact hsum.symm
        rw [this, Nat.mul_div_cancel_left x (by omega)]
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, hdiv, hdiv⟩
    · rintro ⟨d, r⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico] at hp
      have hsum : r + (d - r) = d := by omega
      exact Sigma.ext hsum HEq.rfl
    · rintro ⟨a, b, x, y⟩ _
      dsimp only
      have h1 : (a : ℤ) - ((a + b : ℕ) : ℤ) = -(b : ℤ) := by omega
      have h2 : ((a + b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) := by omega
      rw [h1, h2]
  have hDiagX2 : ∑ q ∈ Xeq, f ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ) =
      ∑ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d, f (d : ℤ) (r : ℤ) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun q => ⟨q.1 + q.2.1, q.2.1⟩)
      (fun p => (p.1 - p.2, p.2, n / p.1, n / p.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xeq, Finset.mem_filter, mem_QSet, Finset.mem_sigma,
        Nat.mem_divisors, Finset.mem_Ico] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, heq⟩
      subst heq
      have hmul : (a + b) * x = n := by rw [add_mul]; exact hsum
      exact ⟨⟨⟨x, hmul.symm⟩, by omega⟩, hb, by omega⟩
    · rintro ⟨d, r⟩ hp
      simp only [Xeq, Finset.mem_filter, mem_QSet, Finset.mem_sigma,
        Nat.mem_divisors, Finset.mem_Ico] at hp ⊢
      rcases hp with ⟨⟨hdvd, _⟩, hr1, hrd⟩
      have hmd : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ n / d := by
        rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
        · rw [h0, mul_zero] at hmd; omega
        · exact hpos
      have hrsub : (d - r) + r = d := by omega
      have hnew : (d - r) * (n / d) + r * (n / d) = n := by
        calc (d - r) * (n / d) + r * (n / d) = ((d - r) + r) * (n / d) := by ring
          _ = d * (n / d) := by rw [hrsub]
          _ = n := hmd
      exact ⟨⟨by omega, hr1, hm1, hm1, hnew⟩, trivial⟩
    · rintro ⟨a, b, x, y⟩ hq
      simp only [Xeq, Finset.mem_filter, mem_QSet] at hq
      rcases hq with ⟨⟨ha, hb, hx, hy, hsum⟩, heq⟩
      subst heq
      have hdiv : n / (a + b) = x := by
        have : n = (a + b) * x := by rw [add_mul]; exact hsum.symm
        rw [this, Nat.mul_div_cancel_left x (by omega)]
      simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, hdiv, hdiv⟩
    · rintro ⟨d, r⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico] at hp
      have hsum : (d - r) + r = d := by omega
      exact Sigma.ext hsum HEq.rfl
    · rintro ⟨a, b, x, y⟩ _
      dsimp only
      have h1 : ((a + b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) := by omega
      rw [h1]
  -- Assemble all 6 terms and cancel all 6 off-diagonal pairs
  have hS1 := sum_trichotomy (QSet n) (fun q => q.1) (fun q => q.2.1)
    (fun q => f (q.1 : ℤ) (q.2.1 : ℤ))
  have hS2 := sum_trichotomy (QSet n) (fun q => q.2.2.1) (fun q => q.2.2.2)
    (fun q => f (q.1 : ℤ) (-(q.2.1 : ℤ)))
  have hS3 := sum_trichotomy (QSet n) (fun q => q.1) (fun q => q.2.1)
    (fun q => f (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ)))
  have hS4 := sum_trichotomy (QSet n) (fun q => q.2.2.1) (fun q => q.2.2.2)
    (fun q => f (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ)))
  have hS5 := sum_trichotomy (QSet n) (fun q => q.1) (fun q => q.2.1)
    (fun q => f ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ))
  have hS6 := sum_trichotomy (QSet n) (fun q => q.2.2.1) (fun q => q.2.2.2)
    (fun q => f ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hDiagA hDiagX1 ⊢
  dsimp only [Agt, Alt, Aeq, Xgt, Xlt, Xeq] at hPairA hPairB hPairC hPairD hPairE hPairF hDiagA hDiagX1 hDiagX2
  rw [hS1, hS2, hS3, hS4, hS5, hS6]
  linarith [hPairA, hPairB, hPairC, hPairD, hPairE, hPairF, hDiagA, hDiagX1, hDiagX2]

/-! ### Section 3: Formal operator `Dq`, `e2Series`, and the four convolution identities -/

noncomputable def e2Series : QSeries :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * divisorPowerSum 1 n

noncomputable def Dq (f : QSeries) : QSeries :=
  PowerSeries.X * PowerSeries.derivative ℚ f

lemma coeff_Dq (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (Dq f) = (n : ℚ) * PowerSeries.coeff n f := by
  cases n with
  | zero =>
    rw [Dq, PowerSeries.coeff_zero_X_mul]
    simp
  | succ m =>
    rw [Dq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

lemma coeff_ofNat_mul (k n : ℕ) [n.AtLeastTwo] (f : QSeries) :
    PowerSeries.coeff k (OfNat.ofNat n * f) = OfNat.ofNat n * PowerSeries.coeff k f := by
  rw [← map_ofNat (PowerSeries.C : ℚ →+* QSeries) n, PowerSeries.coeff_C_mul]

lemma coeff_zero_mul (f g : QSeries) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

lemma coeff_one_mul (f g : QSeries) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := 0),
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

lemma Dq_add (f g : QSeries) : Dq (f + g) = Dq f + Dq g := by
  ext n; simp only [map_add, coeff_Dq]; ring

lemma Dq_sub (f g : QSeries) : Dq (f - g) = Dq f - Dq g := by
  ext n; simp only [map_sub, coeff_Dq]; ring

lemma Dq_neg (f : QSeries) : Dq (-f) = -Dq f := by
  ext n; simp only [map_neg, coeff_Dq]; ring

lemma Dq_C_mul (c : ℚ) (f : QSeries) :
    Dq (PowerSeries.C c * f) = PowerSeries.C c * Dq f := by
  ext n; simp only [PowerSeries.coeff_C_mul, coeff_Dq]; ring

lemma Dq_ofNat_mul (n : ℕ) [n.AtLeastTwo] (f : QSeries) :
    Dq (OfNat.ofNat n * f) = OfNat.ofNat n * Dq f := by
  ext k; rw [coeff_Dq, coeff_ofNat_mul, coeff_ofNat_mul, coeff_Dq]; ring

lemma Dq_one : Dq 1 = 0 := by
  ext n
  rw [coeff_Dq, map_zero, PowerSeries.coeff_one]
  split_ifs with h <;> simp [h]

lemma Dq_X : Dq PowerSeries.X = PowerSeries.X := by
  simp [Dq]

lemma Dq_X_pow (m : ℕ) :
    Dq ((PowerSeries.X : QSeries) ^ m) = PowerSeries.C (m : ℚ) * PowerSeries.X ^ m := by
  ext n
  rw [coeff_Dq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h <;> simp [h]

lemma Dq_mul (f g : QSeries) : Dq (f * g) = Dq f * g + f * Dq g := by
  simp only [Dq, Derivation.leibniz, smul_eq_mul]
  ring

lemma Dq_sq (f : QSeries) : Dq (f ^ 2) = 2 * f * Dq f := by
  rw [pow_two, Dq_mul]
  ring

lemma Dq_cube (f : QSeries) : Dq (f ^ 3) = 3 * f ^ 2 * Dq f := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Dq_mul, Dq_sq]
  ring

lemma Dq_pow (f : QSeries) (k : ℕ) :
    Dq (f ^ k) = PowerSeries.C (k : ℚ) * f ^ (k - 1) * Dq f := by
  simp only [Dq, PowerSeries.derivative_pow]
  rw [← map_natCast (PowerSeries.C : ℚ →+* QSeries) k]
  ring

lemma Dq_inv (f : QSeries) : Dq (f⁻¹) = -(f⁻¹) ^ 2 * Dq f := by
  simp only [Dq, PowerSeries.derivative_inv']
  ring

lemma Dq_subst {f g : QSeries} (hg : PowerSeries.HasSubst g) :
    Dq (f.subst g) = (PowerSeries.derivative ℚ f).subst g * Dq g := by
  simp only [Dq, PowerSeries.derivative_subst hg]
  ring

lemma Dq_subst_X_sq (f : QSeries) :
    Dq (f.subst ((PowerSeries.X : QSeries) ^ 2)) =
      2 * (Dq f).subst ((PowerSeries.X : QSeries) ^ 2) := by
  ext n
  rw [coeff_Dq, coeff_ofNat_mul,
    PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0),
    PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · rw [coeff_Dq]
    have h2 : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by
      have : 2 * (n / 2) = n := Nat.mul_div_cancel' h
      exact_mod_cast this
    linear_combination -PowerSeries.coeff (n / 2) f * h2
  · ring

lemma subst_one {a : QSeries} (ha : PowerSeries.HasSubst a) :
    (1 : QSeries).subst a = 1 := by
  change PowerSeries.subst a 1 = 1
  rw [← PowerSeries.coe_substAlgHom ha, map_one]

lemma subst_ofNat {a : QSeries} (ha : PowerSeries.HasSubst a) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QSeries).subst a = OfNat.ofNat n := by
  change PowerSeries.subst a (OfNat.ofNat n) = OfNat.ofNat n
  rw [← PowerSeries.coe_substAlgHom ha, map_ofNat]

lemma subst_prod {ι : Type*} {a : QSeries} (ha : PowerSeries.HasSubst a)
    (s : Finset ι) (g : ι → QSeries) :
    (∏ i ∈ s, g i).subst a = ∏ i ∈ s, (g i).subst a := by
  change PowerSeries.subst a (∏ i ∈ s, g i) = ∏ i ∈ s, PowerSeries.subst a (g i)
  simp_rw [← PowerSeries.coe_substAlgHom ha]
  exact map_prod (PowerSeries.substAlgHom ha) g s

lemma constantCoeff_subst_of_zero {a f : QSeries}
    (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (f.subst a) = PowerSeries.constantCoeff f := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst hs f, finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    rw [map_pow, ← PowerSeries.constantCoeff_eq, ha, zero_pow hd, smul_zero]

lemma coeff_mul_of_pos (f g : QSeries) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff n g +
      PowerSeries.coeff n f * PowerSeries.coeff 0 g +
      ∑ k ∈ Finset.Ico 1 n, PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  rw [Finset.sum_range_succ, Nat.sub_self]
  cases n with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hshift : ∑ k ∈ Finset.range m,
          PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) g =
        ∑ k ∈ Finset.Ico 1 (m + 1),
          PowerSeries.coeff k f * PowerSeries.coeff (m + 1 - k) g := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_range, Finset.mem_Ico] at ha ⊢; omega
      · intro b hb; simp only [Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega
      · intro a _; omega
      · intro b hb; simp only [Finset.mem_Ico] at hb; omega
      · intro a _; rfl
    rw [hshift]
    ring

lemma coeff_mul_of_lt_zero {f g : QSeries} {n : ℕ}
    (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff n g := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_single (0, n) ?_ ?_
  · intro p hp hne
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hlt : p.2 < n := by
      rcases p with ⟨a, b⟩
      simp only [ne_eq, Prod.mk.injEq] at hne
      dsimp only at hsum ⊢
      omega
    rw [hg p.2 hlt, mul_zero]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))).elim

lemma coeff_mul_eq_zero_of_const_zero {f g : QSeries} {n : ℕ}
    (hf0 : PowerSeries.coeff 0 f = 0) (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * g) = 0 := by
  rw [coeff_mul_of_lt_zero hg, hf0, zero_mul]

lemma coeff_e2Series (n : ℕ) :
    PowerSeries.coeff n e2Series = if n = 0 then 1 else -24 * divisorPowerSum 1 n := by
  simp [e2Series]

lemma coeff_eisensteinFour (n : ℕ) :
    PowerSeries.coeff n eisensteinFour = if n = 0 then 1 else 240 * divisorPowerSum 3 n := by
  simp [eisensteinFour]

lemma coeff_eisensteinSix (n : ℕ) :
    PowerSeries.coeff n eisensteinSix = if n = 0 then 1 else -504 * divisorPowerSum 5 n := by
  simp [eisensteinSix]

lemma coeff_phiZero_odd (n : ℕ) :
    PowerSeries.coeff n phiZero = if n = 0 then 1 else 24 * divisorOddSum n := by
  simp only [phiZero, PowerSeries.coeff_mk]
  by_cases h : n = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, divisorOddSum_eq]

lemma phiZero_eq_e2 :
    phiZero = 2 * e2Series.subst ((PowerSeries.X : QSeries) ^ 2) - e2Series := by
  ext n
  rw [map_sub, coeff_ofNat_mul,
    PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, phiZero, e2Series, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp only [if_pos (dvd_zero 2), Nat.zero_div]
    norm_num
  | succ m =>
    have hne : m + 1 ≠ 0 := by omega
    simp only [if_neg hne]
    by_cases h2 : 2 ∣ m + 1
    · have hmod : (m + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
      have hdiv : (m + 1) / 2 ≠ 0 := by omega
      rw [if_pos hmod, if_pos h2, if_neg hdiv]
      ring
    · have hmod : (m + 1) % 2 ≠ 0 := by omega
      rw [if_neg hmod, if_neg h2]
      ring

lemma ramanujan_E2 : 12 * Dq e2Series = e2Series ^ 2 - eisensteinFour := by
  ext n
  cases n with
  | zero =>
    rw [coeff_ofNat_mul, coeff_Dq, map_sub, pow_two, coeff_zero_mul]
    simp [coeff_e2Series, coeff_eisensteinFour]
  | succ m =>
    set n := m + 1
    have hn : 0 < n := Nat.succ_pos m
    have hne : n ≠ 0 := hn.ne'
    let f1 : ℤ → ℤ → ℚ := fun a b => (a : ℚ) * (b : ℚ)
    have hmaster := hosw_master f1 (fun a b => by dsimp [f1]; push_cast; ring) n hn
    have hlhs : ∑ q ∈ QSet n,
          (f1 (q.1 : ℤ) (q.2.1 : ℤ)
            - f1 (q.1 : ℤ) (-(q.2.1 : ℤ))
            + f1 (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
            - f1 (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
            + f1 ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
            - f1 ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
        -2 * ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 1 (n - k) := by
      have hterm : ∀ q ∈ QSet n,
          (f1 (q.1 : ℤ) (q.2.1 : ℤ)
            - f1 (q.1 : ℤ) (-(q.2.1 : ℤ))
            + f1 (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
            - f1 (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
            + f1 ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
            - f1 ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
          -2 * ((q.1 : ℚ) * (q.2.1 : ℚ)) := fun q _ => by dsimp [f1]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_QSet_mul (fun a => (a : ℚ)) (fun b => (b : ℚ)) n]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [divisorPowerSum]
    have hrhs : ∑ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
          (f1 0 ((n / d : ℕ) : ℤ)
            + f1 ((n / d : ℕ) : ℤ) 0
            + f1 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
            - f1 (r : ℤ) ((r : ℤ) - (d : ℤ))
            - f1 (r : ℤ) (d : ℤ)
            - f1 (d : ℤ) (r : ℤ)) =
        ((6 * (n : ℚ) - 1) * divisorPowerSum 1 n - 5 * divisorPowerSum 3 n) / 6 := by
      have hinner : ∀ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
            (f1 0 ((n / d : ℕ) : ℤ)
              + f1 ((n / d : ℕ) : ℤ) 0
              + f1 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
              - f1 (r : ℤ) ((r : ℤ) - (d : ℤ))
              - f1 (r : ℤ) (d : ℤ)
              - f1 (d : ℤ) (r : ℤ)) =
          (n : ℚ) * ((n / d : ℕ) : ℚ) - ((n / d : ℕ) : ℚ) ^ 2
            - (5 * (d : ℚ) ^ 3 - 6 * (d : ℚ) ^ 2 + (d : ℚ)) / 6 := by
        intro d hd
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hn
        have hdm : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        have hstep : ∑ r ∈ Finset.Ico 1 d,
              (f1 0 ((n / d : ℕ) : ℤ)
                + f1 ((n / d : ℕ) : ℤ) 0
                + f1 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
                - f1 (r : ℤ) ((r : ℤ) - (d : ℤ))
                - f1 (r : ℤ) (d : ℤ)
                - f1 (d : ℤ) (r : ℤ)) =
            ∑ r ∈ Finset.Ico 1 d,
              (((n / d : ℕ) : ℚ) ^ 2 - (r : ℚ) ^ 2 - (d : ℚ) * (r : ℚ)) :=
          Finset.sum_congr rfl fun r _ => by
            dsimp only [f1]; simp only [Int.cast_natCast, Int.cast_sub, Int.cast_zero]; ring
        rw [hstep]
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
        simp only [← Finset.mul_sum]
        rw [sum_Ico_pow2, sum_Ico_pow1]
        linear_combination ((n / d : ℕ) : ℚ) * hdm
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdiv1 := sum_divisors_div_self n (fun d => (d : ℚ))
      have hdiv2 := sum_divisors_div_self n (fun d => (d : ℚ) ^ 2)
      have hpoly : ∑ d ∈ n.divisors, (5 * (d : ℚ) ^ 3 - 6 * (d : ℚ) ^ 2 + (d : ℚ)) / 6 =
          (5 * divisorPowerSum 3 n - 6 * (∑ d ∈ n.divisors, (d : ℚ) ^ 2)
            + divisorPowerSum 1 n) / 6 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        simp [divisorPowerSum]
      have hdp1 : ∑ d ∈ n.divisors, (d : ℚ) = divisorPowerSum 1 n := by
        simp [divisorPowerSum]
      rw [hdiv1, hdiv2, hpoly, hdp1]
      ring
    have hconv : -2 * ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 1 (n - k) =
        ((6 * (n : ℚ) - 1) * divisorPowerSum 1 n - 5 * divisorPowerSum 3 n) / 6 :=
      hlhs.symm.trans (hmaster.trans hrhs)
    rw [coeff_ofNat_mul, coeff_Dq, map_sub, pow_two, coeff_mul_of_pos e2Series e2Series hn]
    have hsum_e2 : ∑ k ∈ Finset.Ico 1 n,
          PowerSeries.coeff k e2Series * PowerSeries.coeff (n - k) e2Series =
        576 * ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 1 (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [coeff_e2Series, coeff_e2Series, if_neg (by omega), if_neg (by omega)]
      ring
    rw [hsum_e2, coeff_e2Series 0, if_pos rfl, coeff_e2Series n, if_neg hne,
      coeff_eisensteinFour n, if_neg hne]
    linear_combination 288 * hconv

lemma ramanujan_E4 :
    3 * Dq eisensteinFour = e2Series * eisensteinFour - eisensteinSix := by
  ext n
  cases n with
  | zero =>
    rw [coeff_ofNat_mul, coeff_Dq, map_sub, coeff_zero_mul]
    simp [coeff_e2Series, coeff_eisensteinFour, coeff_eisensteinSix]
  | succ m =>
    set n := m + 1
    have hn : 0 < n := Nat.succ_pos m
    have hne : n ≠ 0 := hn.ne'
    let f2 : ℤ → ℤ → ℚ := fun a b => (a : ℚ) ^ 2 * (b : ℚ) ^ 2
    have hmaster := hosw_master f2 (fun a b => by dsimp [f2]; push_cast; ring) n hn
    have hlhs : ∑ q ∈ QSet n,
          (f2 (q.1 : ℤ) (q.2.1 : ℤ)
            - f2 (q.1 : ℤ) (-(q.2.1 : ℤ))
            + f2 (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
            - f2 (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
            + f2 ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
            - f2 ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
        -8 * ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 3 (n - k) := by
      have hterm : ∀ q ∈ QSet n,
          (f2 (q.1 : ℤ) (q.2.1 : ℤ)
            - f2 (q.1 : ℤ) (-(q.2.1 : ℤ))
            + f2 (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
            - f2 (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
            + f2 ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
            - f2 ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
          -4 * ((q.1 : ℚ) * (q.2.1 : ℚ) ^ 3) + -4 * ((q.1 : ℚ) ^ 3 * (q.2.1 : ℚ)) :=
        fun q _ => by dsimp [f2]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_QSet_swap n (fun a b => (a : ℚ) ^ 3 * (b : ℚ))]
      have hsym : ∑ q ∈ QSet n, (q.2.1 : ℚ) ^ 3 * (q.1 : ℚ) =
          ∑ q ∈ QSet n, (q.1 : ℚ) * (q.2.1 : ℚ) ^ 3 :=
        Finset.sum_congr rfl fun q _ => mul_comm _ _
      rw [hsym, ← add_mul, show (-4 : ℚ) + -4 = -8 by norm_num,
        sum_QSet_mul (fun a => (a : ℚ)) (fun b => (b : ℚ) ^ 3) n]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [divisorPowerSum]
    have hrhs : ∑ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
          (f2 0 ((n / d : ℕ) : ℤ)
            + f2 ((n / d : ℕ) : ℤ) 0
            + f2 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
            - f2 (r : ℤ) ((r : ℤ) - (d : ℤ))
            - f2 (r : ℤ) (d : ℤ)
            - f2 (d : ℤ) (r : ℤ)) =
        (30 * (n : ℚ) * divisorPowerSum 3 n - 21 * divisorPowerSum 5 n
          - 10 * divisorPowerSum 3 n + divisorPowerSum 1 n) / 30 := by
      have hinner : ∀ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
            (f2 0 ((n / d : ℕ) : ℤ)
              + f2 ((n / d : ℕ) : ℤ) 0
              + f2 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
              - f2 (r : ℤ) ((r : ℤ) - (d : ℤ))
              - f2 (r : ℤ) (d : ℤ)
              - f2 (d : ℤ) (r : ℤ)) =
          (n : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 - ((n / d : ℕ) : ℚ) ^ 4
            - (21 * (d : ℚ) ^ 5 - 30 * (d : ℚ) ^ 4 + 10 * (d : ℚ) ^ 3 - (d : ℚ)) / 30 := by
        intro d hd
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hn
        have hdm : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        have hstep : ∑ r ∈ Finset.Ico 1 d,
              (f2 0 ((n / d : ℕ) : ℤ)
                + f2 ((n / d : ℕ) : ℤ) 0
                + f2 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
                - f2 (r : ℤ) ((r : ℤ) - (d : ℤ))
                - f2 (r : ℤ) (d : ℤ)
                - f2 (d : ℤ) (r : ℤ)) =
            ∑ r ∈ Finset.Ico 1 d,
              (((n / d : ℕ) : ℚ) ^ 4 - (r : ℚ) ^ 4
                + 2 * (d : ℚ) * (r : ℚ) ^ 3 - 3 * (d : ℚ) ^ 2 * (r : ℚ) ^ 2) :=
          Finset.sum_congr rfl fun r _ => by
            dsimp only [f2]; simp only [Int.cast_natCast, Int.cast_sub, Int.cast_zero]; ring
        rw [hstep]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
        simp only [← Finset.mul_sum]
        rw [sum_Ico_pow4, sum_Ico_pow3, sum_Ico_pow2]
        linear_combination ((n / d : ℕ) : ℚ) ^ 3 * hdm
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdiv3 := sum_divisors_div_self n (fun d => (d : ℚ) ^ 3)
      have hdiv4 := sum_divisors_div_self n (fun d => (d : ℚ) ^ 4)
      have hpoly : ∑ d ∈ n.divisors,
            (21 * (d : ℚ) ^ 5 - 30 * (d : ℚ) ^ 4 + 10 * (d : ℚ) ^ 3 - (d : ℚ)) / 30 =
          (21 * divisorPowerSum 5 n - 30 * (∑ d ∈ n.divisors, (d : ℚ) ^ 4)
            + 10 * divisorPowerSum 3 n - divisorPowerSum 1 n) / 30 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        simp [divisorPowerSum]
      have hdp3 : ∑ d ∈ n.divisors, (d : ℚ) ^ 3 = divisorPowerSum 3 n := rfl
      rw [hdiv3, hdiv4, hpoly, hdp3]
      ring
    have hconv : -8 * ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 3 (n - k) =
        (30 * (n : ℚ) * divisorPowerSum 3 n - 21 * divisorPowerSum 5 n
          - 10 * divisorPowerSum 3 n + divisorPowerSum 1 n) / 30 :=
      hlhs.symm.trans (hmaster.trans hrhs)
    rw [coeff_ofNat_mul, coeff_Dq, map_sub, coeff_mul_of_pos e2Series eisensteinFour hn]
    have hsum_prod : ∑ k ∈ Finset.Ico 1 n,
          PowerSeries.coeff k e2Series * PowerSeries.coeff (n - k) eisensteinFour =
        -5760 * ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 3 (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [coeff_e2Series, coeff_eisensteinFour, if_neg (by omega), if_neg (by omega)]
      ring
    rw [hsum_prod, coeff_e2Series 0, if_pos rfl, coeff_e2Series n, if_neg hne,
      coeff_eisensteinFour 0, if_pos rfl, coeff_eisensteinFour n, if_neg hne,
      coeff_eisensteinSix n, if_neg hne]
    linear_combination -720 * hconv

lemma ramanujan_E6 :
    2 * Dq eisensteinSix = e2Series * eisensteinSix - eisensteinFour ^ 2 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_ofNat_mul, coeff_Dq, map_sub, pow_two, coeff_zero_mul, coeff_zero_mul]
    simp [coeff_e2Series, coeff_eisensteinFour, coeff_eisensteinSix]
  | succ m =>
    set n := m + 1
    have hn : 0 < n := Nat.succ_pos m
    have hne : n ≠ 0 := hn.ne'
    let f3 : ℤ → ℤ → ℚ := fun a b =>
      -76 * (a : ℚ) ^ 3 * (b : ℚ) ^ 3 + 69 * (a : ℚ) ^ 4 * (b : ℚ) ^ 2
    have hmaster := hosw_master f3 (fun a b => by dsimp [f3]; push_cast; ring) n hn
    have hlhs : ∑ q ∈ QSet n,
          (f3 (q.1 : ℤ) (q.2.1 : ℤ)
            - f3 (q.1 : ℤ) (-(q.2.1 : ℤ))
            + f3 (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
            - f3 (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
            + f3 ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
            - f3 ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
        84 * (∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 5 (n - k))
          - 400 * (∑ k ∈ Finset.Ico 1 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k)) := by
      have hterm : ∀ q ∈ QSet n,
          (f3 (q.1 : ℤ) (q.2.1 : ℤ)
            - f3 (q.1 : ℤ) (-(q.2.1 : ℤ))
            + f3 (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
            - f3 (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
            + f3 ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
            - f3 ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
          -96 * ((q.1 : ℚ) * (q.2.1 : ℚ) ^ 5)
            + 180 * ((q.1 : ℚ) ^ 5 * (q.2.1 : ℚ))
            - 400 * ((q.1 : ℚ) ^ 3 * (q.2.1 : ℚ) ^ 3) :=
        fun q _ => by dsimp [f3]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_QSet_swap n (fun a b => (a : ℚ) ^ 5 * (b : ℚ))]
      have hsym : ∑ q ∈ QSet n, (q.2.1 : ℚ) ^ 5 * (q.1 : ℚ) =
          ∑ q ∈ QSet n, (q.1 : ℚ) * (q.2.1 : ℚ) ^ 5 :=
        Finset.sum_congr rfl fun q _ => mul_comm _ _
      rw [hsym, sum_QSet_mul (fun a => (a : ℚ)) (fun b => (b : ℚ) ^ 5) n,
        sum_QSet_mul (fun a => (a : ℚ) ^ 3) (fun b => (b : ℚ) ^ 3) n]
      have h15 : ∑ k ∈ Finset.Ico 1 n,
            (∑ a ∈ k.divisors, (a : ℚ)) * (∑ b ∈ (n - k).divisors, (b : ℚ) ^ 5) =
          ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 5 (n - k) :=
        Finset.sum_congr rfl fun k _ => by simp [divisorPowerSum]
      have h33 : ∑ k ∈ Finset.Ico 1 n,
            (∑ a ∈ k.divisors, (a : ℚ) ^ 3) * (∑ b ∈ (n - k).divisors, (b : ℚ) ^ 3) =
          ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k) :=
        Finset.sum_congr rfl fun k _ => by simp [divisorPowerSum]
      rw [h15, h33]
      ring
    have hrhs : ∑ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
          (f3 0 ((n / d : ℕ) : ℤ)
            + f3 ((n / d : ℕ) : ℤ) 0
            + f3 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
            - f3 (r : ℤ) ((r : ℤ) - (d : ℤ))
            - f3 (r : ℤ) (d : ℤ)
            - f3 (d : ℤ) (r : ℤ)) =
        -7 * (n : ℚ) * divisorPowerSum 5 n + (7 / 2) * divisorPowerSum 5 n
          + (10 / 3) * divisorPowerSum 3 n + (1 / 6) * divisorPowerSum 1 n := by
      have hinner : ∀ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
            (f3 0 ((n / d : ℕ) : ℤ)
              + f3 ((n / d : ℕ) : ℤ) 0
              + f3 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
              - f3 (r : ℤ) ((r : ℤ) - (d : ℤ))
              - f3 (r : ℤ) (d : ℤ)
              - f3 (d : ℤ) (r : ℤ)) =
          -7 * (n : ℚ) * ((n / d : ℕ) : ℚ) ^ 5 + 7 * ((n / d : ℕ) : ℚ) ^ 6
            - (7 * (d : ℚ) ^ 6 - (7 / 2) * (d : ℚ) ^ 5
              - (10 / 3) * (d : ℚ) ^ 3 - (1 / 6) * (d : ℚ)) := by
        intro d hd
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hn
        have hdm : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        have hstep : ∑ r ∈ Finset.Ico 1 d,
              (f3 0 ((n / d : ℕ) : ℤ)
                + f3 ((n / d : ℕ) : ℤ) 0
                + f3 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
                - f3 (r : ℤ) ((r : ℤ) - (d : ℤ))
                - f3 (r : ℤ) (d : ℤ)
                - f3 (d : ℤ) (r : ℤ)) =
            ∑ r ∈ Finset.Ico 1 d,
              (-7 * ((n / d : ℕ) : ℚ) ^ 6
                + 7 * (r : ℚ) ^ 6
                - 90 * (d : ℚ) * (r : ℚ) ^ 5
                + 90 * (d : ℚ) ^ 2 * (r : ℚ) ^ 4
                + 76 * (d : ℚ) ^ 3 * (r : ℚ) ^ 3
                - 69 * (d : ℚ) ^ 4 * (r : ℚ) ^ 2) :=
          Finset.sum_congr rfl fun r _ => by
            dsimp only [f3]; simp only [Int.cast_natCast, Int.cast_sub, Int.cast_zero]; ring
        rw [hstep]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
        simp only [← Finset.mul_sum]
        rw [sum_Ico_pow6, sum_Ico_pow5, sum_Ico_pow4, sum_Ico_pow3, sum_Ico_pow2]
        linear_combination -7 * ((n / d : ℕ) : ℚ) ^ 5 * hdm
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiv5 := sum_divisors_div_self n (fun d => (d : ℚ) ^ 5)
      have hdiv6 := sum_divisors_div_self n (fun d => (d : ℚ) ^ 6)
      have hdp1 : ∑ d ∈ n.divisors, (d : ℚ) = divisorPowerSum 1 n := by
        simp [divisorPowerSum]
      have hdp3 : ∑ d ∈ n.divisors, (d : ℚ) ^ 3 = divisorPowerSum 3 n := rfl
      have hdp5 : ∑ d ∈ n.divisors, (d : ℚ) ^ 5 = divisorPowerSum 5 n := rfl
      rw [hdiv5, hdiv6, hdp1, hdp3, hdp5]
      ring
    have hconv :
        84 * (∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 5 (n - k))
          - 400 * (∑ k ∈ Finset.Ico 1 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k)) =
        -7 * (n : ℚ) * divisorPowerSum 5 n + (7 / 2) * divisorPowerSum 5 n
          + (10 / 3) * divisorPowerSum 3 n + (1 / 6) * divisorPowerSum 1 n :=
      hlhs.symm.trans (hmaster.trans hrhs)
    rw [coeff_ofNat_mul, coeff_Dq, map_sub, pow_two,
      coeff_mul_of_pos e2Series eisensteinSix hn,
      coeff_mul_of_pos eisensteinFour eisensteinFour hn]
    have hsum_26 : ∑ k ∈ Finset.Ico 1 n,
          PowerSeries.coeff k e2Series * PowerSeries.coeff (n - k) eisensteinSix =
        12096 * ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 5 (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [coeff_e2Series, coeff_eisensteinSix, if_neg (by omega), if_neg (by omega)]
      ring
    have hsum_44 : ∑ k ∈ Finset.Ico 1 n,
          PowerSeries.coeff k eisensteinFour * PowerSeries.coeff (n - k) eisensteinFour =
        57600 * ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [coeff_eisensteinFour, coeff_eisensteinFour, if_neg (by omega), if_neg (by omega)]
      ring
    rw [hsum_26, hsum_44, coeff_e2Series 0, if_pos rfl, coeff_e2Series n, if_neg hne,
      coeff_eisensteinSix 0, if_pos rfl, coeff_eisensteinSix n, if_neg hne,
      coeff_eisensteinFour 0, if_pos rfl, coeff_eisensteinFour n, if_neg hne]
    linear_combination -144 * hconv

lemma level2_E4_sq :
    4 * eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2) =
      5 * phiZero ^ 2 - eisensteinFour := by
  ext n
  cases n with
  | zero =>
    rw [coeff_ofNat_mul, PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0),
      map_sub, coeff_ofNat_mul, pow_two, coeff_zero_mul]
    simp only [if_pos (dvd_zero 2), Nat.zero_div, Algebra.algebraMap_self, RingHom.id_apply,
      coeff_eisensteinFour, coeff_phiZero_odd]
    norm_num
  | succ m =>
    set n := m + 1
    have hn : 0 < n := Nat.succ_pos m
    have hne : n ≠ 0 := hn.ne'
    let f4 : ℤ → ℤ → ℚ := fun a b => if (a + b) % 2 ≠ 0 then (a : ℚ) * (b : ℚ) else 0
    have hf4 : ∀ a b : ℤ, f4 (-a) (-b) = f4 a b := by
      intro a b
      dsimp only [f4]
      by_cases h : (a + b) % 2 ≠ 0
      · rw [if_pos (show (-a + -b) % 2 ≠ 0 by omega), if_pos h]
        push_cast; ring
      · rw [if_neg (show ¬ (-a + -b) % 2 ≠ 0 by omega), if_neg h]
    have hmaster := hosw_master f4 hf4 n hn
    have hlhs : ∑ q ∈ QSet n,
          (f4 (q.1 : ℤ) (q.2.1 : ℤ)
            - f4 (q.1 : ℤ) (-(q.2.1 : ℤ))
            + f4 (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
            - f4 (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
            + f4 ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
            - f4 ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
        -4 * ∑ k ∈ Finset.Ico 1 n, divisorOddSum k * divisorOddSum (n - k) := by
      have hterm : ∀ q ∈ QSet n,
          (f4 (q.1 : ℤ) (q.2.1 : ℤ)
            - f4 (q.1 : ℤ) (-(q.2.1 : ℤ))
            + f4 (q.1 : ℤ) ((q.1 : ℤ) - (q.2.1 : ℤ))
            - f4 (q.1 : ℤ) ((q.1 : ℤ) + (q.2.1 : ℤ))
            + f4 ((q.2.1 : ℤ) - (q.1 : ℤ)) (q.2.1 : ℤ)
            - f4 ((q.1 : ℤ) + (q.2.1 : ℤ)) (q.2.1 : ℤ)) =
          -4 * ((if q.1 % 2 ≠ 0 then (q.1 : ℚ) else 0) *
                (if q.2.1 % 2 ≠ 0 then (q.2.1 : ℚ) else 0)) := by
        intro q _
        dsimp only [f4]
        by_cases ha : q.1 % 2 = 0 <;> by_cases hb : q.2.1 % 2 = 0
        · rw [if_neg (show ¬ ((q.1 : ℤ) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_neg (show ¬ ((q.1 : ℤ) + -(q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_neg (show ¬ ((q.1 : ℤ) + ((q.1 : ℤ) - (q.2.1 : ℤ))) % 2 ≠ 0 by omega),
            if_neg (show ¬ ((q.1 : ℤ) + ((q.1 : ℤ) + (q.2.1 : ℤ))) % 2 ≠ 0 by omega),
            if_neg (show ¬ (((q.2.1 : ℤ) - (q.1 : ℤ)) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_neg (show ¬ (((q.1 : ℤ) + (q.2.1 : ℤ)) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_neg (show ¬ q.1 % 2 ≠ 0 by omega),
            if_neg (show ¬ q.2.1 % 2 ≠ 0 by omega)]
          ring
        · rw [if_pos (show ((q.1 : ℤ) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_pos (show ((q.1 : ℤ) + -(q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_pos (show ((q.1 : ℤ) + ((q.1 : ℤ) - (q.2.1 : ℤ))) % 2 ≠ 0 by omega),
            if_pos (show ((q.1 : ℤ) + ((q.1 : ℤ) + (q.2.1 : ℤ))) % 2 ≠ 0 by omega),
            if_neg (show ¬ (((q.2.1 : ℤ) - (q.1 : ℤ)) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_neg (show ¬ (((q.1 : ℤ) + (q.2.1 : ℤ)) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_neg (show ¬ q.1 % 2 ≠ 0 by omega),
            if_pos (show q.2.1 % 2 ≠ 0 by omega)]
          push_cast; ring
        · rw [if_pos (show ((q.1 : ℤ) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_pos (show ((q.1 : ℤ) + -(q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_neg (show ¬ ((q.1 : ℤ) + ((q.1 : ℤ) - (q.2.1 : ℤ))) % 2 ≠ 0 by omega),
            if_neg (show ¬ ((q.1 : ℤ) + ((q.1 : ℤ) + (q.2.1 : ℤ))) % 2 ≠ 0 by omega),
            if_pos (show (((q.2.1 : ℤ) - (q.1 : ℤ)) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_pos (show (((q.1 : ℤ) + (q.2.1 : ℤ)) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_pos (show q.1 % 2 ≠ 0 by omega),
            if_neg (show ¬ q.2.1 % 2 ≠ 0 by omega)]
          push_cast; ring
        · rw [if_neg (show ¬ ((q.1 : ℤ) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_neg (show ¬ ((q.1 : ℤ) + -(q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_pos (show ((q.1 : ℤ) + ((q.1 : ℤ) - (q.2.1 : ℤ))) % 2 ≠ 0 by omega),
            if_pos (show ((q.1 : ℤ) + ((q.1 : ℤ) + (q.2.1 : ℤ))) % 2 ≠ 0 by omega),
            if_pos (show (((q.2.1 : ℤ) - (q.1 : ℤ)) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_pos (show (((q.1 : ℤ) + (q.2.1 : ℤ)) + (q.2.1 : ℤ)) % 2 ≠ 0 by omega),
            if_pos (show q.1 % 2 ≠ 0 by omega),
            if_pos (show q.2.1 % 2 ≠ 0 by omega)]
          push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_QSet_mul (fun a => if a % 2 ≠ 0 then (a : ℚ) else 0)
          (fun b => if b % 2 ≠ 0 then (b : ℚ) else 0) n]
      rfl
    have hrhs : ∑ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
          (f4 0 ((n / d : ℕ) : ℤ)
            + f4 ((n / d : ℕ) : ℤ) 0
            + f4 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
            - f4 (r : ℤ) ((r : ℤ) - (d : ℤ))
            - f4 (r : ℤ) (d : ℤ)
            - f4 (d : ℤ) (r : ℤ)) =
        -(divisorPowerSum 3 n + (if n % 2 = 0 then 4 * divisorPowerSum 3 (n / 2) else 0)
          - divisorOddSum n) / 3 := by
      have hinner : ∀ d ∈ n.divisors, ∑ r ∈ Finset.Ico 1 d,
            (f4 0 ((n / d : ℕ) : ℤ)
              + f4 ((n / d : ℕ) : ℤ) 0
              + f4 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
              - f4 (r : ℤ) ((r : ℤ) - (d : ℤ))
              - f4 (r : ℤ) (d : ℤ)
              - f4 (d : ℤ) (r : ℤ)) =
          if d % 2 = 0 then -(d : ℚ) ^ 3 / 2 else -((d : ℚ) ^ 3 - (d : ℚ)) / 3 := by
        intro d _
        have h0m : f4 0 ((n / d : ℕ) : ℤ) = 0 := by simp [f4]
        have hm0 : f4 ((n / d : ℕ) : ℤ) 0 = 0 := by simp [f4]
        have hmm : f4 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ) = 0 := by
          dsimp only [f4]
          rw [if_neg (show ¬ (((n / d : ℕ) : ℤ) + ((n / d : ℕ) : ℤ)) % 2 ≠ 0 by omega)]
        have hstep : ∑ r ∈ Finset.Ico 1 d,
              (f4 0 ((n / d : ℕ) : ℤ)
                + f4 ((n / d : ℕ) : ℤ) 0
                + f4 ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ)
                - f4 (r : ℤ) ((r : ℤ) - (d : ℤ))
                - f4 (r : ℤ) (d : ℤ)
                - f4 (d : ℤ) (r : ℤ)) =
            (∑ r ∈ Finset.Ico 1 d, if d % 2 = 0 then (0 : ℚ)
              else (d : ℚ) * (r : ℚ) - (r : ℚ) ^ 2)
              - 2 * (d : ℚ) * (∑ r ∈ Finset.Ico 1 d,
                  if (r + d) % 2 ≠ 0 then (r : ℚ) else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [h0m, hm0, hmm]
          dsimp only [f4]
          by_cases hd2 : d % 2 = 0 <;> by_cases hsum2 : (r + d) % 2 ≠ 0
          · rw [if_neg (show ¬ ((r : ℤ) + ((r : ℤ) - (d : ℤ))) % 2 ≠ 0 by omega),
              if_pos (show ((r : ℤ) + (d : ℤ)) % 2 ≠ 0 by omega),
              if_pos (show ((d : ℤ) + (r : ℤ)) % 2 ≠ 0 by omega),
              if_pos hd2, if_pos hsum2]
            push_cast; ring
          · rw [if_neg (show ¬ ((r : ℤ) + ((r : ℤ) - (d : ℤ))) % 2 ≠ 0 by omega),
              if_neg (show ¬ ((r : ℤ) + (d : ℤ)) % 2 ≠ 0 by omega),
              if_neg (show ¬ ((d : ℤ) + (r : ℤ)) % 2 ≠ 0 by omega),
              if_pos hd2, if_neg hsum2]
            ring
          · rw [if_pos (show ((r : ℤ) + ((r : ℤ) - (d : ℤ))) % 2 ≠ 0 by omega),
              if_pos (show ((r : ℤ) + (d : ℤ)) % 2 ≠ 0 by omega),
              if_pos (show ((d : ℤ) + (r : ℤ)) % 2 ≠ 0 by omega),
              if_neg hd2, if_pos hsum2]
            push_cast; ring
          · rw [if_pos (show ((r : ℤ) + ((r : ℤ) - (d : ℤ))) % 2 ≠ 0 by omega),
              if_neg (show ¬ ((r : ℤ) + (d : ℤ)) % 2 ≠ 0 by omega),
              if_neg (show ¬ ((d : ℤ) + (r : ℤ)) % 2 ≠ 0 by omega),
              if_neg hd2, if_neg hsum2]
            push_cast; ring
        rw [hstep, sum_Ico_parity_add]
        by_cases hd2 : d % 2 = 0
        · simp only [if_pos hd2, Finset.sum_const_zero]
          ring
        · simp only [if_neg hd2, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_Ico_pow1, sum_Ico_pow2]
          ring
      rw [Finset.sum_congr rfl hinner,
        ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d % 2 = 0)]
      have hpow23 : (2 : ℚ) ^ 3 = 8 := by norm_num
      have heven_part :
          ∑ d ∈ n.divisors.filter (fun d => d % 2 = 0),
            (if d % 2 = 0 then -(d : ℚ) ^ 3 / 2 else -((d : ℚ) ^ 3 - (d : ℚ)) / 3) =
          (-1 / 2 : ℚ) * (if n % 2 = 0 then 8 * divisorPowerSum 3 (n / 2) else 0) := by
        have hc : ∑ d ∈ n.divisors.filter (fun d => d % 2 = 0),
              (if d % 2 = 0 then -(d : ℚ) ^ 3 / 2 else -((d : ℚ) ^ 3 - (d : ℚ)) / 3) =
            (-1 / 2 : ℚ) * ∑ d ∈ n.divisors.filter (fun d => d % 2 = 0), (d : ℚ) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [if_pos (Finset.mem_filter.mp hd).2]
          ring
        rw [hc, sum_divisors_even n 3, hpow23]
      have hodd_part :
          ∑ d ∈ n.divisors.filter (fun d => ¬ d % 2 = 0),
            (if d % 2 = 0 then -(d : ℚ) ^ 3 / 2 else -((d : ℚ) ^ 3 - (d : ℚ)) / 3) =
          (-1 / 3 : ℚ) * (divisorPowerSum 3 n -
            (if n % 2 = 0 then 8 * divisorPowerSum 3 (n / 2) else 0)) +
            (1 / 3 : ℚ) * divisorOddSum n := by
        have hc : ∑ d ∈ n.divisors.filter (fun d => ¬ d % 2 = 0),
              (if d % 2 = 0 then -(d : ℚ) ^ 3 / 2 else -((d : ℚ) ^ 3 - (d : ℚ)) / 3) =
            (-1 / 3 : ℚ) * (∑ d ∈ n.divisors.filter (fun d => ¬ d % 2 = 0), (d : ℚ) ^ 3) +
            (1 / 3 : ℚ) * (∑ d ∈ n.divisors.filter (fun d => ¬ d % 2 = 0), (d : ℚ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [if_neg (Finset.mem_filter.mp hd).2]
          ring
        have hsplit3 := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d % 2 = 0)
          (fun d => (d : ℚ) ^ 3)
        have h3even : ∑ d ∈ n.divisors.filter (fun d => d % 2 = 0), (d : ℚ) ^ 3 =
            if n % 2 = 0 then 8 * divisorPowerSum 3 (n / 2) else 0 := by
          rw [sum_divisors_even n 3, hpow23]
        have h3odd : ∑ d ∈ n.divisors.filter (fun d => ¬ d % 2 = 0), (d : ℚ) ^ 3 =
            divisorPowerSum 3 n - (if n % 2 = 0 then 8 * divisorPowerSum 3 (n / 2) else 0) := by
          have : divisorPowerSum 3 n = ∑ d ∈ n.divisors, (d : ℚ) ^ 3 := rfl
          linarith
        have h1odd : ∑ d ∈ n.divisors.filter (fun d => ¬ d % 2 = 0), (d : ℚ) =
            divisorOddSum n := by
          rw [divisorOddSum, Finset.sum_filter]
        rw [hc, h3odd, h1odd]
      rw [heven_part, hodd_part]
      split_ifs <;> ring
    have hconv : -4 * ∑ k ∈ Finset.Ico 1 n, divisorOddSum k * divisorOddSum (n - k) =
        -(divisorPowerSum 3 n + (if n % 2 = 0 then 4 * divisorPowerSum 3 (n / 2) else 0)
          - divisorOddSum n) / 3 :=
      hlhs.symm.trans (hmaster.trans hrhs)
    rw [coeff_ofNat_mul, PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0),
      map_sub, coeff_ofNat_mul, pow_two, coeff_mul_of_pos phiZero phiZero hn]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hsum_J : ∑ k ∈ Finset.Ico 1 n,
          PowerSeries.coeff k phiZero * PowerSeries.coeff (n - k) phiZero =
        576 * ∑ k ∈ Finset.Ico 1 n, divisorOddSum k * divisorOddSum (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [coeff_phiZero_odd, coeff_phiZero_odd, if_neg (by omega), if_neg (by omega)]
      ring
    rw [hsum_J, coeff_phiZero_odd 0, if_pos rfl, coeff_phiZero_odd n, if_neg hne,
      coeff_eisensteinFour n, if_neg hne]
    by_cases h2 : 2 ∣ n
    · have hmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
      have hdiv : n / 2 ≠ 0 := by omega
      rw [if_pos h2, coeff_eisensteinFour (n / 2), if_neg hdiv]
      rw [if_pos hmod] at hconv
      linear_combination 720 * hconv
    · have hmod : n % 2 ≠ 0 := by omega
      rw [if_neg h2]
      rw [if_neg hmod] at hconv
      linear_combination 720 * hconv

/-! ### Section 4: Infinite eta products (`hauptmodul`, `deltaSeries`) and logarithmic derivatives -/

noncomputable def prodFin (c : ℚ) (N : ℕ) : QSeries :=
  ∏ m ∈ Finset.range N, (1 + PowerSeries.C c * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24

noncomputable def etaProd (c : ℚ) : QSeries :=
  PowerSeries.mk fun n => PowerSeries.coeff n ((PowerSeries.X : QSeries) * prodFin c n)

noncomputable def deltaSeries : QSeries := etaProd (-1)

lemma etaProd_one : etaProd 1 = hauptmodul := by
  ext n
  simp [etaProd, hauptmodul, prodFin]

lemma coeff_mul_one_add_X_pow_mul {f g : QSeries} {k n : ℕ} (h : n < k) :
    PowerSeries.coeff n (f * (1 + (PowerSeries.X : QSeries) ^ k * g)) =
      PowerSeries.coeff n f := by
  rw [mul_add, mul_one, map_add, mul_left_comm, PowerSeries.coeff_X_pow_mul',
    if_neg (by omega), add_zero]

lemma one_add_X_pow_mul_pow (a : QSeries) (k m : ℕ) :
    ∃ g : QSeries, (1 + (PowerSeries.X : QSeries) ^ k * a) ^ m =
      1 + (PowerSeries.X : QSeries) ^ k * g := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rcases ih with ⟨g, hg⟩
    refine ⟨g + a + (PowerSeries.X : QSeries) ^ k * g * a, ?_⟩
    rw [pow_succ, hg]
    ring

lemma coeff_prodFin_eq (c : ℚ) {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n (prodFin c N) = PowerSeries.coeff n (prodFin c n) := by
  induction N with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ k ih =>
    by_cases hnk : n ≤ k
    · rw [prodFin, Finset.prod_range_succ, ← prodFin]
      obtain ⟨g, hg⟩ := one_add_X_pow_mul_pow (PowerSeries.C c) (k + 1) 24
      rw [mul_comm (PowerSeries.C c) ((PowerSeries.X : QSeries) ^ (k + 1)), hg,
        coeff_mul_one_add_X_pow_mul (by omega : n < k + 1), ih hnk]
    · have hne : n = k + 1 := by omega
      subst hne; rfl

lemma coeff_etaProd_eq (c : ℚ) {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n (etaProd c) =
      PowerSeries.coeff n ((PowerSeries.X : QSeries) * prodFin c N) := by
  cases n with
  | zero =>
    simp only [etaProd, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul]
  | succ m =>
    simp only [etaProd, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
    rw [coeff_prodFin_eq c (by omega : m ≤ m + 1),
      coeff_prodFin_eq c (by omega : m ≤ N)]

lemma coeff_zero_etaProd (c : ℚ) : PowerSeries.coeff 0 (etaProd c) = 0 := by
  rw [coeff_etaProd_eq c le_rfl, PowerSeries.coeff_zero_X_mul]

lemma coeff_one_etaProd (c : ℚ) : PowerSeries.coeff 1 (etaProd c) = 1 := by
  rw [coeff_etaProd_eq c (by norm_num : 1 ≤ 1), PowerSeries.coeff_succ_X_mul 0,
    coeff_prodFin_eq c (by norm_num : 0 ≤ 1)]
  simp [prodFin]

lemma constantCoeff_hauptmodul : PowerSeries.constantCoeff hauptmodul = 0 := by
  rw [← etaProd_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_etaProd]

lemma coeff_zero_deltaSeries : PowerSeries.coeff 0 deltaSeries = 0 :=
  coeff_zero_etaProd (-1)

lemma coeff_one_deltaSeries : PowerSeries.coeff 1 deltaSeries = 1 :=
  coeff_one_etaProd (-1)

lemma delta_subst_X_sq :
    deltaSeries.subst ((PowerSeries.X : QSeries) ^ 2) = hauptmodul * deltaSeries := by
  ext n
  have hhs : PowerSeries.HasSubst ((PowerSeries.X : QSeries) ^ 2) :=
    PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
  have hrhs : PowerSeries.coeff n (hauptmodul * deltaSeries) =
      PowerSeries.coeff n (((PowerSeries.X : QSeries) * prodFin 1 n) *
        ((PowerSeries.X : QSeries) * prodFin (-1) n)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← etaProd_one, coeff_etaProd_eq 1 (by omega : p.1 ≤ n),
      deltaSeries, coeff_etaProd_eq (-1) (by omega : p.2 ≤ n)]
  have hprod : ((PowerSeries.X : QSeries) * prodFin 1 n) *
        ((PowerSeries.X : QSeries) * prodFin (-1) n) =
      ((PowerSeries.X : QSeries) * prodFin (-1) n).subst ((PowerSeries.X : QSeries) ^ 2) := by
    rw [PowerSeries.subst_mul hhs, PowerSeries.subst_X hhs]
    simp only [prodFin]
    rw [subst_prod hhs]
    have hmid : ((PowerSeries.X : QSeries) *
          ∏ m ∈ Finset.range n, (1 + PowerSeries.C 1 * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24) *
        ((PowerSeries.X : QSeries) *
          ∏ m ∈ Finset.range n, (1 + PowerSeries.C (-1) * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24) =
        (PowerSeries.X : QSeries) ^ 2 *
          ∏ m ∈ Finset.range n,
            ((1 + PowerSeries.C 1 * (PowerSeries.X : QSeries) ^ (m + 1)) *
             (1 + PowerSeries.C (-1) * (PowerSeries.X : QSeries) ^ (m + 1))) ^ 24 := by
      have hpow : ∀ m ∈ Finset.range n,
          (1 + PowerSeries.C 1 * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24 *
          (1 + PowerSeries.C (-1) * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24 =
          ((1 + PowerSeries.C 1 * (PowerSeries.X : QSeries) ^ (m + 1)) *
           (1 + PowerSeries.C (-1) * (PowerSeries.X : QSeries) ^ (m + 1))) ^ 24 :=
        fun m _ => (mul_pow _ _ 24).symm
      calc ((PowerSeries.X : QSeries) *
              ∏ m ∈ Finset.range n, (1 + PowerSeries.C 1 * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24) *
            ((PowerSeries.X : QSeries) *
              ∏ m ∈ Finset.range n, (1 + PowerSeries.C (-1) * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24)
          = (PowerSeries.X : QSeries) ^ 2 *
              ((∏ m ∈ Finset.range n, (1 + PowerSeries.C 1 * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24) *
               (∏ m ∈ Finset.range n, (1 + PowerSeries.C (-1) * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24)) := by
            ring
        _ = (PowerSeries.X : QSeries) ^ 2 *
              ∏ m ∈ Finset.range n,
                ((1 + PowerSeries.C 1 * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24 *
                 (1 + PowerSeries.C (-1) * (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24) := by
            rw [← Finset.prod_mul_distrib]
        _ = _ := by rw [Finset.prod_congr rfl hpow]
    rw [hmid]
    congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [PowerSeries.subst_pow hhs, PowerSeries.subst_add hhs, subst_one hhs,
      PowerSeries.subst_mul hhs, PowerSeries.subst_C, PowerSeries.subst_pow hhs,
      PowerSeries.subst_X hhs]
    change _ = (1 + PowerSeries.C (-1) * ((PowerSeries.X : QSeries) ^ 2) ^ (m + 1)) ^ 24
    congr 1
    rw [map_one, map_neg, map_one, ← pow_mul, mul_comm 2 (m + 1), pow_mul]
    ring
  rw [hrhs, hprod,
    PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0),
    PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · rw [deltaSeries, coeff_etaProd_eq (-1) (Nat.div_le_self n 2)]
  · rfl

noncomputable def geoPow (c : ℚ) (m : ℕ) : QSeries :=
  PowerSeries.mk fun k => if m ∣ k then (-c) ^ (k / m) else 0

lemma one_add_mul_geoPow (c : ℚ) {m : ℕ} (hm : 0 < m) :
    (1 + PowerSeries.C c * (PowerSeries.X : QSeries) ^ m) * geoPow c m = 1 := by
  ext k
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geoPow, PowerSeries.coeff_mk]
  cases k with
  | zero =>
    have hnot : ¬ m ≤ 0 := by omega
    simp [hnot]
  | succ k =>
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [if_neg hne]
    by_cases hle : m ≤ k + 1
    · rw [if_pos hle]
      by_cases hdvd : m ∣ k + 1
      · rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · rw [mul_zero] at hq; omega
          · exact hpos
        have hsub : k + 1 - m = m * (q - 1) := by
          have hqeq : q = (q - 1) + 1 := by omega
          have hmul : m * q = m * (q - 1) + m := by
            conv_lhs => rw [hqeq]
            rw [mul_add, mul_one]
          omega
        have hdvd' : m ∣ k + 1 - m := ⟨q - 1, hsub⟩
        have hdiv1 : (k + 1) / m = q := by rw [hq, Nat.mul_div_cancel_left q hm]
        have hdiv2 : (k + 1 - m) / m = q - 1 := by rw [hsub, Nat.mul_div_cancel_left (q - 1) hm]
        have hpow : (-c) ^ q = (-c) ^ (q - 1) * (-c) := by
          rw [← pow_succ, show q - 1 + 1 = q by omega]
        rw [if_pos ⟨q, hq⟩, if_pos hdvd', hdiv1, hdiv2, hpow]
        ring
      · have hdvd' : ¬ m ∣ k + 1 - m := by
          rintro ⟨q, hq⟩
          exact hdvd ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
        rw [if_neg hdvd, if_neg hdvd']
        ring
    · rw [if_neg hle]
      have hdvd : ¬ m ∣ k + 1 := fun h => hle (Nat.le_of_dvd (Nat.succ_pos k) h)
      rw [if_neg hdvd]
      ring

noncomputable def logFactor (c : ℚ) (N : ℕ) : QSeries :=
  1 + PowerSeries.C 24 * ∑ m ∈ Finset.range N,
    PowerSeries.C (c * ((m + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (m + 1) *
      geoPow c (m + 1)

lemma Dq_X_mul_prodFin (c : ℚ) (N : ℕ) :
    Dq ((PowerSeries.X : QSeries) * prodFin c N) =
      ((PowerSeries.X : QSeries) * prodFin c N) * logFactor c N := by
  induction N with
  | zero =>
    simp [prodFin, logFactor, Dq_X]
  | succ k ih =>
    set P := (PowerSeries.X : QSeries) * prodFin c k
    set A := 1 + PowerSeries.C c * (PowerSeries.X : QSeries) ^ (k + 1)
    set G := geoPow c (k + 1)
    have hAG : A * G = 1 := one_add_mul_geoPow c (Nat.succ_pos k)
    have hprod : (PowerSeries.X : QSeries) * prodFin c (k + 1) = P * A ^ 24 := by
      simp only [P, A, prodFin, Finset.prod_range_succ, mul_assoc]
    have hlog : logFactor c (k + 1) =
        logFactor c k +
          PowerSeries.C 24 *
            (PowerSeries.C (c * ((k + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (k + 1) * G) := by
      simp only [logFactor, G, Finset.sum_range_succ, mul_add]
      ring
    have hDA : Dq A = PowerSeries.C (c * ((k + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (k + 1) := by
      dsimp only [A]
      rw [Dq_add, Dq_one, zero_add, Dq_C_mul, Dq_X_pow, ← mul_assoc, ← map_mul]
    have hDA24 : Dq (A ^ 24) =
        PowerSeries.C 24 * A ^ 23 *
          (PowerSeries.C (c * ((k + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (k + 1)) := by
      rw [Dq_pow, hDA, show ((24 : ℕ) : ℚ) = 24 by norm_num, show (24 : ℕ) - 1 = 23 by norm_num]
    have hA24G : A ^ 24 * G = A ^ 23 := by
      rw [show (24 : ℕ) = 23 + 1 by norm_num, pow_succ, mul_assoc, hAG, mul_one]
    rw [hprod, hlog, Dq_mul, ih, hDA24]
    calc P * logFactor c k * A ^ 24 +
          P * (PowerSeries.C 24 * A ^ 23 *
            (PowerSeries.C (c * ((k + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (k + 1)))
        = P * logFactor c k * A ^ 24 +
          P * (PowerSeries.C 24 * (A ^ 24 * G) *
            (PowerSeries.C (c * ((k + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (k + 1))) := by
          rw [hA24G]
      _ = P * A ^ 24 *
            (logFactor c k +
              PowerSeries.C 24 *
                (PowerSeries.C (c * ((k + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (k + 1) * G)) := by
          ring

lemma coeff_logFactor (c : ℚ) {k N : ℕ} (hkN : k ≤ N) :
    PowerSeries.coeff k (logFactor c N) =
      if k = 0 then 1
      else 24 * ∑ d ∈ k.divisors, c * (d : ℚ) * (-c) ^ (k / d - 1) := by
  rw [logFactor, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, map_sum]
  cases k with
  | zero =>
    rw [if_pos rfl, if_pos rfl]
    have hzero : ∀ m ∈ Finset.range N,
        PowerSeries.coeff 0
          (PowerSeries.C (c * ((m + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (m + 1) *
            geoPow c (m + 1)) = 0 := by
      intro m _
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        if_neg (by omega), mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero, add_zero]
  | succ j =>
    set k := j + 1
    have hk0 : 0 < k := Nat.succ_pos j
    have hkne : k ≠ 0 := hk0.ne'
    simp only [if_neg hkne, zero_add]
    congr 1
    have hterm : ∀ m ∈ Finset.range N,
        PowerSeries.coeff k
          (PowerSeries.C (c * ((m + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (m + 1) *
            geoPow c (m + 1)) =
        if m + 1 ∣ k then c * ((m + 1 : ℕ) : ℚ) * (-c) ^ (k / (m + 1) - 1) else 0 := by
      intro m _
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp only [geoPow, PowerSeries.coeff_mk]
      by_cases hdvd : m + 1 ∣ k
      · have hle : m + 1 ≤ k := Nat.le_of_dvd hk0 hdvd
        rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · rw [mul_zero] at hq; omega
          · exact hpos
        have hsub : k - (m + 1) = (m + 1) * (q - 1) := by
          have hqeq : q = (q - 1) + 1 := by omega
          have hmul : (m + 1) * q = (m + 1) * (q - 1) + (m + 1) := by
            conv_lhs => rw [hqeq]
            rw [mul_add, mul_one]
          omega
        have hdvd' : m + 1 ∣ k - (m + 1) := ⟨q - 1, hsub⟩
        have hdiv1 : k / (m + 1) = q := by rw [hq, Nat.mul_div_cancel_left q (Nat.succ_pos m)]
        have hdiv2 : (k - (m + 1)) / (m + 1) = q - 1 := by
          rw [hsub, Nat.mul_div_cancel_left (q - 1) (Nat.succ_pos m)]
        rw [if_pos hle, if_pos hdvd', if_pos ⟨q, hq⟩, hdiv1, hdiv2]
      · rw [if_neg hdvd]
        by_cases hle : m + 1 ≤ k
        · have hdvd' : ¬ m + 1 ∣ k - (m + 1) := by
            rintro ⟨q, hq⟩
            exact hdvd ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
          rw [if_pos hle, if_neg hdvd', mul_zero]
        · rw [if_neg hle, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hm ⊢
      exact ⟨hm.2, hkne⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hd ⊢
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 hk0
      have hdk : d ≤ k := Nat.le_of_dvd hk0 hd.1
      have hsub : d - 1 + 1 = d := by omega
      exact ⟨by omega, hsub.symm ▸ hd.1⟩
    · intro m _; omega
    · intro d hd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hk0
      omega
    · intro m _; rfl

lemma coeff_logFactor_one {k N : ℕ} (hkN : k ≤ N) :
    PowerSeries.coeff k (logFactor 1 N) = PowerSeries.coeff k phiZero := by
  rw [coeff_logFactor 1 hkN]
  simp only [phiZero, PowerSeries.coeff_mk]
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]
    congr 1
    have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hsplit := (Finset.sum_filter_add_sum_filter_not k.divisors
      (fun d => (k / d) % 2 = 0) (fun d => (d : ℚ) * (-1 : ℚ) ^ (k / d - 1))).symm
    have hterm : ∑ d ∈ k.divisors, (1 : ℚ) * (d : ℚ) * (-1 : ℚ) ^ (k / d - 1) =
        ∑ d ∈ k.divisors, (d : ℚ) * (-1 : ℚ) ^ (k / d - 1) :=
      Finset.sum_congr rfl fun d _ => by ring
    rw [hterm, hsplit]
    have heven : ∑ d ∈ k.divisors.filter (fun d => (k / d) % 2 = 0),
          (d : ℚ) * (-1 : ℚ) ^ (k / d - 1) =
        -(∑ d ∈ k.divisors.filter (fun d => (k / d) % 2 = 0), (d : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hq_pos : 0 < k / d := by
        have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd.1.1
        rcases Nat.eq_zero_or_pos (k / d) with h0 | hp
        · rw [h0, mul_zero] at hmul; omega
        · exact hp
      have hodd : Odd (k / d - 1) := ⟨(k / d) / 2 - 1, by omega⟩
      rw [hodd.neg_one_pow]
      ring
    have hodd : ∑ d ∈ k.divisors.filter (fun d => ¬ (k / d) % 2 = 0),
          (d : ℚ) * (-1 : ℚ) ^ (k / d - 1) =
        ∑ d ∈ k.divisors.filter (fun d => ¬ (k / d) % 2 = 0), (d : ℚ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      set m := k / d
      set q := m / 2
      have hne2 : m % 2 ≠ 0 := (Finset.mem_filter.mp hd).2
      have hmod1 : m % 2 = 1 := by
        have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
        omega
      have hm_eq : 2 * q + 1 = m := by
        have hdiv := Nat.div_add_mod m 2
        omega
      have hev : Even (m - 1) := ⟨q, by omega⟩
      rw [hev.neg_one_pow, mul_one]
    have htot := (Finset.sum_filter_add_sum_filter_not k.divisors
      (fun d => (k / d) % 2 = 0) (fun d => (d : ℚ))).symm
    have hdp : divisorPowerSum 1 k = ∑ d ∈ k.divisors, (d : ℚ) := by
      simp [divisorPowerSum]
    have hquot : ∑ d ∈ k.divisors.filter (fun d => (k / d) % 2 = 0), (d : ℚ) =
        if k % 2 = 0 then divisorPowerSum 1 (k / 2) else 0 := by
      by_cases h2 : k % 2 = 0
      · rw [if_pos h2, divisorPowerSum]
        have hset : k.divisors.filter (fun d => (k / d) % 2 = 0) = (k / 2).divisors := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hq2⟩
            have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
            have hmul2 : 2 * (d * ((k / d) / 2)) = 2 * (k / 2) := by
              have hk2 : 2 * (k / 2) = k := by omega
              have hqeq : 2 * ((k / d) / 2) = k / d := by omega
              calc 2 * (d * ((k / d) / 2)) = d * (2 * ((k / d) / 2)) := by ring
                _ = d * (k / d) := by rw [hqeq]
                _ = k := hmul
                _ = 2 * (k / 2) := hk2.symm
            exact ⟨⟨(k / d) / 2, by omega⟩, by omega⟩
          · rintro ⟨⟨q, hq⟩, _⟩
            have hk_eq : k = d * (2 * q) := by
              have hk2 : k = 2 * (k / 2) := by omega
              rw [hk2, hq]; ring
            have hd_pos : 0 < d := by
              rcases Nat.eq_zero_or_pos d with rfl | hp
              · rw [zero_mul] at hk_eq; omega
              · exact hp
            have hdiv : k / d = 2 * q := by
              rw [hk_eq, Nat.mul_div_cancel_left (2 * q) hd_pos]
            exact ⟨⟨⟨2 * q, hk_eq⟩, hk⟩, by omega⟩
        rw [hset]
        simp
      · rw [if_neg h2]
        refine Finset.sum_eq_zero fun d hd => ?_
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        set m := k / d
        set q := m / 2
        have hmul : d * m = k := Nat.mul_div_cancel' hd.1.1
        have hmod0 : m % 2 = 0 := hd.2
        have hq2 : m = 2 * q := by
          have hdiv := Nat.div_add_mod m 2
          omega
        have hk_even : k = 2 * (d * q) := by
          calc k = d * m := hmul.symm
            _ = d * (2 * q) := by rw [hq2]
            _ = 2 * (d * q) := by ring
        exfalso
        omega
    rw [heven, hodd]
    by_cases h2 : k % 2 = 0
    · rw [if_pos h2] at hquot ⊢; linarith [htot, hdp, hquot]
    · rw [if_neg h2] at hquot ⊢; linarith [htot, hdp, hquot]

lemma coeff_logFactor_neg_one {k N : ℕ} (hkN : k ≤ N) :
    PowerSeries.coeff k (logFactor (-1) N) = PowerSeries.coeff k e2Series := by
  rw [coeff_logFactor (-1) hkN, coeff_e2Series]
  split_ifs with hk
  · rfl
  · simp only [neg_neg, one_pow, mul_one, neg_mul, one_mul, Finset.sum_neg_distrib]
    have hdp : divisorPowerSum 1 k = ∑ d ∈ k.divisors, (d : ℚ) := by
      simp [divisorPowerSum]
    rw [hdp]
    ring

lemma Dq_hauptmodul : Dq hauptmodul = hauptmodul * phiZero := by
  ext n
  rw [coeff_Dq, ← etaProd_one, coeff_etaProd_eq 1 le_rfl, ← coeff_Dq,
    Dq_X_mul_prodFin 1 n, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_etaProd_eq 1 (by omega : p.1 ≤ n), coeff_logFactor_one (by omega : p.2 ≤ n)]

lemma Dq_deltaSeries : Dq deltaSeries = deltaSeries * e2Series := by
  ext n
  rw [coeff_Dq, deltaSeries, coeff_etaProd_eq (-1) le_rfl, ← coeff_Dq,
    Dq_X_mul_prodFin (-1) n, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_etaProd_eq (-1) (by omega : p.1 ≤ n), coeff_logFactor_neg_one (by omega : p.2 ≤ n)]

/-! ### Section 5: Level-two algebraic bridge and ODE for `phiZero` -/

lemma delta_eq_E4_cube_sub_E6_sq :
    1728 * deltaSeries = eisensteinFour ^ 3 - eisensteinSix ^ 2 := by
  set W : QSeries := 1728 * deltaSeries - (eisensteinFour ^ 3 - eisensteinSix ^ 2)
  have hDW : Dq W = e2Series * W := by
    dsimp only [W]
    rw [Dq_sub, Dq_ofNat_mul, Dq_sub, Dq_deltaSeries, Dq_cube, Dq_sq]
    linear_combination -eisensteinFour ^ 2 * ramanujan_E4 + eisensteinSix * ramanujan_E6
  have hW0 : PowerSeries.coeff 0 W = 0 := by
    dsimp only [W]
    rw [map_sub, coeff_ofNat_mul, map_sub, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two, pow_two,
      coeff_zero_mul, coeff_zero_mul, coeff_zero_mul]
    simp only [coeff_zero_deltaSeries, coeff_eisensteinFour, coeff_eisensteinSix]
    norm_num
  have hW1 : PowerSeries.coeff 1 W = 0 := by
    dsimp only [W]
    have hE4_sq0 : PowerSeries.coeff 0 (eisensteinFour * eisensteinFour) = 1 := by
      rw [coeff_zero_mul]; simp [coeff_eisensteinFour]
    have hE4_sq1 : PowerSeries.coeff 1 (eisensteinFour * eisensteinFour) = 480 := by
      rw [coeff_one_mul]; simp [coeff_eisensteinFour, divisorPowerSum_one]; norm_num
    have hE4_cb1 : PowerSeries.coeff 1 (eisensteinFour ^ 3) = 720 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two, coeff_one_mul, hE4_sq0, hE4_sq1]
      simp [coeff_eisensteinFour, divisorPowerSum_one]; norm_num
    have hE6_sq1 : PowerSeries.coeff 1 (eisensteinSix ^ 2) = -1008 := by
      rw [pow_two, coeff_one_mul]
      simp [coeff_eisensteinSix, divisorPowerSum_one]; norm_num
    rw [map_sub, coeff_ofNat_mul, map_sub, coeff_one_deltaSeries, hE4_cb1, hE6_sq1]
    norm_num
  have hW_zero : ∀ n : ℕ, PowerSeries.coeff n W = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n 2 with hlt | hge
      · interval_cases n
        · exact hW0
        · exact hW1
      · have hEq : PowerSeries.coeff n (Dq W) = PowerSeries.coeff n (e2Series * W) := by
          rw [hDW]
        rw [coeff_Dq, coeff_mul_of_lt_zero ih, coeff_e2Series 0, if_pos rfl, one_mul] at hEq
        have hfac : ((n : ℚ) - 1) * PowerSeries.coeff n W = 0 := by linarith
        have hn1 : (n : ℚ) - 1 ≠ 0 := by
          have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hge
          linarith
        exact (mul_eq_zero.mp hfac).resolve_left hn1
  have hW : W = 0 := by
    ext n
    rw [hW_zero n, map_zero]
  exact sub_eq_zero.mp hW

lemma eq_6_Dq_J :
    6 * Dq phiZero = e2Series * phiZero + eisensteinFour - 2 * phiZero ^ 2 := by
  have hhs : PowerSeries.HasSubst ((PowerSeries.X : QSeries) ^ 2) :=
    PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
  have hDE2_sq : 12 * (Dq e2Series).subst ((PowerSeries.X : QSeries) ^ 2) =
      (e2Series.subst ((PowerSeries.X : QSeries) ^ 2)) ^ 2 -
        eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2) := by
    have h := congrArg (PowerSeries.subst ((PowerSeries.X : QSeries) ^ 2)) ramanujan_E2
    simpa only [PowerSeries.subst_mul hhs, PowerSeries.subst_sub hhs, PowerSeries.subst_pow hhs,
      subst_ofNat hhs] using h
  have hDJ' : 12 * Dq phiZero =
      4 * (12 * (Dq e2Series).subst ((PowerSeries.X : QSeries) ^ 2)) - 12 * Dq e2Series := by
    rw [phiZero_eq_e2, Dq_sub, Dq_ofNat_mul, Dq_subst_X_sq]
    ring
  rw [hDE2_sq, ramanujan_E2] at hDJ'
  have h2E2 : 2 * e2Series.subst ((PowerSeries.X : QSeries) ^ 2) = phiZero + e2Series := by
    linear_combination -phiZero_eq_e2
  have h2sq : 4 * e2Series.subst ((PowerSeries.X : QSeries) ^ 2) ^ 2 =
      (phiZero + e2Series) ^ 2 := by
    linear_combination (2 * e2Series.subst ((PowerSeries.X : QSeries) ^ 2) + (phiZero + e2Series)) * h2E2
  have h12 : 12 * Dq phiZero =
      2 * (e2Series * phiZero + eisensteinFour - 2 * phiZero ^ 2) := by
    linear_combination hDJ' + h2sq - level2_E4_sq
  have hzero : (2 : QSeries) *
      (6 * Dq phiZero - (e2Series * phiZero + eisensteinFour - 2 * phiZero ^ 2)) = 0 := by
    linear_combination h12
  have h2ne : (2 : QSeries) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp only [map_zero, map_ofNat] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left h2ne)

lemma eq_E6_sum :
    8 * eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2) + eisensteinSix =
      15 * phiZero ^ 3 - 6 * phiZero * eisensteinFour := by
  have hhs : PowerSeries.HasSubst ((PowerSeries.X : QSeries) ^ 2) :=
    PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
  have hDE4_sq : 3 * (Dq eisensteinFour).subst ((PowerSeries.X : QSeries) ^ 2) =
      e2Series.subst ((PowerSeries.X : QSeries) ^ 2) *
        eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2) -
      eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2) := by
    have h := congrArg (PowerSeries.subst ((PowerSeries.X : QSeries) ^ 2)) ramanujan_E4
    simpa only [PowerSeries.subst_mul hhs, PowerSeries.subst_sub hhs, subst_ofNat hhs] using h
  have hdiff : Dq (4 * eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2)) =
      Dq (5 * phiZero ^ 2 - eisensteinFour) := congrArg Dq level2_E4_sq
  rw [Dq_ofNat_mul, Dq_subst_X_sq, Dq_sub, Dq_ofNat_mul, Dq_sq] at hdiff
  have h2E2 : 2 * e2Series.subst ((PowerSeries.X : QSeries) ^ 2) = phiZero + e2Series := by
    linear_combination -phiZero_eq_e2
  linear_combination -3 * hdiff + 8 * hDE4_sq - 5 * phiZero * eq_6_Dq_J + ramanujan_E4
    + 4 * eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2) * h2E2
    + (phiZero + e2Series) * level2_E4_sq

lemma eq_E6_diff :
    8 * eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2) - 4 * eisensteinSix =
      9 * phiZero * eisensteinFour - 5 * phiZero ^ 3 := by
  have hhs : PowerSeries.HasSubst ((PowerSeries.X : QSeries) ^ 2) :=
    PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
  have hDE6_sq : 2 * (Dq eisensteinSix).subst ((PowerSeries.X : QSeries) ^ 2) =
      e2Series.subst ((PowerSeries.X : QSeries) ^ 2) *
        eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2) -
      (eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2)) ^ 2 := by
    have h := congrArg (PowerSeries.subst ((PowerSeries.X : QSeries) ^ 2)) ramanujan_E6
    simpa only [PowerSeries.subst_mul hhs, PowerSeries.subst_sub hhs, PowerSeries.subst_pow hhs,
      subst_ofNat hhs] using h
  have hdiff : Dq (8 * eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2) + eisensteinSix) =
      Dq (15 * phiZero ^ 3 - 6 * phiZero * eisensteinFour) := congrArg Dq eq_E6_sum
  rw [Dq_add, Dq_ofNat_mul, Dq_subst_X_sq, Dq_sub, Dq_ofNat_mul, Dq_cube,
    Dq_mul, Dq_ofNat_mul] at hdiff
  have h2E2 : 2 * e2Series.subst ((PowerSeries.X : QSeries) ^ 2) = phiZero + e2Series := by
    linear_combination -phiZero_eq_e2
  have hE4sq2 : 16 * (eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2)) ^ 2 =
      (5 * phiZero ^ 2 - eisensteinFour) ^ 2 := by
    linear_combination (4 * eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2) +
      (5 * phiZero ^ 2 - eisensteinFour)) * level2_E4_sq
  have hmul : phiZero *
      (8 * eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2) - 4 * eisensteinSix -
        (9 * phiZero * eisensteinFour - 5 * phiZero ^ 3)) = 0 := by
    linear_combination 2 * hdiff - 16 * hDE6_sq - ramanujan_E6
      - 8 * eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2) * h2E2
      + hE4sq2 - e2Series * eq_E6_sum
      + (15 * phiZero ^ 2 - 2 * eisensteinFour) * eq_6_Dq_J
      - 4 * phiZero * ramanujan_E4
  have hJne : phiZero ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    rw [coeff_phiZero_odd 0, if_pos rfl, map_zero] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hJne)

lemma eq_E6_J_E4 :
    eisensteinSix = 4 * phiZero ^ 3 - 3 * phiZero * eisensteinFour := by
  have h5 : (5 : QSeries) * (eisensteinSix - (4 * phiZero ^ 3 - 3 * phiZero * eisensteinFour)) = 0 := by
    linear_combination eq_E6_sum - eq_E6_diff
  have h5ne : (5 : QSeries) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp only [map_zero, map_ofNat] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left h5ne)

lemma eq_8_E6_sq :
    8 * eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2) =
      11 * phiZero ^ 3 - 3 * phiZero * eisensteinFour := by
  linear_combination eq_E6_sum - eq_E6_J_E4

lemma eq_E4_hauptmodul :
    (1 + 64 * hauptmodul) * eisensteinFour = (1 + 256 * hauptmodul) * phiZero ^ 2 := by
  have hhs : PowerSeries.HasSubst ((PowerSeries.X : QSeries) ^ 2) :=
    PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
  have hD1 : 1728 * deltaSeries =
      (eisensteinFour - phiZero ^ 2) * (4 * phiZero ^ 2 - eisensteinFour) ^ 2 := by
    linear_combination delta_eq_E4_cube_sub_E6_sq
      - (eisensteinSix + (4 * phiZero ^ 3 - 3 * phiZero * eisensteinFour)) * eq_E6_J_E4
  have hDsq : 1728 * (hauptmodul * deltaSeries) =
      (eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2)) ^ 3 -
      (eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2)) ^ 2 := by
    have h := congrArg (PowerSeries.subst ((PowerSeries.X : QSeries) ^ 2)) delta_eq_E4_cube_sub_E6_sq
    rw [PowerSeries.subst_mul hhs, subst_ofNat hhs, delta_subst_X_sq,
      PowerSeries.subst_sub hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_pow hhs] at h
    exact h
  have hE4_cube : 64 * (eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2)) ^ 3 =
      (5 * phiZero ^ 2 - eisensteinFour) ^ 3 := by
    linear_combination ((4 * eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2)) ^ 2
      + (4 * eisensteinFour.subst ((PowerSeries.X : QSeries) ^ 2)) * (5 * phiZero ^ 2 - eisensteinFour)
      + (5 * phiZero ^ 2 - eisensteinFour) ^ 2) * level2_E4_sq
  have hE6_sq : 64 * (eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2)) ^ 2 =
      (11 * phiZero ^ 3 - 3 * phiZero * eisensteinFour) ^ 2 := by
    linear_combination (8 * eisensteinSix.subst ((PowerSeries.X : QSeries) ^ 2)
      + (11 * phiZero ^ 3 - 3 * phiZero * eisensteinFour)) * eq_8_E6_sq
  have hD2 : 64 * (1728 * (hauptmodul * deltaSeries)) =
      (eisensteinFour - phiZero ^ 2) ^ 2 * (4 * phiZero ^ 2 - eisensteinFour) := by
    linear_combination 64 * hDsq + hE4_cube - hE6_sq
  have hfac : (eisensteinFour - phiZero ^ 2) * (4 * phiZero ^ 2 - eisensteinFour) *
      ((1 + 64 * hauptmodul) * eisensteinFour - (1 + 256 * hauptmodul) * phiZero ^ 2) = 0 := by
    linear_combination 64 * hauptmodul * hD1 - hD2
  have hne1 : eisensteinFour - phiZero ^ 2 ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    rw [map_sub, map_zero, pow_two, coeff_one_mul] at h1
    simp [coeff_eisensteinFour, coeff_phiZero_odd, divisorPowerSum_one, divisorOddSum,
      Nat.divisors_one] at h1
    norm_num at h1
  have hne2 : 4 * phiZero ^ 2 - eisensteinFour ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    rw [map_sub, map_zero, coeff_ofNat_mul, pow_two, coeff_zero_mul] at h0
    simp [coeff_eisensteinFour, coeff_phiZero_odd] at h0
    norm_num at h0
  have hprod_ne : (eisensteinFour - phiZero ^ 2) * (4 * phiZero ^ 2 - eisensteinFour) ≠ 0 :=
    mul_ne_zero hne1 hne2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hprod_ne)

lemma eq_E6_hauptmodul :
    (1 + 64 * hauptmodul) * eisensteinSix = (1 - 512 * hauptmodul) * phiZero ^ 3 := by
  linear_combination (1 + 64 * hauptmodul) * eq_E6_J_E4 - 3 * phiZero * eq_E4_hauptmodul

noncomputable def xSeries : QSeries :=
  hauptmodul * (1 + 64 * hauptmodul)⁻¹

lemma constantCoeff_one_add_64_t :
    PowerSeries.constantCoeff (1 + 64 * hauptmodul) = 1 := by
  simp [constantCoeff_hauptmodul]

lemma constantCoeff_xSeries : PowerSeries.constantCoeff xSeries = 0 := by
  simp [xSeries, constantCoeff_hauptmodul]

lemma one_add_64_t_mul_inv :
    (1 + 64 * hauptmodul) * (1 + 64 * hauptmodul)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_one_add_64_t]; norm_num)

lemma xSeries_mul_denom :
    xSeries * (1 + 64 * hauptmodul) = hauptmodul := by
  rw [xSeries, mul_assoc, mul_comm ((1 + 64 * hauptmodul)⁻¹), one_add_64_t_mul_inv, mul_one]

lemma one_sub_64_x :
    1 - 64 * xSeries = (1 + 64 * hauptmodul)⁻¹ := by
  have hmul : (1 - 64 * xSeries) * (1 + 64 * hauptmodul) = 1 := by
    linear_combination -64 * xSeries_mul_denom
  exact (PowerSeries.eq_inv_iff_mul_eq_one
    (by rw [constantCoeff_one_add_64_t]; norm_num)).mpr hmul

lemma Dq_xSeries :
    Dq xSeries = xSeries * (1 - 64 * xSeries) * phiZero := by
  have hdiff : Dq (xSeries * (1 + 64 * hauptmodul)) = Dq hauptmodul :=
    congrArg Dq xSeries_mul_denom
  rw [Dq_mul, Dq_add, Dq_one, zero_add, Dq_ofNat_mul, Dq_hauptmodul] at hdiff
  have h1 : (1 + 64 * hauptmodul) * (Dq xSeries - xSeries * (1 - 64 * xSeries) * phiZero) = 0 := by
    linear_combination hdiff - (1 - 64 * xSeries) * phiZero * xSeries_mul_denom
  have hne : (1 + 64 * hauptmodul) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [constantCoeff_one_add_64_t, map_zero] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)

lemma ode_phiZero :
    2 * phiZero * Dq (Dq phiZero) - 3 * (Dq phiZero) ^ 2 =
      48 * xSeries * (1 - 64 * xSeries) * phiZero ^ 4 := by
  have hdiff : Dq (6 * Dq phiZero) =
      Dq (e2Series * phiZero + eisensteinFour - 2 * phiZero ^ 2) :=
    congrArg Dq eq_6_Dq_J
  rw [Dq_ofNat_mul, Dq_sub, Dq_add, Dq_mul, Dq_ofNat_mul, Dq_sq] at hdiff
  have hstep : 36 * (2 * phiZero * Dq (Dq phiZero) - 3 * (Dq phiZero) ^ 2) =
      4 * phiZero ^ 4 + 3 * eisensteinFour * phiZero ^ 2 - 3 * eisensteinFour ^ 2 -
        4 * eisensteinSix * phiZero := by
    linear_combination 12 * phiZero * hdiff + phiZero ^ 2 * ramanujan_E2
      + 4 * phiZero * ramanujan_E4
      - (e2Series * phiZero + 18 * Dq phiZero + 2 * phiZero ^ 2 + 3 * eisensteinFour) * eq_6_Dq_J
  have hE4_sq : (1 + 64 * hauptmodul) ^ 2 * eisensteinFour ^ 2 =
      (1 + 256 * hauptmodul) ^ 2 * phiZero ^ 4 := by
    linear_combination ((1 + 64 * hauptmodul) * eisensteinFour +
      (1 + 256 * hauptmodul) * phiZero ^ 2) * eq_E4_hauptmodul
  have hmul : 36 * (1 + 64 * hauptmodul) ^ 2 *
      (2 * phiZero * Dq (Dq phiZero) - 3 * (Dq phiZero) ^ 2 -
        48 * xSeries * (1 - 64 * xSeries) * phiZero ^ 4) = 0 := by
    have hden : (1 - 64 * xSeries) * (1 + 64 * hauptmodul) = 1 := by
      rw [one_sub_64_x, mul_comm, one_add_64_t_mul_inv]
    linear_combination (1 + 64 * hauptmodul) ^ 2 * hstep
      + 3 * (1 + 64 * hauptmodul) * phiZero ^ 2 * eq_E4_hauptmodul
      - 3 * hE4_sq
      - 4 * (1 + 64 * hauptmodul) * phiZero * eq_E6_hauptmodul
      - 1728 * phiZero ^ 4 * xSeries * (1 + 64 * hauptmodul) * hden
      - 1728 * phiZero ^ 4 * xSeries_mul_denom
  have hne : (36 : QSeries) * (1 + 64 * hauptmodul) ^ 2 ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp only [map_mul, map_ofNat, map_pow, constantCoeff_one_add_64_t, one_pow,
      mul_one, map_zero] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

/-! ### Section 6: Hypergeometric series `hyperF`, square root `hSeries`, and ODE uniqueness -/

def uCoeff (m : ℕ) : ℕ :=
  (4 * m).choose (2 * m) * (2 * m).choose m

lemma uCoeff_zero : uCoeff 0 = 1 := by decide

lemma uCoeff_one : uCoeff 1 = 12 := by decide

lemma uCoeff_succ (m : ℕ) :
    (m + 1) ^ 2 * uCoeff (m + 1) = (64 * m ^ 2 + 64 * m + 12) * uCoeff m := by
  have h4s : (4 * (m + 1)).choose (2 * (m + 1)) * Nat.factorial (2 * (m + 1)) *
      Nat.factorial (2 * (m + 1)) = Nat.factorial (4 * (m + 1)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * (m + 1) ≤ 4 * (m + 1) by omega)
    rwa [show 4 * (m + 1) - 2 * (m + 1) = 2 * (m + 1) by omega] at h
  have h2s : (2 * (m + 1)).choose (m + 1) * Nat.factorial (m + 1) *
      Nat.factorial (m + 1) = Nat.factorial (2 * (m + 1)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
    rwa [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h
  have h4 : (4 * m).choose (2 * m) * Nat.factorial (2 * m) *
      Nat.factorial (2 * m) = Nat.factorial (4 * m) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
    rwa [show 4 * m - 2 * m = 2 * m by omega] at h
  have h2 : (2 * m).choose m * Nat.factorial m *
      Nat.factorial m = Nat.factorial (2 * m) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rwa [show 2 * m - m = m by omega] at h
  have hf4 : Nat.factorial (4 * (m + 1)) =
      (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * Nat.factorial (4 * m) := by
    rw [show 4 * (m + 1) = 4 * m + 3 + 1 by omega, Nat.factorial_succ,
      show 4 * m + 3 = 4 * m + 2 + 1 by omega, Nat.factorial_succ,
      show 4 * m + 2 = 4 * m + 1 + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    ring
  have hf2 : Nat.factorial (2 * (m + 1)) =
      (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hf1 : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
  set D := Nat.factorial (2 * (m + 1)) * Nat.factorial (m + 1) * Nat.factorial (m + 1)
  have hDpos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hDpos
  have hLHS : (m + 1) ^ 2 * uCoeff (m + 1) * D =
      (m + 1) ^ 2 * Nat.factorial (4 * (m + 1)) := by
    dsimp only [uCoeff, D]
    calc (m + 1) ^ 2 * ((4 * (m + 1)).choose (2 * (m + 1)) * (2 * (m + 1)).choose (m + 1)) *
          (Nat.factorial (2 * (m + 1)) * Nat.factorial (m + 1) * Nat.factorial (m + 1))
        = (m + 1) ^ 2 * ((4 * (m + 1)).choose (2 * (m + 1)) * Nat.factorial (2 * (m + 1)) *
            ((2 * (m + 1)).choose (m + 1) * Nat.factorial (m + 1) * Nat.factorial (m + 1))) := by
          ring
      _ = (m + 1) ^ 2 * ((4 * (m + 1)).choose (2 * (m + 1)) * Nat.factorial (2 * (m + 1)) *
            Nat.factorial (2 * (m + 1))) := by rw [h2s]
      _ = (m + 1) ^ 2 * Nat.factorial (4 * (m + 1)) := by rw [h4s]
  have hRHS : (64 * m ^ 2 + 64 * m + 12) * uCoeff m * D =
      (m + 1) ^ 2 * Nat.factorial (4 * (m + 1)) := by
    dsimp only [uCoeff, D]
    rw [hf2, hf1, hf4, ← h4]
    calc (64 * m ^ 2 + 64 * m + 12) * ((4 * m).choose (2 * m) * (2 * m).choose m) *
          ((2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) *
            ((m + 1) * Nat.factorial m) * ((m + 1) * Nat.factorial m))
        = (64 * m ^ 2 + 64 * m + 12) * (2 * m + 2) * (2 * m + 1) * (m + 1) ^ 2 *
          ((4 * m).choose (2 * m) * Nat.factorial (2 * m) *
            ((2 * m).choose m * Nat.factorial m * Nat.factorial m)) := by ring
      _ = (64 * m ^ 2 + 64 * m + 12) * (2 * m + 2) * (2 * m + 1) * (m + 1) ^ 2 *
          ((4 * m).choose (2 * m) * Nat.factorial (2 * m) * Nat.factorial (2 * m)) := by rw [h2]
      _ = (m + 1) ^ 2 * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) *
          ((4 * m).choose (2 * m) * Nat.factorial (2 * m) * Nat.factorial (2 * m))) := by ring
  rw [hLHS, hRHS]

noncomputable def hyperF : QSeries :=
  PowerSeries.mk fun m => (uCoeff m : ℚ)

lemma hyperF_ode :
    PowerSeries.derivative ℚ
      ((PowerSeries.X : QSeries) * (1 - 64 * PowerSeries.X) * PowerSeries.derivative ℚ hyperF) =
    12 * hyperF := by
  ext m
  rw [PowerSeries.coeff_derivative, coeff_ofNat_mul]
  have hmul : (PowerSeries.X : QSeries) * (1 - 64 * PowerSeries.X) * PowerSeries.derivative ℚ hyperF =
      PowerSeries.X * PowerSeries.derivative ℚ hyperF -
        64 * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℚ hyperF)) := by ring
  rw [hmul, map_sub, coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simp only [zero_add, hyperF, PowerSeries.coeff_mk, uCoeff_zero, uCoeff_one]
    norm_num
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [hyperF, PowerSeries.coeff_mk]
    have hrec : ((k + 1 + 1 : ℕ) : ℚ) ^ 2 * (uCoeff (k + 1 + 1) : ℚ) =
        (64 * ((k + 1 : ℕ) : ℚ) ^ 2 + 64 * ((k + 1 : ℕ) : ℚ) + 12) * (uCoeff (k + 1) : ℚ) := by
      exact_mod_cast uCoeff_succ (k + 1)
    push_cast at hrec ⊢
    linear_combination hrec

noncomputable def gSeries : QSeries :=
  hyperF.subst xSeries

lemma constantCoeff_gSeries : PowerSeries.constantCoeff gSeries = 1 := by
  rw [gSeries, constantCoeff_subst_of_zero constantCoeff_xSeries,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [hyperF, uCoeff_zero]

lemma constantCoeff_phiZero : PowerSeries.constantCoeff phiZero = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_phiZero_odd 0, if_pos rfl]

lemma phiZero_mul_inv : phiZero * phiZero⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel phiZero (by rw [constantCoeff_phiZero]; norm_num)

lemma inv_mul_phiZero : phiZero⁻¹ * phiZero = 1 :=
  PowerSeries.inv_mul_cancel phiZero (by rw [constantCoeff_phiZero]; norm_num)

lemma ode_gSeries :
    Dq (phiZero⁻¹ * Dq gSeries) =
      12 * xSeries * (1 - 64 * xSeries) * phiZero * gSeries := by
  have hx : PowerSeries.HasSubst xSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_xSeries
  have hstep : phiZero⁻¹ * Dq gSeries =
      ((PowerSeries.X : QSeries) * (1 - 64 * PowerSeries.X) *
        PowerSeries.derivative ℚ hyperF).subst xSeries := by
    rw [gSeries, Dq_subst hx, Dq_xSeries, PowerSeries.subst_mul hx, PowerSeries.subst_mul hx,
      PowerSeries.subst_X hx, PowerSeries.subst_sub hx, subst_one hx,
      PowerSeries.subst_mul hx, subst_ofNat hx, PowerSeries.subst_X hx]
    calc phiZero⁻¹ * ((PowerSeries.derivative ℚ hyperF).subst xSeries *
            (xSeries * (1 - 64 * xSeries) * phiZero))
        = (phiZero⁻¹ * phiZero) * (xSeries * (1 - 64 * xSeries) *
            (PowerSeries.derivative ℚ hyperF).subst xSeries) := by ring
      _ = xSeries * (1 - 64 * xSeries) *
            (PowerSeries.derivative ℚ hyperF).subst xSeries := by rw [inv_mul_phiZero, one_mul]
  rw [hstep, Dq_subst hx, hyperF_ode, PowerSeries.subst_mul hx, subst_ofNat hx, Dq_xSeries]
  dsimp only [gSeries]
  ring

noncomputable def hSeries : QSeries :=
  (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (phiZero - 1)

lemma constantCoeff_phiZero_sub_one :
    PowerSeries.constantCoeff (phiZero - 1) = 0 := by
  simp [constantCoeff_phiZero]

lemma constantCoeff_hSeries : PowerSeries.constantCoeff hSeries = 1 := by
  rw [hSeries, constantCoeff_subst_of_zero constantCoeff_phiZero_sub_one,
    PowerSeries.binomialSeries_constantCoeff]

lemma hSeries_sq : hSeries ^ 2 = phiZero := by
  have hhs : PowerSeries.HasSubst (phiZero - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_phiZero_sub_one
  have hbin : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + PowerSeries.X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  rw [hSeries, ← PowerSeries.subst_pow hhs, hbin, PowerSeries.subst_add hhs,
    subst_one hhs, PowerSeries.subst_X hhs]
  ring

lemma ode_hSeries :
    Dq (phiZero⁻¹ * Dq hSeries) =
      12 * xSeries * (1 - 64 * xSeries) * phiZero * hSeries := by
  have h1 : 2 * hSeries * Dq hSeries = Dq phiZero := by
    have h := congrArg Dq hSeries_sq
    rwa [Dq_sq] at h
  have h2 : 2 * (Dq hSeries) ^ 2 + 2 * hSeries * Dq (Dq hSeries) = Dq (Dq phiZero) := by
    have h := congrArg Dq h1
    rw [Dq_mul, Dq_ofNat_mul] at h
    linear_combination h
  have hDinv : Dq (phiZero⁻¹ * Dq hSeries) =
      phiZero⁻¹ * Dq (Dq hSeries) - (phiZero⁻¹) ^ 2 * Dq phiZero * Dq hSeries := by
    rw [Dq_mul, Dq_inv]
    ring
  have hJinv2 : phiZero ^ 2 * (phiZero⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, phiZero_mul_inv, one_pow]
  have hLHS : 4 * phiZero ^ 2 * hSeries * Dq (phiZero⁻¹ * Dq hSeries) =
      2 * phiZero * Dq (Dq phiZero) - 3 * (Dq phiZero) ^ 2 := by
    rw [hDinv]
    have hA : 4 * phiZero ^ 2 * hSeries * (phiZero⁻¹ * Dq (Dq hSeries)) =
        4 * phiZero * hSeries * Dq (Dq hSeries) := by
      calc 4 * phiZero ^ 2 * hSeries * (phiZero⁻¹ * Dq (Dq hSeries))
          = 4 * phiZero * (phiZero * phiZero⁻¹) * hSeries * Dq (Dq hSeries) := by ring
        _ = 4 * phiZero * hSeries * Dq (Dq hSeries) := by rw [phiZero_mul_inv, mul_one]
    have hB : 4 * phiZero ^ 2 * hSeries * ((phiZero⁻¹) ^ 2 * Dq phiZero * Dq hSeries) =
        4 * hSeries * Dq phiZero * Dq hSeries := by
      calc 4 * phiZero ^ 2 * hSeries * ((phiZero⁻¹) ^ 2 * Dq phiZero * Dq hSeries)
          = 4 * (phiZero ^ 2 * (phiZero⁻¹) ^ 2) * hSeries * Dq phiZero * Dq hSeries := by ring
        _ = 4 * hSeries * Dq phiZero * Dq hSeries := by rw [hJinv2, mul_one]
    rw [mul_sub, hA, hB]
    linear_combination 2 * phiZero * h2
      - (2 * hSeries * Dq hSeries + 3 * Dq phiZero) * h1
      + 4 * (Dq hSeries) ^ 2 * hSeries_sq
  have hRHS : 4 * phiZero ^ 2 * hSeries * (12 * xSeries * (1 - 64 * xSeries) * phiZero * hSeries) =
      48 * xSeries * (1 - 64 * xSeries) * phiZero ^ 4 := by
    linear_combination 48 * xSeries * (1 - 64 * xSeries) * phiZero ^ 3 * hSeries_sq
  have hmul : 4 * phiZero ^ 2 * hSeries *
      (Dq (phiZero⁻¹ * Dq hSeries) - 12 * xSeries * (1 - 64 * xSeries) * phiZero * hSeries) = 0 := by
    rw [mul_sub, hLHS, hRHS, ode_phiZero, sub_self]
  have hne : 4 * phiZero ^ 2 * hSeries ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp only [map_mul, map_ofNat, map_pow, constantCoeff_phiZero, constantCoeff_hSeries,
      one_pow, mul_one, map_zero] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

lemma gSeries_eq_hSeries : gSeries = hSeries := by
  set w : QSeries := gSeries - hSeries
  have hw0 : PowerSeries.coeff 0 w = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [w, constantCoeff_gSeries, constantCoeff_hSeries]
  have hode : Dq (phiZero⁻¹ * Dq w) =
      (12 * xSeries * (1 - 64 * xSeries) * phiZero) * w := by
    dsimp only [w]
    rw [Dq_sub, mul_sub, Dq_sub, ode_gSeries, ode_hSeries]
    ring
  have hcoeff0_A : PowerSeries.coeff 0 (12 * xSeries * (1 - 64 * xSeries) * phiZero) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [constantCoeff_xSeries]
  have hw_zero : ∀ n : ℕ, PowerSeries.coeff n w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hw0
      | succ m =>
        set n := m + 1
        have hEq := congrArg (PowerSeries.coeff n) hode
        rw [coeff_mul_eq_zero_of_const_zero hcoeff0_A ih, coeff_Dq] at hEq
        have hDw_lt : ∀ k < n, PowerSeries.coeff k (Dq w) = 0 := fun k hk => by
          rw [coeff_Dq, ih k hk, mul_zero]
        rw [coeff_mul_of_lt_zero hDw_lt, coeff_Dq,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
          constantCoeff_phiZero, inv_one, one_mul] at hEq
        have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hn_ne)).resolve_left hn_ne
  have hw : w = 0 := by
    ext n
    rw [hw_zero n, map_zero]
  exact sub_eq_zero.mp hw

lemma gSeries_sq : gSeries ^ 2 = phiZero := by
  rw [gSeries_eq_hSeries, hSeries_sq]

/-! ### Section 7: Integral primitive, composition, and `HasMagneticDepth 1 candidateFour` -/

noncomputable def primInt : PowerSeries ℤ :=
  PowerSeries.mk fun N =>
    if N = 0 then 0
    else ∑ r ∈ Finset.range N, ((uCoeff r * uCoeff (N - 1 - r) / N : ℕ) : ℤ)

lemma derivative_primInt_map
    (h1 : ∀ r s : ℕ, r + s + 1 ∣ uCoeff r * uCoeff s) :
    PowerSeries.derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) primInt) = hyperF ^ 2 := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_map, primInt, PowerSeries.coeff_mk,
    if_neg (Nat.succ_ne_zero n), pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i hyperF * PowerSeries.coeff j hyperF)]
  simp only [Int.coe_castRingHom, Int.cast_sum, Int.cast_natCast, Finset.sum_mul,
    hyperF, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt : r < n + 1 := Finset.mem_range.mp hr
  have hsub : n + 1 - 1 - r = n - r := by omega
  rw [hsub]
  have hdvd : n + 1 ∣ uCoeff r * uCoeff (n - r) := by
    have hsum : r + (n - r) + 1 = n + 1 := by omega
    rw [← hsum]
    exact h1 r (n - r)
  have hnat : (uCoeff r * uCoeff (n - r) / (n + 1)) * (n + 1) = uCoeff r * uCoeff (n - r) :=
    Nat.div_mul_cancel hdvd
  have hrat : ((uCoeff r * uCoeff (n - r) / (n + 1) : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) =
      (uCoeff r : ℚ) * (uCoeff (n - r) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hrat ⊢
  exact hrat

noncomputable def hauptmodulInt : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n
    ((PowerSeries.X : PowerSeries ℤ) *
      ∏ m ∈ Finset.range n, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) ^ 24)

lemma map_hauptmodulInt :
    PowerSeries.map (Int.castRingHom ℚ) hauptmodulInt = hauptmodul := by
  ext n
  rw [PowerSeries.coeff_map, hauptmodulInt, hauptmodul, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, ← PowerSeries.coeff_map]
  simp only [map_mul, PowerSeries.map_X, map_prod, map_pow, map_add, map_one]

lemma constantCoeff_hauptmodulInt : PowerSeries.constantCoeff hauptmodulInt = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hauptmodulInt, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_X_mul]

noncomputable def denomInt : PowerSeries ℤ :=
  1 + 64 * hauptmodulInt

lemma constantCoeff_denomInt : PowerSeries.constantCoeff denomInt = (1 : ℤˣ) := by
  simp [denomInt, constantCoeff_hauptmodulInt]

noncomputable def xInt : PowerSeries ℤ :=
  hauptmodulInt * PowerSeries.invOfUnit denomInt 1

lemma constantCoeff_xInt : PowerSeries.constantCoeff xInt = 0 := by
  simp [xInt, constantCoeff_hauptmodulInt]

lemma map_xInt :
    PowerSeries.map (Int.castRingHom ℚ) xInt = xSeries := by
  have hinv_int : PowerSeries.invOfUnit denomInt 1 * denomInt = 1 :=
    PowerSeries.invOfUnit_mul denomInt 1 constantCoeff_denomInt
  have hinv_rat : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit denomInt 1) *
      (1 + 64 * hauptmodul) = 1 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hinv_int
    simpa only [denomInt, map_mul, map_add, map_one, map_ofNat, map_hauptmodulInt] using h
  have hinv_eq : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit denomInt 1) =
      (1 + 64 * hauptmodul)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one (by rw [constantCoeff_one_add_64_t]; norm_num)).mpr hinv_rat
  rw [xInt, map_mul, map_hauptmodulInt, hinv_eq, xSeries]

end ShvetsBridge

open OMA.S_arxiv_2404_04085 in
theorem OMA.solution : OMA.R_arxiv_2404_04085_R1_H1_R2.H2 := by
  intro h1
  have h1' : ∀ r s : ℕ, r + s + 1 ∣ ShvetsBridge.uCoeff r * ShvetsBridge.uCoeff s := h1
  set QInt : PowerSeries ℤ := ShvetsBridge.primInt.subst ShvetsBridge.xInt
  set QRat : QSeries := PowerSeries.map (Int.castRingHom ℚ) QInt
  have hxInt_subst : PowerSeries.HasSubst ShvetsBridge.xInt :=
    PowerSeries.HasSubst.of_constantCoeff_zero' ShvetsBridge.constantCoeff_xInt
  have hx_subst : PowerSeries.HasSubst ShvetsBridge.xSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' ShvetsBridge.constantCoeff_xSeries
  have hQRat : QRat =
      (PowerSeries.map (Int.castRingHom ℚ) ShvetsBridge.primInt).subst ShvetsBridge.xSeries := by
    dsimp only [QRat, QInt]
    have hms : PowerSeries.map (Int.castRingHom ℚ) (ShvetsBridge.primInt.subst ShvetsBridge.xInt) =
        (PowerSeries.map (Int.castRingHom ℚ) ShvetsBridge.primInt).subst
          (PowerSeries.map (Int.castRingHom ℚ) ShvetsBridge.xInt) :=
      PowerSeries.map_subst (h := Int.castRingHom ℚ) hxInt_subst ShvetsBridge.primInt
    rw [hms, ShvetsBridge.map_xInt]
  have hDqQ : ShvetsBridge.Dq QRat = candidateFour := by
    have hDq1 : ShvetsBridge.Dq QRat =
        phiZero ^ 2 * ShvetsBridge.xSeries * (1 - 64 * ShvetsBridge.xSeries) := by
      rw [hQRat, ShvetsBridge.Dq_subst hx_subst, ShvetsBridge.derivative_primInt_map h1',
        PowerSeries.subst_pow hx_subst, ShvetsBridge.Dq_xSeries]
      change ShvetsBridge.gSeries ^ 2 *
        (ShvetsBridge.xSeries * (1 - 64 * ShvetsBridge.xSeries) * phiZero) = _
      rw [ShvetsBridge.gSeries_sq]
      ring
    have h3den_ne : PowerSeries.constantCoeff (3 * (1 + 64 * hauptmodul)) ≠ 0 := by
      rw [map_mul, map_ofNat, ShvetsBridge.constantCoeff_one_add_64_t, mul_one]
      norm_num
    have h3den_cancel : (3 * (1 + 64 * hauptmodul)) * (3 * (1 + 64 * hauptmodul))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ h3den_ne
    have hmul_eq : 3 * (1 + 64 * hauptmodul) ^ 2 * (ShvetsBridge.Dq QRat - candidateFour) = 0 := by
      have hLHS : 3 * (1 + 64 * hauptmodul) ^ 2 * ShvetsBridge.Dq QRat =
          3 * hauptmodul * phiZero ^ 2 := by
        rw [hDq1]
        have hden : (1 - 64 * ShvetsBridge.xSeries) * (1 + 64 * hauptmodul) = 1 := by
          rw [ShvetsBridge.one_sub_64_x, mul_comm, ShvetsBridge.one_add_64_t_mul_inv]
        calc 3 * (1 + 64 * hauptmodul) ^ 2 *
              (phiZero ^ 2 * ShvetsBridge.xSeries * (1 - 64 * ShvetsBridge.xSeries))
            = 3 * phiZero ^ 2 * (ShvetsBridge.xSeries * (1 + 64 * hauptmodul)) *
              ((1 - 64 * ShvetsBridge.xSeries) * (1 + 64 * hauptmodul)) := by ring
          _ = 3 * hauptmodul * phiZero ^ 2 := by
              rw [ShvetsBridge.xSeries_mul_denom, hden]; ring
      have hRHS : 3 * (1 + 64 * hauptmodul) ^ 2 * candidateFour =
          3 * hauptmodul * phiZero ^ 2 := by
        dsimp only [candidateFour]
        calc 3 * (1 + 64 * hauptmodul) ^ 2 *
              (hauptmodul * (4 * phiZero ^ 2 - eisensteinFour) * (3 * (1 + 64 * hauptmodul))⁻¹)
            = hauptmodul * (1 + 64 * hauptmodul) * (4 * phiZero ^ 2 - eisensteinFour) *
              ((3 * (1 + 64 * hauptmodul)) * (3 * (1 + 64 * hauptmodul))⁻¹) := by ring
          _ = hauptmodul * (1 + 64 * hauptmodul) * (4 * phiZero ^ 2 - eisensteinFour) := by
              rw [h3den_cancel, mul_one]
          _ = 3 * hauptmodul * phiZero ^ 2 := by
              linear_combination -hauptmodul * ShvetsBridge.eq_E4_hauptmodul
      rw [mul_sub, hLHS, hRHS, sub_self]
    have hne : (3 : QSeries) * (1 + 64 * hauptmodul) ^ 2 ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      simp only [map_mul, map_ofNat, map_pow, ShvetsBridge.constantCoeff_one_add_64_t,
        one_pow, mul_one, map_zero] at this
      norm_num at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left hne)
  constructor
  · rw [← hDqQ, ShvetsBridge.coeff_Dq]
    simp
  · refine ⟨1, Nat.one_pos, fun n _ => ?_⟩
    refine ⟨PowerSeries.coeff n QInt, ?_⟩
    rw [← hDqQ, ShvetsBridge.coeff_Dq, Nat.cast_one, one_mul, pow_one]
    dsimp only [QRat]
    rw [PowerSeries.coeff_map]
    simp only [Int.coe_castRingHom]
    ring
