import OMAStatements.S_arxiv_2101_01674
import Mathlib

-- Problem: arXiv 2101.01674, Lemma lemma:mtc (an exponential sum)
-- Credit: @yhay81
-- Proof: z = exp(r pi i / p) has z^p = -1 and z^k = 1 only for 2p | k (r odd, coprime to p).
-- With S(y) = sum_{m=1}^{p-1} y^m and H(y) = S(y) + S(1/y): H(1) = 2(p-1), H(y) = -2 if
-- y^p = 1, y != 1, and H(y) = 0 if y^p = -1 (geometric sums). The parity-restricted sum of
-- x^m + x^(-m) is (H(x) + (-1)^s H(-x)) / 2, and T = that for x = z^(j+l) minus that for
-- x = z^(j-l); the seven cases are the resulting bookkeeping.

namespace OMA.PArxiv2101_01674

open Finset Complex OMA.S_arxiv_2101_01674

noncomputable def S (p : ℕ) (y : ℂ) : ℂ := ∑ m ∈ Icc 1 (p - 1), y ^ m

theorem S_eq (p : ℕ) (hp : 1 ≤ p) (y : ℂ) : S p y = ∑ m ∈ range p, y ^ m - 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [S, sum_range_succ', Nat.add_sub_cancel, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, pow_zero]
  ring_nf

noncomputable def H (p : ℕ) (y : ℂ) : ℂ := S p y + S p y⁻¹

theorem H_val (p : ℕ) (hp : 2 ≤ p) (y : ℂ) (hy : y ^ p = 1 ∨ y ^ p = -1) :
    H p y = if y = 1 then 2 * ((p : ℂ) - 1) else if y ^ p = 1 then -2 else 0 := by
  have y0 : y ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hy; norm_num at hy
  split_ifs with h1 h2
  · subst h1; rw [H, inv_one, S_eq p (by omega)]; simp; ring
  · have h1' : y⁻¹ ≠ 1 := by intro h; apply h1; rw [← inv_inv y, h, inv_one]
    have h2' : y⁻¹ ^ p = 1 := by rw [inv_pow, h2, inv_one]
    rw [H, S_eq p (by omega), S_eq p (by omega), geom_sum_eq h1, geom_sum_eq h1', h2, h2']
    simp; norm_num
  · have h3 : y ^ p = -1 := hy.resolve_left h2
    have h1' : y⁻¹ ≠ 1 := by intro h; apply h1; rw [← inv_inv y, h, inv_one]
    have h3' : y⁻¹ ^ p = -1 := by rw [inv_pow, h3]; norm_num
    rw [H, S_eq p (by omega), S_eq p (by omega), geom_sum_eq h1, geom_sum_eq h1', h3, h3']
    have d1 : y - 1 ≠ 0 := sub_ne_zero.2 h1
    have d2 : y⁻¹ - 1 ≠ 0 := sub_ne_zero.2 h1'
    field_simp
    ring

theorem filt (p s : ℕ) (hs : s ≤ 1) (f g : ℕ → ℂ) (hf : ∀ m, f m = (-1) ^ m * g m) :
    ∑ m ∈ (Icc 1 (p - 1)).filter (fun m => m % 2 = s), g m =
      (∑ m ∈ Icc 1 (p - 1), g m + (-1) ^ s * ∑ m ∈ Icc 1 (p - 1), f m) / 2 := by
  rw [sum_filter, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [hf m]
  rcases Nat.even_or_odd m with hm | hm
  · have : m % 2 = 0 := Nat.even_iff.1 hm
    rw [hm.neg_one_pow]
    interval_cases s <;> simp [this]
  · have : m % 2 = 1 := Nat.odd_iff.1 hm
    rw [hm.neg_one_pow]
    interval_cases s <;> simp [this]

theorem B_eq (p s : ℕ) (hs : s ≤ 1) (x : ℂ) :
    ∑ m ∈ (Icc 1 (p - 1)).filter (fun m => m % 2 = s), (x ^ m + x⁻¹ ^ m) =
      (H p x + (-1) ^ s * H p (-x)) / 2 := by
  rw [filt p s hs (fun m => (-x) ^ m + (-x)⁻¹ ^ m)]
  · simp only [H, S, sum_add_distrib]
  · intro m; rw [inv_neg, neg_pow, neg_pow x⁻¹]; ring

theorem Hn (p : ℕ) (hp : 2 ≤ p) (y : ℂ) (n : ℕ) (hy : y ^ p = (-1) ^ n) :
    H p y = if y = 1 then 2 * ((p : ℂ) - 1) else if Even n then -2 else 0 := by
  have hy' : y ^ p = 1 ∨ y ^ p = -1 := by
    rcases Nat.even_or_odd n with h | h
    · left; rw [hy, h.neg_one_pow]
    · right; rw [hy, h.neg_one_pow]
  rw [H_val p hp y hy']
  have : (y ^ p = 1) ↔ Even n := by
    rw [hy]; exact neg_one_pow_eq_one_iff_even (by norm_num)
  by_cases h1 : y = 1
  · simp [h1]
  · simp only [h1, if_false]
    by_cases h2 : Even n
    · rw [if_pos (this.2 h2), if_pos h2]
    · rw [if_neg (fun h => h2 (this.1 h)), if_neg h2]

end OMA.PArxiv2101_01674

open Finset Complex OMA.S_arxiv_2101_01674 OMA.PArxiv2101_01674 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01674.main := by
  intro p r j l s hp hr hrp hj1 hj2 hl1 hl2 hs
  set z : ℂ := Complex.exp (r * Real.pi * Complex.I / p) with hz
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hE : ∀ (K : ℤ) (m : ℕ), Complex.exp ((K : ℂ) * m * r * Real.pi / p * Complex.I) =
      (z ^ K) ^ m := by
    intro K m
    rw [← zpow_natCast, ← zpow_mul, hz, ← Complex.exp_int_mul]
    congr 1; push_cast; field_simp
  have zp : z ^ p = -1 := by
    rw [hz, ← Complex.exp_nat_mul]
    have : (p : ℂ) * (r * Real.pi * Complex.I / p) = (r : ℕ) * (Real.pi * Complex.I) := by
      field_simp
    rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hr.neg_one_pow]
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  have zone : ∀ k : ℤ, z ^ k = 1 → (2 * p : ℤ) ∣ k := by
    intro k hk
    rw [hz, ← Complex.exp_int_mul, Complex.exp_eq_one_iff] at hk
    obtain ⟨n, hn⟩ := hk
    have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 := by
      apply mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    have e : ((k * r : ℤ) : ℂ) = ((2 * p * n : ℤ) : ℂ) := by
      push_cast
      have := congrArg (fun w => w * p / (Real.pi * Complex.I)) hn
      field_simp at this
      linear_combination this
    have e' : k * r = 2 * p * n := by exact_mod_cast e
    have hc : IsCoprime (2 * p : ℤ) r := by
      rw [show (2 * p : ℤ) = ((2 * p : ℕ) : ℤ) by push_cast; ring, Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.mul_left (Nat.coprime_two_left.2 hr) hrp.symm
    exact hc.dvd_of_dvd_mul_right ⟨n, by rw [e']⟩
  have small : ∀ k : ℤ, z ^ k = 1 → -(2 * p : ℤ) < k → k < 2 * p → k = 0 := by
    intro k hk h1 h2
    obtain ⟨c, rfl⟩ := zone k hk
    have : c = 0 := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with hc | hc
      · have : c ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ c := by omega
        nlinarith
    rw [this, mul_zero]
  set x1 : ℂ := z ^ ((j : ℤ) + l) with hx1d
  set x2 : ℂ := z ^ ((j : ℤ) - l) with hx2d
  have hT : Tsum p r j l s =
      (H p x1 + (-1) ^ s * H p (-x1)) / 2 - (H p x2 + (-1) ^ s * H p (-x2)) / 2 := by
    rw [← B_eq p s hs x1, ← B_eq p s hs x2, ← sum_sub_distrib, Tsum]
    refine sum_congr rfl fun m _ => ?_
    have e1 := hE ((j : ℤ) + l) m
    have e2 := hE ((j : ℤ) - l) m
    have e3 := hE (-(j : ℤ) + l) m
    have e4 := hE (-(j : ℤ) - l) m
    push_cast at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    have i1 : z ^ (-(j : ℤ) + l) = x2⁻¹ := by rw [hx2d, ← zpow_neg]; congr 1; ring
    have i2 : z ^ (-(j : ℤ) - l) = x1⁻¹ := by rw [hx1d, ← zpow_neg]; congr 1; ring
    rw [i1, i2]
    ring
  have pw : ∀ k : ℤ, (z ^ k) ^ p = (-1 : ℂ) ^ k := by
    intro k; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zp]
  have px1 : x1 ^ p = (-1) ^ (j + l) := by
    rw [hx1d, pw, show (j : ℤ) + l = ((j + l : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have px2 : x2 ^ p = (-1) ^ (j + l) := by
    rw [hx2d, pw, show (j : ℤ) - l = ((j + l : ℕ) : ℤ) + (-2) * l by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_natCast, zpow_mul]
    norm_num
  have pn1 : (-x1) ^ p = (-1) ^ (p + (j + l)) := by rw [neg_pow, px1, ← pow_add]
  have pn2 : (-x2) ^ p = (-1) ^ (p + (j + l)) := by rw [neg_pow, px2, ← pow_add]
  have zpz : z ^ (p : ℤ) = -1 := by rw [zpow_natCast, zp]
  have hx1 : x1 ≠ 1 := by
    intro h; have := small _ h (by omega) (by omega); omega
  have hnx1 : -x1 = 1 ↔ j + l = p := by
    constructor
    · intro h
      have h' : z ^ ((j : ℤ) + l - p) = 1 := by
        rw [zpow_sub₀ z0, zpz, ← hx1d]; linear_combination h
      have := small _ h' (by omega) (by omega); omega
    · intro h
      rw [hx1d, show (j : ℤ) + l = p by exact_mod_cast h, zpz]; norm_num
  have hx2 : x2 = 1 ↔ j = l := by
    constructor
    · intro h; have := small _ h (by omega) (by omega); omega
    · intro h; rw [hx2d, h, sub_self, zpow_zero]
  have hnx2 : -x2 ≠ 1 := by
    intro h
    have h' : z ^ ((j : ℤ) - l - p) = 1 := by
      rw [zpow_sub₀ z0, zpz, ← hx2d]; linear_combination h
    have := small _ h' (by omega) (by omega); omega
  have H1 := Hn p hp x1 (j + l) px1
  have H2 := Hn p hp (-x1) (p + (j + l)) pn1
  have H3 := Hn p hp x2 (j + l) px2
  have H4 := Hn p hp (-x2) (p + (j + l)) pn2
  rw [if_neg hx1] at H1
  rw [if_neg hnx2] at H4
  simp only [propext hnx1] at H2
  simp only [propext hx2] at H3
  rw [hT, H1, H2, H3, H4]
  have hs' : s = 0 ∨ s = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpo hjl hjlo
    have a1 : ¬ Even (j + l) := Nat.not_even_iff_odd.2 hjlo
    have a2 : Even (p + (j + l)) := by
      rw [Nat.even_add]; simp [Nat.not_even_iff_odd.2 hpo, a1]
    by_cases hc : j + l = p
    · simp only [if_neg a1, if_pos a2, if_neg hjl, if_pos hc]; ring
    · simp only [if_neg a1, if_pos a2, if_neg hjl, if_neg hc]; ring
  · intro hpo hjl hjle
    have a2 : ¬ Even (p + (j + l)) := by
      rw [Nat.even_add]; simp [Nat.not_even_iff_odd.2 hpo, hjle]
    have hc : j + l ≠ p := by
      intro h; rw [h] at hjle; exact (Nat.not_even_iff_odd.2 hpo) hjle
    simp only [if_pos hjle, if_neg a2, if_neg hjl, if_neg hc]; ring
  · intro hpo hjl
    have a1 : Even (j + l) := ⟨j, by omega⟩
    have a2 : ¬ Even (p + (j + l)) := by
      rw [Nat.even_add]; simp [Nat.not_even_iff_odd.2 hpo, a1]
    have hc : j + l ≠ p := by
      intro h; rw [h] at a1; exact (Nat.not_even_iff_odd.2 hpo) a1
    simp only [if_pos a1, if_neg a2, if_pos hjl, if_neg hc]; ring
  · intro hpe hjl hjlo
    have a1 : ¬ Even (j + l) := Nat.not_even_iff_odd.2 hjlo
    have a2 : ¬ Even (p + (j + l)) := by
      rw [Nat.even_add]; simp [hpe, a1]
    have hc : j + l ≠ p := by
      intro h; rw [h] at a1; exact a1 hpe
    simp only [if_neg a1, if_neg a2, if_neg hjl, if_neg hc]; ring
  · intro hpe hjl hjle
    have a2 : Even (p + (j + l)) := by
      rw [Nat.even_add]; simp [hpe, hjle]
    by_cases hc : j + l = p
    · simp only [if_pos hjle, if_pos a2, if_neg hjl, if_pos hc]; ring
    · simp only [if_pos hjle, if_pos a2, if_neg hjl, if_neg hc]; ring
  · intro hpe hjl hs0
    have a1 : Even (j + l) := ⟨j, by omega⟩
    have a2 : Even (p + (j + l)) := by
      rw [Nat.even_add]; simp [hpe, a1]
    subst hs0
    by_cases hc : j + l = p
    · simp only [if_pos a1, if_pos a2, if_pos hjl, if_pos hc]; ring
    · simp only [if_pos a1, if_pos a2, if_pos hjl, if_neg hc]; ring
  · intro hpe hjl hs1
    have a1 : Even (j + l) := ⟨j, by omega⟩
    have a2 : Even (p + (j + l)) := by
      rw [Nat.even_add]; simp [hpe, a1]
    subst hs1
    by_cases hc : j + l = p
    · simp only [if_pos a1, if_pos a2, if_pos hjl, if_pos hc]; ring
    · simp only [if_pos a1, if_pos a2, if_pos hjl, if_neg hc]; ring

