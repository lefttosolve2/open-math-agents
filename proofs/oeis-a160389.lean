import OMAStatements.S_oeis_a160389
import Mathlib

open Filter Topology OMA.S_oeis_a160389 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160389.main := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.cos (Real.pi / 7) := ⟨_, rfl⟩
  have hpi := Real.pi_pos
  have hc1 : 1 / 2 < c := by
    rw [hcdef, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  have hc2 : c ≤ 1 := hcdef ▸ Real.cos_le_one _
  have hcub : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 := by
    have h3 : Real.cos (3 * (Real.pi / 7)) = 4 * c ^ 3 - 3 * c := by
      rw [Real.cos_three_mul, hcdef]
    have h2 : Real.cos (2 * (Real.pi / 7)) = 2 * c ^ 2 - 1 := by
      rw [Real.cos_two_mul, hcdef]
    have h4 : Real.cos (4 * (Real.pi / 7)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
      rw [show 4 * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring, Real.cos_two_mul, h2]
    have h43 : Real.cos (4 * (Real.pi / 7)) = - Real.cos (3 * (Real.pi / 7)) := by
      rw [show 4 * (Real.pi / 7) = Real.pi - 3 * (Real.pi / 7) by ring, Real.cos_pi_sub]
    have hprod : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
      rw [h4, h3] at h43
      linear_combination h43
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * c := ⟨_, rfl⟩
  have hrho : rho = r := by
    unfold rho
    rw [hr, hcdef]
  have hr3 : r ^ 3 - r ^ 2 - 2 * r + 1 = 0 := by
    rw [hr]
    linear_combination hcub
  have hr1 : 1 < r := by rw [hr]; linarith
  have hr2 : r ≤ 2 := by rw [hr]; linarith
  have hlo : 17 / 10 < r := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr h))
      (show (0 : ℝ) ≤ r + 17 / 10 by linarith)]
  have hhi : r < 185 / 100 := by
    by_contra h
    rw [not_lt] at h
    have h5 : 0 ≤ r ^ 2 + 85 / 100 * r - 4275 / 10000 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) h5]
  have n0 : numerator 0 = 1 := rfl
  have n1 : numerator 1 = 3 := rfl
  have n2 : numerator 2 = 10 := rfl
  have d0 : denominator 0 = 1 := rfl
  have d1 : denominator 1 = 2 := rfl
  have d2 : denominator 2 = 6 := rfl
  have hN : ∀ n, numerator (n + 3) =
      5 * numerator (n + 2) - 6 * numerator (n + 1) + numerator n := fun n => rfl
  have hD : ∀ n, denominator (n + 3) =
      5 * denominator (n + 2) - 6 * denominator (n + 1) + denominator n := fun n => rfl
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ,
      E = fun n => (numerator n : ℝ) - r * (denominator n : ℝ) := ⟨_, rfl⟩
  have hE3 : ∀ n, E (n + 3) = 5 * E (n + 2) - 6 * E (n + 1) + E n := by
    intro n
    rw [hE]
    simp only
    rw [hN, hD]
    push_cast
    ring
  have hy : ∀ n, E (n + 2) - (5 - r ^ 2) * E (n + 1) + (r ^ 4 - 5 * r ^ 2 + 6) * E n = 0 := by
    intro n
    induction n with
    | zero =>
      rw [hE]
      simp only
      rw [n0, n1, n2, d0, d1, d2]
      push_cast
      linear_combination (1 - r ^ 2) * hr3
    | succ n ih =>
      rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl, hE3]
      linear_combination (r ^ 2) * ih - ((r ^ 3 + r ^ 2 - 2 * r - 1) * E n) * hr3
  have hs1 : 0 ≤ 5 - r ^ 2 := by nlinarith
  have hs2 : 5 - r ^ 2 ≤ 211 / 100 := by nlinarith
  have ht : |r ^ 4 - 5 * r ^ 2 + 6| ≤ 61 / 100 := by
    have hL1 : 289 / 100 ≤ r ^ 2 := by nlinarith
    have hL2 : r ^ 2 ≤ 34225 / 10000 := by nlinarith
    have e4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [abs_le, e4]
    constructor
    · nlinarith [sq_nonneg (r ^ 2 - 5 / 2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hL1) (sub_nonneg.mpr hL2)]
  have hEb : ∀ n, |E n| ≤ (5 / 2) ^ n ∧ |E (n + 1)| ≤ (5 / 2) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hE]
      simp only
      rw [n0, n1, d0, d1]
      push_cast
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have e : E (n + 2) = (5 - r ^ 2) * E (n + 1) - (r ^ 4 - 5 * r ^ 2 + 6) * E n := by
        linear_combination hy n
      have p1 : (0 : ℝ) ≤ (5 / 2) ^ n := by positivity
      have e1 : (5 / 2 : ℝ) ^ (n + 1) = (5 / 2) ^ n * (5 / 2) := by ring
      have e2 : (5 / 2 : ℝ) ^ (n + 2) = (5 / 2) ^ n * (25 / 4) := by ring
      rw [show n + 1 + 1 = n + 2 from rfl, e]
      calc |(5 - r ^ 2) * E (n + 1) - (r ^ 4 - 5 * r ^ 2 + 6) * E n|
          ≤ |(5 - r ^ 2) * E (n + 1)| + |(r ^ 4 - 5 * r ^ 2 + 6) * E n| := abs_sub _ _
        _ = (5 - r ^ 2) * |E (n + 1)| + |r ^ 4 - 5 * r ^ 2 + 6| * |E n| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs1]
        _ ≤ 211 / 100 * (5 / 2) ^ (n + 1) + 61 / 100 * (5 / 2) ^ n := by gcongr
        _ ≤ (5 / 2) ^ (n + 2) := by
            rw [e1, e2]
            nlinarith
  have hDg : ∀ n, 0 ≤ denominator n ∧ 3 * denominator (n + 1) ≤ denominator (n + 2) ∧
      2 * 3 ^ n ≤ denominator (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [d0, d1, d2]
      norm_num
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have h4 : (0 : ℤ) ≤ 2 * 3 ^ n := by positivity
      refine ⟨by linarith, ?_, ?_⟩
      · rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl, hD]
        linarith
      · rw [show n + 1 + 1 = n + 2 from rfl, pow_succ]
        linarith
  rw [hrho, ← tendsto_add_atTop_iff_nat 1]
  have hkey : ∀ n : ℕ,
      |(numerator (n + 1) : ℝ) / (denominator (n + 1) : ℝ) - r| ≤ 5 / 4 * (5 / 6) ^ n := by
    intro n
    have h3 := (hDg n).2.2
    have hl : (2 * 3 ^ n : ℝ) ≤ (denominator (n + 1) : ℝ) := by exact_mod_cast h3
    have hp : (0 : ℝ) < (denominator (n + 1) : ℝ) := lt_of_lt_of_le (by positivity) hl
    have hEn := (hEb n).2
    have hEeq : (numerator (n + 1) : ℝ) / (denominator (n + 1) : ℝ) - r =
        E (n + 1) / (denominator (n + 1) : ℝ) := by
      rw [hE]
      field_simp
    have e56 : (5 / 2 : ℝ) ^ n = (5 / 6) ^ n * 3 ^ n := by
      rw [← mul_pow]
      norm_num
    rw [hEeq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    calc |E (n + 1)| ≤ (5 / 2) ^ (n + 1) := hEn
      _ = 5 / 4 * (5 / 6) ^ n * (2 * 3 ^ n) := by
          rw [pow_succ, e56]
          ring
      _ ≤ 5 / 4 * (5 / 6) ^ n * (denominator (n + 1) : ℝ) := by gcongr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun n : ℕ => 5 / 4 * (5 / 6 : ℝ) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 6)
      (by norm_num : (5 / 6 : ℝ) < 1)).const_mul (5 / 4)
    simpa using this
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => by rw [Real.norm_eq_abs]; exact hkey n) hg
