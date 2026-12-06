import OMAStatements.S_mo_482338
import Mathlib

namespace OMA.X_mo_482338

open OMA.S_mo_482338 Real

theorem abs_sin_shift (u : ℝ) (a : ℤ) : |sin (π * (u + a))| = |sin (π * u)| := by
  have h : π * (u + a) = π * u + a * π := by ring
  rw [h, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

theorem abs_sin_eq (u : ℝ) (hu : |u| ≤ 1) : |sin (π * u)| = sin (π * |u|) := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ sin (π * |u|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [abs_nonneg u])
  rcases abs_cases u with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h0 ⊢
    exact abs_of_nonneg h0
  · rw [h1] at h0 ⊢
    rw [mul_neg, Real.sin_neg] at h0 ⊢
    rw [abs_of_nonpos (by linarith)]

theorem sin_lower (u : ℝ) (hu : |u| ≤ 1 / 2) : 2 * |u| ≤ |sin (π * u)| := by
  have hpi := Real.pi_pos
  rw [abs_sin_eq u (by linarith)]
  have h := Real.mul_le_sin (x := π * |u|) (by positivity) (by nlinarith [abs_nonneg u])
  have e : 2 / π * (π * |u|) = 2 * |u| := by field_simp
  rw [e] at h
  exact h

theorem sin_upper (u : ℝ) (hu : |u| ≤ 1) : |sin (π * u)| ≤ π * |u| := by
  have hpi := Real.pi_pos
  rw [abs_sin_eq u hu]
  exact Real.sin_le (by positivity)

theorem sin_pos' (u : ℝ) (hu0 : 0 < |u|) (hu : |u| < 1) : 0 < |sin (π * u)| := by
  have hpi := Real.pi_pos
  rw [abs_sin_eq u hu.le]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

theorem part1 (x c : ℝ) (hc : 0 < c)
    (h : ∀ (q : ℕ), 0 < q → ∀ a : ℤ, c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|) :
    Summable (fun n => |term x n|) := by
  have key : ∀ n : ℕ, |term x n| ≤ (1 / (2 * c)) * (1 / (n : ℝ) ^ 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [term]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      set a : ℤ := round ((n : ℝ) * x) with ha
      set u : ℝ := (n : ℝ) * x - a with hu
      have hu2 : |u| ≤ 1 / 2 := abs_sub_round _
      have h1 := h n hn a
      have h2 : x - (a : ℝ) / n = u / n := by
        rw [hu]; field_simp
      rw [h2, abs_div, abs_of_pos hn'] at h1
      have h3 : c / n ≤ |u| := by
        rw [div_le_iff₀ hn']
        have e : (n : ℝ) ^ 2 * (|u| / n) = |u| * n := by field_simp
        rw [e] at h1
        exact h1
      have h4 : (n : ℝ) * π * x = π * (u + a) := by rw [hu]; ring
      have h5 : 2 * c / n ≤ |sin ((n : ℝ) * π * x)| := by
        rw [h4, abs_sin_shift]
        calc 2 * c / n = 2 * (c / n) := by ring
          _ ≤ 2 * |u| := by linarith
          _ ≤ _ := sin_lower u hu2
      have h6 : (0 : ℝ) < 2 * c / n := by positivity
      unfold term
      rw [abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hn']
      have h7 : (n : ℝ) ^ 3 * (2 * c / n) ≤ (n : ℝ) ^ 3 * |sin ((n : ℝ) * π * x)| :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      have h8 : (0 : ℝ) < (n : ℝ) ^ 3 * (2 * c / n) := by positivity
      calc 1 / ((n : ℝ) ^ 3 * |sin ((n : ℝ) * π * x)|) ≤ 1 / ((n : ℝ) ^ 3 * (2 * c / n)) :=
            one_div_le_one_div_of_le h8 h7
        _ = (1 / (2 * c)) * (1 / (n : ℝ) ^ 2) := by field_simp
  exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) key
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _)

theorem part2 (x : ℝ) (hL : Liouville x) : ¬ Summable (term x) := by
  intro hs
  have ht := hs.tendsto_atTop_zero
  have ht' : Filter.Tendsto (fun n => |term x n|) Filter.atTop (nhds 0) := by
    simpa using ht.abs
  obtain ⟨C, hC⟩ := ht'.bddAbove_range
  have hC' : ∀ n, |term x n| ≤ C := fun n => hC ⟨n, rfl⟩
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (π * C) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, b, hb, hne, hlt⟩ := hL (m + 4)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : (0 : ℤ) < b)
  have hb1 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : (2 : ℤ) ≤ b)
  set u : ℝ := (b : ℝ) * x - a with hu
  have h2 : x - (a : ℝ) / b = u / b := by
    rw [hu]; field_simp
  rw [h2, abs_div, abs_of_pos hb0] at hlt
  have hu0 : 0 < |u| := by
    rw [abs_pos]
    intro h0
    apply hne
    rw [hu] at h0
    field_simp
    linarith
  have hu1 : |u| < 1 / (b : ℝ) ^ (m + 3) := by
    rw [div_lt_iff₀ hb0] at hlt
    calc |u| < 1 / (b : ℝ) ^ (m + 4) * b := hlt
      _ = 1 / (b : ℝ) ^ (m + 3) := by
        rw [pow_succ (b : ℝ) (m + 3)]; field_simp
  have hbpow : (1 : ℝ) ≤ (b : ℝ) ^ (m + 3) := one_le_pow₀ (by linarith)
  have hu2 : |u| < 1 := by
    have : 1 / (b : ℝ) ^ (m + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hbpow
    linarith
  have hn : ((b.toNat : ℕ) : ℝ) = b := by
    have : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have h4 : (b : ℝ) * π * x = π * (u + a) := by rw [hu]; ring
  have hterm : |term x b.toNat| = 1 / ((b : ℝ) ^ 3 * |sin (π * u)|) := by
    unfold term
    rw [hn, h4, abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hb0, abs_sin_shift]
  have hsin1 := sin_upper u hu2.le
  have hsin0 := sin_pos' u hu0 hu2
  have hb3 : (0 : ℝ) < (b : ℝ) ^ 3 := by positivity
  have hbm : (0 : ℝ) < (b : ℝ) ^ (m + 3) := by positivity
  -- b^3 |sin| < π / b^m
  have h5 : (b : ℝ) ^ 3 * |sin (π * u)| < π / (b : ℝ) ^ m := by
    have h6 : (b : ℝ) ^ 3 * |sin (π * u)| < (b : ℝ) ^ 3 * (π * (1 / (b : ℝ) ^ (m + 3))) := by
      apply mul_lt_mul_of_pos_left _ hb3
      calc |sin (π * u)| ≤ π * |u| := hsin1
        _ < π * (1 / (b : ℝ) ^ (m + 3)) := mul_lt_mul_of_pos_left hu1 hpi
    have e : (b : ℝ) ^ 3 * (π * (1 / (b : ℝ) ^ (m + 3))) = π / (b : ℝ) ^ m := by
      rw [pow_add]; field_simp
    rw [e] at h6
    exact h6
  have h7 : (b : ℝ) ^ m / π < |term x b.toNat| := by
    rw [hterm]
    have hpos : 0 < (b : ℝ) ^ 3 * |sin (π * u)| := by positivity
    have h8 : 1 / (π / (b : ℝ) ^ m) < 1 / ((b : ℝ) ^ 3 * |sin (π * u)|) :=
      one_div_lt_one_div_of_lt hpos h5
    have e : 1 / (π / (b : ℝ) ^ m) = (b : ℝ) ^ m / π := by field_simp
    rw [e] at h8
    exact h8
  have h9 : (2 : ℝ) ^ m ≤ (b : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hb1 m
  have h10 : C < (b : ℝ) ^ m / π := by
    rw [lt_div_iff₀ hpi]
    linarith
  linarith [hC' b.toNat]

end OMA.X_mo_482338

open OMA.X_mo_482338 in
theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  refine ⟨?_, part2 x⟩
  rintro ⟨c, hc, h⟩
  exact part1 x c hc h
