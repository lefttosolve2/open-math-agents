import OMAStatements.S_arxiv_2508_17485

namespace OMA.X_arxiv_2508_17485

open Polynomial

theorem const_of_cube_one (x : RatFunc ℂ) (h : x ^ 3 = 1) :
    ∃ z : ℂ, algebraMap ℂ (RatFunc ℂ) z = x := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : ℂ[X]) (by
      rw [show (X ^ 2 + X + 1 : ℂ[X]) = C 1 * X ^ 2 + C 1 * X + C 1 by simp]
      rw [Polynomial.degree_quadratic one_ne_zero]; decide)
    exact ⟨ω, by simpa using hω⟩
  set w := algebraMap ℂ (RatFunc ℂ) ω
  have hw : w ^ 2 + w + 1 = 0 := by
    have := congrArg (algebraMap ℂ (RatFunc ℂ)) hω
    simpa [w] using this
  have hprod : (x - 1) * ((x - w) * (x + 1 + w)) = 0 := by
    linear_combination h - (x - 1) * hw
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact ⟨1, by simp; linear_combination -h1⟩
  · rcases mul_eq_zero.mp h2 with h3 | h4
    · exact ⟨ω, by linear_combination -h3⟩
    · exact ⟨-1 - ω, by simp [w] at h4 ⊢; linear_combination -h4⟩

theorem const_of_unit (p : ℂ[X]) (hp : IsUnit p) : ∃ z : ℂ, algebraMap ℂ[X] (RatFunc ℂ) p =
    algebraMap ℂ (RatFunc ℂ) z := by
  obtain ⟨r, _, rfl⟩ := Polynomial.isUnit_iff.mp hp
  exact ⟨r, by rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]⟩

end OMA.X_arxiv_2508_17485

open OMA.X_arxiv_2508_17485 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17485.main := by
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - z ^ 3) (by norm_num : 0 < 3)
    exact ⟨algebraMap ℂ (RatFunc ℂ) w, by rw [← map_pow, ← map_pow, hw, ← map_add]; simp⟩
  · rintro ⟨y, hxy⟩
    by_cases hy : y = 0
    · subst hy; exact const_of_cube_one x (by simpa using hxy)
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    set P := algebraMap (Polynomial ℂ) (RatFunc ℂ) with hP
    have ex := RatFunc.num_div_denom x
    have ey := RatFunc.num_div_denom y
    have dx := RatFunc.denom_ne_zero x
    have dy := RatFunc.denom_ne_zero y
    have nx : RatFunc.num x ≠ 0 := fun h => hx (RatFunc.num_eq_zero_iff.mp h)
    have ny : RatFunc.num y ≠ 0 := fun h => hy (RatFunc.num_eq_zero_iff.mp h)
    have Pdx : P (RatFunc.denom x) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)]; exact dx
    have Pdy : P (RatFunc.denom y) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)]; exact dy
    have hxP : P (RatFunc.num x) = x * P (RatFunc.denom x) := by
      exact (div_eq_iff Pdx).mp ex
    have hyP : P (RatFunc.num y) = y * P (RatFunc.denom y) := by
      exact (div_eq_iff Pdy).mp ey
    set a := RatFunc.num x * RatFunc.denom y
    set b := RatFunc.num y * RatFunc.denom x
    set c := RatFunc.denom x * RatFunc.denom y
    have heq : a ^ 3 + b ^ 3 = c ^ 3 := by
      apply RatFunc.algebraMap_injective ℂ
      rw [← hP]
      simp only [a, b, c, map_add, map_pow, map_mul, hxP, hyP]
      linear_combination (P (RatFunc.denom x) * P (RatFunc.denom y)) ^ 3 * hxy
    obtain ⟨d, a', b', c', ⟨ha, -, hc⟩, ua, -, uc⟩ :=
      fermatLastTheoremWith'_polynomial (k := ℂ) (n := 3) le_rfl (by norm_num) a b c
        (mul_ne_zero nx dy) (mul_ne_zero ny dx) (mul_ne_zero dx dy) heq
    obtain ⟨α, hα⟩ := const_of_unit a' ua
    obtain ⟨γ, hγ⟩ := const_of_unit c' uc
    have hd : P d ≠ 0 := by
      intro h0
      rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)] at h0
      have : c = 0 := by rw [hc, h0, mul_zero]
      exact mul_ne_zero dx dy this
    have hγ0 : algebraMap ℂ (RatFunc ℂ) γ ≠ 0 := by
      intro h0
      have : P c = 0 := by rw [hc, map_mul, hγ, h0, zero_mul]
      rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)] at this
      exact mul_ne_zero dx dy this
    refine ⟨α / γ, ?_⟩
    have hPa : P a = x * P c := by
      simp only [a, c, map_mul, hxP]; ring
    rw [ha, hc, map_mul, map_mul, hα, hγ] at hPa
    rw [map_div₀]
    field_simp
    have hPa' : algebraMap ℂ (RatFunc ℂ) α * P d = (x * algebraMap ℂ (RatFunc ℂ) γ) * P d := by
      rw [hPa]; ring
    have := mul_right_cancel₀ hd hPa'
    linear_combination this
