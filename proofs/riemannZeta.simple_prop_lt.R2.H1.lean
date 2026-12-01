import OMAReductions.R_riemannZeta_simple_prop_lt_R2
import Mathlib

/-!
# Bridge from rational-error integer zero-proportion bounds to little-o form

Given `a / b > 2 - montgomeryTaylorConst⁻¹` such that for every `j ≥ 1`, eventually
`j * a * N(T, 2T) ≤ j * b * Ns(T, 2T) + b * N(T, 2T)`, taking `c = a / b` and
`o T = if N(T, 2T) = 0 then 0 else max (c - Ns(T, 2T) / N(T, 2T)) 0` yields
`(c - o T) * N(T, 2T) ≤ Ns(T, 2T)` for all `T > 0` and `0 ≤ o T ≤ 1 / j` eventually,
whence `o =o[atTop] (1 : ℝ → ℝ)`.
-/

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2.H1 := by
  rintro ⟨a, b, hb, hab, hcore⟩
  let c : ℝ := (a : ℝ) / (b : ℝ)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let o : ℝ → ℝ := fun T =>
    if N riemannZeta T (2 * T) = 0 then 0
    else max (c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0
  refine ⟨c, hab, o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let j : ℕ := max 1 ⌈1 / ε⌉₊
    have hj1 : 1 ≤ j := le_max_left _ _
    have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hjε : 1 / (j : ℝ) ≤ ε := by
      have h1 : 1 / ε ≤ (j : ℝ) :=
        (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_right 1 ⌈1 / ε⌉₊)
      have h2 : 1 ≤ (j : ℝ) * ε := (div_le_iff₀ hε).mp h1
      exact (div_le_iff₀ hjR).mpr (by linarith)
    obtain ⟨T₀, hT₀⟩ := hcore j hj1
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have ho_nn : 0 ≤ o T := by
      dsimp only [o]
      split_ifs
      · exact le_rfl
      · exact le_max_right _ _
    rw [Real.norm_of_nonneg ho_nn, Pi.one_apply, norm_one, mul_one]
    dsimp only [o]
    split_ifs with hN0
    · exact hε.le
    · have hNpos : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN0
      have hnat := hT₀ T hT
      have hR : (j : ℝ) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤
          (j : ℝ) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) +
          (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by
        have h : ((j * a * N riemannZeta T (2 * T) : ℕ) : ℝ) ≤
            ((j * b * Ns riemannZeta T (2 * T) + b * N riemannZeta T (2 * T) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at h
        exact h
      have hdiff : c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) ≤
          1 / (j : ℝ) := by
        dsimp only [c]
        have hmul : (j : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) *
            ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) ≤
            (j : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) * (1 / (j : ℝ)) := by
          have hlhs : (j : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) *
              ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) =
              (j : ℝ) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) -
              (j : ℝ) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) := by
            field_simp [hbR.ne', hNpos.ne']
          have hrhs : (j : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) * (1 / (j : ℝ)) =
              (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by
            field_simp [hjR.ne']
          linarith
        exact le_of_mul_le_mul_left hmul (mul_pos (mul_pos hjR hbR) hNpos)
      exact max_le (hdiff.trans hjε) hε.le
  · intro T _
    dsimp only [o]
    split_ifs with hN0
    · simp [hN0]
    · have hNpos : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN0
      have h1 : c - max (c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0 ≤
          (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) := by
        have := le_max_left (c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
      rwa [div_mul_cancel₀ _ hNpos.ne'] at h2
