import OMAReductions.R_RiemannZetaValues_irrational_seven_R1
import Mathlib

/-!
The value `ζ(7)` is the real series `∑ 1 / n ^ 7`. Splitting it into even and odd indices gives
`ζ(7) = ζ(7) / 128 + λ(7)`, so `ζ(7) = (128 / 127) λ(7)` where `λ(7)` is the odd-index sum.
Arbitrarily small nonzero linear forms `|q λ(7) - p|` rule out `λ(7) = a / b`, because such a form
would be a nonzero integer multiple of `1 / |b|`. Hence `λ(7)` and `ζ(7)` are irrational.
-/

namespace Zeta7Bridge

noncomputable def f (n : ℕ) : ℝ := (1 : ℝ) / (n : ℝ) ^ 7

noncomputable def lam : ℝ := ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7

noncomputable def zet : ℝ := ∑' n : ℕ, f n

theorem summable_f : Summable f := by
  unfold f
  exact Real.summable_one_div_nat_pow.mpr (by norm_num)

theorem even_eq : (fun k : ℕ => f (2 * k)) = fun k : ℕ => (1 / 128 : ℝ) * f k := by
  funext k
  unfold f
  push_cast
  rw [mul_pow]
  ring

theorem split : (1 / 128 : ℝ) * zet + lam = zet := by
  have he : Summable fun k : ℕ => f (2 * k) :=
    summable_f.comp_injective (i := fun k : ℕ => 2 * k) (fun a b h => by simpa using h)
  have ho : Summable fun k : ℕ => f (2 * k + 1) :=
    summable_f.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b h => by simpa using h)
  have h := tsum_even_add_odd he ho
  rw [even_eq, tsum_mul_left] at h
  exact h

theorem zeta_eq : riemannZeta 7 = ((zet : ℝ) : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 7) (by norm_num)
  have e : (7 : ℂ) = ((7 : ℕ) : ℂ) := by norm_num
  rw [e, h, zet, Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  simp [f]

theorem irr_of_forms (x : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (p : ℤ) (q : ℕ),
      0 < |(q : ℝ) * x - (p : ℝ)| ∧ |(q : ℝ) * x - (p : ℝ)| < ε) : Irrational x := by
  rw [irrational_iff_ne_rational]
  intro a b hb hx
  have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < |(b : ℝ)| := abs_pos.mpr hbne
  obtain ⟨p, q, hpos, hlt⟩ := h (1 / |(b : ℝ)|) (by positivity)
  have e : (q : ℝ) * x - (p : ℝ) = (((q : ℤ) * a - p * b : ℤ) : ℝ) / (b : ℝ) := by
    rw [hx]
    push_cast
    field_simp
  rw [e, abs_div] at hpos hlt
  have hne : ((q : ℤ) * a - p * b : ℤ) ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp at hpos
  have hge : (1 : ℝ) ≤ |((((q : ℤ) * a - p * b : ℤ)) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hle : 1 / |(b : ℝ)| ≤ |((((q : ℤ) * a - p * b : ℤ)) : ℝ)| / |(b : ℝ)| :=
    div_le_div_of_nonneg_right hge hbpos.le
  linarith

end Zeta7Bridge

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_seven_R1.H1 := by
  intro h
  have hlam : Irrational Zeta7Bridge.lam := Zeta7Bridge.irr_of_forms _ h
  have hirr : Irrational ((128 / 127 : ℝ) * Zeta7Bridge.lam) := by
    have h2 := hlam.ratCast_mul (q := 128 / 127) (by norm_num)
    simpa using h2
  refine ⟨(128 / 127 : ℝ) * Zeta7Bridge.lam, hirr, ?_⟩
  have hz : Zeta7Bridge.zet = (128 / 127 : ℝ) * Zeta7Bridge.lam := by
    have := Zeta7Bridge.split
    linarith
  rw [Zeta7Bridge.zeta_eq, hz]
