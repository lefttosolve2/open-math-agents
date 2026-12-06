import OMAStatements.S_arxiv_1909_01972
import Mathlib

namespace OMA.P_arxiv_1909_01972

open MeasureTheory

theorem solution_main : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hφint hcov
  have hc : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  have hrowsum : ∀ x, ∑ y, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro x
    unfold OMA.S_arxiv_1909_01972.green
    rw [← integral_finsetSum _ (fun y _ => hint x y)]
    have : ∀ t, ∑ y, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hrow t x, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_inv_cancel₀ hc, sub_self]
    simp only [this, integral_zero]
  have hcolsum : ∀ y, ∑ x, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro y
    unfold OMA.S_arxiv_1909_01972.green
    rw [← integral_finsetSum _ (fun x _ => hint x y)]
    have : ∀ t, ∑ x, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hcol t y, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_inv_cancel₀ hc, sub_self]
    simp only [this, integral_zero]
  refine ⟨hrowsum, hcolsum, ?_⟩
  set S : Ω → ℝ := fun ω => ∑ x, φ x ω with hS
  have hsq : ∀ ω, S ω ^ 2 = ∑ x, ∑ y, φ x ω * φ y ω := by
    intro ω
    simp only [hS, sq, Finset.sum_mul_sum]
  have hint2 : Integrable (fun ω => S ω ^ 2) μ := by
    simp only [hsq]
    exact integrable_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hφint x y))
  have hzero : ∫ ω, S ω ^ 2 ∂μ = 0 := by
    simp only [hsq]
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hφint x y))]
    apply Finset.sum_eq_zero
    intro x _
    rw [integral_finsetSum _ (fun y _ => hφint x y)]
    simp only [hcov]
    exact hrowsum x
  have hae : (fun ω => S ω ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (S ω)) hint2).1 hzero
  filter_upwards [hae] with ω hω
  have h2 : S ω ^ 2 = 0 := hω
  have h3 : S ω = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  show S ω / _ = 0
  rw [h3, zero_div]

end OMA.P_arxiv_1909_01972

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main :=
  OMA.P_arxiv_1909_01972.solution_main
