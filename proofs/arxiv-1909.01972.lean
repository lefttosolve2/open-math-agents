import OMAStatements.S_arxiv_1909_01972

open MeasureTheory
open scoped BigOperators
open OMA.S_arxiv_1909_01972

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hInt hcov
  have hcard_nat : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast hcard_nat
  have hc : (Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹ = 1 := by
    exact mul_inv_cancel₀ hcard
  have hrow_green : ∀ x, ∑ y, green P x y = 0 := by
    intro x
    calc
      ∑ y, green P x y = ∑ y, ∫ t in Set.Ioi (0 : ℝ), (P t x y - (Fintype.card V : ℝ)⁻¹) := by
        rfl
      _ = ∫ t in Set.Ioi (0 : ℝ), ∑ y, (P t x y - (Fintype.card V : ℝ)⁻¹) := by
        exact (integral_finset_sum (Finset.univ) (fun y _ => hint x y)).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), (∑ y, P t x y) - (Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹ := by
        congr 1
        ext t
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, Finset.card_univ]
      _ = ∫ t in Set.Ioi (0 : ℝ), (1 - 1) := by
        congr 1
        ext t
        simp [hrow t x, hc]
      _ = 0 := by simp
  have hcol_green : ∀ y, ∑ x, green P x y = 0 := by
    intro y
    calc
      ∑ x, green P x y = ∑ x, ∫ t in Set.Ioi (0 : ℝ), (P t x y - (Fintype.card V : ℝ)⁻¹) := by
        rfl
      _ = ∫ t in Set.Ioi (0 : ℝ), ∑ x, (P t x y - (Fintype.card V : ℝ)⁻¹) := by
        exact (integral_finset_sum (Finset.univ) (fun x _ => hint x y)).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), (∑ x, P t x y) - (Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹ := by
        congr 1
        ext t
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, Finset.card_univ]
      _ = ∫ t in Set.Ioi (0 : ℝ), (1 - 1) := by
        congr 1
        ext t
        simp [hcol t y, hc]
      _ = 0 := by simp
  let S : Ω → ℝ := fun ω => ∑ x, φ x ω
  have hS_sq : ∀ ω, S ω * S ω = ∑ x, ∑ y, φ x ω * φ y ω := by
    intro ω
    simp only [S]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hS_sq_integrable : Integrable (fun ω => S ω * S ω) μ := by
    have h_eq : (fun ω => S ω * S ω) = fun ω => ∑ x, ∑ y, φ x ω * φ y ω := by
      funext ω
      exact hS_sq ω
    rw [h_eq]
    refine integrable_finset_sum (Finset.univ) ?_
    intro x hx
    refine integrable_finset_sum (Finset.univ) ?_
    intro y hy
    exact hInt x y
  have hInt_S_sq : ∫ ω, S ω * S ω ∂μ = 0 := by
    calc
      ∫ ω, S ω * S ω ∂μ = ∫ ω, ∑ x, ∑ y, φ x ω * φ y ω ∂μ := by
        congr 1
        funext ω
        exact hS_sq ω
      _ = ∑ x, ∫ ω, ∑ y, φ x ω * φ y ω ∂μ := by
        exact integral_finset_sum (Finset.univ) (fun x _ =>
          integrable_finset_sum (Finset.univ) (fun y _ => hInt x y))
      _ = ∑ x, ∑ y, ∫ ω, φ x ω * φ y ω ∂μ := by
        apply Finset.sum_congr rfl
        intro x hx
        exact integral_finset_sum (Finset.univ) (fun y _ => hInt x y)
      _ = ∑ x, ∑ y, green P x y := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        exact hcov x y
      _ = 0 := by
        simp [hrow_green]
  have hsq_ae : (fun ω => S ω * S ω) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (S ω)) hS_sq_integrable).mp hInt_S_sq
  have hS_ae : S =ᵐ[μ] 0 := by
    filter_upwards [hsq_ae] with ω hω
    exact mul_self_eq_zero.mp hω
  refine ⟨hrow_green, hcol_green, ?_⟩
  filter_upwards [hS_ae] with ω hω
  have hsum : (∑ x, φ x ω) = 0 := by simpa [S] using hω
  simp [hsum]
