import OMAStatements.S_arxiv_1909_01972

open MeasureTheory

/-- Proof that a doubly-stochastic transition kernel produces a zero-average Green kernel and
an almost surely zero spatial mean for any field with that covariance. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hP_row hP_col hP_int hφ_int hcov
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow : ∀ x : V, ∑ y : V, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro x
    simp only [OMA.S_arxiv_1909_01972.green]
    rw [← integral_finsetSum _ (fun y _ => hP_int x y)]
    have hfun : (fun t : ℝ => ∑ y : V, (P t x y - (Fintype.card V : ℝ)⁻¹)) = 0 := by
      ext t
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hP_row t x, mul_inv_cancel₀ hV_ne, sub_self, Pi.zero_apply]
    rw [hfun]
    simp
  have hcol : ∀ y : V, ∑ x : V, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro y
    simp only [OMA.S_arxiv_1909_01972.green]
    rw [← integral_finsetSum _ (fun x _ => hP_int x y)]
    have hfun : (fun t : ℝ => ∑ x : V, (P t x y - (Fintype.card V : ℝ)⁻¹)) = 0 := by
      ext t
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hP_col t y, mul_inv_cancel₀ hV_ne, sub_self, Pi.zero_apply]
    rw [hfun]
    simp
  refine ⟨hrow, hcol, ?_⟩
  let F : Ω → ℝ := fun ω => (∑ x : V, φ x ω) ^ 2
  have hsq : ∀ ω, F ω = ∑ x : V, ∑ y : V, φ x ω * φ y ω := fun ω => by
    dsimp only [F]
    rw [sq, Finset.sum_mul_sum]
  have hint : Integrable (fun ω => ∑ x : V, ∑ y : V, φ x ω * φ y ω) μ :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hφ_int x y
  have hintF : Integrable F μ := hint.congr (ae_of_all _ fun ω => (hsq ω).symm)
  have hint_zero : ∫ ω, F ω ∂μ = 0 := by
    calc
      ∫ ω, F ω ∂μ = ∫ ω, ∑ x : V, ∑ y : V, φ x ω * φ y ω ∂μ :=
        integral_congr_ae (ae_of_all _ hsq)
      _ = ∑ x : V, ∫ ω, ∑ y : V, φ x ω * φ y ω ∂μ :=
        integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hφ_int x y
      _ = ∑ x : V, ∑ y : V, ∫ ω, φ x ω * φ y ω ∂μ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact integral_finsetSum _ fun y _ => hφ_int x y
      _ = ∑ x : V, ∑ y : V, OMA.S_arxiv_1909_01972.green P x y := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hcov x y
      _ = 0 := by simp [hrow]
  have hae : F =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) hintF).mp hint_zero
  filter_upwards [hae] with ω hω
  have hsum0 : ∑ x : V, φ x ω = 0 := sq_eq_zero_iff.mp hω
  simp [hsum0]
