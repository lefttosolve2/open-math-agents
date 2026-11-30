import OMAStatements.S_arxiv_1909_01972

open MeasureTheory OMA.S_arxiv_1909_01972

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  classical
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hprod hcov
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum (f : ℝ → V → ℝ) (hf : ∀ t, ∑ y, f t y = 1)
      (hi : ∀ y, IntegrableOn (fun t => f t y - (Fintype.card V : ℝ)⁻¹) (Set.Ioi 0)) :
      (∑ y, ∫ t in Set.Ioi (0 : ℝ), f t y - (Fintype.card V : ℝ)⁻¹) = 0 := by
    rw [← integral_finsetSum _ (fun y _ => hi y)]
    simp [Finset.sum_sub_distrib, hf, nsmul_eq_mul, hn]
  have hR (x : V) : ∑ y, green P x y = 0 :=
    hsum (fun t y => P t x y) (fun t => hrow t x) (hint x)
  have hC (y : V) : ∑ x, green P x y = 0 :=
    hsum (fun t x => P t x y) (fun t => hcol t y) (fun x => hint x y)
  refine ⟨hR, hC, ?_⟩
  have hsq (ω : Ω) : (∑ x, φ x ω) ^ 2 = ∑ x, ∑ y, φ x ω * φ y ω := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hinner (x : V) : Integrable (fun ω => ∑ y, φ x ω * φ y ω) μ :=
    integrable_finsetSum _ fun y _ => hprod x y
  have hI : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    simp_rw [hsq]
    exact integrable_finsetSum _ fun x _ => hinner x
  have hE : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    simp_rw [hsq]
    rw [integral_finsetSum _ (fun x _ => hinner x)]
    calc
      (∑ x, ∫ ω, (∑ y, φ x ω * φ y ω) ∂μ) = ∑ x, ∑ y, green P x y := by
        apply Finset.sum_congr rfl
        intro x _
        rw [integral_finsetSum _ (fun y _ => hprod x y)]
        simp only [hcov]
      _ = 0 := by simp [hR]
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => sq_nonneg (∑ x, φ x ω)) hI).mp hE
  filter_upwards [h] with ω hω
  have hz : (∑ x, φ x ω) = 0 := by
    change (∑ x, φ x ω) ^ 2 = 0 at hω
    nlinarith
  simp [hz]
