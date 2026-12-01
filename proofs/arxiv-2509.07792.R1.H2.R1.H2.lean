import OMAReductions.R_arxiv_2509_07792_R1_H2_R1

-- Step arxiv-2509.07792.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2509.07792.R1.H2.R1
-- Credit: @DataCraftsmanAU
-- On re s = 2 both factors are absolutely convergent L-series: ζ'/ζ = -L(Λ) and
-- ζ^(n) = (-1)^n L(log^n). An absolutely convergent L-series is bounded on a vertical line by
-- the sum of the norms of its terms at re s = 2, so the product is bounded by the product.

open Complex ArithmeticFunction

namespace OMA.Arxiv250907792H2

theorem bound (f : ℕ → ℂ) (hf : LSeriesSummable f 2) (s : ℂ) (hs : s.re = 2) :
    ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f 2 n‖ := by
  have he : (fun n => ‖LSeries.term f s n‖) = (fun n => ‖LSeries.term f 2 n‖) := by
    funext n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp [hs]
  have hsum : Summable (fun n => ‖LSeries.term f s n‖) := by
    rw [he]
    exact hf.norm
  calc ‖LSeries f s‖ = ‖∑' n, LSeries.term f s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' n, ‖LSeries.term f 2 n‖ := by rw [he]

end OMA.Arxiv250907792H2

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1.H2 := by
  intro n
  have hab : ∀ m : ℕ, LSeriesSummable (LSeries.logMul^[m] (1 : ℕ → ℂ)) 2 := fun m =>
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
      rw [LSeries.absicssaOfAbsConv_logPowMul, LSeries.abscissaOfAbsConv_one]
      exact_mod_cast (show (1 : ℝ) < (2 : ℂ).re by norm_num))
  have hΛ : LSeriesSummable (fun k : ℕ => ((vonMangoldt k : ℝ) : ℂ)) 2 :=
    LSeriesSummable_vonMangoldt (by norm_num)
  refine ⟨(∑' k, ‖LSeries.term (fun k : ℕ => ((vonMangoldt k : ℝ) : ℂ)) 2 k‖) *
    ∑' k, ‖LSeries.term (LSeries.logMul^[n] (1 : ℕ → ℂ)) 2 k‖, fun y => ?_⟩
  set s : ℂ := 2 + y * I with hs
  have hre : s.re = 2 := by simp [hs]
  have h1 : 1 < s.re := by rw [hre]; norm_num
  have hld : logDeriv riemannZeta s = - LSeries (fun k : ℕ => ((vonMangoldt k : ℝ) : ℂ)) s := by
    rw [logDeriv_apply, LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1]
    ring
  have hit : iteratedDeriv n riemannZeta s =
      (-1) ^ n * LSeries (LSeries.logMul^[n] (1 : ℕ → ℂ)) s := by
    rw [← LSeries_iteratedDeriv (f := 1) n (by
      rw [LSeries.abscissaOfAbsConv_one]
      exact_mod_cast h1)]
    refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  rw [hld, hit, norm_mul, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_mul (OMA.Arxiv250907792H2.bound _ hΛ s hre)
    (OMA.Arxiv250907792H2.bound _ (hab n) s hre) (norm_nonneg _)
    (tsum_nonneg fun _ => norm_nonneg _)
