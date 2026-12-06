import OMAStatements.S_arxiv_2405_02758

namespace OMA.P_arxiv_2405_02758

open OMA.S_arxiv_2405_02758
open Finset

private lemma angularPart_eq_exp (θ : ℝ) :
    angularPart θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  unfold angularPart
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma angularPart_pow (n : ℕ) (θ : ℝ) :
    angularPart θ ^ n = angularPart (n * θ) := by
  rw [angularPart_eq_exp, angularPart_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma two_mul_card_pairs_lt (m : ℕ) :
    2 * ∑ i : Fin m, (Ioi i).card = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Ioi (Fin.last k)).card = 0 := by
      simp
    rw [hlast, add_zero]
    have hshift : ∀ i : Fin k, (Ioi i.castSucc).card = (Ioi i).card + 1 := by
      intro i
      have h1 : (Ioi i.castSucc).card = k - i.val := by
        rw [Fin.card_Ioi]
        simp
      have h2 : (Ioi i).card = k - 1 - i.val := by
        rw [Fin.card_Ioi]
      omega
    simp_rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    rw [mul_add, ih]
    cases k with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma card_pairs_lt (m : ℕ) :
    ∑ i : Fin m, (Ioi i).card = m * (m - 1) / 2 := by
  have h := two_mul_card_pairs_lt m
  omega

theorem solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α _ q g n _ _ pb hgen hdim e θ hθ
  set D := algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)
  set P := ∏ i : Fin pb.dim, ∏ j ∈ Ioi i, (e i α ^ n - e j α ^ n) ^ 2
  have hD : D = P := by
    -- D = (det (embeddingsMatrix ℚ ℂ pb.basis reindexed by e))^2
    have hdiscr := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pb.basis e
    rw [Algebra.embeddingsMatrixReindex_eq_vandermonde ℂ pb e, Matrix.det_transpose,
      Matrix.det_vandermonde] at hdiscr
    have hprod_sq : (∏ i : Fin pb.dim, ∏ j ∈ Ioi i, (e j pb.gen - e i pb.gen)) ^ 2 = P := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hgen, map_pow, map_pow]
      ring
    simpa [D, hprod_sq] using hdiscr
  refine ⟨hD, ?_⟩
  have hval : ∀ i : Fin pb.dim, e i α ^ n = (Real.sqrt q : ℂ) ^ n * angularPart (n * θ i) := by
    intro i
    rw [hθ i, mul_pow, angularPart_pow]
  have hsqrt_sq : ((Real.sqrt q : ℂ) ^ n) ^ 2 = (q : ℂ) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  have hfactor : P =
      ∏ i : Fin pb.dim, ∏ j ∈ Ioi i,
        ((q : ℂ) ^ n * (angularPart (n * θ i) - angularPart (n * θ j)) ^ 2) := by
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [hval i, hval j, ← mul_sub, mul_pow, hsqrt_sq]
  rw [hfactor]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  rw [← pow_mul, card_pairs_lt pb.dim]
  have hexp : n * (pb.dim * (pb.dim - 1) / 2) = n * g * (2 * g - 1) := by
    rw [hdim]
    have hhalf : 2 * g * (2 * g - 1) / 2 = g * (2 * g - 1) := by
      have : 2 * g * (2 * g - 1) = 2 * (g * (2 * g - 1)) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [hhalf, mul_assoc]
  rw [hexp]

end OMA.P_arxiv_2405_02758

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main :=
  OMA.P_arxiv_2405_02758.solution
