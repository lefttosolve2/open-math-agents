import OMAStatements.S_arxiv_2405_02758

namespace OMA.X_arxiv_2405_02758

open OMA.S_arxiv_2405_02758 Finset

theorem angular_pow (θ : ℝ) (n : ℕ) : angularPart θ ^ n = angularPart (n * θ) := by
  unfold angularPart
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_mul_I_pow,
    Complex.ofReal_cos, Complex.ofReal_sin]
  push_cast
  ring_nf

theorem sum_card_Ioi (N : ℕ) : 2 * ∑ i : Fin N, (Ioi i).card = N * (N - 1) := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N, Finset.sum_range_reflect (fun i => i) N,
    mul_comm, Finset.sum_range_id_mul_two]

end OMA.X_arxiv_2405_02758

open OMA.S_arxiv_2405_02758 OMA.X_arxiv_2405_02758 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α _ q g n _ _ pb hgen hdim e θ hθ
  dsimp only
  constructor
  · rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [hgen, map_pow, map_pow]
    ring
  · have hs : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; simp
    have key : ∀ i j : Fin pb.dim, (e i α ^ n - e j α ^ n) ^ 2 =
        (q : ℂ) ^ n * (angularPart (n * θ i) - angularPart (n * θ j)) ^ 2 := by
      intro i j
      rw [hθ i, hθ j, mul_pow, mul_pow, angular_pow, angular_pow, ← hs, ← pow_mul]
      ring
    simp only [key, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← pow_mul]
    congr 1
    have h2 := sum_card_Ioi pb.dim
    have h4 : pb.dim * (pb.dim - 1) = 2 * (g * (2 * g - 1)) := by
      rw [hdim]; ring
    have : ∑ i : Fin pb.dim, (Ioi i).card = g * (2 * g - 1) := by
      omega
    rw [this]; ring
