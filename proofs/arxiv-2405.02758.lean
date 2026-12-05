import OMAStatements.S_arxiv_2405_02758

open Finset

lemma OMA.angular_eq (θ : ℝ) :
    OMA.S_arxiv_2405_02758.angularPart θ = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I, OMA.S_arxiv_2405_02758.angularPart, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

lemma OMA.card_pairs (m : ℕ) : ∑ i : Fin m, #(Ioi i) = m * (m - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m, Finset.sum_range_reflect
    (fun i => i) m, Finset.sum_range_id]

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α _ q g n _ hn pb hgen hdim e θ hθ D P
  have hD : D = P := by
    simp only [D, P]
    rw [Algebra.discr_powerBasis_eq_prod (pb := pb) (e := e), hgen]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [map_pow]
    ring
  refine ⟨hD, ?_⟩
  have hsq : ((Real.sqrt q : ℂ)) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  have key : ∀ i j : Fin pb.dim, (e i α ^ n - e j α ^ n) ^ 2 = (q : ℂ) ^ n *
      (OMA.S_arxiv_2405_02758.angularPart (n * θ i) -
        OMA.S_arxiv_2405_02758.angularPart (n * θ j)) ^ 2 := by
    intro i j
    rw [hθ, hθ, OMA.angular_eq, OMA.angular_eq, OMA.angular_eq, OMA.angular_eq, ← hsq]
    push_cast
    rw [mul_assoc (n : ℂ), Complex.exp_nat_mul, mul_assoc (n : ℂ), Complex.exp_nat_mul]
    ring
  simp only [P, key]
  rw [Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  simp only [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, OMA.card_pairs, hdim]
  congr 1
  rw [mul_assoc 2 g, Nat.mul_div_cancel_left _ (by norm_num)]
  ring
