import OMAStatements.S_arxiv_2103_11947

open OMA.S_arxiv_2103_11947

namespace OMA.P_arxiv_2103_11947
end OMA.P_arxiv_2103_11947

open Complex in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  unfold spectralTerm
  generalize 2 * Real.pi * θ = φ
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Complex.exp ((φ : ℂ) * I) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : ℂ, E' = Complex.exp (-((φ : ℂ) * I)) := ⟨_, rfl⟩
  have hEE : E * E' = 1 := by rw [hE, hE', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnE : ‖E‖ = 1 := by rw [hE]; exact Complex.norm_exp_ofReal_mul_I φ
  have hnE' : ‖E'‖ = 1 := by
    have h := congrArg norm hEE
    rwa [norm_mul, hnE, one_mul, norm_one] at h
  have hz : ‖(q : ℂ) * E‖ < 1 := by
    rw [norm_mul, hnE, mul_one, Complex.norm_real]; exact hq
  have hw : ‖(q : ℂ) * E'‖ < 1 := by
    rw [norm_mul, hnE', mul_one, Complex.norm_real]; exact hq
  have e1 : ∀ n : ℕ, (q : ℂ) ^ ((n : ℤ)).natAbs * Complex.exp ((((n : ℤ)) : ℂ) * (φ : ℂ) * I) =
      ((q : ℂ) * E) ^ n := by
    intro n
    rw [hE, mul_pow, ← Complex.exp_nat_mul, Int.natAbs_natCast, Int.cast_natCast]
    congr 2
    ring
  have e2 : ∀ n : ℕ, (q : ℂ) ^ (-((n : ℤ) + 1)).natAbs *
      Complex.exp ((((-((n : ℤ) + 1) : ℤ)) : ℂ) * (φ : ℂ) * I) =
      ((q : ℂ) * E') * ((q : ℂ) * E') ^ n := by
    intro n
    have h1 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [h1, hE', ← pow_succ', mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h1 : HasSum (fun n : ℕ => (fun m : ℤ => (q : ℂ) ^ m.natAbs *
      Complex.exp ((m : ℂ) * (φ : ℂ) * I)) (n : ℤ)) (1 - (q : ℂ) * E)⁻¹ := by
    simp only [e1]
    exact hasSum_geometric_of_norm_lt_one hz
  have h2 : HasSum (fun n : ℕ => (fun m : ℤ => (q : ℂ) ^ m.natAbs *
      Complex.exp ((m : ℂ) * (φ : ℂ) * I)) (-((n : ℤ) + 1)))
      (((q : ℂ) * E') * (1 - (q : ℂ) * E')⁻¹) := by
    simp only [e2]
    exact (hasSum_geometric_of_norm_lt_one hw).mul_left _
  have hsum := (HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => (q : ℂ) ^ m.natAbs *
      Complex.exp ((m : ℂ) * (φ : ℂ) * I)) h1 h2).tsum_eq
  refine Eq.trans hsum ?_
  have hcos : (Real.cos φ : ℂ) = (E + E') / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, hE, hE', neg_mul]
  have hz1 : 1 - (q : ℂ) * E ≠ 0 := by
    intro h
    have h' : (q : ℂ) * E = 1 := (sub_eq_zero.1 h).symm
    rw [h', norm_one] at hz
    exact lt_irrefl _ hz
  have hw1 : 1 - (q : ℂ) * E' ≠ 0 := by
    intro h
    have h' : (q : ℂ) * E' = 1 := (sub_eq_zero.1 h).symm
    rw [h', norm_one] at hw
    exact lt_irrefl _ hw
  have hden : 1 - 2 * (q : ℂ) * ((E + E') / 2) + (q : ℂ) ^ 2 =
      (1 - (q : ℂ) * E) * (1 - (q : ℂ) * E') := by
    linear_combination (-(q : ℂ) ^ 2) * hEE
  rw [hcos, hden, eq_div_iff (mul_ne_zero hz1 hw1), add_mul]
  have ha : (1 - (q : ℂ) * E)⁻¹ * (1 - (q : ℂ) * E) = 1 := inv_mul_cancel₀ hz1
  have hb : (1 - (q : ℂ) * E')⁻¹ * (1 - (q : ℂ) * E') = 1 := inv_mul_cancel₀ hw1
  linear_combination (1 - (q : ℂ) * E') * ha + (q : ℂ) * E' * (1 - (q : ℂ) * E) * hb
    + (-(q : ℂ) ^ 2) * hEE
