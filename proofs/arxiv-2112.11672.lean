import OMAStatements.S_arxiv_2112_11672

open PowerSeries

namespace OMA.Aux

lemma const_exp (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    constantCoeff (OMA.S_arxiv_2112_11672.exponential L) = 1 := by
  have hs : HasSubst L := HasSubst.of_constantCoeff_zero' hL
  have h1 := constantCoeff_subst_eq_zero (S := ℂ) (a := L) hL (exp ℂ - 1)
    (by simp [constantCoeff_exp])
  rw [subst_sub hs, ← coe_substAlgHom hs, map_one] at h1
  unfold OMA.S_arxiv_2112_11672.exponential
  rw [← coe_substAlgHom hs]
  have : MvPowerSeries.constantCoeff ((substAlgHom hs) (exp ℂ)) = 1 := by
    rw [map_sub, map_one, sub_eq_zero] at h1; exact h1
  exact this

lemma deriv_exp (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    derivative ℂ (OMA.S_arxiv_2112_11672.exponential L) =
      OMA.S_arxiv_2112_11672.exponential L * derivative ℂ L := by
  unfold OMA.S_arxiv_2112_11672.exponential
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hL), derivative_exp]

lemma eq_const_of_deriv (f : PowerSeries ℂ) (h : derivative ℂ f = 0) :
    f = C (constantCoeff f) := by
  ext n
  rcases n with _ | n
  · simp
  · have := congrArg (coeff n) h
    rw [coeff_derivative] at this
    simp only [map_zero] at this
    rw [coeff_C]
    simp only [Nat.succ_ne_zero, if_false]
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_eq_zero.mp this).resolve_right hn

lemma exp_mul_exp_neg (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    OMA.S_arxiv_2112_11672.exponential L * OMA.S_arxiv_2112_11672.exponential (-L) = 1 := by
  have hL' : constantCoeff (-L) = 0 := by simp [hL]
  have hd : derivative ℂ (OMA.S_arxiv_2112_11672.exponential L *
      OMA.S_arxiv_2112_11672.exponential (-L)) = 0 := by
    rw [Derivation.leibniz, deriv_exp L hL, deriv_exp (-L) hL', map_neg]
    simp only [smul_eq_mul]; ring
  rw [eq_const_of_deriv _ hd, map_mul, const_exp L hL, const_exp _ hL']
  simp


lemma G_coeff (a b : ℂ) (F : PowerSeries ℂ) (n : ℕ) :
    coeff (n+1) (F + X * (C a * F) + X * (X * (C b * derivative ℂ F))) =
      coeff (n+1) F + a * coeff n F + b * n * coeff n F := by
  rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul]
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_C_mul, coeff_derivative]; push_cast; ring

lemma G_iff (a b : ℂ) (F : PowerSeries ℂ) (h0 : constantCoeff F = 1) :
    (F + X * (C a * F) + X * (X * (C b * derivative ℂ F))) = 1 ↔
      ∀ n : ℕ, coeff n F = (-1 : ℂ) ^ n * ∏ m ∈ Finset.range n, (a + b * (m : ℂ)) := by
  constructor
  · intro h n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := congrArg (coeff (n+1)) h
      rw [G_coeff, coeff_one, if_neg (Nat.succ_ne_zero n)] at this
      rw [Finset.prod_range_succ, pow_succ]
      linear_combination this - (a + b * n) * ih
  · intro h
    ext n
    rcases n with _ | n
    · simpa using h0
    · rw [G_coeff, coeff_one, if_neg (Nat.succ_ne_zero n), h, h, Finset.prod_range_succ, pow_succ]
      ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11672.main := by
  intro a b L hL
  have hL' : constantCoeff (-L) = 0 := by simp [hL]
  set E := OMA.S_arxiv_2112_11672.exponential L with hE
  set F := OMA.S_arxiv_2112_11672.exponential (-L) with hF
  have hEF : E * F = 1 := OMA.Aux.exp_mul_exp_neg L hL
  have hdF : derivative ℂ F = F * - derivative ℂ L := by
    rw [hF, OMA.Aux.deriv_exp (-L) hL', map_neg]
  have key : E * (F + X * (C a * F) + X * (X * (C b * derivative ℂ F))) =
      1 + C a * X - C b * X ^ 2 * derivative ℂ L := by
    rw [hdF]
    linear_combination (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * hEF
  rw [← OMA.Aux.G_iff a b F (OMA.Aux.const_exp _ hL')]
  constructor
  · intro h
    rw [← h] at key
    calc _ = F * (E * (F + X * (C a * F) + X * (X * (C b * derivative ℂ F)))) := by
            linear_combination (-(F + X * (C a * F) + X * (X * (C b * derivative ℂ F)))) * hEF
      _ = 1 := by rw [key, mul_comm, hEF]
  · intro h
    rw [h, mul_one] at key
    exact key
