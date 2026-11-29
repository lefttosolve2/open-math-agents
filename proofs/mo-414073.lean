import OMAStatements.S_mo_414073

namespace B6mo414073

open Matrix

def At (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![-1, t; 0, -1]

theorem det_At (t : ℂ) : (At t).det = 1 := by
  simp [At, Matrix.det_fin_two]

theorem not_exp (t : ℂ) (ht : t ≠ 0) :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧ NormedSpace.exp X = At t := by
  rintro ⟨X, htr, hX⟩
  have hc : Commute X (At t) := by
    rw [← hX]; exact (Commute.refl X).exp_right
  have h1 := congrFun (congrFun hc.eq 0) 0
  have h2 := congrFun (congrFun hc.eq 0) 1
  simp [At, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  rw [Matrix.trace_fin_two] at htr
  have c10 : X 1 0 = 0 := by
    rcases h1 with h | h
    · exact absurd h ht
    · exact h
  have a00 : X 0 0 = 0 := by
    have : t * X 0 0 = t * X 1 1 := by linear_combination h2
    have := mul_left_cancel₀ ht this
    linear_combination (htr + this) / 2
  have a11 : X 1 1 = 0 := by linear_combination htr - a00
  have hsq : X ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, c10, a00, a11]
  have hpow : ∀ n : ℕ, 2 ≤ n → X ^ n = 0 := fun n hn => pow_eq_zero_of_le hn hsq
  have hexp : NormedSpace.exp X = 1 + X := by
    rw [NormedSpace.exp_eq_tsum_rat]
    beta_reduce
    have hf : ∀ n ∉ Finset.range 2, ((n.factorial : ℚ)⁻¹) • X ^ n = 0 := by
      intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      rw [hpow n hn, smul_zero]
    rw [tsum_eq_sum hf]
    simp [Finset.sum_range_succ]
  rw [hexp] at hX
  have := congrFun (congrFun hX 0) 0
  simp [At, a00] at this
  have h' : (2 : ℂ) = 0 := by linear_combination this
  norm_num at h'

theorem cont (p : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    Continuous (fun t : ℂ => MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => At t ij.1 ij.2) p) := by
  refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun ij => ?_)
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;> simp [At] <;> fun_prop

theorem id_exp : ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧ NormedSpace.exp X = At 0 := by
  refine ⟨Matrix.diagonal ![(Real.pi : ℂ) * Complex.I, -((Real.pi : ℂ) * Complex.I)], ?_, ?_⟩
  · simp [Matrix.trace_fin_two]
  · rw [Matrix.exp_diagonal, Pi.exp_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [At, Matrix.diagonal, ← Complex.exp_eq_exp_ℂ, Complex.exp_neg, Complex.exp_pi_mul_I]

end B6mo414073

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414073.main) := by
  intro h
  obtain ⟨S, hS⟩ := h 2 le_rfl
  have hz : ∀ p ∈ S, MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => B6mo414073.At 0 ij.1 ij.2) p = 0 := by
    intro p hp
    by_contra h0
    have hf : ∀ t : ℂ, t ≠ 0 →
        MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => B6mo414073.At t ij.1 ij.2) p = 0 :=
      fun t ht => (hS (B6mo414073.At t) (B6mo414073.det_At t)).1 (B6mo414073.not_exp t ht) p hp
    have ev := (B6mo414073.cont p).continuousAt.eventually_ne h0
    obtain ⟨t, ht1, ht2⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).and
      eventually_mem_nhdsWithin).exists
    exact ht1 (hf t ht2)
  exact (hS (B6mo414073.At 0) (B6mo414073.det_At 0)).2 hz B6mo414073.id_exp
