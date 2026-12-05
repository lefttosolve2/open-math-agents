import OMAStatements.S_arxiv_2604_15189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189.main := by
  intro n Q δ τ hQ hδ hτ hdeg hcoef
  have hterm : ∀ m ∈ Q.support, ((Q.coeff m : ℤ) : ℝ) ^ 2 /
      (Nat.multinomial Finset.univ
        (Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i)) : ℝ) ≤
      Real.exp τ ^ 2 := by
    intro m hm
    have h1 : (1 : ℝ) ≤ (Nat.multinomial Finset.univ
        (Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i)) : ℝ) := by
      exact_mod_cast Nat.multinomial_pos _ _
    have h2 : ((Q.coeff m : ℤ) : ℝ) ^ 2 ≤ Real.exp τ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoef m hm) 2
    exact le_trans (div_le_self (sq_nonneg _) h1) h2
  have hS : OMA.S_arxiv_2604_15189.projectiveNormSq Q ≤ Q.support.card * Real.exp τ ^ 2 := by
    unfold OMA.S_arxiv_2604_15189.projectiveNormSq
    calc _ ≤ ∑ m ∈ Q.support, Real.exp τ ^ 2 := Finset.sum_le_sum hterm
      _ = _ := by simp
  have hcard : Q.support.card ≤ (Q.totalDegree + 1) ^ n := by
    have h : Q.support.card ≤ (Finset.univ : Finset (Fin n → Fin (Q.totalDegree + 1))).card := by
      apply Finset.card_le_card_of_injOn
        (fun m i => (⟨min (m i) Q.totalDegree, by omega⟩ : Fin (Q.totalDegree + 1)))
      · intro m _
        exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro m hm m' hm' heq
        ext i
        have h0 := congrFun heq i
        simp only [Fin.mk.injEq] at h0
        have h1 : m i ≤ Q.totalDegree :=
          le_trans (MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.mp hm))
            (MvPolynomial.degreeOf_le_totalDegree Q i)
        have h2 : m' i ≤ Q.totalDegree :=
          le_trans (MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.mp hm'))
            (MvPolynomial.degreeOf_le_totalDegree Q i)
        omega
    simpa using h
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hD : ((Q.totalDegree : ℝ) + 1) ≤ δ ^ 2 := by nlinarith
  have hcard' : (Q.support.card : ℝ) ≤ (δ ^ 2) ^ n := by
    calc (Q.support.card : ℝ) ≤ (((Q.totalDegree + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ((Q.totalDegree : ℝ) + 1) ^ n := by push_cast; ring
      _ ≤ (δ ^ 2) ^ n := pow_le_pow_left₀ (by positivity) hD n
  have hS2 : OMA.S_arxiv_2604_15189.projectiveNormSq Q ≤ (δ ^ n * Real.exp τ) ^ 2 := by
    calc _ ≤ Q.support.card * Real.exp τ ^ 2 := hS
      _ ≤ (δ ^ 2) ^ n * Real.exp τ ^ 2 := mul_le_mul_of_nonneg_right hcard' (sq_nonneg _)
      _ = (δ ^ n * Real.exp τ) ^ 2 := by ring
  have hpos : 0 < δ ^ n * Real.exp τ := by positivity
  have hsq : Real.sqrt (OMA.S_arxiv_2604_15189.projectiveNormSq Q) ≤ δ ^ n * Real.exp τ :=
    (Real.sqrt_le_left hpos.le).mpr hS2
  have hlogδ : 0 ≤ Real.log δ := Real.log_nonneg (by linarith)
  have hrhs : Real.log (δ ^ n * Real.exp τ) = τ + n * Real.log δ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    ring
  rcases (Real.sqrt_nonneg (OMA.S_arxiv_2604_15189.projectiveNormSq Q)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have : 0 ≤ (n : ℝ) * Real.log δ := mul_nonneg (Nat.cast_nonneg n) hlogδ
    linarith
  · rw [← hrhs]
    exact Real.log_le_log h0 hsq
