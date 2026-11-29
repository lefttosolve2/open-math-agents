import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3
-- Credit: @HomelessNoodles
-- H2 := ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →   ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →   ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-
Restrict F to the line t mapsto p0 + t v: substituting C (p0 i) + C (v i) X for the variable i gives
a one-variable polynomial g whose value at t is F at p0 + t v. Each substituted polynomial has degree
at most 1, so g has degree at most the total degree of F, hence at most d. Since g does not vanish
at t0, it is nonzero, and the parameters t of R where F vanishes on the line are roots of g, so there
are at most d of them.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3.H2 := by
  intro d F hF p₀ v t₀ ht₀ R
  classical
  let f : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X
  have heval : ∀ (G : MvPolynomial (Fin 2) ℝ) (t : ℝ),
      (MvPolynomial.aeval f G).eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) G := by
    intro G t
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      simp [hp, f]
      left
      ring
  have hdeg : (MvPolynomial.aeval f F).natDegree ≤ d := by
    have h := MvPolynomial.aeval_natDegree_le (n := 1) F hF f (fun i => by
      simp only [f]
      compute_degree!)
    simpa using h
  have hg0 : MvPolynomial.aeval f F ≠ 0 := by
    intro h0
    apply ht₀
    rw [← heval, h0, Polynomial.eval_zero]
  calc (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card
      ≤ (MvPolynomial.aeval f F).natDegree := by
        apply Polynomial.card_le_degree_of_subset_roots
        intro t ht
        have ht' := Finset.mem_filter.mp (Finset.mem_val.mp ht)
        rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, heval]
        exact ht'.2
    _ ≤ d := hdeg
