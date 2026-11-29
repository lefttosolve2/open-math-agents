import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3.H2 := by
  classical
  intro d F hFd p₀ v t₀ ht₀ R
  let f : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X
  let g : Polynomial ℝ := MvPolynomial.aeval f F
  have heval : ∀ t : ℝ, g.eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) F := by
    intro t
    have key : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval f).toRingHom =
        MvPolynomial.eval (fun i => p₀ i + t * v i) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro i
        simp [f] <;> ring
    exact RingHom.congr_fun key F
  have hf1 : ∀ i, (f i).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hdeg : g.natDegree ≤ d := by
    refine le_trans ?_ hFd
    show (MvPolynomial.aeval f F).natDegree ≤ F.totalDegree
    conv_lhs => rw [F.as_sum, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [MvPolynomial.aeval_monomial]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h0 : (algebraMap ℝ (Polynomial ℝ) (MvPolynomial.coeff m F)).natDegree = 0 := by
      rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C]
    rw [h0, zero_add, Finsupp.prod]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ =>
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf1 i))) ?_
    simp only [mul_one]
    exact MvPolynomial.le_totalDegree hm
  have hg0 : g ≠ 0 := by
    intro h
    apply ht₀
    rw [← heval, h, Polynomial.eval_zero]
  calc (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card
      ≤ g.roots.toFinset.card := by
        apply Finset.card_le_card
        intro t ht
        have h := (Finset.mem_filter.mp ht).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, Polynomial.IsRoot.def, heval]
        exact h
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := Polynomial.card_roots' g
    _ ≤ d := hdeg
