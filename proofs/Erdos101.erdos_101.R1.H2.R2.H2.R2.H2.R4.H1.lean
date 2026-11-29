import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4
-- Credit: @joffewilliam
-- Restrict G to the line: a nonzero one-variable polynomial of degree at most deg G, whose roots
-- include the parameter of every point of S on the line and on the curve.

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1 := by
  intro G S a b _ hex
  obtain ⟨p₀, hp₀L, hp₀⟩ := hex
  set q : Polynomial ℝ := ∑ m ∈ G.support, Polynomial.C (G.coeff m) *
    ∏ i : Fin 2, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)) ^ (m i) with hq
  have heval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (fun i => a i + t * (b i - a i)) G := by
    intro t
    rw [MvPolynomial.eval_eq', hq, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.eval_prod]
  have hdeg : q.natDegree ≤ G.totalDegree := by
    rw [hq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le _ _).trans ?_)
    have h1 : ∀ i : Fin 2,
        ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)) ^ (m i)).natDegree
          ≤ m i := by
      intro i
      have hlin : (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)).natDegree
          ≤ 1 := by
        refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        simp
      refine Polynomial.natDegree_pow_le.trans ?_
      simpa using Nat.mul_le_mul_left (m i) hlin
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    have h2 := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h2
  have hpar : ∀ s : ℝ², s ∈ line[ℝ, a, b] → ∃ t : ℝ, t • (b - a) = s - a := by
    intro s hs
    have h := vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := a) (p₂ := b) (v := s - a)
    simp only [vsub_eq_sub, vadd_eq_add, sub_add_cancel] at h
    exact h.1 hs
  have hval : ∀ (s : ℝ²) (t : ℝ), t • (b - a) = s - a →
      q.eval t = MvPolynomial.eval (fun i => s i) G := by
    intro s t ht
    rw [heval]
    have e : (fun i => a i + t * (b i - a i)) = (fun i => s i) := by
      funext i
      have hi : t * (b i - a i) = s i - a i := by
        simpa using congrArg (fun v : ℝ² => v i) ht
      linarith
    rw [e]
  have hq0 : q ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := hpar p₀ hp₀L
    apply hp₀
    rw [← hval p₀ t ht, h0, Polynomial.eval_zero]
  choose! τ hτ using hpar
  refine le_trans ?_ hdeg
  refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q))
  refine Finset.card_le_card_of_injOn τ ?_ ?_
  · intro s hs
    obtain ⟨_, hsL, hs0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
    refine Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 ?_))
    show q.eval (τ s) = 0
    rw [hval s (τ s) (hτ s hsL)]
    exact hs0
  · intro s hs s' hs' h
    have h1 := hτ s (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2.1
    have h2 := hτ s' (Finset.mem_filter.1 (Finset.mem_coe.1 hs')).2.1
    rw [h] at h1
    exact sub_left_injective (h1.symm.trans h2)
