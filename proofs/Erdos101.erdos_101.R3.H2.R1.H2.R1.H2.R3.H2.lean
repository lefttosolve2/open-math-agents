import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3.H2 := by
  intro d F hd p₀ v t₀ ht₀ R
  let L : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X
  let g : Polynomial ℝ := MvPolynomial.aeval L F
  have hgeval : ∀ t : ℝ, g.eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) F := by
    intro t
    refine MvPolynomial.induction_on
      (motive := fun P => (MvPolynomial.aeval L P).eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) P)
      F ?_ ?_ ?_
    · intro a; simp
    · intro p q hp hq; simp [hp, hq]
    · intro p i hp
      rw [map_mul, Polynomial.eval_mul, map_mul, hp]
      simp only [L, MvPolynomial.aeval_X, MvPolynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  have hg0 : g ≠ 0 := by
    intro h0
    exact ht₀ (by rw [← hgeval t₀, h0, Polynomial.eval_zero])
  have hLdeg : ∀ i : Fin 2, (L i).natDegree ≤ 1 := by
    intro i
    calc (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X).natDegree
        ≤ max (Polynomial.C (p₀ i)).natDegree (Polynomial.C (v i) * Polynomial.X).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max 0 ((Polynomial.C (v i)).natDegree + Polynomial.X.natDegree) := by
          gcongr
          · simp
          · exact Polynomial.natDegree_mul_le
      _ ≤ 1 := by simp
  have hdeg : g.natDegree ≤ F.totalDegree := by
    have hge : g = ∑ s ∈ F.support, Polynomial.C (F.coeff s) * ∏ i : Fin 2, (L i) ^ (s i) := by
      simp [g, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.algebraMap_eq]
    rw [hge]
    refine Polynomial.natDegree_sum_le_of_forall_le F.support _ ?_
    intro s hs
    calc (Polynomial.C (F.coeff s) * ∏ i : Fin 2, (L i) ^ (s i)).natDegree
        ≤ (Polynomial.C (F.coeff s)).natDegree + (∏ i : Fin 2, (L i) ^ (s i)).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (∏ i : Fin 2, (L i) ^ (s i)).natDegree := by simp
      _ ≤ ∑ i : Fin 2, ((L i) ^ (s i)).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i : Fin 2, s i * (L i).natDegree :=
          Finset.sum_le_sum (fun i _ => Polynomial.natDegree_pow_le)
      _ ≤ ∑ i : Fin 2, s i * 1 :=
          Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hLdeg i))
      _ = s.sum (fun _ k => k) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp
      _ ≤ F.totalDegree := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hs
  have hsub : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      g.roots.toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, Polynomial.IsRoot.def, hgeval]
    exact ht.2
  calc (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card
      ≤ g.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
    _ ≤ g.natDegree := Polynomial.card_roots' g
    _ ≤ F.totalDegree := hdeg
    _ ≤ d := hd
