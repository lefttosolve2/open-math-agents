import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4
-- Credit: @diesimones
-- H1 := ∀ (G : MvPolynomial (Fin 2) ℝ) (S : Finset ℝ²) (a b : ℝ²),     a ≠ b → (∃ p : ℝ², p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G ≠ 0) →     (S.filter (fun p => p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G = 0)).card ≤ G.totalDegree

open MvPolynomial in
lemma oma_deg (G : MvPolynomial (Fin 2) ℝ) (f : Fin 2 → Polynomial ℝ)
    (hf : ∀ i, (f i).natDegree ≤ 1) : (MvPolynomial.aeval f G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.aeval_monomial]
  calc _ ≤ (s.prod fun i k => f i ^ k).natDegree := by
          rw [Polynomial.algebraMap_eq]
          exact Polynomial.natDegree_C_mul_le _ _
    _ ≤ s.sum fun _ e => e := by
          rw [Finsupp.prod, Finsupp.sum]
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          apply Finset.sum_le_sum
          intro i _
          refine Polynomial.natDegree_pow_le.trans ?_
          calc s i * (f i).natDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hf i)
            _ = s i := mul_one _
    _ ≤ G.totalDegree := MvPolynomial.le_totalDegree hs

lemma oma_eval (G : MvPolynomial (Fin 2) ℝ) (f : Fin 2 → Polynomial ℝ) (t : ℝ) :
    (MvPolynomial.aeval f G).eval t = MvPolynomial.eval (fun i => (f i).eval t) G := by
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [Polynomial.coe_aeval_eq_eval]
  rfl

open MvPolynomial EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1 := by
  classical
  rintro G S a b hab ⟨p0, hp0, hG0⟩
  let f : Fin 2 → Polynomial ℝ := fun i =>
    Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X
  have hf : ∀ i, (f i).natDegree ≤ 1 := fun i => by
    simp only [f]
    compute_degree
  have hline : ∀ t : ℝ, MvPolynomial.eval (fun i => (AffineMap.lineMap a b t : ℝ²) i) G =
      (MvPolynomial.aeval f G).eval t := by
    intro t
    rw [oma_eval]
    apply congrArg (fun x => MvPolynomial.eval x G)
    funext i
    simp [f, AffineMap.lineMap_apply]
    ring
  have hg0 : MvPolynomial.aeval f G ≠ 0 := by
    obtain ⟨r, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hp0
    intro h
    apply hG0
    rw [hline, h, Polynomial.eval_zero]
  have hsub : S.filter (fun p => p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G = 0) ⊆
      ((MvPolynomial.aeval f G).roots.toFinset).image (fun t => AffineMap.lineMap a b t) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨_, hpl, hpz⟩ := hp
    obtain ⟨r, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hpl
    rw [Finset.mem_image]
    refine ⟨r, ?_, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, Polynomial.IsRoot, ← hline]
    exact hpz
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((MvPolynomial.aeval f G).roots.toFinset).card := Finset.card_image_le
    _ ≤ Multiset.card (MvPolynomial.aeval f G).roots := Multiset.toFinset_card_le _
    _ ≤ (MvPolynomial.aeval f G).natDegree := Polynomial.card_roots' _
    _ ≤ G.totalDegree := oma_deg G f hf
