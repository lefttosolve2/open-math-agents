import OMAStatements.S_arxiv_2604_00124

-- Problem: BPS Lie algebras, perverse filtrations and shuffle algebras
-- Upstream: formal-conjectures statements/arxiv-2604.00124.lean:0 (declaration OMA.S_arxiv_2604_00124.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators
open OMA.S_arxiv_2604_00124

private lemma key_sum {L R K : Type*} [Fintype L] [Fintype R] [AddCommMonoid K]
    (z : L ⊕ R → K) (σ : Equiv.Perm (L ⊕ R)) :
    ∑ i : L ⊕ R, z i = ∑ l : L, z (σ (Sum.inl l)) + ∑ r : R, z (σ (Sum.inr r)) := by
  have h := Fintype.sum_sum_type (fun x : L ⊕ R => z (σ x))
  rw [← h]
  exact (Fintype.sum_equiv σ (fun x => z (σ x)) z (fun _ => rfl)).symm

private lemma translate_sum_deg {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R]
    {k : ℕ} (p : ι → Fin k) :
    (translate p (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι R))).totalDegree ≤ 1 := by
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  have hXi : translate p (MvPolynomial.X i : MvPolynomial ι R) =
      MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X (p i) :=
    MvPolynomial.eval₂Hom_X' _ _ i
  rw [hXi]
  apply le_trans (MvPolynomial.totalDegree_add _ _)
  apply max_le
  · simp [MvPolynomial.totalDegree_C]
  · exact le_of_eq (MvPolynomial.totalDegree_X _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  constructor
  · -- Part 1: multiplyBySum satisfies the Leibniz rule with respect to shuffle
    intro L R K _ _ _ P weight f g z
    simp only [multiplyBySum, shuffle]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [key_sum z σ]
    ring
  · -- Part 2: inFiltration is closed under multiplication by ∑ X i, shifting d by 2
    intro ι R _ _ _ pairing d f _hd hf
    intro k p hk hp hne
    rw [map_mul] at hne ⊢
    have hfne : translate p f ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hd_bound := hf k p hk hp hfne
    have hdeg_q : (translate p (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι R))).totalDegree ≤ 1 :=
      translate_sum_deg p
    have hmul_deg : (translate p f * translate p (∑ i : ι, MvPolynomial.X i)).totalDegree ≤
        (translate p f).totalDegree + 1 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by linarith [hdeg_q])
    linarith [hmul_deg]
