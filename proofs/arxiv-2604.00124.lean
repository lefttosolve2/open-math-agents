import OMAStatements.S_arxiv_2604_00124
import Mathlib

theorem OMA.arxiv_2604_00124_deg {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R] {k : ℕ}
    (p : ι → Fin k) :
    (OMA.S_arxiv_2604_00124.translate (R := R) p (∑ i, MvPolynomial.X i)).totalDegree ≤ 1 := by
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
  unfold OMA.S_arxiv_2604_00124.translate
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    exact zero_le_one
  · rw [MvPolynomial.totalDegree_X]

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  refine ⟨fun {L R K} _ _ _ P weight f g z => ?_, fun {ι R} _ _ _ pairing d f _ hf => ?_⟩
  · unfold OMA.S_arxiv_2604_00124.multiplyBySum OMA.S_arxiv_2604_00124.shuffle
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hs : ∑ x, z x = ∑ l, z (σ (Sum.inl l)) + ∑ r, z (σ (Sum.inr r)) := by
      rw [← Fintype.sum_sum_type (fun x => z (σ x)), Equiv.sum_comp σ z]
    rw [hs]
    ring
  · intro k p hk hp hne
    rw [map_mul] at hne ⊢
    have hne1 : OMA.S_arxiv_2604_00124.translate p f ≠ 0 := left_ne_zero_of_mul hne
    have h1 := hf k p hk hp hne1
    have hdeg : (OMA.S_arxiv_2604_00124.translate p f *
        OMA.S_arxiv_2604_00124.translate p (∑ i, MvPolynomial.X i)).totalDegree ≤
        (OMA.S_arxiv_2604_00124.translate p f).totalDegree + 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        have := OMA.arxiv_2604_00124_deg (R := R) p
        omega)
    have hdeg' : ((OMA.S_arxiv_2604_00124.translate p f *
        OMA.S_arxiv_2604_00124.translate p (∑ i, MvPolynomial.X i)).totalDegree : ℤ) ≤
        ((OMA.S_arxiv_2604_00124.translate p f).totalDegree : ℤ) + 1 := by exact_mod_cast hdeg
    linarith
