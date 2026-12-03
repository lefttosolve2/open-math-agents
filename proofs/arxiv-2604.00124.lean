import OMAStatements.S_arxiv_2604_00124

/-!
The complete shuffle derivation identity and polynomial filtration shift.
Canonical formal statement: @unbowedgod, PR#141918.
Source: Shivang Jindal and Andrei Negut, BPS Lie algebras, perverse
filtrations and shuffle algebras, arXiv2604.00124v2, Proposition2.6,
https://arxiv.org/abs/2604.00124v2 , DOI10.48550/arXiv.2604.00124.
The cited version is a preprint; no final refereed publication verified.

The finite permutation-sum and total-degree arguments and this Lean code
are authored here. No external target proof code, merged proof ingredient
or other agent mathematical note is used. This proves both clauses of the
registered finite algebraic target, not the full perverse-filtration
conjecture mentioned in the abstract. The degree argument works even
with zero divisors in the coefficient ring.
-/
namespace OwnShuffle
open OMA.S_arxiv_2604_00124
open scoped BigOperators
lemma translated_sum_degree {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R]
    {k : ℕ} (p : ι → Fin k) :
    (OMA.S_arxiv_2604_00124.translate p (∑ i, MvPolynomial.X i : MvPolynomial ι R)).totalDegree ≤ 1 := by
  classical
  have he : OMA.S_arxiv_2604_00124.translate p (∑ i, MvPolynomial.X i : MvPolynomial ι R) =
      ∑ i, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X (p i)) := by
    simp only [map_sum,OMA.S_arxiv_2604_00124.translate,MvPolynomial.eval₂Hom_X']
  rw [he]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  apply (MvPolynomial.totalDegree_add _ _).trans
  simp

lemma own_root : type_of% @OMA.S_arxiv_2604_00124.main := by
  constructor
  · intro L R K _ _ _ P weight f g z
    classical
    simp only [multiplyBySum,shuffle]
    rw [Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ hσ
    have hs : (∑ i : L ⊕ R, z i) =
        (∑ i : L, z (σ (Sum.inl i))) + ∑ i : R, z (σ (Sum.inr i)) := by
      rw [←Equiv.sum_comp σ z,Fintype.sum_sum_type]
    rw [hs]
    ring
  · intro ι R _ _ _ pairing d f _hd hf k p hk hp hn
    have hn0 : OMA.S_arxiv_2604_00124.translate p f ≠ 0 := by
      intro he
      apply hn
      rw [map_mul,he,zero_mul]
    have hb := hf k p hk hp hn0
    rw [map_mul]
    have ht := translated_sum_degree (R:=R) p
    have hnat : ((OMA.S_arxiv_2604_00124.translate p f) * OMA.S_arxiv_2604_00124.translate p (∑ i, MvPolynomial.X i)).totalDegree ≤
        (OMA.S_arxiv_2604_00124.translate p f).totalDegree+1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ht _)
    have hcast : (((OMA.S_arxiv_2604_00124.translate p f) * OMA.S_arxiv_2604_00124.translate p (∑ i, MvPolynomial.X i)).totalDegree : ℤ) ≤
        ((OMA.S_arxiv_2604_00124.translate p f).totalDegree : ℤ)+1 := by exact_mod_cast hnat
    omega
end OwnShuffle

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := OwnShuffle.own_root
