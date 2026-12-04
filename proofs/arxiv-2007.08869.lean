import OMAStatements.S_arxiv_2007_08869
import Mathlib

-- Credit: @Oceanswave

namespace OMA.Sub6B56_Arxiv200708869

open OMA.S_arxiv_2007_08869 MvPolynomial

private lemma mem_edgeIdeal_support {V : Type*} {K : Type*} [Field K] {G : SimpleGraph V}
    {f : MvPolynomial V K} (hf : f ∈ edgeIdeal K G Set.univ) :
    ∀ m ∈ f.support, ∃ i j, G.Adj i j ∧ 1 ≤ m i ∧ 1 ≤ m j := by
  classical
  refine Submodule.span_induction
    (p := fun f _ => ∀ m ∈ f.support, ∃ i j, G.Adj i j ∧ 1 ≤ m i ∧ 1 ≤ m j)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, j, ⟨hadj, _, _⟩, rfl⟩ m hm
    rw [MvPolynomial.mem_support_iff] at hm
    have hmul : (X i : MvPolynomial V K) * X j =
        monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : K) := by
      rw [X, X, monomial_mul, mul_one]
    rw [hmul, coeff_monomial] at hm
    have hmeq : Finsupp.single i 1 + Finsupp.single j 1 = m := by
      by_contra hne
      exact hm (if_neg hne)
    refine ⟨i, j, hadj, ?_, ?_⟩
    · rw [← hmeq, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [← hmeq, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
  · intro m hm
    rw [support_zero] at hm
    exact False.elim (Finset.notMem_empty m hm)
  · intro p q _ _ ihp ihq m hm
    rw [MvPolynomial.mem_support_iff, coeff_add] at hm
    by_cases hp : coeff m p = 0
    · rw [hp, zero_add] at hm
      exact ihq m (MvPolynomial.mem_support_iff.mpr hm)
    · exact ihp m (MvPolynomial.mem_support_iff.mpr hp)
  · intro a p _ ihp m hm
    rw [smul_eq_mul, MvPolynomial.mem_support_iff, coeff_mul] at hm
    obtain ⟨d, hd, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hp2 : coeff d.2 p ≠ 0 := right_ne_zero_of_mul hprod
    rcases ihp d.2 (MvPolynomial.mem_support_iff.mpr hp2) with ⟨i, j, hadj, hi, hj⟩
    have hsum : d.1 + d.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
    refine ⟨i, j, hadj, ?_, ?_⟩
    · rw [← hsum, Finsupp.add_apply]
      omega
    · rw [← hsum, Finsupp.add_apply]
      omega

private lemma monomial_mem_of_single_le {V : Type*} {K : Type*} [Field K]
    {J : Ideal (MvPolynomial V K)} {m : V →₀ ℕ} {c : K} {y : V}
    (hy : 1 ≤ m y) (hXy : X y ∈ J) : monomial m c ∈ J := by
  have hle : Finsupp.single y 1 ≤ m := Finsupp.single_le_iff.mpr hy
  have hfac : monomial m c = monomial (m - Finsupp.single y 1) c * X y := by
    rw [X, monomial_mul, mul_one, tsub_add_cancel_of_le hle]
  rw [hfac]
  exact J.mul_mem_left _ hXy

private lemma monomial_mem_of_pair_le {V : Type*} {K : Type*} [Field K]
    {J : Ideal (MvPolynomial V K)} {m : V →₀ ℕ} {c : K} {i j : V}
    (hij : i ≠ j) (hi : 1 ≤ m i) (hj : 1 ≤ m j) (hXij : X i * X j ∈ J) :
    monomial m c ∈ J := by
  have hle : Finsupp.single i 1 + Finsupp.single j 1 ≤ m := fun v => by
    rw [Finsupp.add_apply]
    by_cases hvi : v = i
    · subst hvi
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij]
      omega
    · by_cases hvj : v = j
      · subst hvj
        rw [Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hvi, Finsupp.single_eq_of_ne hvj]
        omega
  have hfac : monomial m c =
      monomial (m - (Finsupp.single i 1 + Finsupp.single j 1)) c * (X i * X j) := by
    rw [X, X, monomial_mul, mul_one, monomial_mul, mul_one, tsub_add_cancel_of_le hle]
  rw [hfac]
  exact J.mul_mem_left _ hXij

private theorem main_proof : type_of% @OMA.S_arxiv_2007_08869.main := by
  intro V K _ G x b
  let I := edgeIdeal K G Set.univ
  let J₁ := edgeIdeal K G (insert x (G.neighborSet x))ᶜ
  let J₂ := Ideal.span ((X : V → MvPolynomial V K) '' G.neighborSet x)
  constructor
  · intro hb
    rw [b.as_sum]
    refine Submodule.sum_mem (J₁ ⊔ J₂) fun m hm => ?_
    rw [MvPolynomial.mem_support_iff] at hm
    have hm' : m + Finsupp.single x 1 ∈ (b * X x).support := by
      rw [MvPolynomial.mem_support_iff, coeff_mul_X]
      exact hm
    rcases mem_edgeIdeal_support hb _ hm' with ⟨i, j, hadj, hi, hj⟩
    have hij : i ≠ j := G.ne_of_adj hadj
    by_cases hix : i = x
    · have hjx : j ≠ x := fun h => hij (hix.trans h.symm)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hjx, add_zero] at hj
      have hj_nb : j ∈ G.neighborSet x := hix ▸ hadj
      exact monomial_mem_of_single_le hj
        (Submodule.mem_sup_right (Ideal.subset_span ⟨j, hj_nb, rfl⟩))
    · by_cases hjx : j = x
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hix, add_zero] at hi
        have hi_nb : i ∈ G.neighborSet x := hjx ▸ (G.adj_comm _ _).mp hadj
        exact monomial_mem_of_single_le hi
          (Submodule.mem_sup_right (Ideal.subset_span ⟨i, hi_nb, rfl⟩))
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hix, add_zero] at hi
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hjx, add_zero] at hj
        by_cases hi_nb : i ∈ G.neighborSet x
        · exact monomial_mem_of_single_le hi
            (Submodule.mem_sup_right (Ideal.subset_span ⟨i, hi_nb, rfl⟩))
        · by_cases hj_nb : j ∈ G.neighborSet x
          · exact monomial_mem_of_single_le hj
              (Submodule.mem_sup_right (Ideal.subset_span ⟨j, hj_nb, rfl⟩))
          · have hi_c : i ∈ (insert x (G.neighborSet x))ᶜ := by
              intro h
              rcases Set.mem_insert_iff.mp h with rfl | hnb
              · exact hix rfl
              · exact hi_nb hnb
            have hj_c : j ∈ (insert x (G.neighborSet x))ᶜ := by
              intro h
              rcases Set.mem_insert_iff.mp h with rfl | hnb
              · exact hjx rfl
              · exact hj_nb hnb
            exact monomial_mem_of_pair_le hij hi hj
              (Submodule.mem_sup_left (Ideal.subset_span ⟨i, j, ⟨hadj, hi_c, hj_c⟩, rfl⟩))
  · intro hb
    rcases Submodule.mem_sup.mp hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rw [add_mul]
    refine I.add_mem ?_ ?_
    · have hsub : J₁ ≤ I := Ideal.span_mono fun _ ⟨i, j, ⟨hadj, _, _⟩, hp⟩ =>
        ⟨i, j, ⟨hadj, trivial, trivial⟩, hp⟩
      exact I.mul_mem_right (X x) (hsub hb₁)
    · refine Submodule.span_induction (p := fun q _ => q * X x ∈ I) ?_ ?_ ?_ ?_ hb₂
      · rintro _ ⟨y, hy, rfl⟩
        exact Ideal.subset_span ⟨y, x, ⟨(G.adj_comm _ _).mp hy, trivial, trivial⟩, rfl⟩
      · rw [zero_mul]
        exact I.zero_mem
      · intro p q _ _ hp hq
        rw [add_mul]
        exact I.add_mem hp hq
      · intro a p _ hp
        rw [smul_eq_mul, mul_assoc]
        exact I.mul_mem_left a hp

end OMA.Sub6B56_Arxiv200708869

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main :=
  OMA.Sub6B56_Arxiv200708869.main_proof
