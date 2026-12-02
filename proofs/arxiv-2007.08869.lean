import OMAStatements.S_arxiv_2007_08869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  open OMA.S_arxiv_2007_08869 MvPolynomial Finsupp Set in
  classical
  intro V K _ G x b
  let N := G.neighborSet x
  let U := (insert x N)ᶜ
  let q (i : V) : V →₀ ℕ := single i 1
  let E (T : Set V) : Set (V →₀ ℕ) :=
    {p | ∃ i j, (G.Adj i j ∧ i ∈ T ∧ j ∈ T) ∧ p = q i + q j}
  let D := q '' N
  let M (p : V →₀ ℕ) : MvPolynomial V K := monomial p 1
  have hx (i : V) : X i = M (q i) := rfl
  have hxx (i j : V) : X i * X j = M (q i + q j) := by
    rw [hx,hx]
    simp [M,monomial_mul]
  have hEdge (T : Set V) : edgeIdeal K G T = Ideal.span (M '' E T) := by
    unfold edgeIdeal
    congr 1
    ext p
    constructor
    · rintro ⟨i,j,h,rfl⟩
      exact ⟨q i+q j,⟨i,j,h,rfl⟩,(hxx i j).symm⟩
    · rintro ⟨a,⟨i,j,h,rfl⟩,rfl⟩
      exact ⟨i,j,h,(hxx i j).symm⟩
  have hN : (X '' N : Set (MvPolynomial V K)) = M '' D := by
    simp [D,image_image,hx,Function.comp_def]
  have hSup : edgeIdeal K G U ⊔ Ideal.span (X '' N) = Ideal.span (M '' (E U ∪ D)) := by
    rw [hEdge,hN,image_union,Ideal.span_union]
  change b * X x ∈ edgeIdeal K G univ ↔ b ∈ edgeIdeal K G U ⊔ Ideal.span (X '' N)
  constructor
  · intro hb
    rw [hEdge] at hb
    change b * X x ∈ Ideal.span ((fun p => monomial p (1 : K)) '' E univ) at hb
    rw [hSup]
    change b ∈ Ideal.span ((fun p => monomial p (1 : K)) '' (E U ∪ D))
    apply mem_ideal_span_monomial_image.mpr
    intro d hd
    have hmem : d + q x ∈ (b * X x).support := by
      rw [MvPolynomial.mem_support_iff]
      simpa [q,coeff_mul_X] using MvPolynomial.mem_support_iff.mp hd
    obtain ⟨_,⟨i,j,⟨hij,_,_⟩,rfl⟩,hle⟩ := mem_ideal_span_monomial_image.mp hb _ hmem
    have hAway (v : V) (hv : v ≠ x) : (q i + q j) v ≤ d v := by
      simpa [q,Finsupp.add_apply,single_apply,Ne.symm hv] using (show (q i + q j) v ≤ (d+q x) v from hle v)
    by_cases hi : i ∈ N
    · refine ⟨q i,Or.inr ⟨i,hi,rfl⟩,single_le_iff.2 ?_⟩
      have h := hAway i (G.ne_of_adj hi).symm
      simp only [q,Finsupp.add_apply,Finsupp.single_eq_same] at h
      omega
    by_cases hj : j ∈ N
    · refine ⟨q j,Or.inr ⟨j,hj,rfl⟩,single_le_iff.2 ?_⟩
      have h := hAway j (G.ne_of_adj hj).symm
      simp only [q,Finsupp.add_apply,Finsupp.single_eq_same] at h
      omega
    have hix : i ≠ x := by intro he; subst i; exact hj hij
    have hjx : j ≠ x := by intro he; subst j; exact hi hij.symm
    have hiU : i ∈ U := by simp [U,hix,hi]
    have hjU : j ∈ U := by simp [U,hjx,hj]
    refine ⟨q i+q j,Or.inl ⟨i,j,⟨hij,hiU,hjU⟩,rfl⟩,?_⟩
    intro v
    by_cases hv : v = x
    · subst v
      simp [q,Finsupp.add_apply,single_apply,hix,hjx]
    · exact hAway _ hv
  · intro hb
    let J := (edgeIdeal K G univ).colon {X x}
    have hSub : edgeIdeal K G U ⊔ Ideal.span (X '' N) ≤ J := by
      apply sup_le
      · apply Ideal.span_le.mpr
        rintro p ⟨i,j,⟨ha,_,_⟩,rfl⟩
        apply Submodule.mem_colon_singleton.mpr
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,j,⟨ha,mem_univ _,mem_univ _⟩,rfl⟩)
      · apply Ideal.span_le.mpr
        rintro p ⟨v,hv,rfl⟩
        apply Submodule.mem_colon_singleton.mpr
        exact Ideal.subset_span ⟨v,x,⟨G.adj_symm hv,mem_univ _,mem_univ _⟩,rfl⟩
    exact Submodule.mem_colon_singleton.mp (hSub hb)
