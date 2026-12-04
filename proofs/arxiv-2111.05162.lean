import OMAStatements.S_arxiv_2111_05162

open MvPolynomial OMA.S_arxiv_2111_05162

namespace OMA.X_arxiv_2111_05162

variable {ι R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private lemma coord_eq_zero {p : MvPolynomial ι R} {d : ι →₀ ℕ} {i : ι}
    (hd : d ∈ p.support) (hi : i ∉ p.vars) : d i = 0 := by
  by_contra h
  exact hi ((mem_vars_iff_mem_support i).2 ⟨d, hd, Finsupp.mem_support_iff.2 h⟩)

private lemma sum_mem_support {p q : MvPolynomial ι R} {a b : ι →₀ ℕ}
    (disjoint_vars : ∀ i ∈ p.vars, i ∉ q.vars)
    (ha : a ∈ p.support) (hb : b ∈ q.support) :
    a + b ∈ (p * q).support := by
  classical
  rw [mem_support_iff, coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
  · rintro ⟨c,d⟩ hcd hne
    by_contra nonzero
    have hc := mem_support_iff.mpr (left_ne_zero_of_mul nonzero)
    have hd := mem_support_iff.mpr (right_ne_zero_of_mul nonzero)
    have hsum : c + d = a + b := Finset.HasAntidiagonal.mem_antidiagonal.mp hcd
    apply hne
    apply Prod.ext
    · ext i
      by_cases hi : i ∈ p.vars
      · have he := congrArg (fun u : ι →₀ ℕ => u i) hsum
        simpa [Finsupp.add_apply, coord_eq_zero hd (disjoint_vars i hi),
          coord_eq_zero hb (disjoint_vars i hi)] using he
      · rw [coord_eq_zero hc hi, coord_eq_zero ha hi]
    · ext i
      by_cases hi : i ∈ p.vars
      · rw [coord_eq_zero hd (disjoint_vars i hi), coord_eq_zero hb (disjoint_vars i hi)]
      · have he := congrArg (fun u : ι →₀ ℕ => u i) hsum
        simpa [Finsupp.add_apply, coord_eq_zero hc hi, coord_eq_zero ha hi] using he
  · simp

private lemma constant_is_unit {p q : MvPolynomial ι R}
    (hp : p.vars = ∅) (h : Ideal.span (Set.range fun d => (p * q).coeff d) = ⊤) : IsUnit p := by
  rw [vars_eq_empty_iff_eq_C.mp hp]
  apply IsUnit.map (C : R →+* MvPolynomial ι R)
  rw [isUnit_iff_dvd_one, ← Ideal.mem_span_singleton]
  have le : Ideal.span (Set.range fun d => (p * q).coeff d) ≤
      Ideal.span {p.coeff 0} := by
    rw [Ideal.span_le]
    rintro _ ⟨d, rfl⟩
    have he : (p * q).coeff d = p.coeff 0 * q.coeff d := by
      conv_lhs => rw [vars_eq_empty_iff_eq_C.mp hp]
      rw [coeff_C_mul]
    change (p * q).coeff d ∈ Ideal.span {p.coeff 0}
    rw [he, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  exact le (by rw [h]; trivial)

private lemma factor_partition {p q : MvPolynomial ι R}
    (hp : p ≠ 0) (hq : q ≠ 0) (hdeg : ∀ i, (p * q).degreeOf i = 1) :
    ∀ i, (i ∈ p.vars ∧ i ∉ q.vars) ∨ (i ∉ p.vars ∧ i ∈ q.vars) := by
  intro i
  specialize hdeg i
  rw [degreeOf_mul_eq hp hq] at hdeg
  simp only [mem_vars_iff_degreeOf_ne_zero]
  omega

private lemma edge_agrees {p q : MvPolynomial ι R}
    (parts : ∀ i, (i ∈ p.vars ∧ i ∉ q.vars) ∨ (i ∉ p.vars ∧ i ∈ q.vars))
    {i j : ι} (hij : (missingPairs (p * q)).Adj i j) :
    i ∈ p.vars ↔ j ∈ p.vars := by
  have disjoint_vars : ∀ k ∈ p.vars, k ∉ q.vars := by
    intro k hk
    rcases parts k with h | h
    · exact h.2
    · exact (h.1 hk).elim
  have no_cross (i j : ι) (he : (missingPairs (p * q)).Adj i j)
      (hi : i ∈ p.vars) (hj : j ∈ q.vars) : False := by
    obtain ⟨a, ha, hia⟩ := (mem_vars_iff_mem_support i).mp hi
    obtain ⟨b, hb, hjb⟩ := (mem_vars_iff_mem_support j).mp hj
    obtain hz | hz := he.2 _ (sum_mem_support disjoint_vars ha hb)
    · simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at hz
      exact (Finsupp.mem_support_iff.mp hia) hz.1
    · simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at hz
      exact (Finsupp.mem_support_iff.mp hjb) hz.2
  have implication {i j : ι} (he : (missingPairs (p * q)).Adj i j)
      (hi : i ∈ p.vars) : j ∈ p.vars := by
    rcases parts j with hj | hj
    · exact hj.1
    · exact (no_cross i j he hi hj.2).elim
  exact ⟨implication hij, implication hij.symm⟩

private lemma walk_agrees {p q : MvPolynomial ι R}
    (parts : ∀ i, (i ∈ p.vars ∧ i ∉ q.vars) ∨ (i ∉ p.vars ∧ i ∈ q.vars))
    {i j : ι} (w : (missingPairs (p * q)).Walk i j) :
    i ∈ p.vars ↔ j ∈ p.vars := by
  induction w with
  | nil => exact Iff.rfl
  | cons he _ ih => exact (edge_agrees parts he).trans ih

end OMA.X_arxiv_2111_05162

open OMA.X_arxiv_2111_05162 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05162.main := by
  intro ι R _ _ _ f hmulti hocc hg hprim
  classical
  obtain ⟨i⟩ := hg.nonempty
  have deg (j : ι) : f.degreeOf j = 1 := by
    have hle := degreeOf_le_iff.mpr (fun d hd => hmulti d hd j)
    obtain ⟨d, hd, hne⟩ := hocc j
    have hv : j ∈ f.vars :=
      (mem_vars_iff_mem_support j).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩
    have hne' := mem_vars_iff_degreeOf_ne_zero.mp hv
    omega
  have hf : f ≠ 0 := by
    intro hz
    simpa [hz] using deg i
  constructor
  · intro hu
    obtain ⟨g, he⟩ := isUnit_iff_dvd_one.mp hu
    have hgn : g ≠ 0 := by
      intro h
      simp [h] at he
    have h := degreeOf_mul_eq (n := i) hf hgn
    rw [← he, deg i] at h
    simp only [degreeOf_one] at h
    omega
  · intro p q he
    subst f
    have hp : p ≠ 0 := left_ne_zero_of_mul hf
    have hq : q ≠ 0 := right_ne_zero_of_mul hf
    have parts := factor_partition hp hq deg
    have reach (j : ι) : i ∈ p.vars ↔ j ∈ p.vars := by
      obtain ⟨w⟩ := hg i j
      exact walk_agrees parts w
    rcases parts i with hi | hi
    · right
      apply constant_is_unit _ (by simpa [mul_comm p q] using hprim)
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun j => ((parts j).resolve_right (fun hn => hn.1 ((reach j).mp hi.1))).2
    · left
      apply constant_is_unit _ hprim
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun j hj => hi.1 ((reach j).mpr hj)
