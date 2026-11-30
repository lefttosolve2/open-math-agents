import OMAStatements.S_mo_165165

open MvPolynomial
open scoped BigOperators

private theorem eval_coordinate {d n : ℕ} (i : Fin d) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.IsHomogeneous n) :
    eval (Pi.single i 1) p = coeff (Finsupp.single i n) p := by
  classical
  rw [p.as_sum, map_sum]
  simp only [eval_monomial]
  rw [Finset.sum_eq_single (Finsupp.single i n)]
  · simp [Finsupp.prod_single_index]
  · intro v hv hne
    have hdeg : v.degree = n := by
      by_contra h
      exact (mem_support_iff.mp hv) (hp.coeff_eq_zero h)
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ v j ≠ 0 := by
      by_contra! hh
      have he : v = Finsupp.single i (v i) := by
        ext j
        by_cases h : j = i
        · subst j; simp
        · simp [h, hh j h]
      have hdeg' := congrArg Finsupp.degree he
      rw [Finsupp.degree_single, hdeg] at hdeg'
      have hvi : v i = n := hdeg'.symm
      exact hne (by rw [← hvi, ← he])
    have hzero : v.prod (fun j e => ((Pi.single i 1 : Fin d → ℝ) j)^e) = 0 := by
      apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj)
      simp [Pi.single_eq_of_ne hji, hj]
    simp [hzero]
  · intro h
    simp [notMem_support_iff.mp h]

private theorem eval_quadratic_sum (p : MvPolynomial (Fin 2) ℝ) (hp : p.IsHomogeneous 2)
    (hl : (∑ j, pderiv j (pderiv j p)) = 0) :
    eval (Pi.single 0 1) p + eval (Pi.single 1 1) p = 0 := by
  have h := congrArg (coeff (0 : Fin 2 →₀ ℕ)) hl
  simp only [Fin.sum_univ_two, coeff_add, coeff_zero, coeff_pderiv, zero_add,
    Finsupp.zero_apply, Finsupp.single_eq_same, Nat.cast_one,
    ← Finsupp.single_add] at h
  rw [eval_coordinate 0 p hp, eval_coordinate 1 p hp]
  norm_num at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro h
  let a : Fin 2 → ℝ := ![1, 2]
  obtain ⟨f, q, hhom, hl, ha, hs⟩ := h 2 1 (by decide) a (by
    intro i
    fin_cases i <;> norm_num [a])
  have hz : (f 0).IsHomogeneous 0 := by simpa using hhom 0
  have hq : (f 1).IsHomogeneous 2 := by simpa using hhom 1
  have h0 : eval (Pi.single 0 1) (f 0) = 1 := ha 0
  have h1 : eval (Pi.single 0 1) (f 1) = 2 := ha 1
  have h0' : eval (Pi.single 1 1) (f 0) = 1 := by
    rw [eval_coordinate 1 _ hz, Finsupp.single_zero]
    rwa [eval_coordinate 0 _ hz, Finsupp.single_zero] at h0
  have h1' : eval (Pi.single 1 1) (f 1) = -2 := by
    have he := eval_quadratic_sum (f 1) hq (hl 1)
    linarith
  have hsum : eval (Pi.single 1 1) ((q.map fun p => p^2).sum) = -1 := by
    rw [← hs]
    simp [Fin.sum_univ_two, h0', h1']
    norm_num
  have hnonneg : 0 ≤ eval (Pi.single 1 1) ((q.map fun p => p^2).sum) := by
    rw [map_list_sum, List.map_map]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, map_pow]
    positivity
  linarith
