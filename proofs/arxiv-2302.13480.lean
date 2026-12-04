import OMAStatements.S_arxiv_2302_13480

open OMA.S_arxiv_2302_13480 SkewPolynomial

private lemma coeff_constant_mul {K : Type*} [Field K]
    [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
    (a : Polynomial K) (P : Twisted K) (j : ℕ) :
    coeff (C a * P) j = a * coeff P j := by
  induction P using SkewPolynomial.induction with
  | h0 => simp
  | ha n b Q _ _ ih =>
    rw [mul_add, coeff_add, C_mul_monomial, ih, coeff_add, mul_add]
    by_cases h : n = j <;> simp [coeff_monomial, h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main := by
  classical
  intro K _ _ J hJ
  have hsome : ∃ d, ∃ P ∈ J, P ≠ 0 ∧ DegreeLE P d := by
    obtain ⟨P, hP, hPne⟩ := (Submodule.ne_bot_iff J).mp hJ
    refine ⟨(support P).sup id, P, hP, hPne, fun j hj => ?_⟩
    exact notMem_support_iff.mp (fun hm => hj.not_ge (Finset.le_sup (f := id) hm))
  let d := Nat.find hsome
  obtain ⟨P, hP, hPne, hPd⟩ := Nat.find_spec hsome
  have hmin : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQ hQd
    by_contra hn
    exact (Nat.find_min hsome he) ⟨Q, hQ, hn, hQd⟩
  have eq_zero (Q : Twisted K) (hQ : Q ∈ J) (hQd : DegreeLE Q d)
      (hcoeff : coeff Q d = 0) : Q = 0 := by
    cases hd : d with
    | zero =>
      apply SkewPolynomial.ext
      intro j
      rcases eq_or_lt_of_le (Nat.zero_le j) with h | h
      · simpa [← h, hd] using hcoeff
      · simpa using hQd j (by simpa [hd] using h)
    | succ e =>
      apply hmin e (by omega) Q hQ
      intro j hj
      rcases eq_or_lt_of_le (show d ≤ j by omega) with h | h
      · exact h ▸ hcoeff
      · exact hQd j h
  let I : Ideal (Polynomial K) :=
    { carrier := {a | ∃ Q ∈ J, DegreeLE Q d ∧ coeff Q d = a}
      zero_mem' := ⟨0, J.zero_mem, fun _ _ => coeff_zero _, coeff_zero _⟩
      add_mem' := by
        rintro a b ⟨A, hA, hAd, rfl⟩ ⟨B, hB, hBd, rfl⟩
        exact ⟨A + B, J.add_mem hA hB,
          fun j hj => by rw [coeff_add, hAd j hj, hBd j hj, add_zero], coeff_add A B d⟩
      smul_mem' := by
        rintro a b ⟨B, hB, hBd, rfl⟩
        exact ⟨C a * B, J.mul_mem_left _ hB,
          fun j hj => by rw [coeff_constant_mul, hBd j hj, mul_zero],
          coeff_constant_mul a B d⟩ }
  let g := Submodule.IsPrincipal.generator I
  have hg : Ideal.span {g} = I := Ideal.span_singleton_generator I
  have hgmem : g ∈ I := by
    rw [← hg]
    exact Ideal.subset_span (Set.mem_singleton g)
  obtain ⟨A, hA, hAd, hAg⟩ := hgmem
  have hgne : g ≠ 0 := by
    intro h
    have hm : coeff P d ∈ I := ⟨P, hP, hPd, rfl⟩
    rw [← hg, h] at hm
    exact hPne (eq_zero P hP hPd (by simpa using hm))
  have hAc : coeff A d ≠ 0 := by simpa only [hAg] using hgne
  have hgen (Q : Twisted K) (hQ : Q ∈ J) (hQd : DegreeLE Q d) :
      ∃ a : Polynomial K, Q = C a * A := by
    have hm : coeff Q d ∈ I := ⟨Q, hQ, hQd, rfl⟩
    rw [← hg, Ideal.mem_span_singleton] at hm
    obtain ⟨a, ha⟩ := hm
    refine ⟨a, sub_eq_zero.mp (eq_zero _ (J.sub_mem hQ (J.mul_mem_left _ hA)) ?_ ?_)⟩
    · intro j hj
      rw [coeff_sub, coeff_constant_mul, hQd j hj, hAd j hj, mul_zero, sub_zero]
    · rw [coeff_sub, coeff_constant_mul, hAg, ha, mul_comm, sub_self]
  refine ⟨d, A, ⟨hA, hAc, hAd, hmin, hgen⟩, ?_⟩
  rintro e Q ⟨hQ, hQc, hQe, hQmin, hQg⟩
  have he : e = d := by
    rcases lt_trichotomy e d with h | h | h
    · exact (hQc (by rw [hmin e h Q hQ hQe, coeff_zero])).elim
    · exact h
    · exact (hAc (by rw [hQmin d h A hA hAd, coeff_zero])).elim
  subst e
  obtain ⟨a, ha⟩ := hgen Q hQ hQe
  obtain ⟨b, hb⟩ := hQg A hA hAd
  have hcoeff : coeff A d = (b * a) * coeff A d := by
    simpa only [ha, coeff_constant_mul, mul_assoc] using
      congrArg (fun S : Twisted K => coeff S d) hb
  have hab : b * a = 1 := mul_right_cancel₀ hAc (hcoeff.symm.trans (one_mul _).symm)
  have hau : IsUnit a := isUnit_iff_dvd_one.mpr ⟨b, by simpa only [mul_comm] using hab.symm⟩
  obtain ⟨c, hc, hca⟩ := Polynomial.isUnit_iff.mp hau
  obtain ⟨u, rfl⟩ := hc
  exact ⟨rfl, u, by simpa only [hca] using ha⟩
