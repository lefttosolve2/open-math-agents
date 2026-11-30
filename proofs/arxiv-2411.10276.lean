import OMAStatements.S_arxiv_2411_10276

open scoped Pointwise
open Set

namespace OMA.S_arxiv_2411_10276

private def s : List ℕ := [2,1,0,1,2,3,2,1]

private def firstWord : List Step := [(0,2),(1,3),(2,4),(3,5)]

private def secondWord : List Step := [(2,0),(1,1),(0,2),(3,5),(2,6),(1,7)]

private lemma subwords_first : fundamentalSubwords 5 1 s = [firstWord] := by decide

private lemma subwords_second : fundamentalSubwords 5 3 s = [secondWord] := by decide

private lemma chart_reduced : reducedWord 5 (flagLongest 5 1 3) s = true := by decide

private noncomputable def witnessExponent : Monomial := exponent [0,2,3,5,6]

private noncomputable def witnessPoint (j : ℕ) : ℝ := witnessExponent j

private lemma exponent_apply (indices : List ℕ) (j : ℕ) :
    exponent indices j = indices.count j := by
  induction indices with
  | nil => simp [exponent]
  | cons i t ih =>
    by_cases h : i = j
    · subst i
      simp [exponent] at ih ⊢
      omega
    · simp [exponent, h, Ne.symm h] at ih ⊢
      exact ih

private lemma term_identity :
    plucker 1 s.zipIdx [1] * plucker 3 s.zipIdx [0,3,4] -
      plucker 1 s.zipIdx [0] * plucker 3 s.zipIdx [1,3,4] =
    MvPolynomial.monomial witnessExponent (1 : ℂ) := by
  have h2 : ((wedgeTerms s.zipIdx (List.range 1)).filter fun re => re.1 = [1]) =
      [([1],[2])] := by decide
  have h1 : ((wedgeTerms s.zipIdx (List.range 1)).filter fun re => re.1 = [0]) =
      [([0],[])] := by decide
  have h145 : ((wedgeTerms s.zipIdx (List.range 3)).filter fun re => re.1 = [0,3,4]) =
      [([0,3,4],[0,3,5,6]), ([0,3,4],[0,1,5,6])] := by decide
  have h245 : ((wedgeTerms s.zipIdx (List.range 3)).filter fun re => re.1 = [1,3,4]) =
      [([1,3,4],[0,1,2,5,6])] := by decide
  rw [plucker, h2, plucker, h145, plucker, h1, plucker, h245]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    mul_add, MvPolynomial.monomial_mul, mul_one]
  have e₁ : exponent [2] + exponent [0,3,5,6] = witnessExponent := by
    ext j
    simp [witnessExponent, exponent, Finsupp.add_apply, add_left_comm]
  have e₂ : exponent [2] + exponent [0,1,5,6] =
      exponent [] + exponent [0,1,2,5,6] := by
    ext j
    simp [exponent, Finsupp.add_apply, add_left_comm, add_comm]
  rw [e₁, e₂, add_sub_cancel_right]

private lemma witness_in_flag : witnessPoint ∈ flagPolytope 1 3 s.zipIdx := by
  apply subset_convexHull ℝ
  refine ⟨MvPolynomial.monomial witnessExponent 1, ?_, witnessExponent, ?_, rfl⟩
  · rw [← term_identity]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨[1],[0,3,4],rfl⟩)
      (Submodule.subset_span ⟨[0],[1,3,4],rfl⟩)
  · constructor
    · simp
    · intro f hf
      left
      by_contra hne
      simp [MvPolynomial.coeff_monomial, Ne.symm hne] at hf

private def halfspace : Set (ℕ → ℝ) := {v | v 6 ≤ v 1}

private lemma convex_halfspace : Convex ℝ halfspace := by
  intro x hx y hy a b ha hb _
  change (a * x 6 + b * y 6 : ℝ) ≤ a * x 1 + b * y 1
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma coeff_outside {k : ℕ} {w : List Step} {e : Monomial}
    (hw : ∀ re ∈ wedgeTerms w (List.range k), exponent re.2 ≠ e)
    (r : List ℕ) : MvPolynomial.coeff e (plucker k w r) = 0 := by
  unfold plucker
  let l := (wedgeTerms w (List.range k)).filter fun re => re.1 = r
  have hl (re : List ℕ × List ℕ) (hr : re ∈ l) :
      MvPolynomial.coeff e (MvPolynomial.monomial (exponent re.2) (1 : ℂ)) = 0 := by
    have hn := hw re (List.mem_filter.mp hr).1
    simp [MvPolynomial.coeff_monomial, hn]
  change MvPolynomial.coeff e ((l.map fun re =>
    MvPolynomial.monomial (exponent re.2) (1 : ℂ)).sum) = 0
  clear_value l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, MvPolynomial.coeff_add, hl a List.mem_cons_self, zero_add]
    exact ih (fun re hr => hl re (List.mem_cons_of_mem _ hr))

private lemma coeff_in_span {k : ℕ} {w : List Step} {p : ChartPolynomial}
    (hp : p ∈ fundamentalSpace k w) {e : Monomial} (he : MvPolynomial.coeff e p ≠ 0) :
    ∃ re ∈ wedgeTerms w (List.range k), exponent re.2 = e := by
  by_contra! hw
  apply he
  revert hp
  exact Submodule.span_induction
    (fun p ⟨r, h⟩ => h ▸ coeff_outside hw r)
    (by simp)
    (fun p q _ _ hp hq => by simp [hp, hq])
    (fun c p _ hp => by simp [hp])

private lemma ordered_exp_eq {u v : List ℕ} (hu : u.SortedLE) (hv : v.SortedLE) :
    exponent u = exponent v ↔ u = v := by
  refine ⟨fun h => List.Perm.eq_of_sortedLE hu hv (List.perm_iff_count.mpr ?_), congrArg exponent⟩
  intro j
  simpa only [exponent_apply] using congrArg (fun e : Monomial => e j) h

private lemma coeff_filtered (l : List (List ℕ × List ℕ)) (r u : List ℕ)
    (hu : u.SortedLE) (hs : ∀ re ∈ l, re.2.SortedLE) :
    MvPolynomial.coeff (exponent u)
      (((l.filter fun re => re.1 = r).map fun re =>
        MvPolynomial.monomial (exponent re.2) (1 : ℂ)).sum) =
    ((l.filter fun re => re.2 = u ∧ re.1 = r).length : ℂ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hs a List.mem_cons_self
    specialize ih (fun re hr => hs re (List.mem_cons_of_mem _ hr))
    by_cases h : a.1 = r
    · by_cases h' : a.2 = u
      · simp [h, h', ih, MvPolynomial.coeff_monomial, add_comm]
      · simp [h, h', ih, MvPolynomial.coeff_monomial, ordered_exp_eq ha hu]
    · simp [h, ih]

private def grassTerms : List (List ℕ × List ℕ) := wedgeTerms secondWord (List.range 3)

private lemma grass_coeff (u r : List ℕ) (hu : u.SortedLE) :
    MvPolynomial.coeff (exponent u) (plucker 3 secondWord r) =
      (((grassTerms.filter fun re => re.2 = u).filter fun re => re.1 = r).length : ℂ) := by
  unfold plucker
  rw [List.filter_filter]
  have hs : ∀ re ∈ grassTerms, re.2.SortedLE := by
    intro re hre
    have h : (grassTerms.all fun t => t.2.SortedLE) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h re hre)
  have hfilter : (fun re : List ℕ × List ℕ => decide (re.1 = r) && decide (re.2 = u)) =
      (fun re => decide (re.2 = u ∧ re.1 = r)) := by
    funext re
    by_cases hr : re.1 = r <;> by_cases hu' : re.2 = u <;> simp [hr, hu']
  rw [hfilter]
  exact coeff_filtered grassTerms r u hu hs

private lemma coeff_equal_in_span {p : ChartPolynomial} (hp : p ∈ fundamentalSpace 3 secondWord)
    {u v : List ℕ}
    (h : ∀ r, MvPolynomial.coeff (exponent u) (plucker 3 secondWord r) =
      MvPolynomial.coeff (exponent v) (plucker 3 secondWord r)) :
    MvPolynomial.coeff (exponent u) p = MvPolynomial.coeff (exponent v) p := by
  revert hp
  exact Submodule.span_induction
    (fun p ⟨r, hr⟩ => hr ▸ h r)
    (by simp)
    (fun p q _ _ hp hq => by simp [hp, hq])
    (fun c p _ hp => by simp [hp])

private lemma wrong_lead {p : ChartPolynomial} {u v : List ℕ}
    (hd : (exponent u).sum (fun _ x => x) = (exponent v).sum (fun _ x => x))
    (h0 : exponent u 0 < exponent v 0) (hl : lowest (exponent u) p)
    (hc : MvPolynomial.coeff (exponent u) p = MvPolynomial.coeff (exponent v) p) : False := by
  have hv : MvPolynomial.coeff (exponent v) p ≠ 0 := hc ▸ hl.1
  rcases hl.2 _ hv with he | hg
  · rw [he] at h0
    exact lt_irrefl _ h0
  · rcases hg with hg | ⟨_, j, hj, hbefore⟩
    · exact (Nat.ne_of_lt hg) hd
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact lt_asymm hj h0
      · exact h0.ne (hbefore 0 hj0)

private lemma first_ineq : fundamentalPolytope 1 firstWord ⊆ halfspace := by
  apply convexHull_min _ convex_halfspace
  rintro _ ⟨p,hp,e,he,rfl⟩
  obtain ⟨re, hre, rfl⟩ := coeff_in_span hp he.1
  change (exponent re.2 6 : ℝ) ≤ exponent re.2 1
  have h : ((wedgeTerms firstWord (List.range 1)).all
      fun t => t.2.count 6 ≤ t.2.count 1) = true := by decide
  exact_mod_cast (by simpa only [exponent_apply] using
    of_decide_eq_true (List.all_eq_true.mp h re hre) : exponent re.2 6 ≤ exponent re.2 1)

private lemma second_ineq : fundamentalPolytope 3 secondWord ⊆ halfspace := by
  apply convexHull_min _ convex_halfspace
  rintro _ ⟨p,hp,e,he,rfl⟩
  obtain ⟨re, hre, rfl⟩ := coeff_in_span hp he.1
  change (exponent re.2 6 : ℝ) ≤ exponent re.2 1
  have h : (grassTerms.all fun t =>
      t.2.count 6 ≤ t.2.count 1 ∨ t.2 = [6] ∨ t.2 = [6,7]) = true := by decide
  rcases of_decide_eq_true (List.all_eq_true.mp h re hre) with hs | hs | hs
  · exact_mod_cast (by simpa only [exponent_apply] using hs : exponent re.2 6 ≤ exponent re.2 1)
  · exfalso
    rw [hs] at he
    apply wrong_lead (v := [0]) (by simp [exponent])
      (by norm_num [exponent_apply, List.count_cons]) he
    apply coeff_equal_in_span hp
    intro r
    have c₁ : (grassTerms.filter fun re => re.2 = [6]) = [([0,1,3],[6])] := by decide
    have c₂ : (grassTerms.filter fun re => re.2 = [0]) = [([0,1,3],[0])] := by decide
    rw [grass_coeff [6] r (by decide), grass_coeff [0] r (by decide), c₁, c₂]
    by_cases hr : [0,1,3] = r <;> simp [hr]
  · exfalso
    rw [hs] at he
    apply wrong_lead (v := [0,1]) (by simp [exponent, Finsupp.sum_add_index])
      (by norm_num [exponent_apply, List.count_cons]) he
    apply coeff_equal_in_span hp
    intro r
    have c₁ : (grassTerms.filter fun re => re.2 = [6,7]) = [([0,2,3],[6,7])] := by decide
    have c₂ : (grassTerms.filter fun re => re.2 = [0,1]) = [([0,2,3],[0,1])] := by decide
    rw [grass_coeff [6,7] r (by decide), grass_coeff [0,1] r (by decide), c₁, c₂]
    by_cases hr : [0,2,3] = r <;> simp [hr]

private lemma witness_excluded :
    witnessPoint ∉ fundamentalPolytope 1 firstWord + fundamentalPolytope 3 secondWord := by
  rintro ⟨u, hu, v, hv, heq⟩
  have h₁ : u 6 ≤ u 1 := first_ineq hu
  have h₂ : v 6 ≤ v 1 := second_ineq hv
  have h := add_le_add h₁ h₂
  change (u + v) 6 ≤ (u + v) 1 at h
  change u + v = witnessPoint at heq
  rw [heq] at h
  norm_num [witnessPoint, witnessExponent, exponent_apply, List.count_cons] at h

private lemma counterexample : ∃ (n a b : ℕ) (s : List ℕ), 0 < a ∧ a < b ∧ b < n ∧
    reducedWord n (flagLongest n a b) s = true ∧
    (∃ u, u ∈ fundamentalSubwords n a s) ∧
    (∃ v, v ∈ fundamentalSubwords n b s) ∧
    (∀ u ∈ fundamentalSubwords n a s, ∀ v ∈ fundamentalSubwords n b s,
      flagPolytope a b s.zipIdx ≠ fundamentalPolytope a u + fundamentalPolytope b v) := by
  refine ⟨5,1,3,s,by decide,by decide,by decide,chart_reduced,?_,?_,?_⟩
  · exact ⟨firstWord, by simp [subwords_first]⟩
  · exact ⟨secondWord, by simp [subwords_second]⟩
  · simp only [subwords_first, subwords_second, List.mem_singleton]
    rintro u rfl v rfl h
    exact witness_excluded (h ▸ witness_in_flag)

end OMA.S_arxiv_2411_10276

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_10276.main := by
  exact OMA.S_arxiv_2411_10276.counterexample
