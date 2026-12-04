import OMAStatements.S_arxiv_2411_10276

/-! Independent SL5 two-step-flag counterexample certificate.
Source: Peter Spacek and Charles Wang, arxiv2411.10276, Conjecture5.4;
formalization @marcusbuffett PR140605. All coordinate identities, coefficient
relations, finite word checks and convex bounds are independently proved below.
-/

open OMA.S_arxiv_2411_10276

namespace D8Chevalley

def word : List ℕ := [2,1,0,1,2,3,2,1]
def full : List Step := word.zipIdx
def ua : List Step := [(0,2),(1,3),(2,4),(3,5)]
def ub : List Step := [(2,0),(1,1),(0,2),(3,5),(2,6),(1,7)]

noncomputable def occRows (L : List (List ℕ × List ℕ)) (e : Monomial) : List (List ℕ) :=
  (L.filter (fun re => exponent re.2 = e)).map Prod.fst

def sa : Set Monomial := {e | ∃ re ∈ wedgeTerms ua (List.range 1), exponent re.2 = e}
def sb : Set Monomial := {e | ∃ re ∈ wedgeTerms ub (List.range 3), exponent re.2 = e}

def indicesAt (k : ℕ) (w : List Step) (r : List ℕ) : List (List ℕ) :=
  ((wedgeTerms w (List.range k)).filter fun re => re.1 = r).map Prod.snd

lemma reduced : reducedWord 5 (flagLongest 5 1 3) word = true := by decide +kernel
lemma subwords_a : fundamentalSubwords 5 1 word = [ua] := by decide +kernel
lemma subwords_b : fundamentalSubwords 5 3 word = [ub] := by decide +kernel
lemma exp_cons (x : ℕ) (xs : List ℕ) :
    exponent (x :: xs) = Finsupp.single x 1 + exponent xs := rfl
lemma exp_apply (xs : List ℕ) (j : ℕ) : exponent xs j = xs.count j := by
  induction xs with
  | nil => simp [exponent]
  | cons x xs ih =>
    rw [exp_cons, Finsupp.add_apply, ih]
    by_cases h : x = j
    · subst x
      simp [Finsupp.single_apply, List.count_cons, Nat.add_comm]
    · simp [Finsupp.single_apply, List.count_cons, h, Ne.symm h]
lemma exp_perm {xs ys : List ℕ} (h : xs.Perm ys) : exponent xs = exponent ys :=
  (h.map (fun j => Finsupp.single j 1)).sum_eq
lemma exp_eq_iff_perm (xs ys : List ℕ) : exponent xs = exponent ys ↔ xs.Perm ys := by
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro j
    rw [← exp_apply, ← exp_apply, h]
  · exact exp_perm

def rowsIndices (L : List (List ℕ × List ℕ)) (ii : List ℕ) : List (List ℕ) :=
  (L.filter (fun re => re.2.Perm ii)).map Prod.fst
lemma occRows_exp (L : List (List ℕ × List ℕ)) (ii : List ℕ) :
    occRows L (exponent ii) = rowsIndices L ii := by
  simp only [occRows, rowsIndices, exp_eq_iff_perm]

lemma records_a_good : ∀ re ∈ wedgeTerms ua (List.range 1), re.2.count 6 ≤ re.2.count 1 := by
  decide +kernel
lemma records_b_good : ∀ re ∈ wedgeTerms ub (List.range 3),
    re.2.count 6 ≤ re.2.count 1 ∨ re.2 = [6] ∨ re.2 = [6,7] := by decide +kernel
lemma sa_good : ∀ e ∈ sa, e 6 ≤ e 1 := by
  rintro e ⟨re, hre, rfl⟩
  simpa only [exp_apply] using records_a_good re hre
lemma sb_good : ∀ e ∈ sb, e 6 ≤ e 1 ∨ e = exponent [6] ∨ e = exponent [6,7] := by
  rintro e ⟨re, hre, rfl⟩
  rcases records_b_good re hre with h | h | h
  · exact Or.inl (by simpa only [exp_apply] using h)
  · exact Or.inr (Or.inl (congrArg exponent h))
  · exact Or.inr (Or.inr (congrArg exponent h))
lemma occ_one : occRows (wedgeTerms ub (List.range 3)) (exponent [6]) =
    occRows (wedgeTerms ub (List.range 3)) (exponent [0]) := by
  rw [occRows_exp, occRows_exp]
  decide +kernel
lemma occ_two : occRows (wedgeTerms ub (List.range 3)) (exponent [6,7]) =
    occRows (wedgeTerms ub (List.range 3)) (exponent [0,1]) := by
  rw [occRows_exp, occRows_exp]
  decide +kernel

lemma coeff_list (L : List (List ℕ × List ℕ)) (r : List ℕ) (e : Monomial) :
    MvPolynomial.coeff e
      (((L.filter fun re => re.1 = r).map fun re =>
        MvPolynomial.monomial (exponent re.2) (1 : ℂ)).sum) =
      ((occRows L e).count r : ℂ) := by
  classical
  induction L with
  | nil => simp [occRows]
  | cons a L ih =>
    rcases a with ⟨rr, ii⟩
    by_cases hr : rr = r <;> by_cases he : exponent ii = e <;>
      simp_all [occRows, List.filter_cons, MvPolynomial.coeff_add,
        MvPolynomial.coeff_monomial, eq_comm, add_comm]

lemma coeff_plucker (k : ℕ) (w : List Step) (r : List ℕ) (e : Monomial) :
    MvPolynomial.coeff e (plucker k w r) =
      ((occRows (wedgeTerms w (List.range k)) e).count r : ℂ) :=
  coeff_list _ _ _

noncomputable def mono (ii : List ℕ) : ChartPolynomial :=
  MvPolynomial.monomial (exponent ii) 1

lemma plucker_indices (k : ℕ) (w : List Step) (r : List ℕ) :
    plucker k w r = ((indicesAt k w r).map mono).sum := by
  simp only [plucker, indicesAt, List.map_map]
  rfl

lemma indices_zero : indicesAt 1 full [0] = [[]] := by decide +kernel
lemma indices_one : indicesAt 1 full [1] = [[2]] := by decide +kernel
lemma indices_034 : indicesAt 3 full [0,3,4] = [[0,3,5,6],[0,1,5,6]] := by decide +kernel
lemma indices_134 : indicesAt 3 full [1,3,4] = [[0,1,2,5,6]] := by decide +kernel

lemma exp_append (xs ys : List ℕ) : exponent (xs ++ ys) = exponent xs + exponent ys := by
  simp [exponent, List.sum_append]
lemma mono_perm {xs ys : List ℕ} (h : xs.Perm ys) : mono xs = mono ys := by
  exact congrArg (fun e => MvPolynomial.monomial e (1 : ℂ)) (exp_perm h)
lemma mono_mul (xs ys : List ℕ) : mono xs * mono ys = mono (xs ++ ys) := by
  simp only [mono, MvPolynomial.monomial_mul, mul_one, exp_append]
lemma mono_nil : mono [] = 1 := by simp [mono, exponent]

lemma witness_identity :
    plucker 1 full [1] * plucker 3 full [0,3,4] -
      plucker 1 full [0] * plucker 3 full [1,3,4] = mono [0,2,3,5,6] := by
  rw [plucker_indices, plucker_indices, plucker_indices, plucker_indices]
  rw [indices_one, indices_034, indices_zero, indices_134]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [mono_nil, one_mul, mul_add, mono_mul, mono_mul]
  have h1 : mono ([2] ++ [0,3,5,6]) = mono [0,2,3,5,6] := mono_perm (by decide)
  have h2 : mono ([2] ++ [0,1,5,6]) = mono [0,1,2,5,6] := mono_perm (by decide)
  rw [h1, h2]
  ring

noncomputable def supported (s : Set Monomial) : Submodule ℂ ChartPolynomial where
  carrier := {p | ∀ e, e ∉ s → MvPolynomial.coeff e p = 0}
  zero_mem' := by intro e he; simp
  add_mem' := by
    intro p q hp hq e he
    simp only [MvPolynomial.coeff_add, hp e he, hq e he, add_zero]
  smul_mem' := by
    intro a p hp e he
    simp only [MvPolynomial.coeff_smul, hp e he, smul_zero]

lemma fundamental_supported (k : ℕ) (w : List Step) (s : Set Monomial)
    (hs : ∀ re ∈ wedgeTerms w (List.range k), exponent re.2 ∈ s) :
    fundamentalSpace k w ≤ supported s := by
  apply Submodule.span_le.mpr
  rintro p ⟨r, rfl⟩ e he
  rw [coeff_plucker]
  have hn : (occRows (wedgeTerms w (List.range k)) e).count r = 0 := by
    apply List.count_eq_zero.mpr
    intro hr
    rcases List.mem_map.mp hr with ⟨re, hre, hrow⟩
    rcases List.mem_filter.mp hre with ⟨hmem, hexp⟩
    have hexp' : exponent re.2 = e := by simpa using hexp
    apply he
    rw [← hexp']
    exact hs re hmem
  simp only [hn, Nat.cast_zero]

noncomputable def coeffEqual (e f : Monomial) : Submodule ℂ ChartPolynomial where
  carrier := {p | MvPolynomial.coeff e p = MvPolynomial.coeff f p}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change MvPolynomial.coeff e (p + q) = MvPolynomial.coeff f (p + q)
    change MvPolynomial.coeff e p = MvPolynomial.coeff f p at hp
    change MvPolynomial.coeff e q = MvPolynomial.coeff f q at hq
    simp only [MvPolynomial.coeff_add, hp, hq]
  smul_mem' := by
    intro a p hp
    change MvPolynomial.coeff e (a • p) = MvPolynomial.coeff f (a • p)
    change MvPolynomial.coeff e p = MvPolynomial.coeff f p at hp
    simp only [MvPolynomial.coeff_smul, hp]

lemma span_coeff_equal (k : ℕ) (w : List Step) (e f : Monomial)
    (hh : occRows (wedgeTerms w (List.range k)) e =
      occRows (wedgeTerms w (List.range k)) f)
    (p : ChartPolynomial) (hp : p ∈ fundamentalSpace k w) :
    MvPolynomial.coeff e p = MvPolynomial.coeff f p := by
  have hle : fundamentalSpace k w ≤ coeffEqual e f := by
    apply Submodule.span_le.mpr
    rintro q ⟨r, rfl⟩
    change MvPolynomial.coeff e (plucker k w r) = MvPolynomial.coeff f (plucker k w r)
    rw [coeff_plucker, coeff_plucker, hh]
  exact hle hp

lemma exp_degree (xs : List ℕ) : (exponent xs).sum (fun _ n => n) = xs.length := by
  induction xs with
  | nil => simp [exponent]
  | cons x xs ih =>
    simp [exp_cons, Finsupp.sum_add_index, ih, Nat.add_comm]

lemma not_grev (e f : Monomial)
    (hd : e.sum (fun _ n => n) = f.sum (fun _ n => n)) (h0 : e 0 < f 0) :
    ¬ grevLess e f := by
  rintro (hlt | ⟨heq, j, hj, hprev⟩)
  · omega
  · by_cases hj0 : j = 0
    · subst j
      omega
    · have hh := hprev 0 (Nat.pos_of_ne_zero hj0)
      omega

lemma not_lowest (p : ChartPolynomial) (e f : Monomial)
    (hc : MvPolynomial.coeff e p = MvPolynomial.coeff f p)
    (hd : e.sum (fun _ n => n) = f.sum (fun _ n => n)) (h0 : e 0 < f 0) :
    ¬ lowest e p := by
  intro h
  have hf : MvPolynomial.coeff f p ≠ 0 := by rw [← hc]; exact h.1
  rcases h.2 f hf with heq | hgrev
  · have hh := congrArg (fun m : Monomial => m 0) heq
    omega
  · exact not_grev e f hd h0 hgrev

lemma exp_mem_support (k : ℕ) (w : List Step) (re : List ℕ × List ℕ)
    (hre : re ∈ wedgeTerms w (List.range k)) :
    exponent re.2 ∈ {e : Monomial | ∃ re ∈ wedgeTerms w (List.range k), exponent re.2 = e} :=
  ⟨re, hre, rfl⟩

lemma lowest_bound_a (p : ChartPolynomial) (hp : p ∈ fundamentalSpace 1 ua)
    (e : Monomial) (he : lowest e p) : e 6 ≤ e 1 := by
  have hs := fundamental_supported 1 ua sa (exp_mem_support 1 ua)
  have hem : e ∈ sa := by
    by_contra hn
    exact he.1 (hs hp e hn)
  exact sa_good e hem

lemma lowest_bound_b (p : ChartPolynomial) (hp : p ∈ fundamentalSpace 3 ub)
    (e : Monomial) (he : lowest e p) : e 6 ≤ e 1 := by
  have hs := fundamental_supported 3 ub sb (exp_mem_support 3 ub)
  have hem : e ∈ sb := by
    by_contra hn
    exact he.1 (hs hp e hn)
  rcases sb_good e hem with h | rfl | rfl
  · exact h
  · exact False.elim ((not_lowest p _ _ (span_coeff_equal 3 ub _ _ occ_one p hp)
      (by simp only [exp_degree]; decide) (by simp [exp_apply])) he)
  · exact False.elim ((not_lowest p _ _ (span_coeff_equal 3 ub _ _ occ_two p hp)
      (by simp only [exp_degree]; decide) (by simp [exp_apply])) he)

open scoped Pointwise

def halfspace : Set (ℕ → ℝ) := {v | v 6 ≤ v 1}

lemma halfspace_convex : Convex ℝ halfspace := by
  intro x hx y hy a b ha hb hab
  change a * x 6 + b * y 6 ≤ a * x 1 + b * y 1
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma fundamental_a_bound : fundamentalPolytope 1 ua ⊆ halfspace := by
  apply convexHull_min ?_ halfspace_convex
  rintro v ⟨p, hp, e, he, rfl⟩
  change (e 6 : ℝ) ≤ (e 1 : ℝ)
  exact_mod_cast lowest_bound_a p hp e he

lemma fundamental_b_bound : fundamentalPolytope 3 ub ⊆ halfspace := by
  apply convexHull_min ?_ halfspace_convex
  rintro v ⟨p, hp, e, he, rfl⟩
  change (e 6 : ℝ) ≤ (e 1 : ℝ)
  exact_mod_cast lowest_bound_b p hp e he

lemma sum_bound : fundamentalPolytope 1 ua + fundamentalPolytope 3 ub ⊆ halfspace := by
  intro v hv
  rcases Set.mem_add.mp hv with ⟨x, hx, y, hy, rfl⟩
  have hx' : x 6 ≤ x 1 := fundamental_a_bound hx
  have hy' : y 6 ≤ y 1 := fundamental_b_bound hy
  change x 6 + y 6 ≤ x 1 + y 1
  exact add_le_add hx' hy' 

lemma mono_lowest (ii : List ℕ) : lowest (exponent ii) (mono ii) := by
  constructor
  · simp [mono]
  · intro f hf
    by_cases h : f = exponent ii
    · exact Or.inl h
    · exact False.elim (hf (by simp [mono, MvPolynomial.coeff_monomial, Ne.symm h]))

lemma witness_mem : mono [0,2,3,5,6] ∈ flagSpace 1 3 full := by
  rw [← witness_identity]
  apply Submodule.sub_mem
  · apply Submodule.subset_span
    exact ⟨[1], [0,3,4], rfl⟩
  · apply Submodule.subset_span
    exact ⟨[0], [1,3,4], rfl⟩

noncomputable def witnessPoint : ℕ → ℝ := fun j => (exponent [0,2,3,5,6] j : ℝ)

lemma witness_point_mem : witnessPoint ∈ flagPolytope 1 3 full := by
  apply subset_convexHull ℝ
  exact ⟨mono [0,2,3,5,6], witness_mem, exponent [0,2,3,5,6],
    mono_lowest [0,2,3,5,6], rfl⟩

lemma witness_not_sum : witnessPoint ∉ fundamentalPolytope 1 ua + fundamentalPolytope 3 ub := by
  intro h
  have hh := sum_bound h
  change (exponent [0,2,3,5,6] 6 : ℝ) ≤ (exponent [0,2,3,5,6] 1 : ℝ) at hh
  norm_num [exp_apply] at hh

lemma flag_ne_sum : flagPolytope 1 3 full ≠ fundamentalPolytope 1 ua + fundamentalPolytope 3 ub := by
  intro h
  exact witness_not_sum (h ▸ witness_point_mem)

theorem whole : ∃ (n a b : ℕ) (s : List ℕ), 0 < a ∧ a < b ∧ b < n ∧
    reducedWord n (flagLongest n a b) s = true ∧
    (∃ u, u ∈ fundamentalSubwords n a s) ∧
    (∃ v, v ∈ fundamentalSubwords n b s) ∧
    (∀ u ∈ fundamentalSubwords n a s, ∀ v ∈ fundamentalSubwords n b s,
      flagPolytope a b s.zipIdx ≠ fundamentalPolytope a u + fundamentalPolytope b v) := by
  refine ⟨5, 1, 3, word, by decide, by decide, by decide, reduced, ?_, ?_, ?_⟩
  · exact ⟨ua, by rw [subwords_a]; simp⟩
  · exact ⟨ub, by rw [subwords_b]; simp⟩
  · intro u hu v hv
    rw [subwords_a] at hu
    rw [subwords_b] at hv
    have hu' : u = ua := List.mem_singleton.mp hu
    have hv' : v = ub := List.mem_singleton.mp hv
    subst u
    subst v
    exact flag_ne_sum

end D8Chevalley

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_10276.main := by
  exact D8Chevalley.whole
