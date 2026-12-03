import OMAStatements.S_arxiv_2411_10276

namespace OMA.X_arxiv_2411_10276

open OMA.S_arxiv_2411_10276 Set
open scoped Pointwise

def word : List ℕ := [2, 1, 0, 1, 2, 3, 2, 1]
def firstSubword : List Step := [(0, 2), (1, 3), (2, 4), (3, 5)]
def secondSubword : List Step := [(2, 0), (1, 1), (0, 2), (3, 5), (2, 6), (1, 7)]

set_option maxRecDepth 4096 in
lemma first_subwords : fundamentalSubwords 5 1 word = [firstSubword] := by decide

set_option maxRecDepth 4096 in
lemma second_subwords : fundamentalSubwords 5 3 word = [secondSubword] := by decide

def firstTerms : List (List ℕ × List ℕ) :=
  [([0], []), ([1], [2]), ([2], [2, 3]), ([3], [2, 3, 4]), ([4], [2, 3, 4, 5])]

def secondTerms : List (List ℕ × List ℕ) :=
  [([0, 1, 2], []), ([0, 1, 3], [6]), ([0, 2, 3], [6, 7]), ([0, 1, 3], [0]),
    ([0, 2, 3], [0, 7]), ([0, 1, 4], [0, 5]), ([0, 2, 4], [0, 5, 7]),
    ([0, 2, 3], [0, 1]), ([0, 2, 4], [0, 1, 5]), ([0, 3, 4], [0, 1, 5, 6]),
    ([1, 2, 3], [0, 1, 2]), ([1, 2, 4], [0, 1, 2, 5]),
    ([1, 3, 4], [0, 1, 2, 5, 6]), ([2, 3, 4], [0, 1, 2, 5, 6, 7])]

lemma first_terms : wedgeTerms firstSubword (List.range 1) = firstTerms := by decide
lemma second_terms : wedgeTerms secondSubword (List.range 3) = secondTerms := by decide

lemma exponent_apply (l : List ℕ) (j : ℕ) : exponent l j = l.count j := by
  induction l with
  | nil => simp [exponent]
  | cons a l ih =>
      simp only [exponent, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
      rw [ih]
      by_cases h : a = j
      · subst a
        simp [Nat.add_comm]
      · simp [h]

lemma exponent_length (l : List ℕ) : (exponent l).sum (fun _ x => x) = l.length := by
  induction l with
  | nil => simp [exponent]
  | cons a l ih =>
      change (Finsupp.single a 1 + exponent l).sum (fun _ x => x) = _
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (by rfl), ih]
      simp [Nat.add_comm]

lemma exponent_eq_perm (l m : List ℕ) : exponent l = exponent m ↔ l.Perm m := by
  rw [Finsupp.ext_iff, List.perm_iff_count]
  simp only [exponent_apply]

lemma coeff_terms (T : List (List ℕ × List ℕ)) (e : Monomial) (r : List ℕ) :
    MvPolynomial.coeff e
      (((T.filter fun t => t.1 = r).map fun t =>
        MvPolynomial.monomial (exponent t.2) (1 : ℂ)).sum) =
        (T.map fun t => if t.1 = r ∧ exponent t.2 = e then (1 : ℂ) else 0).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    by_cases ht : t.1 = r <;>
      simp [ht, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, ih]

lemma coeff_plucker (e : Monomial) (k : ℕ) (w : List Step) (r : List ℕ) :
    MvPolynomial.coeff e (plucker k w r) =
        ((wedgeTerms w (List.range k)).map fun t =>
          if t.1 = r ∧ exponent t.2 = e then (1 : ℂ) else 0).sum := by
  unfold plucker
  exact coeff_terms _ _ _

lemma coeff_eq_on_span {k : ℕ} {w : List Step} {p : ChartPolynomial} {e f : Monomial}
    (hp : p ∈ fundamentalSpace k w)
    (h : ∀ r, MvPolynomial.coeff e (plucker k w r) = MvPolynomial.coeff f (plucker k w r)) :
    MvPolynomial.coeff e p = MvPolynomial.coeff f p := by
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨r, rfl⟩ := hp; exact h r
  | zero => simp
  | add p q hp hq hP hQ => simp [MvPolynomial.coeff_add, hP, hQ]
  | smul c p hp hP => simp [MvPolynomial.coeff_smul, hP]

lemma support_span {k : ℕ} {w : List Step} {p : ChartPolynomial} {e : Monomial}
    (hp : p ∈ fundamentalSpace k w) (he : MvPolynomial.coeff e p ≠ 0) :
    ∃ t ∈ wedgeTerms w (List.range k), exponent t.2 = e := by
  classical
  by_contra! H
  have hr (r : List ℕ) : MvPolynomial.coeff e (plucker k w r) = 0 := by
    rw [coeff_plucker]
    exact List.sum_eq_zero fun z hz => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
      simp [H t ht]
  apply he
  clear he
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨r, rfl⟩ := hp; exact hr r
  | zero => simp
  | add p q hp hq hP hQ => simp [MvPolynomial.coeff_add, hP, hQ]
  | smul c p hp hP => simp [MvPolynomial.coeff_smul, hP]

lemma first_count : ∀ t ∈ firstTerms, t.2.count 6 ≤ t.2.count 1 := by decide

lemma second_count : ∀ t ∈ secondTerms,
    t.2.count 6 ≤ t.2.count 1 ∨ t.2 = [6] ∨ t.2 = [6, 7] := by decide

lemma coeff_plucker_filter (k : ℕ) (w : List Step) (r l : List ℕ) :
    MvPolynomial.coeff (exponent l) (plucker k w r) =
      (((wedgeTerms w (List.range k)).filter fun t => decide (t.2.Perm l)).map fun t =>
        if t.1 = r then (1 : ℂ) else 0).sum := by
  simp only [coeff_plucker, exponent_eq_perm]
  induction wedgeTerms w (List.range k) with
  | nil => simp
  | cons t T ih =>
    by_cases ht : t.2.Perm l <;> simp [ht, ih]

lemma swap_singleton (r : List ℕ) :
    MvPolynomial.coeff (exponent [6]) (plucker 3 secondSubword r) =
      MvPolynomial.coeff (exponent [0]) (plucker 3 secondSubword r) := by
  rw [coeff_plucker_filter, coeff_plucker_filter, second_terms,
    show (secondTerms.filter fun t => decide (t.2.Perm [6])) = [([0, 1, 3], [6])] by decide,
    show (secondTerms.filter fun t => decide (t.2.Perm [0])) = [([0, 1, 3], [0])] by decide]
  rfl

lemma swap_pair (r : List ℕ) :
    MvPolynomial.coeff (exponent [6, 7]) (plucker 3 secondSubword r) =
      MvPolynomial.coeff (exponent [0, 7]) (plucker 3 secondSubword r) := by
  rw [coeff_plucker_filter, coeff_plucker_filter, second_terms,
    show (secondTerms.filter fun t => decide (t.2.Perm [6, 7])) = [([0, 2, 3], [6, 7])] by decide,
    show (secondTerms.filter fun t => decide (t.2.Perm [0, 7])) = [([0, 2, 3], [0, 7])] by decide]
  rfl

lemma lowest_not_later {e f : Monomial} {p : ChartPolynomial}
    (he : lowest e p) (hef : MvPolynomial.coeff e p = MvPolynomial.coeff f p)
    (hdegree : (e.sum fun _ x => x) = (f.sum fun _ x => x))
    (hzero : e 0 < f 0) : False := by
  rcases he.2 f (hef ▸ he.1) with hf | hf
  · rw [hf] at hzero
    exact (lt_irrefl _ hzero)
  · rcases hf with h | ⟨_, j, hj, heq⟩
    · rw [hdegree] at h
      exact (lt_irrefl _ h)
    · cases j with
      | zero => omega
      | succ j =>
        have h := heq 0 (Nat.zero_lt_succ j)
        omega

lemma first_lowest_bound {e : Monomial} {p : ChartPolynomial}
    (hp : p ∈ fundamentalSpace 1 firstSubword) (he : lowest e p) : e 6 ≤ e 1 := by
  obtain ⟨t, ht, rfl⟩ := support_span hp he.1
  rw [first_terms] at ht
  simpa only [exponent_apply] using first_count t ht

lemma second_lowest_bound {e : Monomial} {p : ChartPolynomial}
    (hp : p ∈ fundamentalSpace 3 secondSubword) (he : lowest e p) : e 6 ≤ e 1 := by
  obtain ⟨t, ht, rfl⟩ := support_span hp he.1
  rw [second_terms] at ht
  rcases second_count t ht with h | h | h
  · simpa only [exponent_apply] using h
  · rw [h] at he
    exact (lowest_not_later he (coeff_eq_on_span hp swap_singleton)
      (by simp [exponent_length]) (by simp [exponent_apply])).elim
  · rw [h] at he
    exact (lowest_not_later he (coeff_eq_on_span hp swap_pair)
      (by simp [exponent_length]) (by simp [exponent_apply])).elim

lemma polytope_bound {k : ℕ} {w : List Step}
    (h : ∀ p ∈ fundamentalSpace k w, ∀ e, lowest e p → e 6 ≤ e 1) :
    fundamentalPolytope k w ⊆ {v : ℕ → ℝ | v 6 ≤ v 1} := by
  apply convexHull_min
  · rintro _ ⟨p, hp, e, he, rfl⟩
    change (e 6 : ℝ) ≤ (e 1 : ℝ)
    exact_mod_cast h p hp e he
  · intro x hx y hy a b ha hb _
    change a * x 6 + b * y 6 ≤ a * x 1 + b * y 1
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

noncomputable def mon (t : List ℕ) : ChartPolynomial := MvPolynomial.monomial (exponent t) 1

lemma mon_mul (s t : List ℕ) : mon s * mon t = mon (s ++ t) := by
  have heq : exponent (s ++ t) = exponent s + exponent t := by
    simp [exponent, List.map_append, List.sum_append]
  simp [mon, MvPolynomial.monomial_mul, heq]

lemma mon_perm {s t : List ℕ} (h : s.Perm t) : mon s = mon t := by
  unfold mon exponent
  rw [(h.map fun j => Finsupp.single j (1 : ℕ)).sum_eq]

lemma plucker_from_terms {k : ℕ} {w : List Step} {r : List ℕ}
    {T : List (List ℕ × List ℕ)} (h : (wedgeTerms w (List.range k)).filter (fun t => t.1 = r) = T) :
    plucker k w r = (T.map fun t => mon t.2).sum := by
  unfold plucker
  rw [h]
  rfl

lemma flag_monomial : mon [0, 2, 3, 5, 6] ∈ flagSpace 1 3 word.zipIdx := by
  have hA := Submodule.subset_span (R := ℂ)
    (s := {p | ∃ r t, p = plucker 1 word.zipIdx r * plucker 3 word.zipIdx t})
    (show _ ∈ _ from ⟨[1], [0, 3, 4], rfl⟩)
  have hB := Submodule.subset_span (R := ℂ)
    (s := {p | ∃ r t, p = plucker 1 word.zipIdx r * plucker 3 word.zipIdx t})
    (show _ ∈ _ from ⟨[0], [1, 3, 4], rfl⟩)
  have hDiff := (flagSpace 1 3 word.zipIdx).sub_mem hA hB
  rw [plucker_from_terms (T := [([1], [2])]) (by decide),
    plucker_from_terms (T := [([0, 3, 4], [0, 3, 5, 6]), ([0, 3, 4], [0, 1, 5, 6])]) (by decide),
    plucker_from_terms (T := [([0], [])]) (by decide),
    plucker_from_terms (T := [([1, 3, 4], [0, 1, 2, 5, 6])]) (by decide)] at hDiff
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add, mon_mul,
    List.nil_append, List.cons_append] at hDiff
  rw [mon_perm (show List.Perm [2, 0, 3, 5, 6] [0, 2, 3, 5, 6] from List.Perm.swap 0 2 _),
      mon_perm (show List.Perm [2, 0, 1, 5, 6] [0, 1, 2, 5, 6] from by decide),
      add_sub_cancel_right] at hDiff
  exact hDiff

lemma lowest_mon (t : List ℕ) : lowest (exponent t) (mon t) := by
  classical
  constructor
  · simp [mon, MvPolynomial.coeff_monomial]
  · intro f hf
    left
    by_contra h
    simp [mon, MvPolynomial.coeff_monomial, Ne.symm h] at hf

end OMA.X_arxiv_2411_10276

open OMA.S_arxiv_2411_10276 OMA.X_arxiv_2411_10276 Set
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_10276.main := by
  refine ⟨5, 1, 3, word, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨firstSubword, by rw [first_subwords]; simp⟩
  · exact ⟨secondSubword, by rw [second_subwords]; simp⟩
  · intro u hu v hv hEq
    rw [first_subwords, List.mem_singleton] at hu
    rw [second_subwords, List.mem_singleton] at hv
    subst u
    subst v
    have hFlag : (fun j => (exponent [0, 2, 3, 5, 6] j : ℝ)) ∈ flagPolytope 1 3 word.zipIdx :=
      subset_convexHull ℝ _ ⟨_, flag_monomial, _, lowest_mon _, rfl⟩
    rw [hEq] at hFlag
    obtain ⟨p, hp, q, hq, hsum⟩ := Set.mem_add.mp hFlag
    have hP := polytope_bound (fun _ hp _ he => first_lowest_bound hp he) hp
    have hQ := polytope_bound (fun _ hp _ he => second_lowest_bound hp he) hq
    have hle : (p + q) 6 ≤ (p + q) 1 := add_le_add hP hQ
    rw [hsum] at hle
    norm_num [exponent_apply] at hle
