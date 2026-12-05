import OMAStatements.S_arxiv_2411_10276
import Mathlib

namespace OMA.S_arxiv_2411_10276

open scoped Pointwise

theorem exponent_nil : exponent [] = 0 := by
  simp [exponent]

theorem exponent_cons (a : ℕ) (l : List ℕ) :
    exponent (a :: l) = Finsupp.single a 1 + exponent l := by
  simp [exponent]

theorem exponent_apply (l : List ℕ) (j : ℕ) : exponent l j = l.count j := by
  induction l with
  | nil => simp [exponent_nil]
  | cons a l ih =>
    rw [exponent_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]
    by_cases h : a = j <;> simp [h, add_comm]

theorem monomial_exponent (l : List ℕ) :
    MvPolynomial.monomial (exponent l) (1 : ℂ) = (l.map MvPolynomial.X).prod := by
  induction l with
  | nil => simp [exponent_nil]
  | cons a l ih =>
    rw [exponent_cons, List.map_cons, List.prod_cons, ← ih,
      show (MvPolynomial.X a : MvPolynomial ℕ ℂ) = MvPolynomial.monomial (Finsupp.single a 1) 1
        from rfl, MvPolynomial.monomial_mul, one_mul]

theorem coeff_list_sum_ne {e : Monomial} (L : List ChartPolynomial)
    (h : MvPolynomial.coeff e L.sum ≠ 0) : ∃ q ∈ L, MvPolynomial.coeff e q ≠ 0 := by
  induction L with
  | nil => simp at h
  | cons q L ih =>
    rw [List.sum_cons, MvPolynomial.coeff_add] at h
    by_cases hq : MvPolynomial.coeff e q = 0
    · rw [hq, zero_add] at h
      obtain ⟨q', hq', hne⟩ := ih h
      exact ⟨q', List.mem_cons_of_mem _ hq', hne⟩
    · exact ⟨q, by simp, hq⟩

theorem plucker_support (k : ℕ) (w : List Step) (r : List ℕ) (e : Monomial)
    (h : MvPolynomial.coeff e (plucker k w r) ≠ 0) :
    ∃ re ∈ wedgeTerms w (List.range k), exponent re.2 = e := by
  unfold plucker at h
  obtain ⟨q, hq, hne⟩ := coeff_list_sum_ne _ h
  rw [List.mem_map] at hq
  obtain ⟨re, hre, rfl⟩ := hq
  refine ⟨re, (List.mem_filter.1 hre).1, ?_⟩
  rw [MvPolynomial.coeff_monomial] at hne
  by_contra hcon
  exact hne (if_neg hcon)

theorem span_support (k : ℕ) (w : List Step) (e : Monomial) (p : ChartPolynomial)
    (hp : p ∈ fundamentalSpace k w) :
    MvPolynomial.coeff e p ≠ 0 → ∃ re ∈ wedgeTerms w (List.range k), exponent re.2 = e := by
  unfold fundamentalSpace at hp
  refine Submodule.span_induction (p := fun x _ => MvPolynomial.coeff e x ≠ 0 →
    ∃ re ∈ wedgeTerms w (List.range k), exponent re.2 = e) ?_ ?_ ?_ ?_ hp
  · rintro x ⟨r, rfl⟩ h
    exact plucker_support k w r e h
  · intro h
    simp at h
  · intro x y _ _ ihx ihy h
    rw [MvPolynomial.coeff_add] at h
    by_cases hx : MvPolynomial.coeff e x = 0
    · rw [hx, zero_add] at h
      exact ihy h
    · exact ihx hx
  · intro c x _ ih h
    rw [MvPolynomial.coeff_smul] at h
    exact ih (fun h0 => h (by rw [h0, smul_zero]))

noncomputable def ell : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x 0 - x 1 + x 6
  map_add' x y := by
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem ell_apply (x : ℕ → ℝ) : ell x = x 0 - x 1 + x 6 := rfl

theorem poly_bound (k : ℕ) (w : List Step) (c : ℕ)
    (hw : ∀ re ∈ wedgeTerms w (List.range k),
      re.2.count 0 + re.2.count 6 ≤ c + re.2.count 1) :
    fundamentalPolytope k w ⊆ {x | ell x ≤ (c : ℝ)} := by
  unfold fundamentalPolytope
  refine convexHull_min ?_ (convex_halfSpace_le ell.isLinear _)
  rintro v ⟨p, hp, e, he, rfl⟩
  obtain ⟨re, hre, rfl⟩ := span_support k w e p hp he.1
  have h1 := hw re hre
  have h2 : ((re.2.count 0 + re.2.count 6 : ℕ) : ℝ) ≤ ((c + re.2.count 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2
  change ell (fun j => ((exponent re.2) j : ℝ)) ≤ (c : ℝ)
  rw [ell_apply]
  simp only [exponent_apply]
  linarith

theorem hAdec : ∀ u ∈ fundamentalSubwords 5 1 [2, 1, 0, 1, 2, 3, 2, 1],
    ∀ re ∈ wedgeTerms u (List.range 1), re.2.count 0 + re.2.count 6 ≤ 0 + re.2.count 1 := by
  decide +kernel

theorem hBdec : ∀ v ∈ fundamentalSubwords 5 3 [2, 1, 0, 1, 2, 3, 2, 1],
    ∀ re ∈ wedgeTerms v (List.range 3), re.2.count 0 + re.2.count 6 ≤ 1 + re.2.count 1 := by
  decide +kernel

theorem pl13 : plucker 1 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx [3] =
    MvPolynomial.monomial (exponent [2, 3, 6]) 1 + MvPolynomial.monomial (exponent [2, 3, 4]) 1 := by
  have hf : ((wedgeTerms ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx (List.range 1)).filter
      fun re => re.1 = [3]) = [([3], [2, 3, 6]), ([3], [2, 3, 4])] := by
    decide +kernel
  unfold plucker
  rw [hf]
  simp

theorem pl14 : plucker 1 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx [4] =
    MvPolynomial.monomial (exponent [2, 3, 4, 5]) 1 := by
  have hf : ((wedgeTerms ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx (List.range 1)).filter
      fun re => re.1 = [4]) = [([4], [2, 3, 4, 5])] := by
    decide +kernel
  unfold plucker
  rw [hf]
  simp

theorem pl3014 : plucker 3 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx [0, 1, 4] =
    MvPolynomial.monomial (exponent [4, 5]) 1 + MvPolynomial.monomial (exponent [0, 5]) 1 := by
  have hf : ((wedgeTerms ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx (List.range 3)).filter
      fun re => re.1 = [0, 1, 4]) = [([0, 1, 4], [4, 5]), ([0, 1, 4], [0, 5])] := by
    decide +kernel
  unfold plucker
  rw [hf]
  simp

theorem pl3013 : plucker 3 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx [0, 1, 3] =
    MvPolynomial.monomial (exponent [6]) 1 + MvPolynomial.monomial (exponent [4]) 1 +
      MvPolynomial.monomial (exponent [0]) 1 := by
  have hf : ((wedgeTerms ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx (List.range 3)).filter
      fun re => re.1 = [0, 1, 3]) = [([0, 1, 3], [6]), ([0, 1, 3], [4]), ([0, 1, 3], [0])] := by
    decide +kernel
  unfold plucker
  rw [hf]
  simp [add_assoc]

theorem flag_mem : (fun j => ((exponent [0, 2, 3, 5, 6]) j : ℝ)) ∈
    flagPolytope 1 3 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx := by
  unfold flagPolytope
  apply subset_convexHull
  refine ⟨MvPolynomial.monomial (exponent [0, 2, 3, 5, 6]) 1, ?_, exponent [0, 2, 3, 5, 6],
    ⟨?_, ?_⟩, rfl⟩
  · have key : MvPolynomial.monomial (exponent [0, 2, 3, 5, 6]) (1 : ℂ) =
        plucker 1 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx [3] *
            plucker 3 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx [0, 1, 4] -
          plucker 1 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx [4] *
            plucker 3 ([2, 1, 0, 1, 2, 3, 2, 1] : List ℕ).zipIdx [0, 1, 3] := by
      rw [pl13, pl14, pl3014, pl3013]
      simp only [monomial_exponent, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      ring
    rw [key]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨[3], [0, 1, 4], rfl⟩)
      (Submodule.subset_span ⟨[4], [0, 1, 3], rfl⟩)
  · simp
  · intro f hf
    left
    rw [MvPolynomial.coeff_monomial] at hf
    by_contra hne
    exact hf (if_neg (fun h => hne h.symm))

end OMA.S_arxiv_2411_10276

open OMA.S_arxiv_2411_10276 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_10276.main := by
  refine ⟨5, 1, 3, [2, 1, 0, 1, 2, 3, 2, 1], by norm_num, by norm_num, by norm_num, by decide,
    ⟨[(0, 2), (1, 3), (2, 4), (3, 5)], by decide +kernel⟩,
    ⟨[(2, 0), (1, 1), (0, 2), (3, 5), (2, 6), (1, 7)], by decide +kernel⟩, ?_⟩
  intro u hu v hv heq
  have hA := poly_bound 1 u 0 (hAdec u hu)
  have hB := poly_bound 3 v 1 (hBdec v hv)
  have hmem := flag_mem
  rw [heq] at hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.1 hmem
  have h1 : ell x ≤ ((0 : ℕ) : ℝ) := hA hx
  have h2 : ell y ≤ ((1 : ℕ) : ℝ) := hB hy
  have h3 : ell (x + y) = 2 := by
    rw [hxy, ell_apply]
    simp only [exponent_apply]
    norm_num [List.count_cons]
  rw [map_add] at h3
  push_cast at h1 h2
  linarith
