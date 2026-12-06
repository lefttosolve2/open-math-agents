import OMAStatements.S_arxiv_2411_10276

/-!
# Proof of `OMA.S_arxiv_2411_10276.main`

We exhibit the explicit counterexample for `n = 5`, `a = 1`, `b = 3`, and
`s = [2, 1, 0, 1, 2, 3, 2, 1]`.

1. `fundamentalSubwords 5 1 s` has the unique element `u = [(0, 2), (1, 3), (2, 4), (3, 5)]`,
   and `fundamentalSubwords 5 3 s` has the unique element
   `v = [(2, 0), (1, 1), (0, 2), (3, 5), (2, 6), (1, 7)]`.
2. In `flagSpace 1 3 s.zipIdx`, the polynomial
   `plucker 1 sz [1] * plucker 3 sz [0, 3, 4] - plucker 1 sz [0] * plucker 3 sz [1, 3, 4]`
   cancels to the single monomial `t₀ t₂ t₃ t₅ t₆` with exponent `e₀ = exponent [0, 2, 3, 5, 6]`,
   putting `(fun j => (e₀ j : ℝ))` in `flagPolytope 1 3 sz`.
3. Under the linear functional `Φ x = x 1 - x 0 - x 3 - x 6`, we have `Φ (e₀) = -3`, while every
   monomial of `plucker 1 u r` and `plucker 3 v t` satisfies `Φ ≥ -1`. By convexity of the
   half-space `-1 ≤ Φ`, every element of `fundamentalPolytope 1 u + fundamentalPolytope 3 v`
   has `Φ ≥ -2`.
-/

namespace OMA.P_arxiv_2411_10276

open OMA.S_arxiv_2411_10276

private def s₀ : List ℕ := [2, 1, 0, 1, 2, 3, 2, 1]
private def sz₀ : List Step := s₀.zipIdx
private def u₀ : List Step := [(0, 2), (1, 3), (2, 4), (3, 5)]
private def v₀ : List Step := [(2, 0), (1, 1), (0, 2), (3, 5), (2, 6), (1, 7)]

private lemma reduced_ok : reducedWord 5 (flagLongest 5 1 3) s₀ = true := by decide

private lemma sub_a_eq : fundamentalSubwords 5 1 s₀ = [u₀] := by decide

private lemma sub_b_eq : fundamentalSubwords 5 3 s₀ = [v₀] := by decide

private lemma exponent_apply (l : List ℕ) (j : ℕ) : exponent l j = l.count j := by
  induction l with
  | nil => simp [exponent]
  | cons a l ih =>
      simp only [exponent, List.map_cons, List.sum_cons] at ih ⊢
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ih, List.count_cons]
      by_cases h : a = j <;> simp [h, add_comm]

private lemma exponent_append (a b : List ℕ) : exponent a + exponent b = exponent (a ++ b) := by
  ext j
  simp [exponent_apply, List.count_append]

private lemma plucker_filt_1_1 :
    (wedgeTerms sz₀ (List.range 1)).filter (fun re => re.1 = [1]) = [([1], [2])] := by decide

private lemma plucker_filt_1_0 :
    (wedgeTerms sz₀ (List.range 1)).filter (fun re => re.1 = [0]) = [([0], [])] := by decide

private lemma plucker_filt_3_034 :
    (wedgeTerms sz₀ (List.range 3)).filter (fun re => re.1 = [0, 3, 4]) =
      [([0, 3, 4], [0, 3, 5, 6]), ([0, 3, 4], [0, 1, 5, 6])] := by decide

private lemma plucker_filt_3_134 :
    (wedgeTerms sz₀ (List.range 3)).filter (fun re => re.1 = [1, 3, 4]) =
      [([1, 3, 4], [0, 1, 2, 5, 6])] := by decide

private lemma e₀_in_flagPolytope :
    (fun j => ((exponent [0, 2, 3, 5, 6] j : ℕ) : ℝ)) ∈ flagPolytope 1 3 sz₀ := by
  refine subset_convexHull ℝ _ ?_
  let p1 := plucker 1 sz₀ [1]
  let p2 := plucker 3 sz₀ [0, 3, 4]
  let q1 := plucker 1 sz₀ [0]
  let q2 := plucker 3 sz₀ [1, 3, 4]
  let p : ChartPolynomial := p1 * p2 - q1 * q2
  have hp_mem : p ∈ flagSpace 1 3 sz₀ := by
    refine Submodule.sub_mem _ ?_ ?_
    · exact Submodule.subset_span ⟨[1], [0, 3, 4], rfl⟩
    · exact Submodule.subset_span ⟨[0], [1, 3, 4], rfl⟩
  have hp1 : p1 = MvPolynomial.monomial (exponent [2]) 1 := by
    dsimp only [p1, plucker]
    rw [plucker_filt_1_1]
    simp
  have hq1 : q1 = MvPolynomial.monomial (exponent []) 1 := by
    dsimp only [q1, plucker]
    rw [plucker_filt_1_0]
    simp
  have hp2 : p2 = MvPolynomial.monomial (exponent [0, 3, 5, 6]) 1 +
      MvPolynomial.monomial (exponent [0, 1, 5, 6]) 1 := by
    dsimp only [p2, plucker]
    rw [plucker_filt_3_034]
    simp
  have hq2 : q2 = MvPolynomial.monomial (exponent [0, 1, 2, 5, 6]) 1 := by
    dsimp only [q2, plucker]
    rw [plucker_filt_3_134]
    simp
  have he1 : exponent [2] + exponent [0, 3, 5, 6] = exponent [0, 2, 3, 5, 6] := by
    rw [exponent_append]
    ext j
    simp only [exponent_apply, List.cons_append, List.nil_append, List.count_cons, List.count_nil]
    split_ifs <;> omega
  have he2 : exponent [2] + exponent [0, 1, 5, 6] = exponent [0, 1, 2, 5, 6] := by
    rw [exponent_append]
    ext j
    simp only [exponent_apply, List.cons_append, List.nil_append, List.count_cons, List.count_nil]
    split_ifs <;> omega
  have he3 : exponent [] + exponent [0, 1, 2, 5, 6] = exponent [0, 1, 2, 5, 6] := by
    rw [exponent_append, List.nil_append]
  have hp_eq : p = MvPolynomial.monomial (exponent [0, 2, 3, 5, 6]) 1 := by
    dsimp [p]
    rw [hp1, hp2, hq1, hq2, mul_add, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      MvPolynomial.monomial_mul, one_mul, he1, he2, he3]
    abel
  refine ⟨p, hp_mem, exponent [0, 2, 3, 5, 6], ?_, rfl⟩
  rw [hp_eq]
  refine ⟨by simp, fun f hf => ?_⟩
  rw [MvPolynomial.coeff_monomial] at hf
  split_ifs at hf with h
  · exact Or.inl h.symm
  · exact absurd rfl hf

private def Φ (x : ℕ → ℝ) : ℝ := x 1 - x 0 - x 3 - x 6

private lemma Φ_e₀ : Φ (fun j => ((exponent [0, 2, 3, 5, 6] j : ℕ) : ℝ)) = -3 := by
  simp [Φ, exponent_apply]
  norm_num

private lemma coeff_ne_zero_in_span {k : ℕ} {w : List Step} {p : ChartPolynomial}
    (hp : p ∈ fundamentalSpace k w) :
    ∀ e, MvPolynomial.coeff e p ≠ 0 → ∃ r, MvPolynomial.coeff e (plucker k w r) ≠ 0 := by
  have hle : fundamentalSpace k w ≤
      { carrier := {q : ChartPolynomial | ∀ e, MvPolynomial.coeff e q ≠ 0 →
          ∃ r, MvPolynomial.coeff e (plucker k w r) ≠ 0}
        add_mem' := by
          intro q₁ q₂ h₁ h₂ e he
          rw [MvPolynomial.coeff_add] at he
          by_cases hc₁ : MvPolynomial.coeff e q₁ = 0
          · rw [hc₁, zero_add] at he
            exact h₂ e he
          · exact h₁ e hc₁
        zero_mem' := by
          intro e he
          simp at he
        smul_mem' := by
          intro c q hq e he
          rw [MvPolynomial.coeff_smul, smul_eq_mul] at he
          exact hq e (right_ne_zero_of_mul he) : Submodule ℂ ChartPolynomial } := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩ e he
    exact ⟨r, he⟩
  exact hle hp

private lemma coeff_list_sum_ne_zero (l : List ChartPolynomial) (e : Monomial)
    (h : MvPolynomial.coeff e l.sum ≠ 0) : ∃ p ∈ l, MvPolynomial.coeff e p ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      simp only [List.sum_cons, MvPolynomial.coeff_add] at h
      by_cases ha : MvPolynomial.coeff e a = 0
      · rw [ha, zero_add] at h
        obtain ⟨p, hp, hcp⟩ := ih h
        exact ⟨p, List.mem_cons_of_mem a hp, hcp⟩
      · exact ⟨a, List.mem_cons_self, ha⟩

private lemma Φ_ge_of_mem_wedge {k : ℕ} {w : List Step}
    (hcheck : ((wedgeTerms w (List.range k)).all fun re =>
      decide ((-1 : ℤ) ≤ (re.2.count 1 : ℤ) - re.2.count 0 - re.2.count 3 - re.2.count 6)) = true) :
    ∀ x ∈ fundamentalPolytope k w, -1 ≤ Φ x := by
  have hconv : Convex ℝ {x : ℕ → ℝ | -1 ≤ Φ x} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  refine convexHull_min ?_ hconv
  rintro x ⟨p, hp, e, ⟨hcoeff, _⟩, rfl⟩
  obtain ⟨r, hr⟩ := coeff_ne_zero_in_span hp e hcoeff
  dsimp only [plucker] at hr
  obtain ⟨q, hq, hcq⟩ := coeff_list_sum_ne_zero _ e hr
  rw [List.mem_map] at hq
  obtain ⟨re, hre, rfl⟩ := hq
  rw [MvPolynomial.coeff_monomial] at hcq
  have heq : exponent re.2 = e := by
    by_contra hne
    exact hcq (if_neg hne)
  rw [← heq]
  have hre' : re ∈ wedgeTerms w (List.range k) := (List.mem_filter.mp hre).1
  rw [List.all_eq_true] at hcheck
  have hdec := decide_eq_true_eq.mp (hcheck re hre')
  have hreal : (-1 : ℝ) ≤ ((re.2.count 1 : ℤ) - re.2.count 0 - re.2.count 3 - re.2.count 6 : ℤ) := by
    exact_mod_cast hdec
  push_cast at hreal
  show (-1 : ℝ) ≤ Φ (fun j => ((exponent re.2 j : ℕ) : ℝ))
  simp only [Φ, exponent_apply]
  linarith

private lemma wedge_u_ok :
    ((wedgeTerms u₀ (List.range 1)).all fun re =>
      decide ((-1 : ℤ) ≤ (re.2.count 1 : ℤ) - re.2.count 0 - re.2.count 3 - re.2.count 6)) = true := by
  decide

private lemma wedge_v_ok :
    ((wedgeTerms v₀ (List.range 3)).all fun re =>
      decide ((-1 : ℤ) ≤ (re.2.count 1 : ℤ) - re.2.count 0 - re.2.count 3 - re.2.count 6)) = true := by
  decide

end OMA.P_arxiv_2411_10276

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_10276.main := by
  refine ⟨5, 1, 3, OMA.P_arxiv_2411_10276.s₀, by omega, by omega, by omega,
    OMA.P_arxiv_2411_10276.reduced_ok, ?_, ?_, ?_⟩
  · exact ⟨OMA.P_arxiv_2411_10276.u₀, by simp [OMA.P_arxiv_2411_10276.sub_a_eq]⟩
  · exact ⟨OMA.P_arxiv_2411_10276.v₀, by simp [OMA.P_arxiv_2411_10276.sub_b_eq]⟩
  · intro u hu v hv heq
    rw [OMA.P_arxiv_2411_10276.sub_a_eq, List.mem_singleton] at hu
    rw [OMA.P_arxiv_2411_10276.sub_b_eq, List.mem_singleton] at hv
    subst hu
    subst hv
    have hmem : (fun j => ((OMA.S_arxiv_2411_10276.exponent [0, 2, 3, 5, 6] j : ℕ) : ℝ)) ∈
        OMA.S_arxiv_2411_10276.fundamentalPolytope 1 OMA.P_arxiv_2411_10276.u₀ +
          OMA.S_arxiv_2411_10276.fundamentalPolytope 3 OMA.P_arxiv_2411_10276.v₀ := by
      rw [← heq]
      exact OMA.P_arxiv_2411_10276.e₀_in_flagPolytope
    rcases Set.mem_add.mp hmem with ⟨x, hx, y, hy, hxy⟩
    have hx_ge := OMA.P_arxiv_2411_10276.Φ_ge_of_mem_wedge OMA.P_arxiv_2411_10276.wedge_u_ok x hx
    have hy_ge := OMA.P_arxiv_2411_10276.Φ_ge_of_mem_wedge OMA.P_arxiv_2411_10276.wedge_v_ok y hy
    have hadd : OMA.P_arxiv_2411_10276.Φ (x + y) =
        OMA.P_arxiv_2411_10276.Φ x + OMA.P_arxiv_2411_10276.Φ y := by
      simp [OMA.P_arxiv_2411_10276.Φ, Pi.add_apply]
      ring
    rw [hxy, OMA.P_arxiv_2411_10276.Φ_e₀] at hadd
    linarith
