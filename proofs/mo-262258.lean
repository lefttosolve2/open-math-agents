import OMAStatements.S_mo_262258
import Mathlib

/-!
Part 1 is the formula for the variance of a finite sum of L2 variables (`variance_fun_sum`).
Part 2: the summand equals `normSq (x i j)`, which is symmetric in `(i, j)`; grouping the pairs
gives a sum over `i ≤ j` of `c p * normSq`, with `c p = 1` on the diagonal and `2` elsewhere;
these are pairwise independent, so the variance is additive and `Var[c * N] = c ^ 2 * Var[N]`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hx
  refine ⟨fun k _ hw => variance_fun_sum (X := fun w => OMA.S_mo_262258.walk x w) hw, ?_⟩
  intro hL2 hind
  have hpt : ∀ i j ω, (x i j ω * x j i ω).re = OMA.S_mo_262258.square x (i, j) ω := by
    intro i j ω
    rw [hx i j ω]
    exact (congrArg Complex.re (Complex.mul_conj (x i j ω))).trans (Complex.ofReal_re _)
  have hsym : ∀ i j ω, OMA.S_mo_262258.square x (j, i) ω = OMA.S_mo_262258.square x (i, j) ω := by
    intro i j ω
    show Complex.normSq (x j i ω) = Complex.normSq (x i j ω)
    rw [hx i j ω]
    exact Complex.normSq_conj _
  have hsum : ∀ ω, ∑ i, ∑ j, OMA.S_mo_262258.square x (i, j) ω =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
        (if p.1 = p.2 then (1 : ℝ) else 2) * OMA.S_mo_262258.square x p ω := by
    intro ω
    have h1 : ∑ i, ∑ j, OMA.S_mo_262258.square x (i, j) ω =
        ∑ p : Fin n × Fin n, OMA.S_mo_262258.square x p ω := (Fintype.sum_prod_type (fun p => OMA.S_mo_262258.square x p ω)).symm
    have h2 : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 ≤ p.2),
        OMA.S_mo_262258.square x p ω =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        OMA.S_mo_262258.square x p ω := by
      refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          Prod.fst_swap, Prod.snd_swap] at ha ⊢
        exact ha
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          Prod.fst_swap, Prod.snd_swap] at ha ⊢
        exact ha
      · intro a _
        rfl
      · intro a _
        rfl
      · intro a _
        exact hsym a.2 a.1 ω
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 ≤ p.2),
      h2, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · rw [if_pos h.le, if_pos h, if_pos h.le, if_neg h.ne]
      ring
    · rw [if_pos h.le, if_neg h.not_lt, if_pos h.le, if_pos h]
      ring
    · rw [if_neg h.not_ge, if_neg (lt_asymm h), if_neg h.not_ge]
      ring
  have hfun : (fun ω => ∑ i, ∑ j, (x i j ω * x j i ω).re) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
        (fun ω => (if p.1 = p.2 then (1 : ℝ) else 2) * OMA.S_mo_262258.square x p ω) := by
    funext ω
    rw [Finset.sum_apply]
    simp only [hpt]
    exact hsum ω
  have hmem : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
      MemLp (fun ω => (if p.1 = p.2 then (1 : ℝ) else 2) * OMA.S_mo_262258.square x p ω) 2 μ :=
    fun p _ => (hL2 p).const_mul _
  have hpair : Set.Pairwise (↑((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)))
      fun p q => IndepFun (fun ω => (if p.1 = p.2 then (1 : ℝ) else 2) * OMA.S_mo_262258.square x p ω)
        (fun ω => (if q.1 = q.2 then (1 : ℝ) else 2) * OMA.S_mo_262258.square x q ω) μ := by
    intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    exact (hind p q hp' hq' hpq).comp (measurable_const_mul _) (measurable_const_mul _)
  rw [hfun, IndepFun.variance_sum hmem hpair]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [variance_const_mul]
  split_ifs <;> norm_num
