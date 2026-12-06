import OMAStatements.S_mo_262258

open OMA.S_mo_262258 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hHerm
  constructor
  · intro k _ hLp
    exact variance_fun_sum hLp
  · intro hLp hInd
    classical
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)
    let c (p : Fin n × Fin n) : ℝ := if p.1 = p.2 then 1 else 2
    let Y (p : Fin n × Fin n) (ω : Ω) := c p * square x p ω
    have hSimp (i j : Fin n) (ω : Ω) :
        (x i j ω * x j i ω).re = square x (i, j) ω := by
      rw [hHerm i j ω, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rfl
    have hSym (p : Fin n × Fin n) (ω : Ω) :
        square x p.swap ω = square x p ω := by
      change square x (p.2, p.1) ω = square x (p.1, p.2) ω
      simpa only [hSimp] using congrArg Complex.re (mul_comm (x p.2 p.1 ω) (x p.1 p.2 ω))
    have hSum (ω : Ω) :
        (∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) = ∑ p ∈ S, Y p ω := by
      simp_rw [hSimp]
      rw [← Fintype.sum_prod_type']
      let f (p : Fin n × Fin n) := if p.1 ≤ p.2 then square x p ω else 0
      let g (p : Fin n × Fin n) := if p.1 < p.2 then square x p ω else 0
      have hswap : (∑ p : Fin n × Fin n, g p.swap) = ∑ p, g p :=
        Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
      calc
        _ = ∑ p : Fin n × Fin n, (f p + g p.swap) := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : p.1 ≤ p.2 <;> simp [f, g, hp, not_lt.mpr, lt_of_not_ge, hSym]
        _ = ∑ p, (f p + g p) := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap]
        _ = _ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          rcases lt_trichotomy p.1 p.2 with h | h | h
          · simp [f, g, Y, c, h, h.le, h.ne, two_mul]
          · simp [f, g, Y, c, h]
          · simp [f, g, Y, c, h.not_ge, h.not_gt]
    have hY (p : Fin n × Fin n) : MemLp (Y p) 2 μ := (hLp p).const_mul _
    have hYInd : Set.Pairwise (S : Set (Fin n × Fin n))
        (fun p q => IndepFun (Y p) (Y q) μ) := by
      intro p hp q hq hpq
      exact (hInd p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq).comp
        (by fun_prop : Measurable fun a : ℝ => c p * a)
        (by fun_prop : Measurable fun b : ℝ => c q * b)
    simp_rw [hSum]
    simp only [← Finset.sum_apply]
    rw [IndepFun.variance_sum (fun i _ => hY i) hYInd]
    apply Finset.sum_congr rfl
    intro p _
    rw [show Y p = fun ω => c p * square x p ω from rfl, variance_const_mul]
    by_cases hp : p.1 = p.2 <;> norm_num [c, hp]
