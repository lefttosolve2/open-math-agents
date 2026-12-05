import OMAStatements.S_mo_414249

open OMA.S_mo_414249
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_414249.main := by
  intro f K hK ε hε
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : C(K, ℝ) := ⟨fun x => Real.exp (2 * x.val), by fun_prop⟩
  let A : Subalgebra ℝ C(K, ℝ) := (Polynomial.aeval e).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨(e : K → ℝ), ⟨e, ⟨Polynomial.X, Polynomial.aeval_X e⟩, rfl⟩, ?_⟩
    intro h
    apply hxy
    apply Subtype.ext
    have := Real.exp_injective h
    change 2 * x.val = 2 * y.val at this
    linarith
  have hf : Continuous (fun x : K => f x.val / gaussian x.val) := by
    apply Continuous.div (by fun_prop)
    exact (by unfold gaussian; fun_prop : Continuous (fun x : K => gaussian x.val))
    exact fun x => (Real.exp_pos _).ne'
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    (fun x : K => f x.val / gaussian x.val) hf ε hε
  obtain ⟨p, hp⟩ := g.property
  refine ⟨p.natDegree + 1, (fun n => p.coeff n * Real.exp ((n : ℝ) ^ 2)), ?_⟩
  intro x hx
  have hgx := hg ⟨x, hx⟩
  change ‖(g : C(K, ℝ)) ⟨x, hx⟩ - f x / gaussian x‖ < ε at hgx
  rw [← hp, Real.norm_eq_abs] at hgx
  have hev : ((Polynomial.aeval e).toRingHom p) ⟨x, hx⟩ = p.eval (Real.exp (2*x)) := by
    simpa [e] using (Polynomial.aeval_algHom_apply
      (ContinuousMap.evalAlgHom ℝ ℝ (⟨x, hx⟩ : K)) e p).symm
  rw [hev] at hgx
  have hidentity : (∑ n ∈ Finset.range (p.natDegree + 1),
      p.coeff n * Real.exp ((n : ℝ) ^ 2) * gaussian (x - n)) =
        p.eval (Real.exp (2*x)) * gaussian x := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp only [gaussian, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hidentity]
  have hpos : 0 < gaussian x := Real.exp_pos _
  have hle : gaussian x ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
  calc
    |p.eval (Real.exp (2 * x)) * gaussian x - f x| =
        |p.eval (Real.exp (2 * x)) - f x / gaussian x| * gaussian x := by
      have hm := abs_mul (p.eval (Real.exp (2*x)) - f x / gaussian x) (gaussian x)
      rwa [abs_of_pos hpos, sub_mul, div_mul_cancel₀ _ hpos.ne'] at hm
    _ ≤ |p.eval (Real.exp (2 * x)) - f x / gaussian x| :=
      mul_le_of_le_one_right (abs_nonneg _) hle
    _ < ε := hgx
