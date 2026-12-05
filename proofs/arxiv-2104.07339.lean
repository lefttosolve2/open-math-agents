import OMAStatements.S_arxiv_2104_07339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main := by
  intro s a Q ha hQ hrat i₀
  by_contra hi₀
  have hnot : a i₀ ∉ Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) := by
    intro hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    apply hi₀
    refine ⟨r, ?_⟩
    rw [← hr, Rat.smul_def, mul_one]
  obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hφq : ∀ r : ℚ, φ (r : ℝ) = 0 := by
    intro r
    have hmem : φ (r : ℝ) ∈ (Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)).map φ := by
      refine Submodule.mem_map_of_mem ?_
      rw [Submodule.mem_span_singleton]
      exact ⟨r, by rw [Rat.smul_def, mul_one]⟩
    rw [hφ2] at hmem
    exact (Submodule.mem_bot ℚ).1 hmem
  have hev : ∀ (x y : ℕ) (i : Fin s), MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] (Q i) =
      ((MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (Q i) : ℚ) : ℝ) := by
    intro x y i
    have hfun : (![(x : ℝ), (y : ℝ)] : Fin 2 → ℝ) =
        (algebraMap ℚ ℝ) ∘ ![(x : ℚ), (y : ℚ)] := by
      funext k
      fin_cases k <;> simp
    rw [MvPolynomial.aeval_def, hfun, ← MvPolynomial.eval₂_comp]
    exact eq_ratCast _ _
  have hP : ∑ i, φ (a i) • Q i = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℕ → ℚ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro v hv
    obtain ⟨x, hx⟩ := hv 0 (Set.mem_univ _)
    obtain ⟨y, hy⟩ := hv 1 (Set.mem_univ _)
    have hv' : v = ![(x : ℚ), (y : ℚ)] := by
      funext k
      fin_cases k <;> simp [hx, hy]
    rw [hv', map_zero, map_sum]
    simp only [MvPolynomial.smul_eval]
    obtain ⟨r, hr⟩ := hrat x y
    have h1 := congrArg φ hr
    rw [hφq, map_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hev, mul_comm (a i), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact hφ1 (Fintype.linearIndependent_iff.1 hQ (fun i => φ (a i)) hP i₀)
