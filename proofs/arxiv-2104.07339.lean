import OMAStatements.S_arxiv_2104_07339

-- Proof (Doğa Özden and Claude) of Lemma 10.2 of arXiv:2104.07339 (Kuca).
-- Suppose a_i ∉ ℚ. Then a_i ∉ ℚ·1 inside the ℚ-vector space ℝ, so some ℚ-linear φ : ℝ → ℚ has
-- φ(1) = 0 and φ(a_i) ≠ 0. Applying φ to Σ_j a_j Q_j(x, y) = r ∈ ℚ (with Q_j(x, y) ∈ ℚ) gives
-- Σ_j φ(a_j) Q_j(x, y) = 0 for all x, y ∈ ℕ, so the rational polynomial Σ_j φ(a_j) Q_j vanishes
-- on the infinite grid ℕ² and is zero. Linear independence gives φ(a_j) = 0 for all j,
-- contradicting φ(a_i) ≠ 0.

namespace OMA.P2104_07339


open MvPolynomial in
theorem main_proof : ∀ (s : ℕ) (a : Fin s → ℝ) (Q : Fin s → MvPolynomial (Fin 2) ℚ),
    (∀ i, a i ≠ 0) → LinearIndependent ℚ Q →
    (∀ x y : ℕ, ∃ r : ℚ, ∑ i, a i * aeval ![(x : ℝ), (y : ℝ)] (Q i) = r) →
    ∀ i, ∃ r : ℚ, a i = r := by
  intro s a Q _ hQ hval i
  by_contra hne
  push Not at hne
  have hnot : a i ∉ Submodule.span ℚ ({1} : Set ℝ) := by
    intro hm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
    exact hne r (by rw [← hr, Rat.smul_def, mul_one])
  obtain ⟨φ, hφa, hφ1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hφ1' : φ 1 = 0 := by
    have : φ 1 ∈ (Submodule.span ℚ ({1} : Set ℝ)).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    rw [hφ1] at this
    simpa using this
  set P : MvPolynomial (Fin 2) ℚ := ∑ j, φ (a j) • Q j with hP
  have hev : ∀ v : Fin 2 → ℚ, v ∈ Set.pi Set.univ (fun _ => Set.range ((↑) : ℕ → ℚ)) →
      eval v P = eval v 0 := by
    intro v hv
    obtain ⟨x, hx⟩ := hv 0 (Set.mem_univ _)
    obtain ⟨y, hy⟩ := hv 1 (Set.mem_univ _)
    obtain ⟨r, hr⟩ := hval x y
    have hcast : ∀ j, aeval ![(x : ℝ), (y : ℝ)] (Q j) = ((eval v (Q j) : ℚ) : ℝ) := by
      intro j
      have : ![(x : ℝ), (y : ℝ)] = (algebraMap ℚ ℝ) ∘ v := by
        funext t; fin_cases t <;> simp [← hx, ← hy]
      rw [this, aeval_algebraMap_apply]
      have e : aeval v (Q j) = eval v (Q j) := by
        first
          | exact congrFun (coe_aeval_eq_eval v) (Q j)
          | (rw [aeval_def]; congr 1)
      rw [e]
      exact eq_ratCast _ _
    simp only [hcast] at hr
    have h2 := congrArg φ hr
    have hφr : φ (r : ℝ) = 0 := by
      have : (r : ℝ) = r • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
      rw [this, map_smul, hφ1', smul_zero]
    rw [hφr, map_sum] at h2
    rw [hP, map_zero, map_sum]
    rw [← h2]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_eval, mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_def, mul_comm]
  have hP0 : P = 0 :=
    funext_set (fun _ => Set.range ((↑) : ℕ → ℚ)) (fun _ => Set.infinite_range_of_injective
      Nat.cast_injective) hev
  have := (Fintype.linearIndependent_iff.1 hQ) (fun j => φ (a j)) hP0 i
  exact hφa this

end OMA.P2104_07339

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main :=
  OMA.P2104_07339.main_proof
