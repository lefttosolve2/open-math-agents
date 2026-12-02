import OMAStatements.S_arxiv_2104_07339

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main := by
  intro s a Q _ hQ hrat i
  classical
  let L := LinearMap.range (Algebra.linearMap ℚ ℝ)
  by_contra! hi
  have hiL : a i ∉ L := by
    rintro ⟨r, hr⟩
    exact hi r hr.symm
  obtain ⟨φ, hφ, hLφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hiL inferInstance
  have hcast (r : ℚ) : φ (r : ℝ) = 0 := by
    have hr : (r : ℝ) ∈ L := ⟨r, rfl⟩
    have hm : φ (r : ℝ) ∈ L.map φ := Submodule.mem_map_of_mem hr
    rw [hLφ] at hm
    exact (Submodule.mem_bot ℚ).mp hm
  let P : MvPolynomial (Fin 2) ℚ := ∑ j, φ (a j) • Q j
  let S : Set ℚ := Set.range fun n : ℕ => (n : ℚ)
  have hS : S.Infinite := Set.infinite_range_of_injective Nat.cast_injective
  have hzero : P = 0 := by
    apply MvPolynomial.funext_set (s := fun _ => S) (fun _ => hS)
    intro x hx
    obtain ⟨u, hu⟩ := hx 0 (Set.mem_univ _)
    obtain ⟨v, hv⟩ := hx 1 (Set.mem_univ _)
    have hxR : (fun k => (x k : ℝ)) = ![(u : ℝ), (v : ℝ)] := by
      funext k
      fin_cases k <;> simp [← hu, ← hv]
    obtain ⟨r, hr⟩ := hrat u v
    have he (p : MvPolynomial (Fin 2) ℚ) :
        (MvPolynomial.eval x p : ℝ) = aeval ![(u : ℝ), (v : ℝ)] p := by
      rw [← hxR, MvPolynomial.aeval_def]
      change (algebraMap ℚ ℝ) (MvPolynomial.eval x p) =
        p.eval₂ (algebraMap ℚ ℝ) (fun k => (algebraMap ℚ ℝ) (x k))
      simpa only [MvPolynomial.eval₂_id, RingHom.comp_id] using
        p.hom_eval₂ (RingHom.id ℚ) (algebraMap ℚ ℝ) x
    have hsum : (∑ j, φ (a j) * MvPolynomial.eval x (Q j)) = 0 := by
      have h := congrArg φ hr
      change φ (∑ j, a j * aeval ![(u : ℝ), (v : ℝ)] (Q j)) = φ (r : ℝ) at h
      rw [hcast, map_sum] at h
      have hterm (j : Fin s) :
          φ (a j * aeval ![(u : ℝ), (v : ℝ)] (Q j)) = φ (a j) * MvPolynomial.eval x (Q j) := by
        rw [← he, mul_comm (a j)]
        change φ (MvPolynomial.eval x (Q j) • a j) = _
        rw [map_smul, smul_eq_mul, mul_comm]
      simpa only [hterm] using h
    simpa [P, map_sum, smul_eq_mul] using hsum
  have hall := Fintype.linearIndependent_iff.mp hQ (fun j => φ (a j)) hzero i
  exact hφ hall
