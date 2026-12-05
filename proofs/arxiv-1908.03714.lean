import OMAStatements.S_arxiv_1908_03714
namespace OMA.X_arxiv_1908_03714
open Module

theorem ker_sup_eq {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) : (⨆ m : ℕ, LinearMap.ker (f ^ m)) = LinearMap.ker (f ^ finrank ℚ V) := by
  apply le_antisymm
  · apply iSup_le
    intro m
    rcases le_total m (finrank ℚ V) with h | h
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have : f ^ finrank ℚ V = f ^ (finrank ℚ V - m) * f ^ m := by
        rw [← pow_add, Nat.sub_add_cancel h]
      rw [this, Module.End.mul_apply, hx, map_zero]
    · rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le h]
  · exact le_iSup (fun m : ℕ => LinearMap.ker (f ^ m)) (finrank ℚ V)

theorem proj_comm {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) (v : V) :
    ((⨅ m : ℕ, LinearMap.range (f ^ m)).projection (⨆ m : ℕ, LinearMap.ker (f ^ m))
      f.isCompl_iSup_ker_pow_iInf_range_pow.symm) (f v) =
    f (((⨅ m : ℕ, LinearMap.range (f ^ m)).projection (⨆ m : ℕ, LinearMap.ker (f ^ m))
      f.isCompl_iSup_ker_pow_iInf_range_pow.symm) v) := by
  set P := ⨅ m : ℕ, LinearMap.range (f ^ m)
  set K := ⨆ m : ℕ, LinearMap.ker (f ^ m)
  set h : IsCompl P K := f.isCompl_iSup_ker_pow_iInf_range_pow.symm
  have hv := Submodule.projection_add_projection_eq_self h v
  set p := P.projection K h v
  set k := K.projection P h.symm v
  have hp : p ∈ P := Submodule.projection_apply_mem h v
  have hk : k ∈ K := Submodule.projection_apply_mem h.symm v
  have hfp : f p ∈ P := by
    simp only [P, Submodule.mem_iInf] at hp ⊢
    intro m
    obtain ⟨y, hy⟩ := hp m
    refine ⟨f y, ?_⟩
    rw [← hy, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
  have hfk : f k ∈ K := by
    simp only [K, ker_sup_eq] at hk ⊢
    rw [LinearMap.mem_ker] at hk ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hk, map_zero]
  conv_lhs => rw [← hv, map_add, map_add]
  rw [Submodule.projection_apply_of_mem_left h hfp, Submodule.projection_apply_of_mem_right h hfk,
    add_zero]

theorem proj_pow {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) (v : V) (m : ℕ) (hm : finrank ℚ V ≤ m) :
    (f ^ m) v = (f ^ m) (((⨅ m : ℕ, LinearMap.range (f ^ m)).projection
      (⨆ m : ℕ, LinearMap.ker (f ^ m)) f.isCompl_iSup_ker_pow_iInf_range_pow.symm) v) := by
  set P := ⨅ m : ℕ, LinearMap.range (f ^ m)
  set K := ⨆ m : ℕ, LinearMap.ker (f ^ m)
  set h : IsCompl P K := f.isCompl_iSup_ker_pow_iInf_range_pow.symm
  have hv := Submodule.projection_add_projection_eq_self h v
  have hk : K.projection P h.symm v ∈ K := Submodule.projection_apply_mem h.symm v
  have hk2 : (f ^ m) (K.projection P h.symm v) = 0 := by
    have : K = LinearMap.ker (f ^ m) := by
      simp only [K, ker_sup_eq]; rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hm]
    have hmem : ∀ x ∈ K, (f ^ m) x = 0 := by
      intro x hx; rw [this] at hx; exact hx
    exact hmem _ hk
  conv_lhs => rw [← hv, map_add, hk2, add_zero]

end OMA.X_arxiv_1908_03714
namespace OMA.X_arxiv_1908_03714
open OMA.S_arxiv_1908_03714 Matrix Module

theorem vecMul_pow_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) (m : ℕ) :
    (B.vecMulLinear ^ m) v = v ᵥ* B ^ m := by
  induction m generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ']
    simp

theorem proj_comm_pow {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) (v : V) (m : ℕ) :
    ((⨅ m : ℕ, LinearMap.range (f ^ m)).projection (⨆ m : ℕ, LinearMap.ker (f ^ m))
      f.isCompl_iSup_ker_pow_iInf_range_pow.symm) ((f ^ m) v) =
    (f ^ m) (((⨅ m : ℕ, LinearMap.range (f ^ m)).projection (⨆ m : ℕ, LinearMap.ker (f ^ m))
      f.isCompl_iSup_ker_pow_iInf_range_pow.symm) v) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, proj_comm, ih]

theorem rat_vecMul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) (m : ℕ) :
    (fun i => (z i : ℚ)) ᵥ* rationalMatrix A ^ m = fun i => ((z ᵥ* A ^ m) i : ℚ) := by
  have h1 : rationalMatrix A ^ m = rationalMatrix (A ^ m) := by
    unfold rationalMatrix; rw [map_pow]
  rw [h1]
  funext i
  have := RingHom.map_vecMul (Int.castRingHom ℚ) (A ^ m) z i
  simp only [eq_intCast] at this
  rw [this]; rfl

theorem nonneg_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) :
    ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (hA l j))

end OMA.X_arxiv_1908_03714

open OMA.X_arxiv_1908_03714 OMA.S_arxiv_1908_03714 Matrix Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA B π
  have hfr : finrank ℚ (Fin n → ℚ) = n := Module.finrank_fin_fun ℚ
  have part1 : ∀ (v : Row n) (m : ℕ), π (v ᵥ* B ^ m) = π v ᵥ* B ^ m ∧
      (n ≤ m → v ᵥ* B ^ m = π v ᵥ* B ^ m) := by
    intro v m
    refine ⟨?_, fun hm => ?_⟩
    · have := proj_comm_pow (rationalMatrix A).vecMulLinear v m
      rw [vecMul_pow_eq, vecMul_pow_eq] at this
      exact this
    · have := proj_pow (rationalMatrix A).vecMulLinear v m (by rw [hfr]; exact hm)
      rw [vecMul_pow_eq, vecMul_pow_eq] at this
      exact this
  refine ⟨part1, fun z => ?_⟩
  have hmem : π (fun i => (z i : ℚ)) ∈ eventualRange A := Submodule.projection_apply_mem _ _
  have key : π (fun i => (z i : ℚ)) ᵥ* B ^ n = fun i => ((z ᵥ* A ^ n) i : ℚ) := by
    rw [← (part1 _ n).2 le_rfl]
    exact rat_vecMul A z n
  refine ⟨⟨hmem, n, z ᵥ* A ^ n, key⟩, fun hz => ⟨hmem, n, z ᵥ* A ^ n, ?_, key⟩⟩
  intro i
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (hz l) (nonneg_pow A hA n l i))
