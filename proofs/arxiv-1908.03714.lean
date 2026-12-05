import OMAStatements.S_arxiv_1908_03714
import Mathlib

open Matrix OMA.S_arxiv_1908_03714

theorem OMA.aux_pow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Fin n → ℚ) :
    (B.vecMulLinear ^ m) v = v ᵥ* B ^ m := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul]

theorem OMA.aux_ker {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    eventualKernel A = LinearMap.ker ((rationalMatrix A).vecMulLinear ^ n) := by
  apply le_antisymm
  · apply iSup_le
    intro m
    have h := Module.End.ker_pow_le_ker_pow_finrank ((rationalMatrix A).vecMulLinear) m
    rwa [Module.finrank_fin_fun] at h
  · exact le_iSup (fun m => LinearMap.ker ((rationalMatrix A).vecMulLinear ^ m)) n

theorem OMA.aux_ker_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (hm : n ≤ m) :
    eventualKernel A ≤ LinearMap.ker ((rationalMatrix A).vecMulLinear ^ m) := by
  rw [OMA.aux_ker]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add]
  exact LinearMap.ker_le_ker_comp _ _

theorem OMA.aux_fR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Row n)
    (hv : v ∈ eventualRange A) : (rationalMatrix A).vecMulLinear v ∈ eventualRange A := by
  unfold eventualRange at hv ⊢
  rw [Submodule.mem_iInf] at hv ⊢
  intro j
  obtain ⟨w, hw⟩ := hv j
  refine ⟨(rationalMatrix A).vecMulLinear w, ?_⟩
  have h : ((rationalMatrix A).vecMulLinear ^ j * (rationalMatrix A).vecMulLinear) w
      = ((rationalMatrix A).vecMulLinear * (rationalMatrix A).vecMulLinear ^ j) w := by
    rw [← pow_succ, ← pow_succ']
  rw [Module.End.mul_apply, Module.End.mul_apply, hw] at h
  exact h

theorem OMA.aux_fK {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Row n)
    (hv : v ∈ eventualKernel A) : (rationalMatrix A).vecMulLinear v ∈ eventualKernel A := by
  rw [OMA.aux_ker, LinearMap.mem_ker] at hv ⊢
  have h : ((rationalMatrix A).vecMulLinear ^ n * (rationalMatrix A).vecMulLinear) v
      = ((rationalMatrix A).vecMulLinear * (rationalMatrix A).vecMulLinear ^ n) v := by
    rw [← pow_succ, ← pow_succ']
  rw [Module.End.mul_apply, Module.End.mul_apply, hv, map_zero] at h
  exact h

theorem OMA.aux_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Row n) :
    rangeProjection A v ∈ eventualRange A :=
  Submodule.projection_apply_mem _ v

theorem OMA.aux_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Row n) :
    v - rangeProjection A v ∈ eventualKernel A := by
  have h : rangeProjection A (v - rangeProjection A v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (Submodule.projection_apply_of_mem_left _ (OMA.aux_mem A v)).symm
  exact (Submodule.projection_apply_eq_zero_iff _).mp h

theorem OMA.aux_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Row n) :
    rangeProjection A ((rationalMatrix A).vecMulLinear v)
      = (rationalMatrix A).vecMulLinear (rangeProjection A v) := by
  have h1 := OMA.aux_fR A _ (OMA.aux_mem A v)
  have h2 := OMA.aux_fK A _ (OMA.aux_sub A v)
  have h3 : rangeProjection A ((rationalMatrix A).vecMulLinear (rangeProjection A v))
      = (rationalMatrix A).vecMulLinear (rangeProjection A v) :=
    Submodule.projection_apply_of_mem_left _ h1
  have h4 : rangeProjection A ((rationalMatrix A).vecMulLinear (v - rangeProjection A v)) = 0 :=
    (Submodule.projection_apply_eq_zero_iff _).mpr h2
  rw [map_sub, map_sub, h3, sub_eq_zero] at h4
  exact h4

theorem OMA.aux_comm_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (v : Row n) :
    rangeProjection A (v ᵥ* rationalMatrix A ^ m)
      = rangeProjection A v ᵥ* rationalMatrix A ^ m := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.vecMul_vecMul, ih, ← Matrix.vecMul_vecMul]
    exact congrArg (fun w => w ᵥ* rationalMatrix A ^ m) (OMA.aux_comm A v)

theorem OMA.aux_tail {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (hm : n ≤ m) (v : Row n) :
    v ᵥ* rationalMatrix A ^ m = rangeProjection A v ᵥ* rationalMatrix A ^ m := by
  have h := OMA.aux_ker_le A m hm (OMA.aux_sub A v)
  rw [LinearMap.mem_ker, OMA.aux_pow, Matrix.sub_vecMul, sub_eq_zero] at h
  exact h

theorem OMA.aux_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) :
    ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

theorem OMA.aux_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (z : Fin n → ℤ) :
    (fun i => (z i : ℚ)) ᵥ* rationalMatrix A ^ m = fun i => ((z ᵥ* A ^ m) i : ℚ) := by
  unfold rationalMatrix
  rw [← map_pow]
  funext i
  exact (RingHom.map_vecMul (Int.castRingHom ℚ) (A ^ m) z i).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA
  dsimp only
  refine ⟨fun v m => ⟨OMA.aux_comm_pow A m v, fun hm => OMA.aux_tail A m hm v⟩,
    fun z => ⟨?_, ?_⟩⟩
  · refine ⟨OMA.aux_mem A _, n, z ᵥ* A ^ n, ?_⟩
    rw [← OMA.aux_tail A n le_rfl, OMA.aux_cast]
  · intro hz
    refine ⟨OMA.aux_mem A _, n, z ᵥ* A ^ n, ?_, ?_⟩
    · intro i
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hz k) (OMA.aux_nonneg A hA n k i)
    · rw [← OMA.aux_tail A n le_rfl, OMA.aux_cast]
