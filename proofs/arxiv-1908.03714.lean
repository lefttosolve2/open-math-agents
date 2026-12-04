import OMAStatements.S_arxiv_1908_03714
import Mathlib

open OMA.S_arxiv_1908_03714 Matrix

theorem Tpow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Fin n → ℚ) :
    (B.vecMulLinear ^ m) v = v ᵥ* B ^ m := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, vecMulLinear_apply, vecMul_vecMul, ← pow_succ']

theorem ker_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    eventualKernel A = LinearMap.ker ((rationalMatrix A).vecMulLinear ^ n) := by
  set T := (rationalMatrix A).vecMulLinear
  have hfr : Module.finrank ℚ (Row n) = n := by simp [Row]
  apply le_antisymm
  · apply iSup_le
    intro k
    rcases le_total k n with h | h
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have : T ^ n = T ^ (n - k) * T ^ k := by rw [← pow_add]; congr 1; omega
      rw [this, Module.End.mul_apply, hx, map_zero]
    · have := Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := T) (m := k) (by rw [hfr]; exact h)
      rw [this, hfr]
  · exact le_iSup (fun m => LinearMap.ker (T ^ m)) n

theorem ker_stable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (hm : n ≤ m) (x : Row n)
    (hx : x ∈ eventualKernel A) : x ᵥ* (rationalMatrix A) ^ m = 0 := by
  rw [ker_eq, LinearMap.mem_ker] at hx
  rw [← Tpow]
  have : (rationalMatrix A).vecMulLinear ^ m
      = (rationalMatrix A).vecMulLinear ^ (m - n) * (rationalMatrix A).vecMulLinear ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [this, Module.End.mul_apply, hx, map_zero]

theorem ker_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (x : Row n)
    (hx : x ∈ eventualKernel A) : x ᵥ* (rationalMatrix A) ^ m ∈ eventualKernel A := by
  rw [ker_eq, LinearMap.mem_ker] at hx ⊢
  rw [← Tpow, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hx,
    map_zero]

theorem range_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (x : Row n)
    (hx : x ∈ eventualRange A) : x ᵥ* (rationalMatrix A) ^ m ∈ eventualRange A := by
  unfold eventualRange at hx ⊢
  rw [Submodule.mem_iInf] at hx ⊢
  intro k
  obtain ⟨y, rfl⟩ := hx k
  refine ⟨((rationalMatrix A).vecMulLinear ^ m) y, ?_⟩
  rw [← Tpow, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]

theorem proj_facts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Row n) :
    rangeProjection A x ∈ eventualRange A ∧ x - rangeProjection A x ∈ eventualKernel A := by
  unfold rangeProjection
  refine ⟨Submodule.projection_apply_mem _ x, ?_⟩
  have hpq := (rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm
  have hmem := Submodule.projection_apply_mem (p := eventualKernel A) (q := eventualRange A)
    hpq.symm x
  convert hmem using 1
  exact (Submodule.projection_eq_self_sub_projection _ x).symm

theorem proj_uniq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x a : Row n)
    (ha : a ∈ eventualRange A) (hxa : x - a ∈ eventualKernel A) : rangeProjection A x = a := by
  unfold rangeProjection
  have h1 := Submodule.projection_apply_of_mem_left (p := eventualRange A) (q := eventualKernel A)
    (rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm ha
  have h2 := Submodule.projection_apply_of_mem_right (p := eventualRange A) (q := eventualKernel A)
    (rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm hxa
  calc _ = ((eventualRange A).projection (eventualKernel A)
          (rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm) (a + (x - a)) := by
        congr 1; abel
    _ = a := by rw [map_add, h1, h2, add_zero]

theorem cast_vecMul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (z : Fin n → ℤ) :
    (fun i => (z i : ℚ)) ᵥ* (rationalMatrix A) ^ m = fun i => ((z ᵥ* A ^ m) i : ℚ) := by
  have : (rationalMatrix A) ^ m = (A ^ m).map (Int.castRingHom ℚ) := by
    unfold rationalMatrix
    rw [← map_pow]
    rfl
  rw [this]
  ext i
  have := RingHom.map_vecMul (Int.castRingHom ℚ) (A ^ m) z i
  simpa [Function.comp_def] using this.symm

theorem pow_nonneg' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) :
    ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ, mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hA k j))

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA
  simp only
  have partA : ∀ (v : Row n) (m : ℕ), rangeProjection A (v ᵥ* rationalMatrix A ^ m)
      = rangeProjection A v ᵥ* rationalMatrix A ^ m := by
    intro v m
    apply proj_uniq
    · exact range_inv A m _ (proj_facts A v).1
    · rw [← sub_vecMul]
      exact ker_inv A m _ (proj_facts A v).2
  have partB : ∀ (v : Row n) (m : ℕ), n ≤ m →
      v ᵥ* rationalMatrix A ^ m = rangeProjection A v ᵥ* rationalMatrix A ^ m := by
    intro v m hm
    have := ker_stable A m hm _ (proj_facts A v).2
    rw [sub_vecMul] at this
    exact sub_eq_zero.mp this
  refine ⟨fun v m => ⟨partA v m, partB v m⟩, fun z => ⟨?_, fun hz => ?_⟩⟩
  · refine ⟨(proj_facts A _).1, n, z ᵥ* A ^ n, ?_⟩
    rw [← partB _ n le_rfl, cast_vecMul]
  · refine ⟨(proj_facts A _).1, n, z ᵥ* A ^ n, ?_, ?_⟩
    · intro i
      simp only [vecMul, dotProduct]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hz j) (pow_nonneg' A hA n j i))
    · rw [← partB _ n le_rfl, cast_vecMul]
