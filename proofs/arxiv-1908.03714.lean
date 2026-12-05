import OMAStatements.S_arxiv_1908_03714

open Matrix OMA.S_arxiv_1908_03714

namespace OMA.S_arxiv_1908_03714

theorem row_pow_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Row n) :
    (B.vecMulLinear ^ m) v = v ᵥ* B ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Matrix.vecMul_one]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
      pow_succ]

theorem eventualKernel_eq_ker_pow_of_size_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hm : n ≤ m) : eventualKernel A = LinearMap.ker ((rationalMatrix A).vecMulLinear ^ m) := by
  let L : Module.End ℚ (Row n) := (rationalMatrix A).vecMulLinear
  have hdim : Module.finrank ℚ (Row n) = n := by
    simp only [Row, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hk : LinearMap.ker (L ^ m) = LinearMap.ker (L ^ n) := by
    simpa only [hdim] using Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := L) (hdim.trans_le hm)
  change (⨆ k : ℕ, LinearMap.ker (L ^ k)) = LinearMap.ker (L ^ m)
  refine le_antisymm (iSup_le fun k => ?_) (le_iSup (fun k : ℕ => LinearMap.ker (L ^ k)) m)
  rw [hk]
  simpa only [hdim] using Module.End.ker_pow_le_ker_pow_finrank L k

end OMA.S_arxiv_1908_03714

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA
  dsimp only
  let B := rationalMatrix A
  let L : Module.End ℚ (Row n) := B.vecMulLinear
  let P := rangeProjection A
  have hcompl : IsCompl (eventualRange A) (eventualKernel A) :=
    L.isCompl_iSup_ker_pow_iInf_range_pow.symm
  have projected (v : Row n) : P v ∈ eventualRange A :=
    Submodule.projection_apply_mem hcompl v
  have remainder (v : Row n) : v - P v ∈ eventualKernel A :=
    Submodule.sub_projection_mem hcompl v
  have commutePowers (m k : ℕ) (v : Row n) :
      (L ^ m) ((L ^ k) v) = (L ^ k) ((L ^ m) v) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, (Commute.pow_pow_self L m k).eq]
  have rangeStable (m : ℕ) {v : Row n} (hv : v ∈ eventualRange A) :
      (L ^ m) v ∈ eventualRange A := by
    rw [eventualRange, Submodule.mem_iInf] at hv ⊢
    intro k
    obtain ⟨w, hw⟩ := hv k
    exact ⟨(L ^ m) w, by rw [← commutePowers, hw]⟩
  have kernelStable (m : ℕ) {v : Row n} (hv : v ∈ eventualKernel A) :
      (L ^ m) v ∈ eventualKernel A := by
    rw [eventualKernel_eq_ker_pow_of_size_le A (le_rfl : n ≤ n), LinearMap.mem_ker] at hv ⊢
    change (L ^ n) v = 0 at hv
    change (L ^ n) ((L ^ m) v) = 0
    rw [commutePowers, hv, map_zero]
  have vanishes (v : Row n) (m : ℕ) (hm : n ≤ m) : (L ^ m) v = (L ^ m) (P v) := by
    have hv := remainder v
    rw [eventualKernel_eq_ker_pow_of_size_le A hm, LinearMap.mem_ker, map_sub, sub_eq_zero] at hv
    exact hv
  constructor
  · intro v m
    simp only [← row_pow_apply]
    change P ((L ^ m) v) = (L ^ m) (P v) ∧ (n ≤ m → (L ^ m) v = (L ^ m) (P v))
    refine ⟨?_, vanishes v m⟩
    have hzero : P ((L ^ m) (v - P v)) = 0 :=
      Submodule.projection_apply_of_mem_right hcompl (kernelStable m (remainder v))
    have hfix : P ((L ^ m) (P v)) = (L ^ m) (P v) :=
      Submodule.projection_apply_of_mem_left hcompl (rangeStable m (projected v))
    rwa [map_sub, map_sub, hfix, sub_eq_zero] at hzero
  · intro z
    have hrow : P (fun i => (z i : ℚ)) ᵥ* B ^ n = fun i => ((z ᵥ* A ^ n) i : ℚ) := by
      rw [← row_pow_apply]
      change (L ^ n) (P (fun i => (z i : ℚ))) = _
      rw [← vanishes _ n le_rfl]
      change (B.vecMulLinear ^ n) (fun i => (z i : ℚ)) = _
      rw [row_pow_apply]
      funext i
      have hcast := (Int.castRingHom ℚ).map_vecMul (A ^ n) z i
      rw [Matrix.map_pow] at hcast
      exact hcast.symm
    refine ⟨⟨projected _, n, z ᵥ* A ^ n, hrow⟩, fun hz => ?_⟩
    refine ⟨projected _, n, z ᵥ* A ^ n, ?_, hrow⟩
    intro i
    rw [Matrix.vecMul_apply_eq_sum]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hz j) (Matrix.pow_apply_nonneg hA n j i)
