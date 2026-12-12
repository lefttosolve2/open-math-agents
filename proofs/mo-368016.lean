import OMAStatements.S_mo_368016
import Mathlib

-- Problem: mo-368016
-- Upstream: https://mathoverflow.net/questions/368016
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_368016
open OMA.S_mo_368016 LinearMap
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
variable (s : V →ₗ[E] V)

lemma left (n : ℕ) : (s - 1) * normOp s n = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    rw [normOp, mul_add, ih, sub_mul, one_mul, pow_succ' s n]
    abel

lemma right (n : ℕ) : normOp s n * (s - 1) = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    rw [normOp, add_mul, ih, mul_sub, mul_one, pow_succ]
    abel

lemma fixed (n : ℕ) (v : V) (hv : v ∈ ker (s - 1)) :
    normOp s n v = (n : E) • v := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    have h := DFunLike.congr_fun (right s n) v
    rw [Module.End.mul_apply, mem_ker.mp hv, map_zero, LinearMap.sub_apply, Module.End.one_apply] at h
    rw [normOp, LinearMap.add_apply, ih, sub_eq_zero.mp h.symm, Nat.cast_succ, add_smul, one_smul]

lemma diff (n : ℕ) (v : V) :
    (n : E) • v - normOp s n v ∈ range (s - 1) := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    have h : (s ^ n) v - v ∈ range (s - 1) := by
      exact ⟨normOp s n v, DFunLike.congr_fun (left s n) v⟩
    rw [normOp, LinearMap.add_apply, Nat.cast_succ, add_smul, one_smul]
    convert (range (s - 1)).sub_mem ih h using 1
    abel

lemma splitNorm (m : ℕ) (hs : s ^ m = 1) (hm : (m : E) ≠ 0) :
    IsCompl (ker (s - 1)) (range (s - 1)) ∧
    ker (s - 1) = range (normOp s m) ∧ ker (normOp s m) = range (s - 1) := by
  have a : range (normOp s m) ≤ ker (s - 1) :=
    range_le_ker_iff.mpr ((left s m).trans (sub_eq_zero.mpr hs))
  have b : range (s - 1) ≤ ker (normOp s m) :=
    range_le_ker_iff.mpr ((right s m).trans (sub_eq_zero.mpr hs))
  have cancel (P : Submodule E V) (x : V) (h : (m : E) • x ∈ P) : x ∈ P := by
    simpa [smul_smul, hm] using P.smul_mem (m : E)⁻¹ h
  refine ⟨⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩, le_antisymm ?_ a,
    le_antisymm ?_ b⟩
  · intro x hx hy
    have h := mem_ker.mp (b hy)
    rw [fixed s m x hx] at h
    exact (smul_eq_zero.mp h).resolve_left hm
  · intro x _
    apply cancel
    exact Submodule.mem_sup.mpr ⟨_, a (mem_range_self (normOp s m) x), _, diff s m x,
      add_sub_cancel _ _⟩
  · intro x hx
    exact cancel _ x ⟨x, fixed s m x hx⟩
  · intro x hx
    apply cancel
    simpa [mem_ker.mp hx] using diff s m x

end OMA.Aux_mo_368016

open OMA.S_mo_368016 OMA.Aux_mo_368016

theorem OMA.solution : type_of% @OMA.S_mo_368016.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E V _ _ _ s m hs hm
    have hc := (splitNorm s m hs hm).1
    refine ⟨hc, (Submodule.quotientEquivOfIsCompl _ _ hc.symm).symm.bijective, ?_⟩
    intro F q hF
    have chain : (s - 1) * F = F * normOp s q * (s - 1) := by
      change s * F = F * s ^ q at hF
      rw [mul_assoc, right, mul_sub, mul_one, sub_mul, one_mul, hF]
    refine ⟨chain, ?_⟩
    intro v hv
    constructor
    · apply LinearMap.mem_ker.mpr
      change ((s - 1) * F) v = 0
      rw [chain, Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
    · rw [LinearMap.comp_apply, fixed s q v hv, map_smul]
  · intro E V _ _ _ s m hs
    constructor
    · intro k
      unfold cyclicDiff
      split_ifs with h g
      · omega
      · exact (left s m).trans (sub_eq_zero.mpr hs)
      · exact (right s m).trans (sub_eq_zero.mpr hs)
      · omega
    · intro hm k hk
      unfold cyclicDiff
      split_ifs with h g
      · omega
      · exact (splitNorm s m hs hm).2.1
      · exact (splitNorm s m hs hm).2.2
      · omega
  · intro E V _ _ _ _ m hm
    have hn : normOp (1 : V →ₗ[E] V) m = 0 := by
      ext v
      rw [fixed _ m v (by simp), hm, zero_smul, LinearMap.zero_apply]
    have hd (k : ℕ) : cyclicDiff (1 : V →ₗ[E] V) m k = 0 := by
      simp [cyclicDiff, hn]
    refine ⟨hd, ?_⟩
    intro k _
    rw [hd, hd, LinearMap.range_zero, LinearMap.ker_zero]
    exact bot_lt_top
