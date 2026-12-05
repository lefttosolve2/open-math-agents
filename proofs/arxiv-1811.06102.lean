import OMAStatements.S_arxiv_1811_06102
import Mathlib
namespace Work
open OMA.S_arxiv_1811_06102
 theorem solve : type_of% @OMA.S_arxiv_1811_06102.main := by
  intro M V _ _ _ j g N hj hN hg
  classical
  let S : Module.End ℤ M := ∑ i ∈ Finset.range N, g ^ i
  let A := averaging j g N
  let R := LinearMap.range (1 - g)
  let C := M ⧸ R
  let q : M →ₗ[ℤ] C := R.mkQ
  have hS : S * (1 - g) = 0 := by
    dsimp [S]
    rw [← neg_sub g 1, mul_neg, geom_sum_mul, hg]
    simp
  have hA (x : M) : A x = (N : ℚ)⁻¹ • j (S x) := rfl
  have hkill : R ≤ LinearMap.ker A := by
    rintro _ ⟨x, rfl⟩
    change A ((1 - g) x) = 0
    rw [hA]
    have h := LinearMap.congr_fun hS x
    change S ((1 - g) x) = 0 at h
    rw [h, map_zero, smul_zero]
  let f : C →ₗ[ℤ] V := R.liftQ A hkill
  have hqg (x : M) : q (g x) = q x := by
    have h : q ((1 - g) x) = 0 := by
      change R.mkQ ((1 - g) x) = 0
      apply LinearMap.mem_ker.mp
      rw [Submodule.ker_mkQ]
      exact ⟨x, rfl⟩
    change q (x - g x) = 0 at h
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hqpow (i : ℕ) (x : M) : q ((g ^ i) x) = q x := by
    induction i with
    | zero => simp
    | succ i ih => simpa [pow_succ', Module.End.mul_apply, hqg] using ih
  have hqS (x : M) : q (S x) = (N : ℤ) • q x := by
    simp [S, LinearMap.sum_apply, map_sum, hqpow]
  have hk : LinearMap.ker f = Submodule.torsion ℤ C := by
    ext c
    induction c using Submodule.Quotient.induction_on with
    | _ x =>
      change A x = 0 ↔ q x ∈ Submodule.torsion ℤ C
      constructor
      · intro hx
        have hs : S x = 0 := by
          apply hj
          rw [map_zero]
          have hn : (N : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          exact (smul_eq_zero.mp ((hA x).symm.trans hx)).resolve_left hn
        have ht : (N : ℤ) • q x = 0 := by rw [← hqS, hs, map_zero]
        rw [Submodule.mem_torsion_iff]
        exact ⟨⟨(N : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hN))⟩, ht⟩
      · intro hx
        rw [Submodule.mem_torsion_iff] at hx
        obtain ⟨a, hx⟩ := hx
        have ha : (a : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
        change (a : ℤ) • q x = 0 at hx
        have hf : (a : ℤ) • f (q x) = 0 := by
          rw [← map_smul, hx, map_zero]
        have hf' : ((a : ℤ) : ℚ) • f (q x) = 0 := by
          simpa only [Int.cast_smul_eq_zsmul] using hf
        have ha' : ((a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ha
        exact (smul_eq_zero.mp hf').resolve_left ha'
  let e := (Submodule.quotEquivOfEq _ _ hk.symm).trans f.quotKerEquivRange
  have hr : LinearMap.range f = LinearMap.range A := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩
      induction c using Submodule.Quotient.induction_on with
      | _ x => exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨q x, rfl⟩
  refine ⟨e.trans (LinearEquiv.ofEq _ _ hr), ?_⟩
  intro x
  rfl
end Work
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06102.main := Work.solve
