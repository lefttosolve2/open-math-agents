import OMAStatements.S_mo_234486
import Mathlib

-- Problem: mo-234486
-- Upstream: https://mathoverflow.net/questions/234486
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_234486 Matrix
namespace OMA.Aux_mo_234486

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

lemma twist (f : A →ₗ[K] K) (hf : ∀ X Y, f (lieBr X Y) = 0)
    (h : 1 + f 1 ≠ 0) :
    (∀ X Y, lieBr (centralTwist f X) (centralTwist f Y) = centralTwist f (lieBr X Y)) ∧
    (∀ X, centralTwist (-(1 + f 1)⁻¹ • f) (centralTwist f X) = X ∧
      centralTwist f (centralTwist (-(1 + f 1)⁻¹ • f) X) = X) ∧
    Function.Bijective (centralTwist f) := by
  have inv : ∀ X, centralTwist (-(1 + f 1)⁻¹ • f) (centralTwist f X) = X ∧
      centralTwist f (centralTwist (-(1 + f 1)⁻¹ • f) X) = X := by
    intro X
    simp only [centralTwist, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul,
      add_assoc, ← add_smul]
    have aux : ∀ a : K, a = 0 → a • (1 : A) = 0 := fun a ha => by rw [ha, zero_smul]
    constructor <;> apply add_eq_left.mpr <;> apply aux <;> field_simp <;> ring
  refine ⟨?_, inv, Function.bijective_iff_has_inverse.mpr
    ⟨_, fun x => (inv x).1, fun x => (inv x).2⟩⟩
  intro X Y
  simp only [centralTwist, hf, zero_smul, add_zero]
  simp only [lieBr, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_smul, mul_comm (f X) (f Y)]
  abel

end OMA.Aux_mo_234486
open OMA.Aux_mo_234486

theorem OMA.solution : type_of% @OMA.S_mo_234486.main := by
  constructor
  · intro K A _ _ _ _
    refine ⟨?_, ?_, twist, ?_, ?_, ?_⟩
    · intro U V uv vu
      have cancel (X : A) : V * (U * X) = X := by rw [← mul_assoc, vu, one_mul]
      have cancel' (X : A) : U * (V * X) = X := by rw [← mul_assoc, uv, one_mul]
      constructor
      · intro X Y
        simp only [lieBr, mul_sub, sub_mul, mul_assoc, cancel]
      · apply Function.bijective_iff_has_inverse.mpr
        exact ⟨fun X => V * X * U, fun X => by simp [mul_assoc, vu, cancel],
          fun X => by simp [mul_assoc, uv, cancel']⟩
    · intro t ht one bij
      refine ⟨fun X Y => by simp [lieBr, ht], neg_bijective.comp bij, ?_⟩
      intro inst
      rw [one]
      have h : (-1 : K) ≠ 1 := by norm_num
      simpa using (FaithfulSMul.algebraMap_injective K A).ne h
    · intro f g X
      simp only [centralTwist, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, add_assoc, ← add_smul]
      congr 2
      ring
    · intro hs f hf
      have z : f = 0 := by
        ext x
        obtain ⟨l, rfl⟩ := hs x
        change f _ = 0
        induction l with
        | nil => simp
        | cons p l ih => simp [hf, ih]
      simp [z, centralTwist]
    · intro s hs
      constructor
      · intro X Y hx hy
        simp [lieBr, hs, hx, hy]
      · intro U V X hu hv hx
        simp [hs, hu, hv, hx, mul_assoc]
  · intro K _ _ n hn
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      let f := c • traceLinearMap (Fin n) K K
      have hf (X Y : Matrix (Fin n) (Fin n) K) : f (lieBr X Y) = 0 := by
        change c * (X * Y - Y * X).trace = 0
        rw [trace_sub, trace_mul_comm, sub_self, mul_zero]
      have h : 1 + f 1 ≠ 0 := by
        change 1 + c * (1 : Matrix (Fin n) (Fin n) K).trace ≠ 0
        simpa [mul_comm] using hc
      refine ⟨(twist f hf h).1, (twist f hf h).2.2, ?_⟩
      constructor
      · intro he
        let i : Fin n := ⟨0, by omega⟩
        have eq := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i)
          (he (single i i 1))
        simpa [traceTwist] using eq
      · rintro rfl X
        simp [traceTwist]
    · refine ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], ?_, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · intro X
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [traceTwist, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
            Matrix.neg_apply, transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply] <;>
          simp
    · intro h3 U V c _ vu he
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      let k : Fin n := ⟨2, by omega⟩
      have hij : i ≠ j := by simp [i, j]
      have hjk : j ≠ k := by simp [j, k]
      have hik : i ≠ k := by simp [i, k]
      have off (a b : Fin n) (hab : a ≠ b) :
          U * single a b 1 * V = -single b a 1 := by
        have e := he (single a b 1)
        rw [traceTwist, trace_mul_cycle, vu, one_mul, trace_single_eq_of_ne a b _ hab,
          mul_zero, zero_smul, add_zero, transpose_single] at e
        exact e.symm
      have eq : U * single i k 1 * V =
          (U * single i j 1 * V) * (U * single j k 1 * V) := by
        have cancel (X : Matrix (Fin n) (Fin n) K) : V * (U * X) = X := by
          rw [← mul_assoc, vu, one_mul]
        simp only [mul_assoc, cancel]
        rw [← mul_assoc (single i j 1), single_mul_single_same, one_mul]
      rw [off i k hik, off i j hij, off j k hjk, neg_mul_neg,
        single_mul_single_of_ne _ _ _ _ hik] at eq
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) K => M k i) eq
