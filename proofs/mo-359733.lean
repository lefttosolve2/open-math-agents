import OMAStatements.S_mo_359733
import Mathlib

open OMA.S_mo_359733

theorem xg_359733 (g : T) : T.x * g = T.x := by cases g <;> rfl
theorem yg_359733 (g : T) : T.y * g = T.y := by cases g <;> rfl
theorem gx_359733 (g : T) : g * T.x = T.y ↔ g = T.y := by cases g <;> decide
theorem gy_359733 (g : T) : g * T.y = T.x ↔ g = T.x := by cases g <;> decide

theorem esingle_359733 (K : Type) [Field K] (g : T) (c : K) :
    (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * MonoidAlgebra.single g c =
      c • (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) := by
  simp only [MonoidAlgebra.of_apply, sub_mul, MonoidAlgebra.single_mul_single, xg_359733,
    yg_359733, one_mul, smul_sub, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem ee_359733 (K : Type) [Field K] :
    (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) *
      (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0 := by
  have h1 := esingle_359733 K T.x 1
  have h2 := esingle_359733 K T.y 1
  rw [← MonoidAlgebra.of_apply] at h1 h2
  rw [mul_sub, h1, h2]
  simp

theorem ne_359733 (K : Type) [Field K] :
    MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 := by
  intro h
  have := congrArg (fun f : MonoidAlgebra K T => f.coeff T.x) h
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_apply] at this

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  have hzero : ∀ a : MonoidAlgebra K T,
      (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
        (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0 := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [mul_add, add_mul, hf, hg, add_zero]
    | single g c => rw [esingle_359733, smul_mul_assoc, ee_359733, smul_zero]
  refine ⟨?_, hzero, ne_359733 K, ?_⟩
  · apply le_antisymm _ bot_le
    intro z hz
    rw [Subalgebra.mem_center_iff] at hz
    have h1 := congrArg (fun f : MonoidAlgebra K T => f.coeff T.y) (hz (MonoidAlgebra.of K T T.x))
    have h2 := congrArg (fun f : MonoidAlgebra K T => f.coeff T.x) (hz (MonoidAlgebra.of K T T.y))
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mul_apply, MonoidAlgebra.coeff_single] at h1 h2
    rw [Finsupp.sum_single_index (by simp)] at h1 h2
    simp only [Finsupp.sum_single_index, mul_zero, ite_self, mul_one, gx_359733,
      gy_359733] at h1 h2
    rw [Finsupp.sum_ite_self_eq'] at h1 h2
    have hy : z.coeff T.y = 0 := by
      rw [← h1]
      simp [xg_359733]
    have hx : z.coeff T.x = 0 := by
      rw [← h2]
      simp [yg_359733]
    rw [Algebra.mem_bot]
    refine ⟨z.coeff T.one, ?_⟩
    apply MonoidAlgebra.ext
    ext g
    have h1T : (1 : T) = T.one := rfl
    cases g
    · simp [MonoidAlgebra.coe_algebraMap, h1T]
    · simp [MonoidAlgebra.coe_algebraMap, h1T, hx]
    · simp [MonoidAlgebra.coe_algebraMap, h1T, hy]
  · intro h
    obtain ⟨b, hb⟩ := h (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y)
    exact ne_359733 K (hb.trans (hzero b))
