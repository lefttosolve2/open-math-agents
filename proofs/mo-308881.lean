import OMAStatements.S_mo_308881
import Mathlib

namespace OMA.W308881

open OMA.S_mo_308881


theorem of_mul_inv {n : ℕ} (x : FreeGroup (Fin n)) :
    MonoidAlgebra.of ℚ (FreeGroup (Fin n)) x * MonoidAlgebra.of ℚ (FreeGroup (Fin n)) x⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem of_inv_mul {n : ℕ} (x : FreeGroup (Fin n)) :
    MonoidAlgebra.of ℚ (FreeGroup (Fin n)) x⁻¹ * MonoidAlgebra.of ℚ (FreeGroup (Fin n)) x = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

noncomputable def gen {n : ℕ} (j i : Fin n) : (Matrix (Fin 2) (Fin 2) (QG n))ˣ where
  val := !![MonoidAlgebra.of ℚ (FreeGroup (Fin n)) (FreeGroup.of i), if i = j then 1 else 0; 0, 1]
  inv := !![MonoidAlgebra.of ℚ (FreeGroup (Fin n)) (FreeGroup.of i)⁻¹,
    -(MonoidAlgebra.of ℚ (FreeGroup (Fin n)) (FreeGroup.of i)⁻¹ * (if i = j then 1 else 0)); 0, 1]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, mul_neg, ← mul_assoc, of_mul_inv]
    simp only [one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, neg_add_cancel]
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, of_inv_mul]
    simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, add_neg_cancel]

noncomputable def M {n : ℕ} (j : Fin n) : FreeGroup (Fin n) →* (Matrix (Fin 2) (Fin 2) (QG n))ˣ :=
  FreeGroup.lift (gen j)

theorem shape {n : ℕ} (j : Fin n) (g : FreeGroup (Fin n)) :
    (M j g : Matrix (Fin 2) (Fin 2) (QG n)) 0 0 = MonoidAlgebra.of ℚ (FreeGroup (Fin n)) g ∧
    (M j g : Matrix (Fin 2) (Fin 2) (QG n)) 1 0 = 0 ∧
    (M j g : Matrix (Fin 2) (Fin 2) (QG n)) 1 1 = 1 := by
  induction g using FreeGroup.induction_on with
  | C1 => simp [-MonoidAlgebra.of_apply, map_one]
  | of x => simp [M, gen, -MonoidAlgebra.of_apply]
  | inv_of x _ =>
    simp only [map_inv, M, FreeGroup.lift_apply_of]
    simp [gen, Units.inv_mk, -MonoidAlgebra.of_apply]
  | mul x y hx hy =>
    simp only [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2.1, hx.2.2,
      hy.1, hy.2.1, hy.2.2]
    simp [-MonoidAlgebra.of_apply]

noncomputable def Phi {n : ℕ} (j : Fin n) : QG n →ₐ[ℚ] Matrix (Fin 2) (Fin 2) (QG n) :=
  MonoidAlgebra.lift ℚ (Matrix (Fin 2) (Fin 2) (QG n)) (FreeGroup (Fin n))
    ((Units.coeHom _).comp (M j))

theorem Phi_entries {n : ℕ} (j : Fin n) (a : QG n) :
    Phi j a 0 0 = a ∧ Phi j a 1 0 = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [Phi, MonoidAlgebra.lift_of, MonoidHom.coe_comp, Function.comp_apply,
      Units.coeHom_apply]
    exact ⟨(shape j g).1, (shape j g).2.1⟩
  | add x y hx hy => simp [hx.1, hx.2, hy.1, hy.2]
  | smul r x hx => simp [hx.1, hx.2]

theorem Phi_gen {n : ℕ} (j i : Fin n) :
    Phi j (MonoidAlgebra.of ℚ (FreeGroup (Fin n)) (FreeGroup.of i)) = (gen j i : Matrix _ _ _) := by
  simp [Phi, M]

theorem inj (n : ℕ) : Function.Injective (dMap n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  funext j
  have h := congrArg (fun z => Phi j z 0 1) ha
  simp only [dMap, Fintype.linearCombination_apply, map_sum, map_zero, Matrix.zero_apply,
    Matrix.sum_apply, smul_eq_mul, map_mul, map_sub, map_one, Phi_gen] at h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Phi_entries, gen] at h
  simpa using h

theorem range_mem (n : ℕ) (g : FreeGroup (Fin n)) :
    MonoidAlgebra.of ℚ (FreeGroup (Fin n)) g - 1 ∈ LinearMap.range (dMap n) := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one, sub_self]; exact zero_mem _
  | of x =>
    refine ⟨Pi.single x 1, ?_⟩
    simp [dMap, Fintype.linearCombination_apply_single]
  | inv_of x hx =>
    have := (LinearMap.range (dMap n)).smul_mem
      (-(MonoidAlgebra.of ℚ (FreeGroup (Fin n)) (FreeGroup.of x)⁻¹)) hx
    convert this using 1
    rw [smul_eq_mul, mul_sub, neg_mul, of_inv_mul]
    noncomm_ring
  | mul x y hx hy =>
    have := (LinearMap.range (dMap n)).smul_mem (MonoidAlgebra.of ℚ (FreeGroup (Fin n)) x) hy
    convert add_mem this hx using 1
    rw [smul_eq_mul, map_mul]
    noncomm_ring

theorem exact (n : ℕ) : Function.Exact (dMap n) (aug n) := by
  intro y
  constructor
  · intro hy
    have key : ∀ z : QG n, z - algebraMap ℚ (QG n) (aug n z) ∈ LinearMap.range (dMap n) := by
      intro z
      induction z using MonoidAlgebra.induction_on with
      | of g =>
        simpa only [aug, MonoidAlgebra.lift_of, MonoidHom.one_apply, map_one] using range_mem n g
      | add x y hx hy =>
        convert add_mem hx hy using 1
        rw [map_add, map_add]
        noncomm_ring
      | smul r x hx =>
        have := (LinearMap.range (dMap n)).smul_mem (algebraMap ℚ (QG n) r) hx
        convert this using 1
        rw [smul_eq_mul, map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
        noncomm_ring
    have := key y
    rwa [hy, map_zero, sub_zero] at this
  · rintro ⟨a, rfl⟩
    simp [dMap, Fintype.linearCombination_apply, aug]

end OMA.W308881

theorem OMA.solution : type_of% @OMA.S_mo_308881.main := by
  intro n
  refine ⟨OMA.W308881.inj n, OMA.W308881.exact n, ?_⟩
  intro q
  exact ⟨algebraMap ℚ _ q, (OMA.S_mo_308881.aug n).commutes q⟩

