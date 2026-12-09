import OMAStatements.S_mo_476796
import Mathlib

-- Problem: mo-476796
-- Upstream: https://mathoverflow.net/questions/476796
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux476796

open OMA.S_mo_476796

def mat : Generator → Matrix (Fin 3) (Fin 3) ℚ
  | .e => !![0,0,0;0,0,1;0,0,0]
  | .f => !![0,0,0;0,0,0;0,1,0]
  | .k => !![1,0,0;0,3,0;0,0,1/3]
  | .kinv => !![1,0,0;0,1/3,0;0,0,3]

noncomputable def phi : QuantumGroup →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ mat, by
    intro a b h
    cases h <;>
      (simp only [freeGen, map_mul, map_one, map_sub, map_smul, map_nsmul,
        FreeAlgebra.lift_ι_apply, mat]
       ext i j
       fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.vecHead,
          Matrix.vecTail] <;> norm_num)⟩

theorem phi_gen (g : Generator) : phi (gen g) = mat g := by
  simp [phi, gen, freeGen]

theorem hKL : gen .k * gen .kinv = 1 := by
  have := RingQuot.mkAlgHom_rel ℚ Relations.k_kinv
  simpa [gen, map_mul] using this

theorem hLK : gen .kinv * gen .k = 1 := by
  have := RingQuot.mkAlgHom_rel ℚ Relations.kinv_k
  simpa [gen, map_mul] using this

theorem hKE : gen .k * gen .e = (9 : ℚ) • (gen .e * gen .k) := by
  have := RingQuot.mkAlgHom_rel ℚ Relations.k_e
  simp only [map_mul, map_nsmul] at this
  simp only [gen]
  rw [this]
  module

theorem hKF : gen .k * gen .f = (1 / 9 : ℚ) • (gen .f * gen .k) := by
  have := RingQuot.mkAlgHom_rel ℚ Relations.k_f
  simpa only [gen, map_mul, map_smul] using this

theorem hEF : gen .e * gen .f = gen .f * gen .e + (3 / 8 : ℚ) • (gen .k - gen .kinv) := by
  have := RingQuot.mkAlgHom_rel ℚ Relations.e_f
  simp only [map_mul, map_smul, map_sub] at this
  simp only [gen]
  rw [← this]
  abel

theorem hLE : gen .kinv * gen .e = (1 / 9 : ℚ) • (gen .e * gen .kinv) := by
  have h : gen .kinv * (gen .k * gen .e) * gen .kinv
      = gen .kinv * ((9 : ℚ) • (gen .e * gen .k)) * gen .kinv := by rw [hKE]
  have h1 : gen .kinv * (gen .k * gen .e) * gen .kinv = gen .e * gen .kinv := by
    rw [← mul_assoc, hLK, one_mul]
  have h2 : gen .kinv * ((9 : ℚ) • (gen .e * gen .k)) * gen .kinv
      = (9 : ℚ) • (gen .kinv * gen .e) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, hKL, mul_one]
  rw [h1, h2] at h
  rw [h, smul_smul]; norm_num

theorem hLF : gen .kinv * gen .f = (9 : ℚ) • (gen .f * gen .kinv) := by
  have h : gen .kinv * (gen .k * gen .f) * gen .kinv
      = gen .kinv * ((1 / 9 : ℚ) • (gen .f * gen .k)) * gen .kinv := by rw [hKF]
  have h1 : gen .kinv * (gen .k * gen .f) * gen .kinv = gen .f * gen .kinv := by
    rw [← mul_assoc, hLK, one_mul]
  have h2 : gen .kinv * ((1 / 9 : ℚ) • (gen .f * gen .k)) * gen .kinv
      = (1 / 9 : ℚ) • (gen .kinv * gen .f) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, hKL, mul_one]
  rw [h1, h2] at h
  rw [h, smul_smul]; norm_num

theorem aKL (x : QuantumGroup) : gen .k * (gen .kinv * x) = x := by
  rw [← mul_assoc, hKL, one_mul]
theorem aLK (x : QuantumGroup) : gen .kinv * (gen .k * x) = x := by
  rw [← mul_assoc, hLK, one_mul]
theorem aKE (x : QuantumGroup) : gen .k * (gen .e * x) = (9 : ℚ) • (gen .e * (gen .k * x)) := by
  rw [← mul_assoc, hKE, smul_mul_assoc, mul_assoc]
theorem aKF (x : QuantumGroup) :
    gen .k * (gen .f * x) = (1 / 9 : ℚ) • (gen .f * (gen .k * x)) := by
  rw [← mul_assoc, hKF, smul_mul_assoc, mul_assoc]
theorem aLE (x : QuantumGroup) :
    gen .kinv * (gen .e * x) = (1 / 9 : ℚ) • (gen .e * (gen .kinv * x)) := by
  rw [← mul_assoc, hLE, smul_mul_assoc, mul_assoc]
theorem aLF (x : QuantumGroup) :
    gen .kinv * (gen .f * x) = (9 : ℚ) • (gen .f * (gen .kinv * x)) := by
  rw [← mul_assoc, hLF, smul_mul_assoc, mul_assoc]
theorem aEF (x : QuantumGroup) : gen .e * (gen .f * x)
    = gen .f * (gen .e * x) + (3 / 8 : ℚ) • (gen .k * x - gen .kinv * x) := by
  rw [← mul_assoc, hEF, add_mul, smul_mul_assoc, sub_mul, mul_assoc]

noncomputable def comb (a b c d : ℚ) : QuantumGroup :=
  a • gen .kinv + b • (gen .e * gen .kinv) + c • gen .f
    + d • (gen .e * gen .f - (1 / 9 : ℚ) • (gen .f * gen .e))

noncomputable def V : Submodule ℚ QuantumGroup where
  carrier := {x | ∃ a b c d : ℚ, x = comb a b c d}
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a', b', c', d', rfl⟩
    exact ⟨a + a', b + b', c + c', d + d', by simp only [comb]; module⟩
  zero_mem' := ⟨0, 0, 0, 0, by simp [comb]⟩
  smul_mem' := by
    rintro r _ ⟨a, b, c, d, rfl⟩
    exact ⟨r * a, r * b, r * c, r * d, by simp only [comb]; module⟩

theorem V_stable (g : Generator) (x : QuantumGroup) (hx : x ∈ V) : adj g x ∈ V := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  cases g
  case' e => refine ⟨0, (8 / 9) * a - (10 / 27) * d, 0, c, ?_⟩
  case' f => refine ⟨0, 0, -8 * a + (10 / 3) * d, -9 * b, ?_⟩
  case' k => refine ⟨a, 9 * b, (1 / 9) * c, d, ?_⟩
  case' kinv => refine ⟨a, (1 / 9) * b, 9 * c, d, ?_⟩
  all_goals
    simp only [adj, comb, mul_assoc, hKL, hLK, hKE, hKF, hLE, hLF, hEF, aKE, aKF, aLE,
      aLF, aEF, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, smul_add,
      smul_sub, smul_smul, mul_one, one_mul]
    module

theorem cyclic_le : Cyclic ≤ V :=
  sInf_le ⟨⟨1, 0, 0, 0, by simp [comb]⟩, V_stable⟩

theorem V_le_span : V ≤ Submodule.span ℚ
    ({gen .kinv, gen .e * gen .kinv, gen .f,
      gen .e * gen .f - (1 / 9 : ℚ) • (gen .f * gen .e)} : Set QuantumGroup) := by
  rintro _ ⟨a, b, c, d, rfl⟩
  simp only [comb]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem k_notin : gen .k ∉ V := by
  rintro ⟨a, b, c, d, h⟩
  have h' := congrArg phi h
  simp only [comb, map_add, map_smul, map_sub, map_mul, phi_gen, mat] at h'
  have h0 := congrFun (congrFun h' 0) 0
  have h1 := congrFun (congrFun h' 1) 1
  have h2 := congrFun (congrFun h' 2) 2
  simp at h0 h1 h2
  linarith

end OMA.Aux476796

open OMA.S_mo_476796 OMA.Aux476796 in
theorem OMA.solution : type_of% @OMA.S_mo_476796.main := by
  refine ⟨?_, fun h => k_notin (cyclic_le h)⟩
  have hfin : Module.Finite ℚ (Submodule.span ℚ
      ({gen .kinv, gen .e * gen .kinv, gen .f,
        gen .e * gen .f - (1 / 9 : ℚ) • (gen .f * gen .e)} : Set QuantumGroup)) :=
    Module.Finite.span_of_finite ℚ (by simp)
  exact Submodule.finiteDimensional_of_le (cyclic_le.trans V_le_span)
