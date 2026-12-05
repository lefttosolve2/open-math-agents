import OMAStatements.S_mo_433281
import Mathlib

open CliffordAlgebra

noncomputable section

namespace G5aux433281

def Q0 : QuadraticForm ℚ (ℚ × ℚ) := (QuadraticMap.sq (R := ℚ)).comp (LinearMap.fst ℚ ℚ ℚ)

lemma Q0_apply (v : ℚ × ℚ) : Q0 v = v.1 * v.1 := by
  simp [Q0]

def chi : CliffordAlgebra Q0 →ₐ[ℚ] ℚ :=
  CliffordAlgebra.lift Q0 ⟨LinearMap.fst ℚ ℚ ℚ, fun v => by simp [Q0_apply]⟩

lemma chi_ι (v : ℚ × ℚ) : chi (ι Q0 v) = v.1 := by
  unfold chi
  first | exact lift_ι_apply _ _ _ v | (rw [lift_ι_apply]; rfl) | (erw [lift_ι_apply]; rfl)

def XM : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
def YM : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

def rhoLin : (ℚ × ℚ) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight XM + (LinearMap.snd ℚ ℚ ℚ).smulRight YM

lemma rhoLin_sq (v : ℚ × ℚ) :
    rhoLin v * rhoLin v = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Q0 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoLin, XM, YM, Q0_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply] <;> ring

def rho : CliffordAlgebra Q0 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  CliffordAlgebra.lift Q0 ⟨rhoLin, rhoLin_sq⟩

lemma rho_ι (v : ℚ × ℚ) : rho (ι Q0 v) = rhoLin v := by
  simp [rho]

abbrev ex : CliffordAlgebra Q0 := ι Q0 (1, 0)
abbrev ey : CliffordAlgebra Q0 := ι Q0 (0, 1)

lemma exx : ex * ex = 1 := by
  rw [ex, ι_sq_scalar]; simp [Q0_apply]

lemma eyy : ey * ey = 0 := by
  rw [ey, ι_sq_scalar]; simp [Q0_apply]

lemma eyx : ey * ex = -(ex * ey) := by
  have h := ι_mul_ι_add_swap (Q := Q0) (1, 0) (0, 1)
  have hp : QuadraticMap.polar Q0 (1, 0) (0, 1) = 0 := by
    simp [QuadraticMap.polar, Q0_apply]
  rw [hp, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

def c0 : CliffordAlgebra Q0 := (1 + ex) * ey

lemma ex_c0 : ex * c0 = c0 := by
  unfold c0
  rw [← mul_assoc, mul_add, mul_one, exx, add_comm]

lemma ey_c0 : ey * c0 = 0 := by
  unfold c0
  rw [← mul_assoc, mul_add, mul_one, add_mul, eyy, eyx, neg_mul, mul_assoc, eyy]
  simp

lemma ι_eq (v : ℚ × ℚ) : ι Q0 v = v.1 • ex + v.2 • ey := by
  have : v = v.1 • ((1, 0) : ℚ × ℚ) + v.2 • ((0, 1) : ℚ × ℚ) := by
    ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]

lemma key (a : CliffordAlgebra Q0) : a * c0 = chi a • c0 := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.smul_def]
    rfl
  | ι v =>
    rw [chi_ι, ι_eq, add_mul, smul_mul_assoc, smul_mul_assoc, ex_c0, ey_c0]
    simp
  | mul a b ha hb =>
    rw [mul_assoc, hb, mul_smul_comm, ha, smul_smul, map_mul, mul_comm]
  | add a b ha hb =>
    rw [add_mul, ha, hb, map_add, add_smul]

instance modInst : Module (CliffordAlgebra Q0) ℚ := Module.compHom ℚ (chi : CliffordAlgebra Q0 →+* ℚ)

lemma smul_def' (a : CliffordAlgebra Q0) (t : ℚ) : a • t = chi a * t := rfl

instance towerInst : IsScalarTower ℚ (CliffordAlgebra Q0) ℚ :=
  ⟨fun q a t => by
    rw [smul_def', smul_def', map_smul, smul_mul_assoc]⟩

def phi : ℚ →ₗ[CliffordAlgebra Q0] CliffordAlgebra Q0 where
  toFun t := t • c0
  map_add' s t := add_smul s t c0
  map_smul' a t := by
    change (a • t) • c0 = a * (t • c0)
    rw [smul_def', mul_smul_comm, key, smul_smul, mul_comm]

lemma phi_one : phi 1 = c0 := by
  change (1 : ℚ) • c0 = c0
  simp

theorem contra : ¬ (type_of% @OMA.S_mo_433281.main) := by
  intro h
  obtain ⟨e, he⟩ := h ℚ (ℚ × ℚ) Q0 ℚ
  obtain ⟨f, hf⟩ := e.surjective phi
  have h1 := he ex f 1
  have hx1 : (reverse ex : CliffordAlgebra Q0) = ex := reverse_ι _
  have hsm : ∀ t : ℚ, (ex • t : ℚ) = t := fun t => by
    rw [smul_def', chi_ι]; simp
  have hcomp : f.comp (Algebra.lsmul ℚ ℚ ℚ (reverse ex)) = f := by
    apply LinearMap.ext
    intro t
    rw [hx1]
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe, hsm]
  rw [hcomp, hf, hx1, phi_one] at h1
  have h3 := congrArg rho h1
  unfold c0 at h3
  simp only [map_mul, map_add, map_one, rho_ι] at h3
  have h4 := congrFun (congrFun h3 0) 1
  simp [rhoLin, XM, YM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply] at h4
  norm_num at h4

end G5aux433281

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433281.main) := G5aux433281.contra
