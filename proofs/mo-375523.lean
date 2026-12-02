import OMAStatements.S_mo_375523
import Mathlib

namespace OMA.W235b

lemma alg (a b c p q r : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (E1 : r * a = p * q) (E2 : q * b = p * r) (E3 : p * c = q * r)
    (D1 : b * a - p ^ 2 = c * a - q ^ 2) (D2 : a * b - p ^ 2 = c * b - r ^ 2)
    (hd : a * b * c + 2 * p * q * r - a * r ^ 2 - b * q ^ 2 - c * p ^ 2 = 1) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ a = 1 ∧ b = 1 ∧ c = 1 := by
  have h1 : a * b * c - p * q * r = 1 := by
    have : a * r ^ 2 = p * q * r := by linear_combination r * E1
    have : b * q ^ 2 = p * q * r := by linear_combination q * E2
    have : c * p ^ 2 = p * q * r := by linear_combination p * E3
    linarith
  have h2 : (p * q * r) * (a * b * c - p * q * r) = 0 := by
    have : (r * a) * (q * b) * (p * c) = (p * q) * (p * r) * (q * r) := by rw [E1, E2, E3]
    linear_combination this
  rw [h1, mul_one] at h2
  have hpqr : p = 0 ∧ q = 0 ∧ r = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · subst h
        have : r = 0 := by
          have : r * a = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · exact h
          · linarith
        subst this
        have : q * b = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact ⟨rfl, h, rfl⟩
        · linarith
      · subst h
        have : r = 0 := by
          have : r * a = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · exact h
          · linarith
        subst this
        have : p * c = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact ⟨h, rfl, rfl⟩
        · linarith
    · subst h
      have : q * b = 0 := by linarith
      have hq : q = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · linarith
      subst hq
      have : p * c = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact ⟨h, rfl, rfl⟩
      · linarith
  obtain ⟨rfl, rfl, rfl⟩ := hpqr
  have hbc : b = c := by
    have : (b - c) * a = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hac : a = c := by
    have : (a - c) * b = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  subst hbc; subst hac
  have : a ^ 3 = 1 := by linarith
  have ha1 : a = 1 := by
    rwa [pow_eq_one_iff_of_nonneg ha.le (by norm_num)] at this
  exact ⟨rfl, rfl, rfl, ha1, ha1, ha1⟩


open OMA.S_mo_375523
open scoped InnerProductSpace

noncomputable abbrev ee (i : Fin 3) : E := EuclideanSpace.single i 1

lemma inner_ee (i j : Fin 3) : ⟪ee i, ee j⟫_ℝ = if i = j then 1 else 0 := by
  simp [ee, EuclideanSpace.inner_single_left]

lemma gram (N : E →ₗ[ℝ] E) (i j : Fin 3) :
    ⟪N (ee i), N (ee j)⟫_ℝ =
      ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis N).transpose *
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis N) i j := by
  simp [Matrix.mul_apply, LinearMap.toMatrix_apply, PiLp.inner_apply, ee, mul_comm]


lemma ee_ne (i : Fin 3) : ee i ≠ 0 := by
  intro h
  have := congrArg (fun w : E => w i) h
  simp [ee] at this

lemma expand (u : E) : u = ∑ i, u i • ee i := by
  ext j
  simp [ee, Fin.sum_univ_three]
  fin_cases j <;> simp

lemma eqn (A B : E ≃ₗ[ℝ] E) (c : ℝ) (i j k : Fin 3)
    (h : ∀ u v : E, directionForm A.symm (B (ee i)) u v = c * directionForm B.symm (B (ee i)) u v) :
    ⟪A.symm (B (ee j)), A.symm (B (ee k))⟫_ℝ - ⟪A.symm (B (ee i)), A.symm (B (ee j))⟫_ℝ *
      ⟪A.symm (B (ee i)), A.symm (B (ee k))⟫_ℝ / ⟪A.symm (B (ee i)), A.symm (B (ee i))⟫_ℝ =
    c * ((if j = k then 1 else 0) - (if i = j then 1 else 0) * (if i = k then 1 else 0) / 1) := by
  have := h (B (ee j)) (B (ee k))
  simp only [directionForm, LinearEquiv.symm_apply_apply, inner_ee, if_true] at this
  exact this

end OMA.W235b

open OMA.W235b OMA.S_mo_375523 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_375523.main := by
  intro A B hA hB
  constructor
  · intro h
    have hpos : ∀ i, 0 < ⟪A.symm (B (ee i)), A.symm (B (ee i))⟫_ℝ := by
      intro i
      rw [real_inner_self_pos]
      simpa using ee_ne i
    have hcomm : ∀ i j, ⟪A.symm (B (ee i)), A.symm (B (ee j))⟫_ℝ =
        ⟪A.symm (B (ee j)), A.symm (B (ee i))⟫_ℝ := fun i j => real_inner_comm _ _
    obtain ⟨c0, -, h0⟩ := h (B (ee 0)) (by simpa using ee_ne 0)
    obtain ⟨c1, -, h1⟩ := h (B (ee 1)) (by simpa using ee_ne 1)
    obtain ⟨c2, -, h2⟩ := h (B (ee 2)) (by simpa using ee_ne 2)
    have e012 := eqn A B c0 0 1 2 h0
    have e011 := eqn A B c0 0 1 1 h0
    have e022 := eqn A B c0 0 2 2 h0
    have e102 := eqn A B c1 1 0 2 h1
    have e100 := eqn A B c1 1 0 0 h1
    have e122 := eqn A B c1 1 2 2 h1
    have e201 := eqn A B c2 2 0 1 h2
    simp at e012 e011 e022 e102 e100 e122 e201
    simp only [← real_inner_self_eq_norm_sq] at e012 e011 e022 e102 e100 e122 e201
    set N : E →ₗ[ℝ] E := (A.symm : E →ₗ[ℝ] E) ∘ₗ (B : E →ₗ[ℝ] E) with hN
    have hdetN : LinearMap.det N = 1 := by
      rw [hN, LinearMap.det_comp, ← LinearEquiv.coe_det, ← LinearEquiv.coe_det,
        LinearEquiv.det_symm]
      simp [hA, hB]
    set M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis N with hM
    have hdet : (M.transpose * M).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_transpose, hM, LinearMap.det_toMatrix, hdetN, mul_one]
    rw [Matrix.det_fin_three] at hdet
    simp only [hM, ← gram] at hdet
    simp only [hN, LinearMap.comp_apply, LinearEquiv.coe_coe] at hdet
    set a := ⟪A.symm (B (ee 0)), A.symm (B (ee 0))⟫_ℝ with had
    set b := ⟪A.symm (B (ee 1)), A.symm (B (ee 1))⟫_ℝ with hbd
    set cc := ⟪A.symm (B (ee 2)), A.symm (B (ee 2))⟫_ℝ with hccd
    set p := ⟪A.symm (B (ee 0)), A.symm (B (ee 1))⟫_ℝ with hpd
    set q := ⟪A.symm (B (ee 0)), A.symm (B (ee 2))⟫_ℝ with hqd
    set r := ⟪A.symm (B (ee 1)), A.symm (B (ee 2))⟫_ℝ with hrd
    have s10 : ⟪A.symm (B (ee 1)), A.symm (B (ee 0))⟫_ℝ = p := hcomm 1 0
    have s20 : ⟪A.symm (B (ee 2)), A.symm (B (ee 0))⟫_ℝ = q := hcomm 2 0
    have s21 : ⟪A.symm (B (ee 2)), A.symm (B (ee 1))⟫_ℝ = r := hcomm 2 1
    rw [s10, s20, s21] at hdet
    rw [s10] at e102 e100
    rw [s20, s21] at e201
    have ha := hpos 0
    have hb := hpos 1
    have hc := hpos 2
    have E1 : r * a = p * q := by
      rw [sub_eq_zero, eq_div_iff ha.ne'] at e012; exact e012
    have E2 : q * b = p * r := by
      rw [sub_eq_zero, eq_div_iff hb.ne'] at e102; exact e102
    have E3 : p * cc = q * r := by
      rw [sub_eq_zero, eq_div_iff hc.ne'] at e201; exact e201
    have D1 : b * a - p ^ 2 = cc * a - q ^ 2 := by
      have k : (b - p * p / a) * a = (cc - q * q / a) * a := by rw [e011, e022]
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ ha.ne'] at k
      linarith
    have D2 : a * b - p ^ 2 = cc * b - r ^ 2 := by
      have k : (a - p * p / b) * b = (cc - r * r / b) * b := by rw [e100, e122]
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at k
      linarith
    have hd : a * b * cc + 2 * p * q * r - a * r ^ 2 - b * q ^ 2 - cc * p ^ 2 = 1 := by
      linarith
    obtain ⟨hp0, hq0, hr0, ha1, hb1, hc1⟩ := alg a b cc p q r ha hb hc E1 E2 E3 D1 D2 hd
    rw [hpd] at hp0; rw [hqd] at hq0; rw [hrd] at hr0
    rw [had] at ha1; rw [hbd] at hb1; rw [hccd] at hc1
    have hG : ∀ i j, ⟪A.symm (B (ee i)), A.symm (B (ee j))⟫_ℝ = ⟪ee i, ee j⟫_ℝ := by
      intro i j
      rw [inner_ee]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first | assumption | (rw [real_inner_comm]; assumption)
    intro u v
    rw [expand u, expand v]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hG]
  · intro hO
    have hO' : ∀ u v : E, ⟪A.symm u, A.symm v⟫_ℝ = ⟪B.symm u, B.symm v⟫_ℝ := by
      intro u v
      have := hO (B.symm u) (B.symm v)
      simpa using this
    intro x _
    refine ⟨1, one_pos, fun u v => ?_⟩
    simp only [directionForm, hO', one_mul]
