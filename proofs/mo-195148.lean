import OMAStatements.S_mo_195148
import Mathlib

namespace W256C
open Polynomial

theorem unit_sq (T : ℤ_[3]) : ‖(1 + T ^ 2 : ℤ_[3])‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) ?_
  by_contra hlt
  push Not at hlt
  have hm : (1 + T ^ 2 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] := PadicInt.mem_nonunits.mpr hlt
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  simp only [map_add, map_one, map_pow] at hm
  have : ∀ s : ZMod 3, 1 + s ^ 2 ≠ 0 := by decide
  exact this _ hm

theorem key_norm (x y : ℚ_[3]) : ‖x ^ 2 + y ^ 2‖ = max ‖x‖ ‖y‖ ^ 2 := by
  wlog h : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [add_comm, max_comm]; exact this y x (le_of_not_ge h)
  by_cases hx : x = 0
  · subst hx; have : y = 0 := by simpa using h
    subst this; simp
  have ht : ‖y / x‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  let T : ℤ_[3] := ⟨y / x, ht⟩
  have hT := unit_sq T
  have e : x ^ 2 + y ^ 2 = x ^ 2 * ((1 + T ^ 2 : ℤ_[3]) : ℚ_[3]) := by
    rw [PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_pow]
    show _ = x ^ 2 * (1 + (y / x) ^ 2)
    field_simp
  rw [e, norm_mul, PadicInt.norm_def.symm, hT, max_eq_left h, norm_pow, mul_one]

theorem not_third (x y : ℚ_[3]) : 3 * (x ^ 2 + y ^ 2) ≠ 1 := by
  intro h
  have h1 := congrArg norm h
  rw [norm_mul, key_norm] at h1
  have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
    have := Padic.norm_p (p := 3); simpa using this
  rw [h3, norm_one] at h1
  rcases le_total ‖y‖ ‖x‖ with hle | hle
  · rw [max_eq_left hle] at h1
    have hx : x ≠ 0 := by
      rintro rfl; simp at h1
    rw [Padic.norm_eq_zpow_neg_valuation hx] at h1
    push_cast at h1
    have hw : ((3:ℝ) ^ (-x.valuation)) ^ (2:ℕ) = 3 := by
      have := h1; field_simp at this; linarith
    rw [← zpow_natCast, ← zpow_mul] at hw
    have := zpow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num)
      (hw.trans (zpow_one (3:ℝ)).symm)
    push_cast at this
    omega
  · rw [max_eq_right hle] at h1
    have hy : y ≠ 0 := by
      rintro rfl; simp at h1
    rw [Padic.norm_eq_zpow_neg_valuation hy] at h1
    push_cast at h1
    have hw : ((3:ℝ) ^ (-y.valuation)) ^ (2:ℕ) = 3 := by
      have := h1; field_simp at this; linarith
    rw [← zpow_natCast, ← zpow_mul] at hw
    have := zpow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num)
      (hw.trans (zpow_one (3:ℝ)).symm)
    push_cast at this
    omega


noncomputable def fq : ℚ_[3][X] := X ^ 2 + 1

theorem fq_irr : Irreducible fq := by
  have hd : fq.natDegree = 2 := by unfold fq; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
  intro x hx
  simp only [fq, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
  have := key_norm x 1
  rw [one_pow, hx, norm_zero, norm_one] at this
  have h2 : (0:ℝ) < max ‖x‖ 1 ^ 2 := by positivity
  linarith

instance fq_fact : Fact (Irreducible fq) := ⟨fq_irr⟩

abbrev EE := AdjoinRoot fq

theorem root_sq : AdjoinRoot.root fq ^ 2 = -1 := by
  have h : AdjoinRoot.mk fq (X ^ 2 + 1 : ℚ_[3][X]) = 0 := AdjoinRoot.mk_self
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  linear_combination h

theorem decomp (u : EE) : ∃ x y : ℚ_[3], u = algebraMap ℚ_[3] EE x +
    algebraMap ℚ_[3] EE y * AdjoinRoot.root fq := by
  induction u using AdjoinRoot.induction_on with
  | ih g =>
  induction g using Polynomial.induction_on with
  | C a => exact ⟨a, 0, by simp [AdjoinRoot.mk_C]⟩
  | add p q hp hq =>
    obtain ⟨x1, y1, h1⟩ := hp
    obtain ⟨x2, y2, h2⟩ := hq
    exact ⟨x1 + x2, y1 + y2, by rw [map_add, h1, h2]; simp only [map_add]; ring⟩
  | monomial n a ih =>
    obtain ⟨x1, y1, h1⟩ := ih
    refine ⟨-y1, x1, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, h1, AdjoinRoot.mk_X, map_neg]
    linear_combination (algebraMap ℚ_[3] EE y1) * root_sq

theorem neg_root_aeval : aeval (-AdjoinRoot.root fq) fq = 0 := by
  show aeval (-AdjoinRoot.root fq) (X ^ 2 + 1 : ℚ_[3][X]) = 0
  simp only [map_add, map_pow, aeval_X, map_one]
  rw [neg_sq, root_sq]; ring

noncomputable def phi : EE →ₐ[ℚ_[3]] EE := AdjoinRoot.liftAlgHom fq (Algebra.ofId _ _)
  (-AdjoinRoot.root fq) (by simpa [aeval_def] using neg_root_aeval)

theorem phi_root : phi (AdjoinRoot.root fq) = -AdjoinRoot.root fq := by
  simp [phi]

theorem phi_phi (x : EE) : phi (phi x) = x := by
  have : phi.comp phi = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp [phi_root]
  exact congrArg (fun g => g x) this

noncomputable def sig : EE ≃ₐ[ℚ_[3]] EE :=
  AlgEquiv.ofBijective phi ⟨phi.toRingHom.injective, fun x => ⟨phi x, phi_phi x⟩⟩

theorem sig_root : sig (AdjoinRoot.root fq) = -AdjoinRoot.root fq := phi_root

theorem finrank_EE : Module.finrank ℚ_[3] EE = 2 := by
  rw [(AdjoinRoot.powerBasis fq_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  unfold fq; compute_degree!

end W256C

namespace W256C
open Polynomial

theorem norm_form (u : EE) : ∃ x y : ℚ_[3], sig u * u = algebraMap ℚ_[3] EE (x ^ 2 + y ^ 2) := by
  obtain ⟨x, y, rfl⟩ := decomp u
  refine ⟨x, y, ?_⟩
  simp only [map_add, map_mul, AlgEquiv.commutes, sig_root, map_pow]
  linear_combination (-(algebraMap ℚ_[3] EE y) ^ 2) * root_sq

theorem charz (n : ℕ) (hn : n ≠ 0) : (n : EE) ≠ 0 := by
  have : (n : EE) = algebraMap ℚ_[3] EE (n : ℚ_[3]) := by simp
  rw [this]
  exact (map_ne_zero (algebraMap ℚ_[3] EE)).mpr (by exact_mod_cast hn)

theorem adj_mul (X Y : Matrix (Fin 2) (Fin 2) EE) :
    OMA.S_mo_195148.adjoint sig (X * Y) =
      OMA.S_mo_195148.adjoint sig Y * OMA.S_mo_195148.adjoint sig X := by
  ext i j
  simp [OMA.S_mo_195148.adjoint, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

instance fdEE : FiniteDimensional ℚ_[3] EE := (AdjoinRoot.powerBasis fq_irr.ne_zero).finite

end W256C

open W256C in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195148.main) := by
  intro H
  set r : EE := AdjoinRoot.root fq with hr
  have hr2 : r ^ 2 = -1 := root_sq
  have hsr : sig r = -r := sig_root
  have hs3 : sig (3 : EE) = 3 := map_ofNat _ 3
  let A : Matrix (Fin 2) (Fin 2) EE := !![1 + r, 1; 3, -3 + 3 * r]
  have h9 : ((9 : ℕ) : EE) ≠ 0 := charz 9 (by norm_num)
  have h2 : ((2 : ℕ) : EE) ≠ 0 := charz 2 (by norm_num)
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two_of]
    intro h0; apply h9; push_cast; linear_combination -h0 + 3 * hr2
  have hsig : sig ≠ AlgEquiv.refl := by
    intro h
    have := sig_root
    rw [h] at this
    change r = -r at this
    apply h2; push_cast
    linear_combination (-r) * this + 2 * hr2
  obtain ⟨U, V, -, hUU, -, hVV, hT⟩ := H 3 ℚ_[3] EE finrank_EE sig hsig A hA
  set adj := OMA.S_mo_195148.adjoint sig with hadj
  have hUU' : adj U * U = 1 := mul_eq_one_comm.mp hUU
  have h1 : A.transpose * adj A.transpose * U = U * (A * adj A) := by
    rw [hT, hadj, adj_mul, adj_mul, ← hadj]
    simp only [Matrix.mul_assoc]
    rw [hUU', Matrix.mul_one, ← Matrix.mul_assoc V (adj V), hVV, Matrix.one_mul]
  have e00 := congrFun (congrFun h1 0) 0
  have n00 := congrFun (congrFun hUU' 0) 0
  have e00' : ((1 + r) * (1 - r) + 3 * 3) * U 0 0 + ((1 + r) * 1 + 3 * (-3 - 3 * r)) * U 1 0
      = U 0 0 * ((1 + r) * (1 - r) + 1 * 1) + U 0 1 * (3 * (1 - r) + (-3 + 3 * r) * 1) := by
    convert e00 using 1 <;>
      simp [A, hadj, OMA.S_mo_195148.adjoint, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hsr, hs3] <;> ring
  have n00' : sig (U 0 0) * U 0 0 + sig (U 1 0) * U 1 0 = 1 := by
    convert n00 using 1
    · simp [hadj, OMA.S_mo_195148.adjoint, Matrix.mul_apply, Fin.sum_univ_two]
    · simp
  have k1 : 8 * U 0 0 = (8 + 8 * r) * U 1 0 := by linear_combination e00'
  have k2 : 8 * sig (U 0 0) = (8 - 8 * r) * sig (U 1 0) := by
    have := congrArg sig k1
    have hs8 : sig (8 : EE) = 8 := map_ofNat _ 8
    simpa [map_mul, map_add, hsr, hs8, sub_eq_add_neg] using this
  obtain ⟨x, y, hxy⟩ := norm_form (U 1 0)
  have k3 : (192 : EE) * algebraMap ℚ_[3] EE (x ^ 2 + y ^ 2) = 64 := by
    rw [← hxy]
    linear_combination 64 * n00' - (8 * sig (U 0 0)) * k1 -
      ((8 + 8 * r) * U 1 0) * k2 + (64 * sig (U 1 0) * U 1 0) * hr2
  have k4 : algebraMap ℚ_[3] EE (192 * (x ^ 2 + y ^ 2)) = algebraMap ℚ_[3] EE 64 := by
    rw [map_mul, map_ofNat (algebraMap ℚ_[3] EE) 192, map_ofNat (algebraMap ℚ_[3] EE) 64]
    exact k3
  have k5 := (algebraMap ℚ_[3] EE).injective k4
  exact not_third x y (by linear_combination k5 / 64)
