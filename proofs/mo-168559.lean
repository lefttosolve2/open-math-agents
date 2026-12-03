import OMAStatements.S_mo_168559
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Int.Basic

private def r0 : Equiv.Perm ℤ := Equiv.neg ℤ

private def r1 : Equiv.Perm ℤ where
  toFun n := 1 - n
  invFun n := 1 - n
  left_inv n := sub_sub_cancel 1 n
  right_inv n := sub_sub_cancel 1 n

private lemma r0_sq : r0 ^ 2 = 1 := by
  ext n; simp [pow_two, r0]

private lemma r1_sq : r1 ^ 2 = 1 := by
  ext n; simp [pow_two, r1]

private def φ : FreeGroup (Fin 2) →* Equiv.Perm ℤ :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then r0 else r1)

private lemma φ_comp_α (w : FreeGroup (Fin 2)) : φ (OMA.S_mo_168559.α w) = 1 := by
  have hcomp : φ.comp OMA.S_mo_168559.α = 1 := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, OMA.S_mo_168559.α,
      FreeGroup.lift_apply_of, map_pow, φ]
    match i with
    | ⟨0, _⟩ => exact r0_sq
    | ⟨1, _⟩ => exact r1_sq
  exact congrFun (congrArg DFunLike.coe hcomp) w

private lemma φ_ab (n : ℤ) : φ OMA.S_mo_168559.ab n = n - 1 := by
  have h0 : φ OMA.S_mo_168559.ab = r0 * r1 := by
    simp only [OMA.S_mo_168559.ab, map_mul, φ, FreeGroup.lift_apply_of]
    rfl
  rw [h0, Equiv.Perm.mul_apply]
  change -(1 - n) = n - 1
  omega

private lemma φ_ab_pow (k : ℕ) (n : ℤ) : (φ OMA.S_mo_168559.ab ^ k) n = n - (k : ℤ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, φ_ab]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  have hpart1 : ∀ j k : ℕ, j ≠ k → (OMA.S_mo_168559.ab ^ j)⁻¹ * OMA.S_mo_168559.ab ^ k ∉
      OMA.S_mo_168559.α.range := by
    rintro j k hjk ⟨w, hw⟩
    have h1 := congrArg φ hw
    rw [φ_comp_α, map_mul, map_inv, map_pow, map_pow] at h1
    have h2 : (φ OMA.S_mo_168559.ab ^ j) = (φ OMA.S_mo_168559.ab ^ k) :=
      inv_mul_eq_one.mp h1.symm
    have h0 := congrFun (congrArg DFunLike.coe h2) 0
    rw [φ_ab_pow, φ_ab_pow] at h0
    omega
  refine ⟨hpart1, ?_⟩
  have hinj : Function.Injective
      (fun k : ℕ => (QuotientGroup.mk (OMA.S_mo_168559.ab ^ k) :
        FreeGroup (Fin 2) ⧸ OMA.S_mo_168559.α.range)) := by
    intro j k hEq
    by_contra hne
    have hmem : (OMA.S_mo_168559.ab ^ j)⁻¹ * OMA.S_mo_168559.ab ^ k ∈
        OMA.S_mo_168559.α.range := QuotientGroup.eq.mp hEq
    exact hpart1 j k hne hmem
  haveI : Infinite (FreeGroup (Fin 2) ⧸ OMA.S_mo_168559.α.range) :=
    Infinite.of_injective _ hinj
  exact Nat.card_eq_zero_of_infinite
