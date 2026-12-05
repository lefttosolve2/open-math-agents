import OMAStatements.S_mo_168559
import Mathlib

/-!
# Infinite-index endomorphism image in FreeGroup (Fin 2) (MathOverflow 168559)

We prove `OMA.S_mo_168559.main` by projecting `FreeGroup (Fin 2)` onto `Equiv.Perm ℤ`
via the two reflections `g₀(z) = -z` and `g₁(z) = 1 - z`. Since `g₀² = g₁² = 1`, the
image `α.range` lies in the kernel, whereas `g₀ * g₁` is translation by `-1`,
separating all powers `(ab)^n` in distinct left cosets.
-/

namespace OMA.P168559

open OMA.S_mo_168559

private def g0 : Equiv.Perm ℤ where
  toFun z := -z
  invFun z := -z
  left_inv z := by ring
  right_inv z := by ring

private def g1 : Equiv.Perm ℤ where
  toFun z := 1 - z
  invFun z := 1 - z
  left_inv z := by ring
  right_inv z := by ring

private lemma g0_sq : g0 ^ 2 = 1 := by
  ext z
  simp [sq, Equiv.Perm.mul_apply, g0]

private lemma g1_sq : g1 ^ 2 = 1 := by
  ext z
  simp [sq, Equiv.Perm.mul_apply, g1]

private noncomputable def Φ : FreeGroup (Fin 2) →* Equiv.Perm ℤ :=
  FreeGroup.lift fun i => if i = 0 then g0 else g1

private lemma Φ_comp_α : Φ.comp α = 1 := by
  apply FreeGroup.lift.symm.injective
  ext i
  fin_cases i
  · simp [Φ, α, g0_sq]
  · simp [Φ, α, g1_sq]

private lemma Φ_ab_pow (n : ℕ) (z : ℤ) : Φ (ab ^ n) z = z - n := by
  have h1 : ∀ w : ℤ, Φ ab w = w - 1 := by
    intro w
    simp [ab, Φ, Equiv.Perm.mul_apply, g0, g1]
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, Equiv.Perm.mul_apply, h1, ih]
    push_cast
    ring

private lemma distinct_cosets (j k : ℕ) (hjk : j ≠ k) :
    (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
  rintro ⟨w, hw⟩
  have hphi : Φ ((ab ^ j)⁻¹ * ab ^ k) = 1 := by
    rw [← hw]
    exact DFunLike.congr_fun Φ_comp_α w
  rw [map_mul, map_inv, inv_mul_eq_one] at hphi
  have h0 : Φ (ab ^ j) 0 = Φ (ab ^ k) 0 := by rw [hphi]
  rw [Φ_ab_pow, Φ_ab_pow] at h0
  exact hjk (by omega)

end OMA.P168559

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  refine ⟨OMA.P168559.distinct_cosets, ?_⟩
  have hinj : Function.Injective
      (fun n : ℕ => QuotientGroup.mk (s := OMA.S_mo_168559.α.range) (OMA.S_mo_168559.ab ^ n)) := by
    intro j k hjk
    by_contra hne
    rw [QuotientGroup.eq] at hjk
    exact OMA.P168559.distinct_cosets j k hne hjk
  have : Infinite (FreeGroup (Fin 2) ⧸ OMA.S_mo_168559.α.range) :=
    Infinite.of_injective _ hinj
  exact Nat.card_eq_zero_of_infinite
