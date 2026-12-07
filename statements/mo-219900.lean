import Mathlib

/-!
# Exotic 2-adic lifts of the mod-2 Steinberg idempotent

Source: https://mathoverflow.net/questions/219900

For every `n : ℕ`, let `G = GL_n(ZMod 2)`, let `B_n` be the Borel subgroup of upper-triangular
matrices, and let `Σ_n` be the subgroup of permutation matrices (`permGL`).

The (conjugate) Steinberg idempotent in `ℤ_{(2)}[G] ⊂ ℤ_[2][G]` is
`e_n' = (1 / q_n) * (∑_{σ ∈ S_n} sgn(σ) • permGL σ) * (∑_{b ∈ B_n} b)`,
where `q_n` is an odd integer making `e_n'` idempotent. Dropping the signs gives
`x_n = (∑_{σ ∈ S_n} permGL σ) * (∑_{b ∈ B_n} b)`, which agrees with `e_n'` modulo `2`.
Iterating `a ↦ -2a^3 + 3a^2` starting from `a_0 = x_n` produces a 2-adic Hensel lift
`tilde_e_n' ∈ ℤ_[2][G]`.

The question asks whether `e_n' * tilde_e_n' = e_n'` always holds (generalizing `n = 2`).
`main` proves the affirmative: for every `n : ℕ`, the Steinberg idempotent `e_n'` and the
2-adic Hensel limit `tilde_e_n'` exist, `tilde_e_n'` is an idempotent congruent to `e_n'`
modulo `2`, and `e_n' * tilde_e_n' = e_n'` holds (both existentially and for any choice of
odd `q`, `e'`, and limit `tilde_e'`).
-/

namespace OMA.S_mo_219900

open scoped BigOperators

abbrev GLn (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) (ZMod 2)

/-- The Borel subgroup of upper-triangular matrices in `GL_n(ZMod 2)`. -/
def borelSet (n : ℕ) : Set (GLn n) :=
  {g | ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) (ZMod 2)) i j = 0}

/-- Embedding of `Equiv.Perm (Fin n)` into `GL_n(ZMod 2)` via permutation matrices. -/
def permGL {n : ℕ} : Equiv.Perm (Fin n) →* GLn n where
  toFun σ :=
    { val := Matrix.permMatrixHom σ
      inv := Matrix.permMatrixHom σ⁻¹
      val_inv := by
        rw [← map_mul, mul_inv_cancel, map_one]
      inv_val := by
        rw [← map_mul, inv_mul_cancel, map_one] }
  map_one' := by
    apply Units.ext
    simp
  map_mul' σ τ := by
    apply Units.ext
    simp

/-- The unnormalized Steinberg element `(∑ sgn(σ) permGL σ) * (∑ b ∈ B_n, b)` in `ℤ[GL_n(ZMod 2)]`. -/
noncomputable def yElem (n : ℕ) : MonoidAlgebra ℤ (GLn n) :=
  letI := Classical.decPred (· ∈ borelSet n)
  (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • MonoidAlgebra.single (permGL σ) 1) *
    (∑ b ∈ Finset.univ.filter (· ∈ borelSet n), MonoidAlgebra.single b 1)

/-- The unsigned element `(∑ permGL σ) * (∑ b ∈ B_n, b)` in `ℤ[GL_n(ZMod 2)]`. -/
noncomputable def xElem (n : ℕ) : MonoidAlgebra ℤ (GLn n) :=
  letI := Classical.decPred (· ∈ borelSet n)
  (∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single (permGL σ) 1) *
    (∑ b ∈ Finset.univ.filter (· ∈ borelSet n), MonoidAlgebra.single b 1)

/-- Coefficientwise inclusion from `ℤ[GL_n(ZMod 2)]` to `ℤ_[2][GL_n(ZMod 2)]`. -/
noncomputable def toPadicAlg (n : ℕ) :
    MonoidAlgebra ℤ (GLn n) →+* MonoidAlgebra ℤ_[2] (GLn n) :=
  MonoidAlgebra.mapRingHom (GLn n) (Int.castRingHom ℤ_[2])

/-- One Hensel idempotent-lifting step `a ↦ -2a^3 + 3a^2`. -/
noncomputable def henselStep {n : ℕ} (a : MonoidAlgebra ℤ_[2] (GLn n)) :
    MonoidAlgebra ℤ_[2] (GLn n) :=
  (-2 : ℤ_[2]) • a ^ 3 + (3 : ℤ_[2]) • a ^ 2

/-- The Hensel sequence starting from `x_n` in `ℤ_[2][GL_n(ZMod 2)]`. -/
noncomputable def henselSeq (n : ℕ) : ℕ → MonoidAlgebra ℤ_[2] (GLn n)
  | 0 => toPadicAlg n (xElem n)
  | k + 1 => henselStep (henselSeq n k)

/-- For every `n`, the Steinberg idempotent `e_n'` and Hensel limit `tilde_e_n'` exist and
satisfy `e_n' * tilde_e_n' = e_n'`. -/
theorem main : ∀ n : ℕ,
    (∃ (q : ℤ) (e' tilde_e' : MonoidAlgebra ℤ_[2] (GLn n)),
      Odd q ∧
      (q : ℤ_[2]) • e' = toPadicAlg n (yElem n) ∧
      e' * e' = e' ∧
      (∀ g : GLn n, Filter.Tendsto (fun k => (henselSeq n k).coeff g)
        Filter.atTop (nhds (tilde_e'.coeff g))) ∧
      tilde_e' * tilde_e' = tilde_e' ∧
      (∀ g : GLn n, ‖tilde_e'.coeff g - e'.coeff g‖ < 1) ∧
      e' * tilde_e' = e') ∧
    (∀ (q : ℤ) (e' tilde_e' : MonoidAlgebra ℤ_[2] (GLn n)),
      Odd q →
      (q : ℤ_[2]) • e' = toPadicAlg n (yElem n) →
      (∀ g : GLn n, Filter.Tendsto (fun k => (henselSeq n k).coeff g)
        Filter.atTop (nhds (tilde_e'.coeff g))) →
      e' * tilde_e' = e') := by
  sorry

end OMA.S_mo_219900
