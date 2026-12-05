import OMAStatements.S_mo_300233
import Mathlib

/-!
For p = 2 the relation is T² = T + 2 = (T - 2)(T + 1), with distinct roots, so H₀ ≅ ℂ × ℂ ≅ ℂ[S₂].
Explicitly T ↦ 1/2 + (3/2)·w, where w is the transposition, and w ↦ (2T - 1)/3; both are algebra
maps (w² = 1 and ((2T - 1)/3)² = 1 in H₀) and they are mutually inverse.
-/

open OMA.S_mo_300233 Polynomial

namespace OMA.P300233


private abbrev MA := MonoidAlgebra ℂ (Equiv.Perm (Fin 2))

private noncomputable def g : MA := MonoidAlgebra.of ℂ _ (Equiv.swap 0 1)

private lemma gg : g * g = 1 := by
  simp only [g, ← map_mul, Equiv.swap_mul_self, map_one]

private noncomputable def T : MA := (1/2 : ℂ) • 1 + (3/2 : ℂ) • g

private lemma hT : aeval T (X ^ 2 - C (((2:ℕ) : ℂ) - 1) * X - C ((2:ℕ) : ℂ)) = 0 := by
  simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  simp only [T, sq, add_mul, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, gg]
  push_cast
  module

private noncomputable def r : H0 2 := AdjoinRoot.root _

private lemma hr : r ^ 2 - r - 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C (((2:ℕ) : ℂ) - 1) * X - C ((2:ℕ) : ℂ))
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
  have e1 : AdjoinRoot.of (X ^ 2 - C (((2:ℕ) : ℂ) - 1) * X - C ((2:ℕ) : ℂ)) (((2:ℕ):ℂ) - 1) = 1 := by
    norm_num
  have e2 : AdjoinRoot.of (X ^ 2 - C (((2:ℕ) : ℂ) - 1) * X - C ((2:ℕ) : ℂ)) ((2:ℕ):ℂ) = 2 := by
    exact (map_natCast _ 2).trans Nat.cast_ofNat
  rw [e1, e2, one_mul] at h
  exact h

private noncomputable def c3 : H0 2 := algebraMap ℂ (H0 2) (1/3)

private lemma hc : 3 * c3 = 1 := by
  rw [c3, ← map_ofNat (algebraMap ℂ (H0 2)) 3, ← map_mul]; norm_num

private lemma c3_mul (x : H0 2) : c3 * x = (1/3 : ℂ) • x := by rw [c3, Algebra.smul_def]

private noncomputable def s : H0 2 := c3 * (2 * r - 1)

private lemma ss : s * s = 1 := by
  unfold s
  linear_combination (4 * c3 ^ 2) * hr + (3 * c3 + 1) * hc

private lemma perm2 (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

private lemma swap_ne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide

private noncomputable def φ : Equiv.Perm (Fin 2) →* H0 2 where
  toFun σ := if σ = 1 then 1 else s
  map_one' := by simp
  map_mul' a b := by
    rcases perm2 a with rfl | rfl <;> rcases perm2 b with rfl | rfl <;>
      simp [swap_ne, ss]

private noncomputable def F : H0 2 →ₐ[ℂ] MA :=
  Ideal.Quotient.liftₐ _ (aeval T) (fun a ha => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hT, mul_zero])

private lemma hFr : F r = T := by
  show Ideal.Quotient.liftₐ _ _ _ (Ideal.Quotient.mk _ X) = T
  rw [Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  exact aeval_X T

private lemma s_eq : s = (2/3 : ℂ) • r - (1/3 : ℂ) • 1 := by
  rw [s, c3_mul, two_mul]
  module

private noncomputable def G : MA →ₐ[ℂ] H0 2 := MonoidAlgebra.lift ℂ (H0 2) (Equiv.Perm (Fin 2)) φ


private lemma h1 : F.comp G = AlgHom.id ℂ MA := by
  apply MonoidAlgebra.algHom_ext
  intro σ
  · rcases perm2 σ with rfl | rfl
    · simp [G, φ, MonoidAlgebra.one_def]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, G, MonoidAlgebra.lift_single, one_smul]
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, swap_ne, if_false]
      rw [s_eq, map_sub, map_smul, map_smul, map_one, hFr, T]
      have : (MonoidAlgebra.single (Equiv.swap (0 : Fin 2) 1) (1 : ℂ) : MA) = g := rfl
      rw [this]
      module
  · apply AlgHom.ext; intro c
    simp [G, MonoidAlgebra.lift_single, φ, MonoidAlgebra.one_def, MonoidAlgebra.smul_single']

private lemma h2 : G.comp F = AlgHom.id ℂ (H0 2) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply, show AdjoinRoot.root _ = r from rfl, hFr, T, map_add, map_smul, map_one]
  have : G g = s := by
    simp [G, g, φ, swap_ne]
  rw [this, s_eq]
  show _ = r
  module

end OMA.P300233

open OMA.P300233 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300233.main) := by
  intro h
  exact (h 2 Nat.prime_two).false (AlgEquiv.ofAlgHom F G h1 h2)
