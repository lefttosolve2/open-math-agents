import OMAStatements.S_mo_233632
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Determinant
import Mathlib.SetTheory.Cardinal.Finite

-- Problem: Complexity of Z^n tilings (MathOverflow 233632)
-- Credit: @yhay81
-- T is a Λ-tile iff T → ℤ^n / Λ is injective ((i)) and surjective ((ii)). Injectivity is
-- condition (b); the quotient has |det A| elements (Submodule.natAbs_det_equiv applied to
-- x ↦ A x), so an injective map from T is onto exactly when |T| = |det A|.

namespace OMA.P233632

open OMA.S_mo_233632

theorem sol :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (T : Finset (Fin n → ℤ)), A.det ≠ 0 →
      (IsTile T (Set.range A.mulVec) ↔
        T.card = A.det.natAbs ∧
          ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec) := by
  intro n A T hdet
  set N : Submodule ℤ (Fin n → ℤ) := LinearMap.range (Matrix.toLin' A) with hN
  have hmem : ∀ l, l ∈ N ↔ l ∈ Set.range A.mulVec := by
    intro l; simp [N, Matrix.toLin'_apply]
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdet
  have hinj' : Function.Injective (Matrix.toLin' A) := by
    intro x y h; exact hinj (by simpa [Matrix.toLin'_apply] using h)
  let e := LinearEquiv.ofInjective (Matrix.toLin' A) hinj'
  have hcard : Nat.card ((Fin n → ℤ) ⧸ N) = A.det.natAbs := by
    rw [← Submodule.natAbs_det_equiv N e]
    have : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ N) =
        Matrix.toLin' A := by
      refine LinearMap.ext fun x => ?_
      simp [e]
    rw [this, LinearMap.det_toLin']
  have hfin : Finite ((Fin n → ℤ) ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.2 hdet)
  let f : T → (Fin n → ℤ) ⧸ N := fun u => Submodule.Quotient.mk u.1
  have hfinj : Function.Injective f ↔
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec := by
    constructor
    · intro hf u hu v hv huv hd
      apply huv
      have : f ⟨u, hu⟩ = f ⟨v, hv⟩ := by
        simp only [f]
        rw [Submodule.Quotient.eq]
        exact (hmem _).2 hd
      exact congrArg Subtype.val (hf this)
    · intro hb u v huv
      simp only [f] at huv
      rw [Submodule.Quotient.eq, hmem] at huv
      by_contra hne
      exact hb u.1 u.2 v.1 v.2 (fun h => hne (Subtype.ext h)) huv
  have hfsurj : Function.Surjective f ↔
      ∀ z : Fin n → ℤ, ∃ u ∈ T, ∃ l ∈ Set.range A.mulVec, z = u + l := by
    constructor
    · intro hf z
      obtain ⟨⟨u, hu⟩, hz⟩ := hf (Submodule.Quotient.mk z)
      simp only [f] at hz
      rw [Submodule.Quotient.eq, hmem] at hz
      refine ⟨u, hu, z - u, ?_, by abel⟩
      have : u - z ∈ N := (hmem _).2 hz
      have := N.neg_mem this
      rw [neg_sub] at this
      exact (hmem _).1 this
    · intro hc q
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective N q
      obtain ⟨u, hu, l, hl, hz⟩ := hc z
      refine ⟨⟨u, hu⟩, ?_⟩
      simp only [f]
      rw [Submodule.Quotient.eq, hz]
      have : u - (u + l) = -l := by abel
      rw [this]
      exact N.neg_mem ((hmem _).2 hl)
  have hdisj : (∀ l₁ ∈ Set.range A.mulVec, ∀ l₂ ∈ Set.range A.mulVec, l₁ ≠ l₂ →
      ∀ u ∈ T, ∀ v ∈ T, u + l₁ ≠ v + l₂) ↔
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec := by
    constructor
    · rintro h u hu v hv huv ⟨x, hx⟩
      refine h 0 ⟨0, Matrix.mulVec_zero A⟩ (u - v) ⟨x, hx⟩ ?_ u hu v hv (by abel)
      intro h0; apply huv; exact (sub_eq_zero.1 h0.symm)
    · rintro h l₁ ⟨x₁, rfl⟩ l₂ ⟨x₂, rfl⟩ hne u hu v hv heq
      have huv : u ≠ v := by
        rintro rfl; exact hne (add_left_cancel heq)
      refine h u hu v hv huv ⟨x₂ - x₁, ?_⟩
      rw [Matrix.mulVec_sub]
      have : u = v + A.mulVec x₂ - A.mulVec x₁ := by rw [← heq]; abel
      rw [this]; abel
  have hTcard : Nat.card T = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  constructor
  · rintro ⟨h1, h2⟩
    have hb := hdisj.1 h1
    refine ⟨?_, hb⟩
    have hbij : Function.Bijective f := ⟨hfinj.2 hb, hfsurj.2 h2⟩
    rw [← hTcard, ← hcard]
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  · rintro ⟨hc, hb⟩
    have hbij : Function.Bijective f := by
      rw [Nat.bijective_iff_injective_and_card]
      exact ⟨hfinj.2 hb, by rw [hTcard, hcard, hc]⟩
    exact ⟨hdisj.2 hb, hfsurj.1 hbij.2⟩

end OMA.P233632

theorem OMA.solution : type_of% @OMA.S_mo_233632.main := OMA.P233632.sol
