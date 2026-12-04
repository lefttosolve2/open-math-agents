import Mathlib

/-!
# The weak topology on relatively weakly compact sets in W¹,¹

Source: https://mathoverflow.net/questions/307649
Credit: @futurum-dev

Let Ω be a domain with smooth boundary. If S ⊆ W¹,¹(Ω) is relatively weakly
compact, is S metrizable in its weak topology? `main` answers yes.

We realize W¹,¹ as its graph in the finite product of real L¹ spaces:
the first component is the function and the other components are its first
distributional derivatives. The product norm and the usual sum norm are
equivalent, hence define the same continuous dual and weak topology.
-/

namespace OMA.S_mo_307649

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

def SmoothDomain {n : ℕ} (Ω : Set (Coord n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ ∀ x ∈ frontier Ω,
    ∃ V : Set (Coord n), IsOpen V ∧ x ∈ V ∧
      ∃ ρ : Coord n → ℝ, ContDiffOn ℝ ∞ ρ V ∧ ρ x = 0 ∧
        fderiv ℝ ρ x ≠ 0 ∧ ∀ y ∈ V, (y ∈ Ω ↔ 0 < ρ y)

noncomputable abbrev LOne {n : ℕ} (Ω : Set (Coord n)) := Lp ℝ 1 (volume.restrict Ω)
noncomputable abbrev LInf {n : ℕ} (Ω : Set (Coord n)) := Lp ℝ ∞ (volume.restrict Ω)

noncomputable def testPair {n : ℕ} (Ω : Set (Coord n)) :
    LOne Ω →L[ℝ] LInf Ω →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict Ω) 1 ∞

/-- Weak derivative equations, tested against smooth functions compactly supported in Ω.
The L∞ representatives a and b denote the test function and its coordinate derivative. -/
def W11 {n : ℕ} (Ω : Set (Coord n)) : Submodule ℝ (LOne Ω × (Fin n → LOne Ω)) where
  carrier := {u | ∀ (i : Fin n) (φ : Coord n → ℝ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ a b : LInf Ω,
    (∀ᵐ x ∂volume.restrict Ω, a x = φ x) →
    (∀ᵐ x ∂volume.restrict Ω, b x = fderiv ℝ φ x (EuclideanSpace.single i 1)) →
    testPair Ω u.1 b + testPair Ω (u.2 i) a = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i φ hφ hc hs a b ha hb
    have h₁ := hu i φ hφ hc hs a b ha hb
    have h₂ := hv i φ hφ hc hs a b ha hb
    change testPair Ω (u.1 + v.1) b + testPair Ω (u.2 i + v.2 i) a = 0
    simp only [map_add, add_apply]
    linarith
  smul_mem' := by
    intro r u hu i φ hφ hc hs a b ha hb
    have h := hu i φ hφ hc hs a b ha hb
    change testPair Ω (r • u.1) b + testPair Ω (r • u.2 i) a = 0
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_add, h, mul_zero]

theorem main : ∀ (n : ℕ) (Ω : Set (Coord n)), SmoothDomain Ω →
    ∀ S : Set (WeakSpace ℝ (W11 Ω)), IsCompact (closure S) → MetrizableSpace S := by
  sorry

end OMA.S_mo_307649
