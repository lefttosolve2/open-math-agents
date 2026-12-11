import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1
import Mathlib.Order.Zorn

-- Reduction KaplanskyUInvariant.u_invariant_values.variants.fifteen.R1.H2.R1 of step KaplanskyUInvariant.u_invariant_values.variants.fifteen.R1.H2
-- Credit: @para1lel

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1_H2_R1

open QuadraticForm QuadraticMap
open scoped BigOperators

/-- A fixed diagonal form stays anisotropic in an initial subfield. Each diagonal
16-form over an intermediate subfield preserving it has a zero in some further
intermediate subfield which still preserves the fixed form. -/
def H1 : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NeZero (2 : E)) (a : Fin 15 → E),
    let preserves (S : Subfield E) : Prop :=
      (∀ i, a i ∈ S) ∧
        ∀ x : Fin 15 → E, (∀ i, x i ∈ S) → (∑ i, a i * x i ^ 2) = 0 → x = 0
    (∃ S, preserves S) ∧
      ∀ S : Subfield E, preserves S → ∀ b : Fin 16 → E, (∀ i, b i ∈ S) →
        ∃ T : Subfield E, S ≤ T ∧ preserves T ∧
          ∃ y : Fin 16 → E, (∀ i, y i ∈ T) ∧ y ≠ 0 ∧ (∑ i, b i * y i ^ 2) = 0

/-- In characteristic different from two a 16-dimensional anisotropic form
has an anisotropic diagonal representative. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NeZero (2 : F)], 16 ∈ anisotropicDims F →
    ∃ b : Fin 16 → F, ∀ y : Fin 16 → F, (∑ i, b i * y i ^ 2) = 0 → y = 0

private theorem exists_maximal_preserving {E : Type} [Field E] (a : Fin 15 → E)
    (P : Subfield E → Prop)
    (hP : ∀ S, P S ↔ (∀ i, a i ∈ S) ∧
      ∀ x : Fin 15 → E, (∀ i, x i ∈ S) → (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hne : ∃ S, P S) : ∃ S, Maximal P S := by
  classical
  obtain ⟨S₀, hS₀⟩ := hne
  refine zorn_le₀ {S | P S} ?_
  intro c hc hchain
  by_cases hempty : c.Nonempty
  · have hd := hchain.directedOn
    refine ⟨sSup c, (hP _).2 ⟨?_, ?_⟩, fun S hS => le_sSup hS⟩
    · obtain ⟨T, hT⟩ := hempty
      exact fun i => (le_sSup hT : T ≤ sSup c) ((hP T).1 (hc hT) |>.1 i)
    · intro x hx hzero
      have hcollect : ∀ s : Finset (Fin 15), ∃ T ∈ c, ∀ i ∈ s, x i ∈ T := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          obtain ⟨T, hT⟩ := hempty
          exact ⟨T, hT, by simp⟩
        | insert i s _ ih =>
          obtain ⟨T, hT, hi⟩ := (Subfield.mem_sSup_of_directedOn hempty hd).1 (hx i)
          obtain ⟨U, hU, hs⟩ := ih
          obtain ⟨V, hV, hTV, hUV⟩ := hd T hT U hU
          refine ⟨V, hV, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact hTV hi
          · exact hUV (hs j hjs)
      obtain ⟨T, hT, hxT⟩ := hcollect Finset.univ
      exact ((hP T).1 (hc hT)).2 x (fun i => hxT i (Finset.mem_univ i)) hzero
  · refine ⟨S₀, hS₀, fun S hS => ?_⟩
    exact (hempty ⟨S, hS⟩).elim

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1.H2 := by
  intro hlocal hdiag
  obtain ⟨E, _, _, a, hseed, hsplit⟩ := hlocal
  let P (S : Subfield E) : Prop :=
    (∀ i, a i ∈ S) ∧
      ∀ x : Fin 15 → E, (∀ i, x i ∈ S) → (∑ i, a i * x i ^ 2) = 0 → x = 0
  obtain ⟨S, hS⟩ := exists_maximal_preserving a P (fun _ => Iff.rfl) hseed
  let : NeZero (2 : S) := ⟨fun h => (NeZero.ne (2 : E)) (by
    simpa only [map_ofNat, map_zero] using congrArg S.subtype h)⟩
  refine ⟨S, inferInstance, inferInstance, ?_, ?_⟩
  · apply QuadraticForm.mem_anisotropicDims_iff.mpr
    let aS (i : Fin 15) : S := ⟨a i, hS.prop.1 i⟩
    refine ⟨weightedSumSquares S aS, fun v hv => ?_⟩
    let x (i : Fin 15) : E := v i
    have hxzero : (∑ i, a i * x i ^ 2) = 0 := by
      simpa [weightedSumSquares_apply, smul_eq_mul, pow_two, x, aS] using congrArg S.subtype hv
    have hx := hS.prop.2 x (fun i => (v i).property) hxzero
    exact funext fun i => S.subtype.injective (congrFun hx i)
  · intro h16
    obtain ⟨bS, hbS⟩ := hdiag S h16
    let b (i : Fin 16) : E := bS i
    obtain ⟨T, hST, hT, y, hyT, hyne, hyzero⟩ :=
      hsplit S hS.prop b (fun i => (bS i).property)
    have heq : S = T := le_antisymm hST (hS.le_of_ge hT hST)
    subst T
    let yS (i : Fin 16) : S := ⟨y i, hyT i⟩
    have hsum : (∑ i, bS i * yS i ^ 2) = 0 := by
      apply S.subtype.injective
      simpa [b, yS] using hyzero
    have hyS := hbS yS hsum
    exact hyne (funext fun i => congrArg S.subtype (congrFun hyS i))

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1_H2_R1
