import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1
import Mathlib

/-! Reduce rational Frobenius existence to divergent reciprocal norm sums
in cyclic extensions. Prime ideals of composite norm contribute a bounded sum. -/
namespace OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1_H1_R1
open NumberField

/-- In a cyclic extension the prime ideals with generator τ as Frobenius
have divergent reciprocal norm sum. This is the cyclic analytic input. -/
def H1 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L] (τ : L ≃ₐ[K] L),
    (∀ g : L ≃ₐ[K] L, ∃ i : ℤ, τ^i = g) → ∀ C : ℝ, ∃ S : Finset (Ideal (𝓞 K)),
      C < ∑ P ∈ S, (P.absNorm : ℝ)⁻¹ ∧ ∀ P ∈ S, P.IsMaximal ∧
        ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver P ∧ IsArithFrobAt (𝓞 K) τ Q

/-- Prime ideals of residue degree at least two have a bounded reciprocal
norm sum, uniformly over finite subsets. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ,
    ∀ T : Finset (Ideal (𝓞 K)), (∀ P ∈ T, P.IsMaximal ∧ ¬ P.absNorm.Prime) →
      ∑ P ∈ T, (P.absNorm : ℝ)⁻¹ ≤ C

section

private lemma pick_prime {K : Type} [Field K] [NumberField K] (hbound : H2)
    (good : Ideal (𝓞 K) → Prop)
    (diverges : ∀ C : ℝ, ∃ S : Finset (Ideal (𝓞 K)), C < ∑ P ∈ S, (P.absNorm : ℝ)⁻¹ ∧
      ∀ P ∈ S, P.IsMaximal ∧ good P) (bad : Finset ℕ) :
    ∃ P : Ideal (𝓞 K), P.absNorm.Prime ∧ P.absNorm ∉ bad ∧ good P := by
  classical
  obtain ⟨C, hC⟩ := hbound K
  let small := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) (bad.sup id)).toFinset
  let wt (P : Ideal (𝓞 K)) := (P.absNorm : ℝ)⁻¹
  obtain ⟨S, hlarge, hg⟩ := diverges (C + ∑ P ∈ small, wt P)
  by_contra! h
  have h₁ : ∑ P ∈ S \ small, wt P ≤ C := by
    apply hC
    intro P hP
    obtain ⟨hS, hs⟩ := Finset.mem_sdiff.mp hP
    refine ⟨(hg P hS).1, fun hp => ?_⟩
    apply hs
    change P ∈ (Ideal.finite_setOfPred_absNorm_le _).toFinset
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact Finset.le_sup (f := id) (by
      by_contra hb
      exact h P hp hb (hg P hS).2)
  have h₂ : ∑ P ∈ S ∩ small, wt P ≤ ∑ P ∈ small, wt P :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; positivity)
  have he := Finset.sum_inter_add_sum_sdiff S small wt
  change C + ∑ P ∈ small, wt P < ∑ P ∈ S, wt P at hlarge
  linarith


theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1.H1 := by
  intro cyclic bound L _ _ _ σ bad
  let H := Subgroup.zpowers σ
  let K := IntermediateField.fixedField H
  let e := IntermediateField.subgroupEquivAlgEquiv H
  let s : H := ⟨σ, Subgroup.mem_zpowers σ⟩
  let τ : L ≃ₐ[K] L := e s
  have hgen (g : L ≃ₐ[K] L) : ∃ i : ℤ, τ^i = g := by
    obtain ⟨v, rfl⟩ := e.surjective g
    obtain ⟨i, hi⟩ := v.2
    exact ⟨i, (map_zpow e s i).symm.trans (congrArg e (Subtype.ext hi))⟩
  obtain ⟨P, hp, hout, Q, hQ, hQP, hτ⟩ := pick_prime bound _ (cyclic K L τ hgen) bad
  refine ⟨P.absNorm, hp, hout, ?_⟩
  let : Fact P.absNorm.Prime := ⟨hp⟩
  have hnorm : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = P.absNorm := by
    rw [← Q.over_def P]; rfl
  have hmem : (P.absNorm : 𝓞 L) ∈ Q := by
    have hm : (P.absNorm : 𝓞 K) ∈ Q.under (𝓞 K) := (Q.over_def P) ▸ P.absNorm_mem
    change algebraMap (𝓞 K) (𝓞 L) _ ∈ Q at hm
    simpa using hm
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let : CharP (𝓞 L ⧸ Q) P.absNorm := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
  let : Algebra (ZMod P.absNorm) (𝓞 L ⧸ Q) := (ZMod.castHom (dvd_refl _) _).toAlgebra
  let j : (𝓞 L ⧸ Q) →ₐ[ZMod P.absNorm] AlgebraicClosure (ZMod P.absNorm) := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  have hx := hτ.mk_apply a
  rw [hnorm] at hx
  have hsame : τ • a = σ • a := by
    apply Subtype.ext
    rfl
  change Ideal.Quotient.mk Q (τ • a) = _ at hx
  rw [hsame] at hx
  exact (congrArg j hx).trans (map_pow j _ _)
end

end OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1_H1_R1
