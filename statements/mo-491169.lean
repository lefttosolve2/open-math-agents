import Mathlib

/-!
# Finiteness for global functions on a blowup

Source: https://mathoverflow.net/questions/491169

Formalizes the first question of MathOverflow #491169: given a commutative ring `R`,
a finitely generated ideal `I : Ideal R`, and the blowup `Proj (reesAlgebra I)` of `Spec R`
along `V(I)`, is the ring of global sections `Γ(Proj (reesAlgebra I), ⊤)` a finite
`R`-module?

Not stated here: the second bulleted question concerning inverse limits of completions.
-/

namespace OMA.S_mo_491169

open Polynomial AlgebraicGeometry CategoryTheory Opposite

/-- The degree-`n` homogeneous piece of `reesAlgebra I`, consisting of monomials `a * X ^ n`
with `a ∈ I ^ n`. -/
def reesGrade {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) : Submodule R (reesAlgebra I) where
  carrier := { p | ∃ r ∈ I ^ n, p.1 = monomial n r }
  zero_mem' := ⟨0, Ideal.zero_mem _, by simp⟩
  add_mem' := by
    rintro p q ⟨a, ha, hpa⟩ ⟨b, hb, hqb⟩
    exact ⟨a + b, Ideal.add_mem _ ha hb, by simp [hpa, hqb, map_add]⟩
  smul_mem' := by
    rintro c p ⟨a, ha, hpa⟩
    refine ⟨c * a, Ideal.mul_mem_left _ c ha, ?_⟩
    change c • p.1 = monomial n (c * a)
    rw [hpa, smul_monomial, smul_eq_mul]

/-- The `ℕ`-grading on `reesAlgebra I`. -/
noncomputable instance reesGradedRing {R : Type} [CommRing R] (I : Ideal R) :
    GradedRing (reesGrade I) where
  one_mem := ⟨1, by simp, by simp [monomial_zero_left]⟩
  mul_mem := by
    rintro i j p q ⟨a, ha, hpa⟩ ⟨b, hb, hqb⟩
    refine ⟨a * b, ?_, ?_⟩
    · rw [pow_add]
      exact Ideal.mul_mem_mul ha hb
    · change p.1 * q.1 = monomial (i + j) (a * b)
      rw [hpa, hqb, monomial_mul_monomial]
  decompose' p :=
    ∑ n ∈ p.1.support, DirectSum.of (fun n => reesGrade I n) n
      ⟨⟨monomial n (p.1.coeff n), reesAlgebra.monomial_mem.mpr (p.2 n)⟩,
        p.1.coeff n, p.2 n, Eq.refl _⟩
  left_inv p := by
    apply Subtype.ext
    change (DirectSum.coeAddMonoidHom (reesGrade I)
      (∑ n ∈ p.1.support, DirectSum.of (fun n => reesGrade I n) n
        ⟨⟨monomial n (p.1.coeff n), reesAlgebra.monomial_mem.mpr (p.2 n)⟩,
          p.1.coeff n, p.2 n, Eq.refl _⟩)).1 = p.1
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of, AddSubmonoidClass.coe_finsetSum]
    exact p.1.as_sum_support.symm
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rcases x with ⟨x, r, hr, hxr⟩
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hr0 : r = 0
      · have hx0 : x = 0 := Subtype.ext (by simp [hxr, hr0])
        subst hx0
        have hzero : (⟨0, r, hr, hxr⟩ : reesGrade I i) = 0 := Eq.refl _
        rw [hzero, map_zero]
        simp
      · have hsupp : x.1.support = {i} := by
          rw [hxr, support_monomial]
          simp [hr0]
        have hcoeff : x.1.coeff i = r := by rw [hxr, coeff_monomial_same]
        rw [hsupp, Finset.sum_singleton]
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        change monomial i (x.1.coeff i) = x.1
        rw [hcoeff, hxr]
    | add x y hx hy =>
      classical
      let sumFn (p : reesAlgebra I) : DirectSum ℕ (fun n => reesGrade I n) :=
        ∑ n ∈ p.1.support, DirectSum.of (fun n => reesGrade I n) n
          ⟨⟨monomial n (p.1.coeff n), reesAlgebra.monomial_mem.mpr (p.2 n)⟩,
            p.1.coeff n, p.2 n, Eq.refl _⟩
      change sumFn (DirectSum.coeAddMonoidHom (reesGrade I) (x + y)) = x + y
      rw [map_add]
      have hsub : ∀ (p : reesAlgebra I) (S : Finset ℕ), p.1.support ⊆ S →
          sumFn p = ∑ n ∈ S, DirectSum.of (fun n => reesGrade I n) n
            ⟨⟨monomial n (p.1.coeff n), reesAlgebra.monomial_mem.mpr (p.2 n)⟩,
              p.1.coeff n, p.2 n, Eq.refl _⟩ := by
        intro p S hS
        refine Finset.sum_subset hS fun n _ hn => ?_
        have hc : p.1.coeff n = 0 := notMem_support_iff.mp hn
        have hzero : (⟨⟨monomial n (p.1.coeff n), reesAlgebra.monomial_mem.mpr (p.2 n)⟩,
            p.1.coeff n, p.2 n, Eq.refl _⟩ : reesGrade I n) = 0 := by
          apply Subtype.ext; apply Subtype.ext; simp [hc]
        rw [hzero, map_zero]
      let a := DirectSum.coeAddMonoidHom (reesGrade I) x
      let b := DirectSum.coeAddMonoidHom (reesGrade I) y
      have hS1 : a.1.support ⊆ a.1.support ∪ b.1.support := Finset.subset_union_left
      have hS2 : b.1.support ⊆ a.1.support ∪ b.1.support := Finset.subset_union_right
      have hS12 : (a + b).1.support ⊆ a.1.support ∪ b.1.support := by
        intro k hk
        rw [mem_support_iff] at hk
        change ((a.1 + b.1).coeff k) ≠ 0 at hk
        rw [coeff_add] at hk
        by_contra h
        rw [Finset.mem_union, not_or] at h
        exact hk (by simp [notMem_support_iff.mp h.1, notMem_support_iff.mp h.2])
      rw [hsub (a + b) (a.1.support ∪ b.1.support) hS12]
      have hadd : sumFn a + sumFn b =
          ∑ n ∈ a.1.support ∪ b.1.support, DirectSum.of (fun n => reesGrade I n) n
            ⟨⟨monomial n ((a + b).1.coeff n), reesAlgebra.monomial_mem.mpr ((a + b).2 n)⟩,
              (a + b).1.coeff n, (a + b).2 n, Eq.refl _⟩ := by
        rw [hsub a _ hS1, hsub b _ hS2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr (Eq.refl _) fun n _ => ?_
        rw [← map_add]
        congr 1
        apply Subtype.ext; apply Subtype.ext
        change monomial n (a.1.coeff n) + monomial n (b.1.coeff n) =
          monomial n ((a.1 + b.1).coeff n)
        rw [coeff_add, map_add]
      change sumFn a = x at hx
      change sumFn b = y at hy
      rw [← hadd, hx, hy]

/-- Canonical ring homomorphism from `R` into the degree-`0` piece of `reesAlgebra I`. -/
noncomputable def reesZeroHom {R : Type} [CommRing R] (I : Ideal R) : R →+* reesGrade I 0 where
  toFun r := ⟨⟨C r, algebraMap_mem (reesAlgebra I) r⟩, r, by simp, by simp⟩
  map_one' := Subtype.ext (Subtype.ext (by simp))
  map_mul' a b := Subtype.ext (Subtype.ext (by simp))
  map_zero' := Subtype.ext (Subtype.ext (by simp))
  map_add' a b := Subtype.ext (Subtype.ext (by simp))

theorem main :
    ∀ (R : Type) [CommRing R] (I : Ideal R), I.FG →
      letI : Algebra R ((Proj (reesGrade I)).presheaf.obj (op ⊤)) :=
        RingHom.toAlgebra
          ((CommRingCat.ofHom (reesZeroHom I) ≫
            (Scheme.ΓSpecIso (.of <| reesGrade I 0)).inv ≫
            (Proj.toSpecZero (reesGrade I)).appTop).hom)
      Module.Finite R ((Proj (reesGrade I)).presheaf.obj (op ⊤)) := by
  sorry

end OMA.S_mo_491169
