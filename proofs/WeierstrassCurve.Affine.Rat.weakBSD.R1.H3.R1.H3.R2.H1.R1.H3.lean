import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1
import Mathlib

open scoped WeierstrassCurve.Affine
open IsDedekindDomain NumberField

namespace GalDesc2

open WeierstrassCurve WeierstrassCurve.Affine

/-- The points of order dividing 2 on a Weierstrass curve over a field of characteristic zero
form a finite set: a nonzero such point `(x, y)` has `y = negY x y`, so `x` is a root of the
2-division cubic `4X³ + b₂X² + 2b₄X + b₆`, and `y` is determined by `x`. -/
theorem two_torsion_finite {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) : {P : W.Point | 2 • P = 0}.Finite := by
  let p : Polynomial K := Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C W.b₂ * Polynomial.X ^ 2
    + Polynomial.C (2 * W.b₄) * Polynomial.X + Polynomial.C W.b₆
  have hp : p ≠ 0 := by
    intro h
    have h3 : p.coeff 3 = 4 := by
      simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [h, Polynomial.coeff_zero] at h3
    norm_num at h3
  have hroot : ∀ (x y : K) (h : W.Nonsingular x y), 2 • (Point.some x y h) = 0 →
      p.IsRoot x ∧ y = W.negY x y := by
    intro x y h h2
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at h2
    have hy := h2.2
    refine ⟨?_, hy⟩
    have hE := (equation_iff x y).1 h.1
    have hN : 2 * y + W.a₁ * x + W.a₃ = 0 := by
      rw [negY] at hy
      linear_combination hy
    simp only [p, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, b₂, b₄, b₆]
    linear_combination (2 * y + W.a₁ * x + W.a₃) * hN - 4 * hE
  let f : W.Point → Option K := fun P => match P with
    | .zero => none
    | .some x _ _ => some x
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine Set.Finite.subset (((Polynomial.finite_setOfPred_isRoot hp).image some).insert none) ?_
    rintro _ ⟨P, hP, rfl⟩
    rcases P with _ | ⟨x, y, h⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨x, (hroot x y h hP).1, rfl⟩
  · rintro (_ | ⟨x, y, h⟩) hP (_ | ⟨x', y', h'⟩) hP' hf
    · rfl
    · simp [f] at hf
    · simp [f] at hf
    · simp only [f, Option.some.injEq] at hf
      subst hf
      have hy := (hroot x y h hP).2
      have hy' := (hroot x y' h' hP').2
      rcases Y_eq_of_X_eq h.1 h'.1 rfl with e | e
      · subst e; rfl
      · have : y = y' := by rw [e, ← hy']
        subst this; rfl

variable {E : WeierstrassCurve ℚ} {L : Type} [Field L] [NumberField L] [DecidableEq L]
  [IsGalois ℚ L]

/-- A point of `E(L)` fixed by every element of `Gal(L/ℚ)` comes from `E(ℚ)`. -/
theorem exists_of_fixed (Q : (E⁄L).Point)
    (hQ : ∀ σ : L ≃ₐ[ℚ] L, Point.map (W' := E) σ.toAlgHom Q = Q) :
    ∃ R : E.toAffine.Point, Point.baseChange (W' := E) ℚ L R = Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hxy : ∀ σ : L ≃ₐ[ℚ] L, σ x = x ∧ σ y = y := fun σ => by
      have := hQ σ
      rw [Point.map_some, Point.some.injEq] at this
      exact this
    obtain ⟨a, rfl⟩ : ∃ a : ℚ, algebraMap ℚ L a = x :=
      IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed x).2 fun σ => (hxy σ).1)
    obtain ⟨b, rfl⟩ : ∃ b : ℚ, algebraMap ℚ L b = y :=
      IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed y).2 fun σ => (hxy σ).2)
    have h' : (E⁄ℚ).Nonsingular a b :=
      (baseChange_nonsingular (W := E) (f := Algebra.ofId ℚ L) (algebraMap ℚ L).injective a b).1 h
    exact ⟨Point.some a b h', rfl⟩

/-- Galois descent of weak Mordell–Weil at 2. -/
theorem descent : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1.H3 := by
  intro E _ L _ _ _ _ hfin
  -- the base change map `E(ℚ) → E(L)`
  let ι : E.Point →+ (E⁄L).Point := Point.baseChange (W' := E) ℚ L
  have ιinj : Function.Injective ι := Point.map_injective (W' := E) (Algebra.ofId ℚ L)
  have ιfix : ∀ (σ : L ≃ₐ[ℚ] L) (P : E.Point), Point.map (W' := E) σ.toAlgHom (ι P) = ι P :=
    fun σ P => Point.map_baseChange (W' := E) σ.toAlgHom P
  set N := (nsmulAddMonoidHom (α := E.Point) 2).range with hN
  set H := (nsmulAddMonoidHom (α := (E⁄L).Point) 2).range with hH
  -- `V` = kernel of `E(ℚ)/2E(ℚ) → E(L)/2E(L)`, lifted to `E(ℚ)`
  let V : AddSubgroup E.Point := ((QuotientAddGroup.mk' H).comp ι).ker
  have memV : ∀ P : E.Point, P ∈ V ↔ ι P ∈ H := fun P => by
    simp only [V, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
  have hNV : N ≤ V := by
    rintro _ ⟨P, rfl⟩
    rw [memV]
    exact ⟨ι P, by simp⟩
  -- `E(ℚ)/V` embeds in the finite group `E(L)/2E(L)`
  have hV : V.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    have : Nonempty ((QuotientAddGroup.mk' H).comp ι).range := ⟨⟨0, zero_mem _⟩⟩
    exact Nat.card_pos.ne'
  -- `V/2E(ℚ)` is finite: the cocycle `σ ↦ σQ - Q` of a half `Q` of `P` in `E(L)`
  have hrel : N.relIndex V ≠ 0 := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_ne_zero_iff_finite]
    have hex : ∀ v : V, ∃ Q : (E⁄L).Point, 2 • Q = ι v := fun v => by
      obtain ⟨Q, hQ⟩ := (memV v).1 v.2
      exact ⟨Q, hQ⟩
    choose Q hQ using hex
    let c : V → (L ≃ₐ[ℚ] L) → (E⁄L).Point := fun v σ => Point.map (W' := E) σ.toAlgHom (Q v) - Q v
    have hc2 : ∀ v σ, c v σ ∈ {P : (E⁄L).Point | 2 • P = 0} := by
      intro v σ
      simp only [c, Set.mem_setOf_eq, smul_sub, ← map_nsmul, hQ, ιfix, sub_self]
    have hcfin : (Set.range c).Finite := by
      refine Set.Finite.subset (Set.Finite.pi (t := fun _ => {P : (E⁄L).Point | 2 • P = 0})
        fun _ => two_torsion_finite _) ?_
      rintro _ ⟨v, rfl⟩ σ _
      exact hc2 v σ
    have hinj : ∀ v w : V, c v = c w → ((v : E.Point) - w) ∈ N := by
      intro v w h
      have hfix : ∀ σ : L ≃ₐ[ℚ] L, Point.map (W' := E) σ.toAlgHom (Q v - Q w) = Q v - Q w := by
        intro σ
        have := congrFun h σ
        simp only [c] at this
        rw [map_sub]
        exact sub_eq_sub_iff_sub_eq_sub.mp this
      obtain ⟨R, hR⟩ := exists_of_fixed (Q v - Q w) hfix
      refine ⟨R, ?_⟩
      apply ιinj
      change ι (2 • R) = ι (v - w)
      rw [map_nsmul, map_sub, show ι R = Q v - Q w from hR, smul_sub, hQ, hQ]
    have : Finite (Set.range c) := hcfin.to_subtype
    choose rep hrep using fun f : Set.range c => f.2
    refine Finite.of_surjective
      (fun f : Set.range c => (QuotientAddGroup.mk (rep f) : V ⧸ N.addSubgroupOf V)) ?_
    intro q
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨⟨c v, v, rfl⟩, ?_⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have := hinj (rep ⟨c v, v, rfl⟩) v (hrep _)
    have h2 := N.neg_mem this
    simpa [neg_sub, sub_eq_neg_add] using h2
  have := AddSubgroup.relIndex_mul_index hNV
  rw [← AddSubgroup.index_ne_zero_iff_finite, ← this]
  exact mul_ne_zero hrel hV

end GalDesc2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1.H3 :=
  GalDesc2.descent
