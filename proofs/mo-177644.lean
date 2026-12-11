import OMAStatements.S_mo_177644
import Mathlib

/-!
Everything follows from two facts about `MvPolynomial.map`: twisting by `a` after twisting by
`b` is the identity when `a ∘ b = id` (`map_map`, `map_id`), and
`a (eval P (map b f)) = eval (a ∘ P) f` (`eval_map`, `eval₂_comp_left`).  The statements on
ideals and zero loci are then obtained by unfolding membership and using injectivity of `sigma`.
-/

open OMA.S_mo_177644 in
theorem OMA.solution : type_of% @OMA.S_mo_177644.main := by
  intro k _ sigma m
  have hTT : ∀ (a b : k ≃+* k), (∀ x, a (b x) = x) → ∀ f : MvPolynomial (Fin m) k,
      twistPoly m a (twistPoly m b f) = f := by
    intro a b hab f
    have hcomp : (a : k →+* k).comp (b : k →+* k) = RingHom.id k := RingHom.ext hab
    show MvPolynomial.map (a : k →+* k) (MvPolynomial.map (b : k →+* k) f) = f
    rw [MvPolynomial.map_map, hcomp, MvPolynomial.map_id]
  have hEv : ∀ (a b : k ≃+* k), (∀ x, a (b x) = x) → ∀ (f : MvPolynomial (Fin m) k)
      (P : Fin m → k), a (MvPolynomial.eval P (twistPoly m b f)) = MvPolynomial.eval (a ∘ P) f := by
    intro a b hab f P
    have hcomp : (a : k →+* k).comp (b : k →+* k) = RingHom.id k := RingHom.ext hab
    have h := MvPolynomial.eval₂_comp_left (a : k →+* k) (b : k →+* k) P f
    rw [hcomp] at h
    have h2 : MvPolynomial.eval P (twistPoly m b f) =
        MvPolynomial.eval₂ (b : k →+* k) P f := MvPolynomial.eval_map _ _ _
    rw [h2]
    exact h
  have hCo : ∀ (a b : k ≃+* k), (∀ x, a (b x) = x) → ∀ (P : Fin m → k),
      Ideal.comap (twistPoly m b) (pointIdeal P) = pointIdeal (a ∘ P) := by
    intro a b hab P
    ext f
    rw [Ideal.mem_comap, pointIdeal, pointIdeal, RingHom.mem_ker, RingHom.mem_ker,
      ← hEv a b hab f P]
    exact (map_eq_zero_iff a a.injective).symm
  have hT1 := hTT sigma sigma.symm sigma.apply_symm_apply
  have hT2 := hTT sigma.symm sigma sigma.symm_apply_apply
  have hs := hEv sigma sigma.symm sigma.apply_symm_apply
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun f => ⟨hT1 f, hT2 f⟩
  · exact fun c => MvPolynomial.map_C _ c
  · exact fun i => MvPolynomial.map_X _ i
  · intro f d
    constructor
    · exact fun h => h.map _
    · intro h
      have h2 : (twistPoly m sigma (twistPoly m sigma.symm f)).IsHomogeneous d := h.map _
      rwa [hT1] at h2
  · exact hs
  · intro idx F P
    constructor
    · intro h j
      rw [← hs (F j) P, show MvPolynomial.eval P (twistPoly m sigma.symm (F j)) = 0 from h j,
        map_zero]
    · intro h j
      have h1 := hs (F j) P
      rw [show MvPolynomial.eval (sigma ∘ P) (F j) = 0 from h j] at h1
      exact (map_eq_zero_iff sigma sigma.injective).mp h1
  · intro P
    exact exists_congr fun i => not_congr (map_eq_zero_iff sigma sigma.injective).symm
  · intro P Q
    constructor
    · rintro ⟨lam, hl, h⟩
      refine ⟨sigma lam, (map_ne_zero_iff sigma sigma.injective).mpr hl, fun i => ?_⟩
      show sigma (Q i) = sigma lam * sigma (P i)
      rw [h i, map_mul]
    · rintro ⟨lam, hl, h⟩
      refine ⟨sigma.symm lam, (map_ne_zero_iff sigma.symm sigma.symm.injective).mpr hl,
        fun i => ?_⟩
      apply sigma.injective
      rw [map_mul, sigma.apply_symm_apply]
      exact h i
  · exact hCo sigma sigma.symm sigma.apply_symm_apply
  · intro P i
    have h1 : twistPoly m sigma.symm (MvPolynomial.X i) = MvPolynomial.X i :=
      MvPolynomial.map_X _ i
    have h2 : twistPoly m sigma.symm (MvPolynomial.C (sigma (P i))) = MvPolynomial.C (P i) :=
      (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C (sigma.symm_apply_apply (P i)))
    rw [map_sub, h1, h2]
  · intro idx F
    apply le_antisymm
    · intro f hf
      have h1 : Ideal.span (Set.range fun j => twistPoly m sigma.symm (F j)) ≤
          Ideal.comap (twistPoly m sigma) (Ideal.span (Set.range F)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        show twistPoly m sigma (twistPoly m sigma.symm (F j)) ∈ Ideal.span (Set.range F)
        rw [hT1]
        exact Ideal.subset_span ⟨j, rfl⟩
      have h2 := h1 (Ideal.mem_comap.mp hf)
      rw [Ideal.mem_comap, hT1] at h2
      exact h2
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      show twistPoly m sigma.symm (F j) ∈
        Ideal.span (Set.range fun j => twistPoly m sigma.symm (F j))
      exact Ideal.subset_span ⟨j, rfl⟩
  · exact hCo sigma.symm sigma sigma.symm_apply_apply
