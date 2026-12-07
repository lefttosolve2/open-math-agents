import OMAStatements.S_mo_368810
import Mathlib

open OMA.S_mo_368810
open Polynomial

private lemma graphChart_surj : Function.Surjective graphChart := by
  intro p
  refine ⟨p.map (algebraMap ℂ Base), ?_⟩
  change Polynomial.eval₂ Base.val.toRingHom X (p.map (algebraMap ℂ Base)) = p
  rw [Polynomial.eval₂_map]
  have hcomp : Base.val.toRingHom.comp (algebraMap ℂ Base) = Polynomial.C :=
    RingHom.ext fun c => Base.val.commutes c
  rw [hcomp, Polynomial.eval₂_C_X]

private lemma generic_x_ne_zero : generic x ≠ 0 := by
  intro h
  have h0 : x = 0 := IsFractionRing.injective Base (FractionRing Base) (by simpa [generic] using h)
  have hx : xPoly = 0 := congrArg Subtype.val h0
  have hev := congrArg (Polynomial.eval (0 : ℂ)) hx
  simp [xPoly] at hev

private lemma node_x_eq_zero : node x = 0 := by
  simp [node, x, xPoly]

private lemma node_y_eq_zero : node y = 0 := by
  simp [node, y, yPoly, xPoly]

private lemma graphChart_quad : graphChart quadRelation = 0 := by
  simp [graphChart, quadRelation, x, xPoly]

private lemma graphChart_linear : graphChart linearRelation = 0 := by
  simp [graphChart, linearRelation, x, y, yPoly]
  ring

private lemma graphFiber_iff_xy {F : Type*} [Field F] [Algebra ℂ F]
    (b : Base →ₐ[ℂ] F) (r : F) :
    GraphFiber b r ↔ (Polynomial.aeval r xPoly = b x ∧ Polynomial.aeval r yPoly = b y) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [GraphFiber, x] using congrArg (fun f => f x) h
    · simpa [GraphFiber, y] using congrArg (fun f => f y) h
  · rintro ⟨hx, hy⟩
    ext ⟨z, hz⟩
    change Polynomial.aeval r z = b ⟨z, hz⟩
    induction hz using Algebra.adjoin_induction with
    | mem p hp =>
      rcases hp with rfl | rfl
      · exact hx
      · exact hy
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact (b.commutes c).symm
    | add p q hp hq ihp ihq =>
      change Polynomial.aeval r (p + q) = b (⟨p, hp⟩ + ⟨q, hq⟩)
      rw [map_add, map_add, ihp, ihq]
    | mul p q hp hq ihp ihq =>
      change Polynomial.aeval r (p * q) = b (⟨p, hp⟩ * ⟨q, hq⟩)
      rw [map_mul, map_mul, ihp, ihq]

private lemma base_rel : y ^ 2 = x ^ 2 * (x + 1) := by
  ext
  simp [x, y, xPoly, yPoly]
  ring

private lemma eval_map_eq_zero_of_graphFiber {F : Type*} [Field F] [Algebra ℂ F]
    {b : Base →ₐ[ℂ] F} {r : F} (hb : GraphFiber b r)
    {p : Base[X]} (hp : graphChart p = 0) :
    (p.map b.toRingHom).eval r = 0 := by
  rw [Polynomial.eval_map]
  have hcomp : b.toRingHom = (Polynomial.aeval r).toRingHom.comp Base.val.toRingHom := by
    ext z
    exact (congrArg (fun f => f z) hb).symm
  rw [hcomp]
  have hev : (Polynomial.aeval r).toRingHom (p.eval₂ Base.val.toRingHom (X : ℂ[X])) =
      p.eval₂ ((Polynomial.aeval r).toRingHom.comp Base.val.toRingHom) r := by
    rw [Polynomial.hom_eval₂]
    simp
  rw [← hev]
  change Polynomial.aeval r (graphChart p) = 0
  rw [hp, map_zero]

private lemma pointDeg_affine {F : Type*} [Field F] (a : F) :
    pointDegree (affinePoint a) = 1 := by
  simp [pointDegree, affinePoint]

private lemma primeDivisor_affine {F : Type*} [Field F] (a : F) :
    pointCycle (affinePoint a) - pointCycle none ∈ Principal F := by
  let p : {p : F[X] // p.Monic ∧ Irreducible p} :=
    ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩
  have hmem : primeDivisor p ∈ Principal F := AddSubgroup.subset_closure ⟨p, rfl⟩
  have hdeg : pointDegree (some p) = (1 : ℤ) := by
    simp [pointDegree, p]
  simpa [primeDivisor, p, affinePoint, hdeg] using hmem

private noncomputable def degHom : ZeroCycle ℂ →+ ℤ where
  toFun z := z.sum fun p n => n * pointDegree p
  map_zero' := by simp
  map_add' z w := Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)

private lemma degHom_pointCycle (p : ClosedPoint ℂ) :
    degHom (pointCycle p) = pointDegree p := by
  change (pointCycle p).sum (fun q n => n * pointDegree q) = pointDegree p
  simp [pointCycle, Finsupp.sum_single_index]

private lemma degHom_eq_zero_of_principal {z : ZeroCycle ℂ} (hz : z ∈ Principal ℂ) :
    degHom z = 0 := by
  have hle : Principal ℂ ≤ degHom.ker := by
    rw [Principal, AddSubgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, primeDivisor, map_sub, map_zsmul,
      degHom_pointCycle]
    have hnone : pointDegree (none : ClosedPoint ℂ) = 1 := rfl
    rw [hnone, smul_eq_mul, mul_one, sub_self]
  exact hle hz

theorem OMA.solution : type_of% @OMA.S_mo_368810.main := by
  refine ⟨graphChart_surj, generic_x_ne_zero, node_x_eq_zero, graphChart_quad, graphChart_linear,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ b u hu
    have hsq : u ^ 2 = 0 := by simpa using hu.1
    exact sq_eq_zero_iff.mp hsq
  · intro F _ _ b hb
    have hby2 : b y ^ 2 = b x ^ 2 * (b x + 1) := by
      have h := congrArg b base_rel
      simpa [map_pow, map_mul, map_add, map_one] using h
    have hfib : ∀ r : F, GraphFiber b r ↔ r = b y / b x := by
      intro r
      rw [graphFiber_iff_xy]
      constructor
      · rintro ⟨hx, hy⟩
        have hx' : r ^ 2 - 1 = b x := by simpa [xPoly] using hx
        have hy' : r * (r ^ 2 - 1) = b y := by simpa [yPoly, xPoly] using hy
        rw [hx'] at hy'
        exact eq_div_of_mul_eq hb hy'
      · intro hr
        subst hr
        have hx : Polynomial.aeval (b y / b x) xPoly = b x := by
          simp only [xPoly, map_sub, map_pow, aeval_X, map_one]
          field_simp [hb]
          linear_combination hby2
        have hy : Polynomial.aeval (b y / b x) yPoly = b y := by
          simp only [yPoly, map_mul, aeval_X, hx]
          exact div_mul_cancel₀ (b y) hb
        exact ⟨hx, hy⟩
    refine ⟨hfib, ?_, ?_⟩
    · apply le_antisymm
      · rw [fiberIdeal, Ideal.map_le_iff_le_comap]
        intro p hp
        rw [Ideal.mem_comap, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]
        exact eval_map_eq_zero_of_graphFiber ((hfib (b y / b x)).2 rfl) hp
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        have hlin : linearRelation ∈ RingHom.ker graphChart := graphChart_linear
        have hmem : linearRelation.map b.toRingHom ∈ fiberIdeal b :=
          Ideal.mem_map_of_mem _ hlin
        have hmul : C (b x)⁻¹ * linearRelation.map b.toRingHom ∈ fiberIdeal b :=
          Ideal.mul_mem_left _ _ hmem
        have heq : C (b x)⁻¹ * linearRelation.map b.toRingHom = X - C (b y / b x) := by
          simp only [linearRelation, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, C_1, one_mul, ← C_mul,
            inv_mul_eq_div]
        rwa [heq] at hmul
    · rw [RationallyEquivalent]
      have h1 := primeDivisor_affine (b y / b x)
      have h2 := primeDivisor_affine (0 : F)
      have hsub := AddSubgroup.sub_mem (Principal F) h1 h2
      simpa [sub_sub_sub_cancel_right] using hsub
  · intro r
    rw [graphFiber_iff_xy]
    constructor
    · rintro ⟨hx, _⟩
      have hx' : r ^ 2 - 1 = 0 := by simpa [xPoly, node_x_eq_zero] using hx
      have hfac : (r - 1) * (r + 1) = 0 := by linear_combination hx'
      rcases mul_eq_zero.mp hfac with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · rintro (rfl | rfl)
      · simp [xPoly, yPoly, node_x_eq_zero, node_y_eq_zero]
      · simp [xPoly, yPoly, node_x_eq_zero, node_y_eq_zero]
  · apply le_antisymm
    · rw [fiberIdeal, Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      have hfib1 : GraphFiber node (1 : ℂ) := by
        rw [graphFiber_iff_xy]
        simp [xPoly, yPoly, node_x_eq_zero, node_y_eq_zero]
      have hfibm1 : GraphFiber node (-1 : ℂ) := by
        rw [graphFiber_iff_xy]
        simp [xPoly, yPoly, node_x_eq_zero, node_y_eq_zero]
      have ev1 : (p.map node.toRingHom).eval 1 = 0 := eval_map_eq_zero_of_graphFiber hfib1 hp
      have evm1 : (p.map node.toRingHom).eval (-1) = 0 := eval_map_eq_zero_of_graphFiber hfibm1 hp
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ev1
      have hqev : q.eval (-1) = 0 := by
        have := congrArg (Polynomial.eval (-1)) hq
        rw [evm1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
        have hne : (-1 : ℂ) - 1 ≠ 0 := by norm_num
        exact (mul_eq_zero.mp this.symm).resolve_left hne
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.2 hqev
      refine ⟨q', ?_⟩
      change map node.toRingHom p = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) * q'
      rw [hq, hq']
      ring
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have hquad : quadRelation ∈ RingHom.ker graphChart := graphChart_quad
      have hmem : quadRelation.map node.toRingHom ∈ fiberIdeal node :=
        Ideal.mem_map_of_mem _ hquad
      have heq : quadRelation.map node.toRingHom = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
        rw [quadRelation, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C]
        change X ^ 2 - C (node (x + 1)) = (X - C (1 : ℂ)) * (X - C (-1 : ℂ))
        rw [map_add, map_one, node_x_eq_zero, zero_add]
        simp only [map_one, map_neg]
        ring
      rwa [heq] at hmem
  · intro h
    have hdeg := degHom_eq_zero_of_principal h
    simp only [map_sub, map_add, degHom_pointCycle, pointDeg_affine] at hdeg
    norm_num at hdeg
