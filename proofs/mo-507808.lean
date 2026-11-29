import OMAStatements.S_mo_507808

-- Problem: MO 507808 disproof: char 2 power series counterexample, isomorphism over K does not descend to a maximal subfield
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_507808.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO507808

noncomputable section

private abbrev F := RatFunc (ZMod 2)
private abbrev k := RatFunc F
private abbrev R₀ := PowerSeries k

private def A₀ : F := RatFunc.X
private def A : R₀ := PowerSeries.C (RatFunc.C A₀)
private def U : R₀ := PowerSeries.C RatFunc.X
private def V : R₀ := PowerSeries.X
private def B : R₀ := U ^ 2 + A * V ^ 2

private theorem square_in_ring {D L : Type*} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Field L] [Algebra D L] [IsFractionRing D L]
    (d : D) (x : L) (h : x ^ 2 = algebraMap D L d) :
    ∃ y : D, y ^ 2 = d := by
  have hi : IsIntegral D (x ^ 2) := h ▸ isIntegral_algebraMap
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  exact ⟨y, IsFractionRing.injective D L (by simpa only [map_pow] using h)⟩

private theorem A₀_nonsquare (x : F) : x ^ 2 ≠ A₀ := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa [A₀] using h.symm)
  have e := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hx hx, A₀, RatFunc.intDegree_X] at e
  omega

private theorem A_nonsquare (x : FractionRing R₀) :
    x ^ 2 ≠ algebraMap R₀ (FractionRing R₀) A := by
  intro hx
  obtain ⟨y, hy⟩ := square_in_ring A x hx
  have hk : (PowerSeries.constantCoeff y) ^ 2 = RatFunc.C A₀ := by
    simpa [A] using congrArg PowerSeries.constantCoeff hy
  have hk' : (PowerSeries.constantCoeff y) ^ 2 =
      algebraMap (Polynomial F) k (Polynomial.C A₀) := by simpa using hk
  obtain ⟨p, hp⟩ := square_in_ring _ _ hk'
  exact A₀_nonsquare (p.eval 0) (by
    simpa using congrArg (Polynomial.evalRingHom (0 : F)) hp)

private def coeffMap : F →+* R₀ := PowerSeries.C.comp RatFunc.C
private def specialize : Polynomial F →+* R₀ := Polynomial.eval₂RingHom coeffMap B

private theorem denominator_unit (p : nonZeroDivisors (Polynomial F)) :
    IsUnit (specialize p) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply IsUnit.mk0 _
  have hinj := transcendental_iff_injective.mp
    ((RatFunc.transcendental_X (K := F)).pow (by decide : 0 < 2))
  have he : PowerSeries.constantCoeff (specialize p) =
      Polynomial.aeval ((RatFunc.X : k) ^ 2) (p : Polynomial F) := by
    change PowerSeries.constantCoeff ((p : Polynomial F).eval₂ coeffMap B) = _
    rw [Polynomial.hom_eval₂]
    simp [Polynomial.aeval_def, B, A, V, U, coeffMap, RatFunc.algebraMap_eq_C]
    rfl
  rw [he]
  exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp p.property)
    (hinj (h.trans (map_zero _).symm))

private def seed : k →+* R₀ := IsLocalization.lift (S := k) denominator_unit

private theorem A_mem_seed : A ∈ seed.range := by
  refine ⟨algebraMap (Polynomial F) k (Polynomial.C A₀), ?_⟩
  rw [seed, IsLocalization.lift_eq]
  simp [specialize, coeffMap, A]

private theorem B_mem_seed : B ∈ seed.range := by
  refine ⟨algebraMap (Polynomial F) k Polynomial.X, ?_⟩
  rw [seed, IsLocalization.lift_eq]
  simp [specialize]

private theorem seed_field : IsField seed.range := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  rintro ⟨_, x, rfl⟩ hx
  have hx' : x ≠ 0 := by rintro rfl; exact hx (by ext; simp)
  refine ⟨⟨seed x⁻¹, x⁻¹, rfl⟩, Subtype.ext ?_⟩
  change seed x * seed x⁻¹ = 1
  rw [← map_mul, mul_inv_cancel₀ hx', map_one]

private theorem extend_field {D : Type} [CommRing D] [IsDomain D]
    (T : Subring D) (hT : IsField T) :
    ∃ S : Subring D, T ≤ S ∧ OMA.S_mo_507808.IsMaximalSubfield S := by
  obtain ⟨S, hTS, hm⟩ := zorn_le_nonempty₀ {W : Subring D | IsField W}
    (fun c hc hchain y hy => by
      refine ⟨sSup c, ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩, fun _ h => le_sSup h⟩
      intro a ha
      obtain ⟨W, hW, haw⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn).mp a.2
      have hne : (⟨a.val, haw⟩ : W) ≠ 0 := fun e => ha (Subtype.ext (congrArg (fun t : W => (t : D)) e))
      obtain ⟨b, hb⟩ := (hc hW).mul_inv_cancel hne
      exact ⟨⟨b.val, le_sSup hW b.2⟩, Subtype.ext (congrArg (fun t : W => (t : D)) hb)⟩) T hT
  exact ⟨S, hTS, hm.prop, fun W hW hSW => le_antisymm (hm.le_of_ge hW hSW) hSW⟩

end
end MO507808

namespace MO507808
open Polynomial
noncomputable section

def quad {F : Type*} [CommRing F] (a : F) : Polynomial F := X ^ 2 - C a

theorem quad_eval {F D : Type*} [CommRing F] [CommRing D] (i : F →+* D) (x : D) (a : F) :
    (quad a).eval₂ i x = x^2 - i a := by simp [quad]

theorem quad_irr {F : Type*} [Field F] {a : F}
    (ha : ∀ w : F, w ^ 2 ≠ a) : Irreducible (quad a) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [quad]
  · intro x h
    apply ha x
    simpa [IsRoot, quad, sub_eq_zero] using h

theorem quad_root {F : Type*} [CommRing F] (a : F) :
    AdjoinRoot.root (quad a) ^ 2 = algebraMap F _ a := by
  have h := AdjoinRoot.eval₂_root (quad a)
  exact sub_eq_zero.mp ((quad_eval _ _ _).symm.trans h)

theorem quad_rep {F : Type*} [CommRing F] (a : F) (z : AdjoinRoot (quad a)) :
    ∃ c d : F, z = algebraMap F _ c + algebraMap F _ d * AdjoinRoot.root (quad a) := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C c => exact ⟨c, 0, by simp⟩
    | add p q hp hq =>
      obtain ⟨c, d, hc⟩ := hp
      obtain ⟨e, f, he⟩ := hq
      exact ⟨c + e, d + f, by rw [map_add, hc, he, map_add, map_add]; ring⟩
    | monomial n t ih =>
      obtain ⟨c, d, hc⟩ := ih
      refine ⟨d * a, c, ?_⟩
      rw [pow_succ, ← mul_assoc, map_mul, hc, AdjoinRoot.mk_X, map_mul]
      linear_combination (algebraMap F _ d) * quad_root a

theorem quad_coeff_unique {F : Type*} [Field F] [CharP F 2] {a c d u v : F}
    (ha : ∀ w : F, w ^ 2 ≠ a) (h : c ^ 2 + a * d ^ 2 = u ^ 2 + a * v ^ 2) :
    d = v := by
  by_contra hn
  have hd := sub_ne_zero.mpr hn
  apply ha ((c - u) / (d - v))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hd)]
  have sub_sq_char (x y : F) : (x - y) ^ 2 = x ^ 2 - y ^ 2 := by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, CharTwo.sub_eq_add]
  rw [sub_sq_char, sub_sq_char]
  have ht : d^2 - v^2 = v^2 - d^2 := by simp only [CharTwo.sub_eq_add]; ring
  rw [ht]
  linear_combination h

theorem quad_iso {F : Type*} [Field F] [CharP F 2] {a b u v : F}
    (hi : Irreducible (quad a)) (hj : Irreducible (quad b))
    (hb : b = u ^ 2 + a * v ^ 2) (hv : v ≠ 0) :
    Nonempty (AdjoinRoot (quad a) ≃ₐ[F] AdjoinRoot (quad b)) := by
  let : Fact (Irreducible (quad a)) := ⟨hi⟩
  let : Fact (Irreducible (quad b)) := ⟨hj⟩
  let j := algebraMap F (AdjoinRoot (quad a))
  let k := algebraMap F (AdjoinRoot (quad b))
  let x := AdjoinRoot.root (quad a)
  let y := AdjoinRoot.root (quad b)
  let : CharP (AdjoinRoot (quad a)) 2 := charP_of_injective_ringHom j.injective 2
  have hh : (quad b).eval₂ (Algebra.ofId F (AdjoinRoot (quad a))) (j u + j v * x) = 0 := by
    change (quad b).eval₂ j (j u + j v * x) = 0
    rw [quad_eval, sub_eq_zero]
    rw [CharTwo.add_sq, mul_pow, show x^2 = j a from quad_root a, hb, map_add,
      map_mul, map_pow, map_pow]
    ring
  let phi := AdjoinRoot.liftAlgHom (quad b) (Algebra.ofId F _) _ hh
  have hy : phi y = j u + j v * x := AdjoinRoot.liftAlgHom_root .. 
  have hk (s : F) : phi (k s) = j s := phi.commutes s
  have hsur : Function.Surjective phi := by
    intro z
    obtain ⟨c, d, hz⟩ := quad_rep a z
    refine ⟨k c + k (d / v) * (y - k u), ?_⟩
    rw [map_add, map_mul, map_sub, hy, hk, hk, hk, add_sub_cancel_left]
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ d hv]
    exact hz.symm
  exact ⟨(AlgEquiv.ofBijective phi ⟨phi.injective, hsur⟩).symm⟩

theorem quad_coeff {F : Type*} [Field F] [CharP F 2] {a b : F}
    (hi : Irreducible (quad a))
    (e : AdjoinRoot (quad a) ≃ₐ[F] AdjoinRoot (quad b)) :
    ∃ c d : F, b = c^2 + a*d^2 := by
  let : Fact (Irreducible (quad a)) := ⟨hi⟩
  let j := algebraMap F (AdjoinRoot (quad a))
  let : CharP (AdjoinRoot (quad a)) 2 := charP_of_injective_ringHom j.injective 2
  obtain ⟨c, d, h⟩ := quad_rep a (e.symm (AdjoinRoot.root (quad b)))
  refine ⟨c, d, j.injective ?_⟩
  have h' := congrArg e.symm (quad_root b)
  rw [map_pow, e.symm.commutes, h, CharTwo.add_sq, mul_pow, quad_root] at h'
  rw [map_add, map_mul, map_pow, map_pow, mul_comm (j a)]
  exact h'.symm

theorem refute {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CharP R 2]
    (S : Subring R) (hS : OMA.S_mo_507808.IsMaximalSubfield S) (a b : S) (u v : R)
    (hv : v ≠ 0) (hnv : ¬ IsUnit v) (hb : (b : R) = u ^ 2 + (a : R) * v ^ 2)
    (ha : ∀ w : FractionRing R, w ^ 2 ≠ algebraMap R (FractionRing R) (a : R)) :
    ¬ (type_of% @OMA.S_mo_507808.main) := by
  intro H
  let : Field S := hS.1.toField
  let : CharP S 2 := S.subtype.charP Subtype.val_injective 2
  let j := algebraMap R (FractionRing R)
  let emb := j.comp S.subtype
  have hinj : Function.Injective j := IsFractionRing.injective R _
  have hv' : j v ≠ 0 := fun h => hv (hinj (h.trans (map_zero j).symm))
  have hb' : emb b = (j u)^2 + emb a * (j v)^2 := by
    simpa only [emb, RingHom.comp_apply, Subring.subtype_apply, map_add, map_mul, map_pow]
      using congrArg j hb
  have nb : ∀ w : FractionRing R, w ^ 2 ≠ emb b := by
    intro w hw
    apply hv'
    exact (quad_coeff_unique (a := emb a) (c := w) (d := 0) ha (by simpa [hw] using hb')).symm
  have ia := quad_irr (a := emb a) ha
  have ib := quad_irr nb
  have lift_ns (t : S) (h : ∀ w : FractionRing R, w ^ 2 ≠ emb t) :
      Irreducible (quad t) := quad_irr fun w hw => h (emb w) (by rw [← map_pow, hw])
  have isa := lift_ns a ha
  have isb := lift_ns b nb
  have hm (t : S) : (quad t).map emb = quad (emb t) := by simp [quad]
  have he := H R inferInstance S hS (quad a) (quad b) isa isb
  change Irreducible ((quad a).map emb) → Irreducible ((quad b).map emb) →
      Nonempty (AdjoinRoot ((quad a).map emb) ≃ₐ[FractionRing R] AdjoinRoot ((quad b).map emb)) →
      Nonempty (AdjoinRoot (quad a) ≃ₐ[S] AdjoinRoot (quad b)) at he
  rw [hm, hm] at he
  obtain ⟨e⟩ := he ia ib (quad_iso ia ib hb' hv')
  obtain ⟨c, d, h⟩ := quad_coeff isa e
  have hh : (emb c)^2 + emb a * (emb d)^2 = (j u)^2 + emb a * (j v)^2 := by
    rw [← hb', h, map_add, map_mul, map_pow, map_pow]
  have hd : (d : R) = v := hinj (quad_coeff_unique ha hh)
  have hd0 : d ≠ 0 := fun h => hv (by simpa [h] using hd.symm)
  exact hnv (hd ▸ (isUnit_iff_ne_zero.mpr hd0).map S.subtype)

end
end MO507808

open MO507808 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507808.main) := by
  letI : CharP F 2 := charP_of_injective_ringHom (RatFunc.C (K := ZMod 2)).injective 2
  letI : CharP k 2 := charP_of_injective_ringHom (RatFunc.C (K := F)).injective 2
  letI : CharP R₀ 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R := k)) 2
  obtain ⟨S, hS, hm⟩ := extend_field seed.range seed_field
  exact refute S hm ⟨A, hS A_mem_seed⟩ ⟨B, hS B_mem_seed⟩ U V
    PowerSeries.X_ne_zero (by
      intro hv
      have h := PowerSeries.isUnit_iff_constantCoeff.mp hv
      simp [V] at h) rfl A_nonsquare
