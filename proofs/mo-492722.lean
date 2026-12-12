import OMAStatements.S_mo_492722

/-
Crux: for every pair of types Λ and k with CommRing Λ, Field k and Algebra Λ k,
every n : ℕ, and every Λ-algebra homomorphism
L : MvPowerSeries (Fin n) Λ →ₐ[Λ] TrivSqZeroExt k k satisfying
∀ f, (L f).fst = algebraMap Λ k (MvPowerSeries.constantCoeff f),
one has, for every f : MvPowerSeries (Fin n) Λ,
(L f).snd = ∑ i : Fin n, algebraMap Λ k
  (MvPowerSeries.coeff (Finsupp.single i 1) f) * (L (MvPowerSeries.X i)).snd.
-/

open scoped BigOperators
open OMA.S_mo_492722 MvPowerSeries

namespace OMA

private noncomputable def linearPart {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {n : ℕ} (v : Fin n → k) (f : MvPowerSeries (Fin n) Λ) : k :=
  ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) f) * v i

private theorem coeff_mul_var {Λ : Type*} [CommRing Λ] {n : ℕ}
    (i : Fin n) (f g : MvPowerSeries (Fin n) Λ) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
      coeff (Finsupp.single i 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff]

private noncomputable def firstOrderEval {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {n : ℕ} (v : Fin n → k) : MvPowerSeries (Fin n) Λ →ₐ[Λ] DualNumbers k where
  toFun f := ⟨algebraMap Λ k (constantCoeff f), linearPart v f⟩
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp [linearPart]
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [linearPart, coeff_one, Finsupp.single_ne_zero]
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · change algebraMap Λ k (constantCoeff (f + g)) = _ + _
      simp
    · change linearPart v (f + g) = linearPart v f + linearPart v g
      simp [linearPart, add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · change algebraMap Λ k (constantCoeff (f * g)) = _ * _
      simp
    · change linearPart v (f * g) =
        algebraMap Λ k (constantCoeff f) * linearPart v g +
          linearPart v f * algebraMap Λ k (constantCoeff g)
      simp only [linearPart, coeff_mul_var, map_add, map_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  commutes' r := by
    change (⟨algebraMap Λ k (constantCoeff ((algebraMap Λ (MvPowerSeries (Fin n) Λ)) r)),
      linearPart v ((algebraMap Λ (MvPowerSeries (Fin n) Λ)) r)⟩ : DualNumbers k) =
        ⟨algebraMap Λ k r, 0⟩
    apply TrivSqZeroExt.ext <;>
      simp [MvPowerSeries.algebraMap_apply, linearPart, coeff_C, Finsupp.single_ne_zero]

private theorem linearPart_X {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {n : ℕ} (v : Fin n → k) (i : Fin n) :
    linearPart v (X i : MvPowerSeries (Fin n) Λ) = v i := by
  classical
  simp [linearPart, coeff_X, Finsupp.single_left_inj]

-- Assign every nonconstant monomial to the least variable dividing it.
private noncomputable def variableTail {Λ : Type*} [CommRing Λ] {n : ℕ}
    (f : MvPowerSeries (Fin n) Λ) (i : Fin n) : MvPowerSeries (Fin n) Λ :=
  fun a =>
    let d := a + Finsupp.single i 1
    if d.support.min = (i : WithTop (Fin n)) then coeff d f else 0

private theorem coeff_variableTail {Λ : Type*} [CommRing Λ] {n : ℕ}
    (f : MvPowerSeries (Fin n) Λ) (i : Fin n) (a : Fin n →₀ ℕ) :
    coeff a (variableTail f i) =
      if (a + Finsupp.single i 1).support.min = (i : WithTop (Fin n))
      then coeff (a + Finsupp.single i 1) f else 0 := rfl

private theorem constantCoeff_variableTail {Λ : Type*} [CommRing Λ] {n : ℕ}
    (f : MvPowerSeries (Fin n) Λ) (i : Fin n) :
    constantCoeff (variableTail f i) = coeff (Finsupp.single i 1) f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_variableTail]
  simp [Finsupp.support_single_ne_zero, Finset.min_singleton]

private theorem expand_variables {Λ : Type*} [CommRing Λ] {n : ℕ}
    (f : MvPowerSeries (Fin n) Λ) :
    f = C (constantCoeff f) + ∑ i, X i * variableTail f i := by
  classical
  apply MvPowerSeries.ext
  intro d
  simp only [map_add, map_sum, coeff_C, X, coeff_monomial_mul, one_mul]
  by_cases hd : d = 0
  · subst d
    simp [Finsupp.single_le_iff, coeff_zero_eq_constantCoeff]
  · rw [if_neg hd, zero_add]
    have hsupport : d.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Finsupp.support_eq_empty.not.mpr hd)
    let i := d.support.min' hsupport
    have hmin : d.support.min = (i : WithTop (Fin n)) := (Finset.coe_min' hsupport).symm
    have hi : Finsupp.single i 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupport)))
    have hshift (j : Fin n) (hj : Finsupp.single j 1 ≤ d) :
        coeff (d - Finsupp.single j 1) (variableTail f j) =
          if d.support.min = (j : WithTop (Fin n)) then coeff d f else 0 := by
      rw [coeff_variableTail, tsub_add_cancel_of_le hj]
    rw [Finset.sum_eq_single i]
    · rw [if_pos hi, hshift i hi, if_pos hmin]
    · intro j _ hji
      by_cases hj : Finsupp.single j 1 ≤ d
      · rw [if_pos hj, hshift j hj, hmin, if_neg]
        exact fun h => hji (WithTop.coe_eq_coe.mp h).symm
      · exact if_neg hj
    · simp

private theorem tangent_snd {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {n : ℕ} (L : MvPowerSeries (Fin n) Λ →ₐ[Λ] DualNumbers k)
    (hL : ∀ f, (L f).fst = algebraMap Λ k (constantCoeff f))
    (f : MvPowerSeries (Fin n) Λ) :
    (L f).snd = linearPart (fun i => (L (X i)).snd) f := by
  have hconst : (L (C (constantCoeff f))).snd = 0 := by
    have heq : C (constantCoeff f) =
        algebraMap Λ (MvPowerSeries (Fin n) Λ) (constantCoeff f) := by
      simp [MvPowerSeries.algebraMap_apply]
    rw [heq, L.commutes]
    rfl
  have hterm (i : Fin n) :
      (L (X i * variableTail f i)).snd =
        algebraMap Λ k (coeff (Finsupp.single i 1) f) * (L (X i)).snd := by
    rw [map_mul]
    change (L (X i)).fst * (L (variableTail f i)).snd +
      (L (X i)).snd * (L (variableTail f i)).fst = _
    rw [hL (X i), hL (variableTail f i), constantCoeff_variableTail,
      constantCoeff_X, map_zero, zero_mul, zero_add, mul_comm]
  calc
    (L f).snd = (L (C (constantCoeff f) + ∑ i, X i * variableTail f i)).snd :=
      congrArg (fun g => (L g).snd) (expand_variables f)
    _ = linearPart (fun i => (L (X i)).snd) f := by
      rw [map_add, map_sum, TrivSqZeroExt.snd_add, hconst, zero_add, TrivSqZeroExt.snd_sum]
      exact Finset.sum_congr rfl (fun i _ => hterm i)

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_492722.main := by
  classical
  intro Λ _ _ _ _ R _ _ point _ n m presentation surjective relations relations_present origin
  let k := IsLocalRing.ResidueField Λ
  let I := RingHom.ker presentation.toRingHom
  let quotientEquiv := Ideal.quotientKerAlgEquivOfSurjective surjective
  have hquot (f : MvPowerSeries (Fin n) Λ) :
      quotientEquiv (Ideal.Quotient.mk I f) = presentation f := rfl
  have hrel (j : Fin m) : presentation (relations j) = 0 := by
    apply RingHom.mem_ker.mp
    change relations j ∈ RingHom.ker presentation.toRingHom
    rw [← relations_present]
    exact Ideal.subset_span ⟨j, rfl⟩
  let coordinates (lift : TangentPoints point) (i : Fin n) : k :=
    (lift.val (presentation (X i))).snd
  have hlift (lift : TangentPoints point) (f : MvPowerSeries (Fin n) Λ) :
      (lift.val (presentation f)).snd = linearPart (coordinates lift) f := by
    exact tangent_snd (lift.val.comp presentation)
      (fun g => (lift.property (presentation g)).trans (origin g)) f
  let toKernel (lift : TangentPoints point) : { v : Fin n → k // InJacobianKernel relations v } :=
    ⟨coordinates lift, fun j => by
      change linearPart (coordinates lift) (relations j) = 0
      rw [← hlift, hrel, map_zero]
      rfl⟩
  have evalZero (v : { v : Fin n → k // InJacobianKernel relations v }) :
      ∀ f ∈ I, firstOrderEval v.val f = 0 := by
    have hle : I ≤ RingHom.ker (firstOrderEval (Λ := Λ) v.val).toRingHom := by
      dsimp only [I]
      rw [← relations_present, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      apply RingHom.mem_ker.mpr
      apply TrivSqZeroExt.ext
      · change algebraMap Λ k (constantCoeff (relations j)) = 0
        rw [← origin, hrel, map_zero]
      · exact v.property j
    exact fun f hf => RingHom.mem_ker.mp (hle hf)
  let descend (v : { v : Fin n → k // InJacobianKernel relations v }) :
      R →ₐ[Λ] DualNumbers k :=
    (Ideal.Quotient.liftₐ I (firstOrderEval v.val) (evalZero v)).comp
      quotientEquiv.symm.toAlgHom
  have hdescend (v : { v : Fin n → k // InJacobianKernel relations v })
      (f : MvPowerSeries (Fin n) Λ) :
      descend v (presentation f) = firstOrderEval v.val f := by
    rw [← hquot]
    change Ideal.Quotient.liftₐ I (firstOrderEval v.val) (evalZero v)
      (quotientEquiv.symm (quotientEquiv (Ideal.Quotient.mk I f))) = _
    exact congrArg (Ideal.Quotient.liftₐ I (firstOrderEval v.val) (evalZero v))
      (quotientEquiv.symm_apply_apply (Ideal.Quotient.mk I f))
  let fromKernel (v : { v : Fin n → k // InJacobianKernel relations v }) :
      TangentPoints point :=
    ⟨descend v, fun r => by
      obtain ⟨f, rfl⟩ := surjective r
      rw [hdescend, origin]
      rfl⟩
  refine ⟨⟨toKernel, fromKernel, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro lift
    apply Subtype.ext
    apply AlgHom.ext
    intro r
    obtain ⟨f, rfl⟩ := surjective r
    change descend (toKernel lift) (presentation f) = lift.val (presentation f)
    rw [hdescend]
    apply TrivSqZeroExt.ext
    · exact (origin f).symm.trans (lift.property (presentation f)).symm
    · exact (hlift lift f).symm
  · intro v
    apply Subtype.ext
    funext i
    change (descend v (presentation (X i))).snd = v.val i
    rw [hdescend]
    exact linearPart_X v.val i
