import OMAStatements.S_mo_218830
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Cast.Order

namespace OMA.SquareZeroForms

open ExteriorAlgebra

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

private def contract (d : Module.Dual R V) : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R V)) d

private theorem contract_wedge (d : Module.Dual R V) (v w : V) :
    contract d (ι R v * ι R w) = ι R (d v • w - d w • v) := by
  unfold contract
  rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
    ← Algebra.commutes, ← Algebra.smul_def, map_sub, map_smul, map_smul]

private theorem two_span {a : ExteriorAlgebra R V} (h : a ∈ exteriorPower R 2 V) :
    a ∈ Submodule.span R (Set.range (ιMulti R 2 (M := V))) := by
  rwa [ιMulti_span_fixedDegree]

private theorem contract_two_in_range (d : Module.Dual R V) {a : ExteriorAlgebra R V}
    (h : a ∈ exteriorPower R 2 V) : contract d a ∈ LinearMap.range (ι R) := by
  refine Submodule.span_induction (p := fun z _ => contract d z ∈ LinearMap.range (ι R))
    ?_ ?_ ?_ ?_ (two_span h)
  · rintro _ ⟨v, rfl⟩
    simp only [ιMulti_succ_apply, ιMulti_zero_apply, mul_one, contract_wedge]
    exact LinearMap.mem_range_self _ _
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

private theorem contract_mul_two (d : Module.Dual R V) (b : ExteriorAlgebra R V)
    {a : ExteriorAlgebra R V} (h : a ∈ exteriorPower R 2 V) :
    contract d (a * b) = contract d a * b + a * contract d b := by
  refine Submodule.span_induction
    (p := fun x _ => contract d (x * b) = contract d x * b + x * contract d b)
    ?_ ?_ ?_ ?_ (two_span h)
  · rintro _ ⟨v, rfl⟩
    simp only [ιMulti_succ_apply, ιMulti_zero_apply, mul_one, contract_wedge, map_sub, map_smul]
    rw [mul_assoc, contract, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul]
    simp only [mul_sub, sub_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
    abel
  · simp
  · intro x y _ _ hx hy
    simp only [add_mul, map_add, hx, hy]
    abel
  · intro r x _ hx
    simp only [Algebra.smul_mul_assoc, map_smul, hx, smul_add]

private theorem wedge_swap (v w : V) : ι R v * ι R w = -(ι R w * ι R v) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w)

private theorem two_mul_ι (v : V) {a : ExteriorAlgebra R V} (h : a ∈ exteriorPower R 2 V) :
    a * ι R v = ι R v * a := by
  refine Submodule.span_induction (p := fun x _ => x * ι R v = ι R v * x)
    ?_ ?_ ?_ ?_ (two_span h)
  · rintro _ ⟨w, rfl⟩
    simp only [ιMulti_succ_apply, ιMulti_zero_apply, mul_one]
    rw [mul_assoc, wedge_swap (R := R) (Matrix.vecTail w 0) v, mul_neg,
      ← mul_assoc, wedge_swap (R := R) (w 0) v, neg_mul, neg_neg, mul_assoc]
  · simp
  · intro x y _ _ hx hy
    rw [add_mul, mul_add, hx, hy]
  · intro r x _ hx
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hx]

private theorem euler_two {I : Type*} [Fintype I] (b : Module.Basis I R V)
    {a : ExteriorAlgebra R V} (h : a ∈ exteriorPower R 2 V) :
    ∑ i, ι R (b i) * contract (b.coord i) a = (2 : R) • a := by
  refine Submodule.span_induction
    (p := fun x _ => ∑ i, ι R (b i) * contract (b.coord i) x = (2 : R) • x)
    ?_ ?_ ?_ ?_ (two_span h)
  · rintro _ ⟨f, rfl⟩
    simp only [ιMulti_succ_apply, ιMulti_zero_apply, mul_one, contract_wedge, map_sub, map_smul,
      mul_sub, Algebra.mul_smul_comm, Module.Basis.coord_apply]
    rw [Finset.sum_sub_distrib]
    let v := f 0
    let w := Matrix.vecTail f 0
    change (∑ i, b.repr v i • (ι R (b i) * ι R w)) -
      (∑ i, b.repr w i • (ι R (b i) * ι R v)) = (2 : R) • (ι R v * ι R w)
    simp_rw [← Algebra.smul_mul_assoc, ← LinearMap.map_smul]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum, b.sum_repr, b.sum_repr,
      wedge_swap (R := R) w v, sub_neg_eq_add, two_smul, map_add, add_mul]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, smul_add]
  · intro r x _ hx
    simp only [map_smul, Algebra.mul_smul_comm, ← Finset.smul_sum, hx, smul_comm (2 : R) r]

theorem square_zero_degree_two_is_wedge {I : Type*} [Fintype I] (basis : Module.Basis I R V)
    (two_ne : (2 : R) ≠ 0) {a : ExteriorAlgebra R V} (ha : a ∈ exteriorPower R 2 V)
    (hsquare : a * a = 0) : ∃ v w : V, a = ι R v * ι R w := by
  by_cases haz : a = 0
  · exact ⟨0, 0, by simp [haz]⟩
  have hc : ∃ i, contract (basis.coord i) a ≠ 0 := by
    by_contra! h
    have he := euler_two basis ha
    simp only [h, mul_zero, Finset.sum_const_zero] at he
    exact haz ((smul_eq_zero.mp he.symm).resolve_left two_ne)
  obtain ⟨i, hi⟩ := hc
  let d := basis.coord i
  obtain ⟨v, hv⟩ := contract_two_in_range d ha
  have hv0 : v ≠ 0 := by
    intro h
    apply hi
    rw [← hv, h, map_zero]
  have hmul : ι R v * a = 0 := by
    have h := contract_mul_two d a ha
    rw [hsquare, map_zero, ← hv, two_mul_ι v ha, ← two_smul R] at h
    exact (smul_eq_zero.mp h.symm).resolve_left two_ne
  have hj : ∃ j, basis.coord j v ≠ 0 := by
    by_contra! h
    apply hv0
    have hh := basis.sum_repr v
    simpa only [← Module.Basis.coord_apply, h, zero_smul, Finset.sum_const_zero] using hh.symm
  obtain ⟨j, hj⟩ := hj
  let e := basis.coord j
  obtain ⟨w, hw⟩ := contract_two_in_range e ha
  have hh : (e v) • a = ι R v * ι R w := by
    have he : contract e (ι R v * a) = (e v) • a - ι R v * contract e a :=
      CliffordAlgebra.contractLeft_ι_mul e v a
    rw [hmul, map_zero, ← hw] at he
    exact sub_eq_zero.mp he.symm
  refine ⟨(e v)⁻¹ • v, w, ?_⟩
  rw [map_smul, Algebra.smul_mul_assoc, ← hh, smul_smul, inv_mul_cancel₀ hj, one_smul]

private theorem dual_zero_of_map_bot {P : Submodule R V} {d : Module.Dual R V}
    (hd : P.map d = ⊥) {v : V} (hv : v ∈ P) : d v = 0 := by
  have h : d v ∈ P.map d := ⟨v, hv, rfl⟩
  rw [hd] at h
  exact (Submodule.mem_bot R).mp h

theorem wedge_ne_zero_iff_linearIndependent (v w : V) :
    ι R v * ι R w ≠ 0 ↔ LinearIndependent R ![v, w] := by
  constructor
  · intro h
    have hv : v ≠ 0 := by
      intro hv
      exact h (by simp [hv])
    refine (LinearIndependent.pair_iff' hv).mpr fun r heq => h ?_
    rw [← heq, map_smul, Algebra.mul_smul_comm, ι_sq_zero, smul_zero]
  · intro hvw h
    have hv : v ≠ 0 := by simpa using hvw.ne_zero (0 : Fin 2)
    have hw : w ∉ Submodule.span R ({v} : Set V) := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      exact (LinearIndependent.pair_iff' hv).mp hvw a ha
    obtain ⟨d, hdw, hd⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    have hdv := dual_zero_of_map_bot hd (Submodule.subset_span (Set.mem_singleton v))
    have he := congrArg (contract d) h
    rw [contract_wedge, map_zero, ι_eq_zero_iff, hdv, zero_smul, zero_sub, neg_eq_zero] at he
    exact hv ((smul_eq_zero.mp he).resolve_left hdw)

theorem mem_span_of_wedge_eq {a b v w : V}
    (h : ι R a * ι R b = ι R v * ι R w) (hne : ι R a * ι R b ≠ 0) :
    a ∈ Submodule.span R ({v, w} : Set V) := by
  by_contra ha
  obtain ⟨d, hda, hd⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hdv := dual_zero_of_map_bot hd (Submodule.subset_span (Set.mem_insert v _))
  have hdw := dual_zero_of_map_bot hd (Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton w)))
  have hcontract := congrArg (contract d) h
  rw [contract_wedge, contract_wedge, ι_inj, hdv, hdw, zero_smul, zero_smul, sub_zero] at hcontract
  have hsmul := sub_eq_zero.mp hcontract
  have hdep : ((d a)⁻¹ * d b) • a = b := by
    rw [← smul_smul, ← hsmul, smul_smul, inv_mul_cancel₀ hda, one_smul]
  have ha0 : a ≠ 0 := fun ha0 => hne (by simp [ha0])
  exact (LinearIndependent.pair_iff' ha0).mp ((wedge_ne_zero_iff_linearIndependent a b).mp hne) _ hdep

theorem wedge_of_two_linear_combinations (v w : V) (A : Matrix (Fin 2) (Fin 2) R) :
    ι R (A 0 0 • v + A 1 0 • w) * ι R (A 0 1 • v + A 1 1 • w) =
      A.det • (ι R v * ι R w) := by
  simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, ι_sq_zero, smul_zero, zero_add, add_zero,
    wedge_swap (R := R) w v, smul_neg, Matrix.det_fin_two, sub_smul]
  rw [mul_comm (A 1 1) (A 0 0)]
  abel

private def wedgePair (x : Fin 2 → V) : ExteriorAlgebra R V :=
  ι R (x 0) * ι R (x 1)

private theorem range_pair {W : Type*} (v w : W) : Set.range (![v, w] : Fin 2 → W) = {v, w} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

noncomputable def wedgeFiberEquiv (v w : V) (h : ι R v * ι R w ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 2) R ≃
      {x : Fin 2 → V // wedgePair x = ι R v * ι R w} := by
  let L := Fintype.linearCombination R (![v, w] : Fin 2 → V)
  have hlinj : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp
      ((wedge_ne_zero_iff_linearIndependent v w).mp h)
  have hcol (A : Matrix (Fin 2) (Fin 2) R) :
      wedgePair (fun j => L fun i => A i j) = A.det • (ι R v * ι R w) := by
    simpa [L, wedgePair, Fintype.linearCombination_apply, Fin.sum_univ_two] using
      wedge_of_two_linear_combinations v w A
  let enc (A : Matrix.SpecialLinearGroup (Fin 2) R) :
      {x : Fin 2 → V // wedgePair x = ι R v * ι R w} :=
    ⟨fun j => L fun i => A.val i j, by rw [hcol, A.prop, one_smul]⟩
  apply Equiv.ofBijective enc
  constructor
  · intro A B hAB
    apply Subtype.ext
    funext i j
    have hh := congrFun (congrArg Subtype.val hAB) j
    exact congrFun (hlinj hh) i
  · intro x
    have hx : ι R (x.val 0) * ι R (x.val 1) = ι R v * ι R w := x.property
    have hrev : ι R (x.val 1) * ι R (x.val 0) = ι R w * ι R v := by
      rw [wedge_swap (R := R) (x.val 1) (x.val 0), wedge_swap (R := R) w v, hx]
    have hxrange (j : Fin 2) : x.val j ∈ LinearMap.range L := by
      change x.val j ∈ LinearMap.range (Fintype.linearCombination R (![v, w] : Fin 2 → V))
      rw [Fintype.range_linearCombination, range_pair]
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
      rcases hj with rfl | rfl
      · exact mem_span_of_wedge_eq hx (fun hz => h (hx.symm.trans hz))
      · have hn : ι R (x.val 1) * ι R (x.val 0) ≠ 0 := by
          rw [wedge_swap (R := R) (x.val 1) (x.val 0), hx, neg_ne_zero]
          exact h
        simpa only [Set.pair_comm] using mem_span_of_wedge_eq hrev hn
    let A : Matrix (Fin 2) (Fin 2) R := fun i j => Classical.choose (hxrange j) i
    have hA : (fun j => L fun i => A i j) = x.val :=
      funext fun j => Classical.choose_spec (hxrange j)
    have hdet : A.det = 1 := by
      apply sub_eq_zero.mp
      have hs : (A.det - 1) • (ι R v * ι R w) = 0 := by
        rw [sub_smul, one_smul, ← hcol, hA, x.property, sub_self]
      exact (smul_eq_zero.mp hs).resolve_right h
    exact ⟨⟨A, hdet⟩, Subtype.ext hA⟩

private abbrev IndependentPair (R V : Type*) [Field R] [AddCommGroup V] [Module R V] :=
  {x : Fin 2 → V // LinearIndependent R x}

private abbrev NonzeroSquareZero (R V : Type*) [Field R] [AddCommGroup V] [Module R V] :=
  {a : ExteriorAlgebra R V // a ∈ exteriorPower R 2 V ∧ a * a = 0 ∧ a ≠ 0}

private theorem wedgePair_mem (x : Fin 2 → V) : wedgePair (R := R) x ∈ exteriorPower R 2 V := by
  have h := ιMulti_range (R := R) 2 ⟨x, rfl⟩
  simpa [wedgePair, Matrix.vecTail] using h

private theorem wedgePair_square (x : Fin 2 → V) : wedgePair (R := R) x * wedgePair x = 0 := by
  unfold wedgePair
  let v := ι R (x 0)
  let w := ι R (x 1)
  have hswap : w * v = -(v * w) := wedge_swap (x 1) (x 0)
  have hzero : v * v = 0 := ι_sq_zero (x 0)
  change (v * w) * (v * w) = 0
  calc
    _ = v * (w * v) * w := by noncomm_ring
    _ = -(v * v * w * w) := by rw [hswap]; noncomm_ring
    _ = 0 := by rw [hzero]; simp

private theorem wedgePair_ne_iff (x : Fin 2 → V) :
    wedgePair (R := R) x ≠ 0 ↔ LinearIndependent R x := by
  have hx : (![x 0, x 1] : Fin 2 → V) = x := by
    funext i
    fin_cases i <;> rfl
  unfold wedgePair
  rw [← hx] at ⊢
  simpa using wedge_ne_zero_iff_linearIndependent (R := R) (x 0) (x 1)

private def wedgeMap (x : IndependentPair R V) : NonzeroSquareZero R V :=
  ⟨wedgePair x.val, wedgePair_mem x.val, wedgePair_square x.val, (wedgePair_ne_iff x.val).mpr x.prop⟩

private theorem wedgeMap_surjective {I : Type*} [Fintype I] (b : Module.Basis I R V)
    (two_ne : (2 : R) ≠ 0) : Function.Surjective (wedgeMap (R := R) (V := V)) := by
  intro a
  rcases square_zero_degree_two_is_wedge b two_ne a.prop.1 a.prop.2.1 with ⟨v, w, h⟩
  have hp : wedgePair (R := R) (![v, w] : Fin 2 → V) = a.val := by simpa [wedgePair] using h.symm
  have hind : LinearIndependent R (![v, w] : Fin 2 → V) :=
    (wedgePair_ne_iff _).mp fun hz => a.prop.2.2 (hp.symm.trans hz)
  exact ⟨⟨![v, w], hind⟩, Subtype.ext hp⟩

private def wedgeMapFiberView (a : NonzeroSquareZero R V) :
    {x : IndependentPair R V // wedgeMap x = a} ≃ {x : Fin 2 → V // wedgePair x = a.val} where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.prop⟩
  invFun x := ⟨⟨x.val, (wedgePair_ne_iff x.val).mp fun hz => a.prop.2.2 (x.prop.symm.trans hz)⟩,
    Subtype.ext x.prop⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

theorem independent_card_eq_form_card_mul_sl {I : Type*} [Fintype I] [Finite V]
    (b : Module.Basis I R V) (two_ne : (2 : R) ≠ 0) :
    Nat.card (IndependentPair R V) =
      Nat.card (NonzeroSquareZero R V) * Nat.card (Matrix.SpecialLinearGroup (Fin 2) R) := by
  classical
  have hsurj := wedgeMap_surjective b two_ne
  let _ : Finite (NonzeroSquareZero R V) := Finite.of_surjective _ hsurj
  let _ : Fintype (NonzeroSquareZero R V) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (wedgeMap (R := R) (V := V))), Nat.card_sigma]
  have hfiber (a : NonzeroSquareZero R V) :
      Nat.card {x : IndependentPair R V // wedgeMap x = a} =
        Nat.card (Matrix.SpecialLinearGroup (Fin 2) R) := by
    obtain ⟨v, w, h⟩ := square_zero_degree_two_is_wedge b two_ne a.prop.1 a.prop.2.1
    have hn : ι R v * ι R w ≠ 0 := fun hz => a.prop.2.2 (h.trans hz)
    have heq := Nat.card_congr (wedgeMapFiberView a)
    rw [h] at heq
    exact heq.trans (Nat.card_congr (wedgeFiberEquiv v w hn)).symm
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Nat.card_eq_fintype_card (α := NonzeroSquareZero R V)]

private abbrev GL₂ (R : Type*) [Field R] := Matrix.GeneralLinearGroup (Fin 2) R

private def slEquivDetKernel : Matrix.SpecialLinearGroup (Fin 2) R ≃
    (Matrix.GeneralLinearGroup.det : GL₂ R →* Rˣ).ker where
  toFun g := ⟨g.toGL, Matrix.SpecialLinearGroup.coeToGL_det g⟩
  invFun g := ⟨g.val.val, congrArg Units.val (MonoidHom.mem_ker.mp g.prop)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)

theorem card_sl_two [Fintype R] : Nat.card (Matrix.SpecialLinearGroup (Fin 2) R) =
    Fintype.card R * (Fintype.card R ^ 2 - 1) := by
  let det : GL₂ R →* Rˣ := Matrix.GeneralLinearGroup.det
  have hr := det.range_eq_top_of_surjective Matrix.GeneralLinearGroup.det_surjective
  have h := det.ker.card_mul_index
  rw [Subgroup.index_ker, hr, Subgroup.card_top, ← Nat.card_congr (slEquivDetKernel (R := R)),
    Matrix.card_GL_field] at h
  simp only [Nat.card_units, Nat.card_eq_fintype_card (α := R), Fin.prod_univ_two,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  let q := Fintype.card R
  have hpos : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have heq : q ^ 2 - q = q * (q - 1) := by rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    _ = (q ^ 2 - 1) * (q ^ 2 - q) := h
    _ = (q * (q ^ 2 - 1)) * (q - 1) := by rw [heq]; ac_rfl

private abbrev SquareZero (R V : Type*) [Field R] [AddCommGroup V] [Module R V] :=
  {a : ExteriorAlgebra R V // a ∈ exteriorPower R 2 V ∧ a ^ 2 = 0}

private noncomputable def squareZeroOption : Option (NonzeroSquareZero R V) ≃ SquareZero R V := by
  classical
  refine
    { toFun := fun a => match a with
        | none => ⟨0, Submodule.zero_mem _, by simp⟩
        | some a => ⟨a.val, a.prop.1, by simpa [pow_two] using a.prop.2.1⟩
      invFun := fun a => if h : a.val = 0 then none else
        some ⟨a.val, a.prop.1, by simpa [pow_two] using a.prop.2, h⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (_ | a)
    · simp
    · simp [a.prop.2.2]
  · intro a
    by_cases h : a.val = 0
    · apply Subtype.ext
      simp [h]
    · apply Subtype.ext
      simp [h]

open Finset in
theorem even_square_zero_count (p r : ℕ) (prime : p.Prime) (odd : Odd p) (hr : 0 < r) :
    (({a : ExteriorAlgebra (ZMod p) (Fin (2 * r) → ZMod p) |
      a ∈ exteriorPower (ZMod p) 2 (Fin (2 * r) → ZMod p) ∧ a ^ 2 = 0}).ncard : ℚ) =
      (∑ j ∈ range r, (p : ℚ) ^ (2 * r - 1 + 2 * j)) -
      (∑ j ∈ range r, (p : ℚ) ^ (2 * j)) + 1 := by
  classical
  let _ : Fact p.Prime := ⟨prime⟩
  let n := 2 * r
  let Rₚ := ZMod p
  let Vₙ := Fin n → Rₚ
  let b := Pi.basisFun Rₚ (Fin n)
  have hp : 2 < p := by
    obtain ⟨k, hk⟩ := odd
    have h := prime.two_le
    omega
  have two_ne : (2 : Rₚ) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  let _ : Finite (NonzeroSquareZero Rₚ Vₙ) := Finite.of_surjective _ (wedgeMap_surjective b two_ne)
  let N := Nat.card (NonzeroSquareZero Rₚ Vₙ)
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hdim : Module.finrank Rₚ (Fin n → Rₚ) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hc : N * (p * (p ^ 2 - 1)) = (p ^ n - 1) * (p ^ n - p) := by
    have h := independent_card_eq_form_card_mul_sl b two_ne
    rw [card_sl_two, card_linearIndependent (K := Rₚ) (V := Fin n → Rₚ)
      (by rw [hdim]; exact hn)] at h
    simpa only [hdim, show Fintype.card Rₚ = p from ZMod.card p,
      Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] using h.symm
  let q : ℚ := p
  have hpone : 1 < q := by
    change (1 : ℚ) < (p : ℚ)
    exact_mod_cast (show 1 < p by omega)
  have hpn : p ≤ p ^ n := by
    simpa using Nat.pow_le_pow_right prime.pos (show 1 ≤ n by omega)
  have hpow2 : 1 ≤ p ^ 2 := Nat.succ_le_of_lt (Nat.pow_pos prime.pos)
  have hc' : (N : ℚ) * (q * (q ^ 2 - 1)) = (q ^ n - 1) * (q ^ n - q) := by
    have hh := congrArg (fun k : ℕ => (k : ℚ)) hc
    simpa only [Nat.cast_mul, Nat.cast_sub hpow2, Nat.cast_sub hpn,
      Nat.cast_sub ((show 1 ≤ p by omega).trans hpn), Nat.cast_pow, Nat.cast_one] using hh
  let Q := ∑ j ∈ range r, q ^ (2 * j)
  have hQ : Q * (q ^ 2 - 1) = q ^ n - 1 := by
    change (∑ j ∈ range r, q ^ (2 * j)) * (q ^ 2 - 1) = q ^ (2 * r) - 1
    simp only [pow_mul]
    exact geom_sum_mul (q ^ 2) r
  have hnsub : q ^ n - q = q * (q ^ (n - 1) - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    ring
  have hfactor : q * (q ^ 2 - 1) ≠ 0 := by
    have h : 1 < q ^ 2 := one_lt_pow₀ hpone (by decide)
    exact mul_ne_zero (ne_of_gt (zero_lt_one.trans hpone)) (sub_pos.mpr h).ne'
  have hcount : (N : ℚ) = Q * (q ^ (n - 1) - 1) := by
    apply mul_right_cancel₀ hfactor
    calc
      _ = (q ^ n - 1) * (q ^ n - q) := hc'
      _ = _ := by rw [← hQ, hnsub]; ring
  have hcard : Nat.card (SquareZero Rₚ Vₙ) = N + 1 := by
    rw [← Nat.card_congr (squareZeroOption (R := Rₚ) (V := Vₙ)), Finite.card_option]
  change (Nat.card (SquareZero Rₚ Vₙ) : ℚ) = _
  rw [hcard, Nat.cast_add, Nat.cast_one, hcount]
  change Q * (q ^ (n - 1) - 1) + 1 = (∑ j ∈ range r, q ^ (n - 1 + 2 * j)) - Q + 1
  have hExpand : Q * q ^ (n - 1) = ∑ j ∈ range r, q ^ (n - 1 + 2 * j) := by
    simp only [Q, sum_mul, ← pow_add]
    exact sum_congr rfl fun j _ => by rw [add_comm (2 * j) (n - 1)]
  rw [mul_sub, mul_one, hExpand]

end OMA.SquareZeroForms

namespace OMA.SquareZeroCounting

open Finset Polynomial

-- Remove the integer exponent shift by comparing ordinary polynomials at odd primes.
theorem evenCount_not_uniformly_sparse
    (count : ℕ → ℕ → ℕ)
    (evenCount : ∀ p r : ℕ, p.Prime → Odd p → 0 < r →
      (count p (2 * r) : ℚ) =
        (∑ j ∈ range r, (p : ℚ) ^ (2 * r - 1 + 2 * j)) -
        (∑ j ∈ range r, (p : ℚ) ^ (2 * j)) + 1) :
    ¬ ∃ (k : ℕ) (a : Fin k → ℚ) (e : Fin k → ℕ → ℤ),
      ∀ p n : ℕ, p.Prime → Odd p →
        (count p n : ℚ) = ∑ i : Fin k, a i * (p : ℚ) ^ e i n := by
  classical
  rintro ⟨k, a, e, hcount⟩
  let r := k + 1
  have hr : 0 < r := Nat.succ_pos k
  let shift := ∑ i : Fin k, (e i (2 * r)).natAbs
  let idx (i : Fin k) := ((shift : ℤ) + e i (2 * r)).toNat
  have hidx (i : Fin k) : (idx i : ℤ) = (shift : ℤ) + e i (2 * r) := by
    have hbound : (e i (2 * r)).natAbs ≤ shift :=
      single_le_sum (f := fun j => (e j (2 * r)).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact Int.toNat_of_nonneg (by omega)
  let oddIndex (j : ℕ) := shift + (2 * r - 1 + 2 * j)
  let oddPart : ℚ[X] := ∑ j ∈ range r, monomial (oddIndex j) 1
  let evenPart : ℚ[X] := ∑ j ∈ range r, monomial (shift + 2 * j) 1
  let full := oddPart - evenPart + monomial shift 1
  let sparse : ℚ[X] := ∑ i : Fin k, monomial (idx i) (a i)
  have hfull (p : ℕ) (hp : p.Prime) (ho : Odd p) :
      full.eval (p : ℚ) = (p : ℚ) ^ shift * (count p (2 * r) : ℚ) := by
    rw [evenCount p r hp ho hr]
    simp [full, oddPart, evenPart, oddIndex, eval_finsetSum, pow_add, mul_sum,
      mul_add, mul_sub]
  have hsparse (p : ℕ) (hp : p.Prime) (ho : Odd p) :
      sparse.eval (p : ℚ) = (p : ℚ) ^ shift * (count p (2 * r) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [hcount p (2 * r) hp ho, mul_sum]
    simp only [sparse, eval_finsetSum, eval_monomial]
    refine sum_congr rfl fun i _ => ?_
    rw [← zpow_natCast (p : ℚ) (idx i), hidx i, zpow_add₀ hp0, zpow_natCast]
    ring
  let primes : Set ℕ := {p | p.Prime} \ {2}
  have hprimes : primes.Infinite := by
    have hp : Set.Infinite {p : ℕ | p.Prime} := by
      exact fun h => Nat.not_bddAbove_setOfPred_prime h.bddAbove
    exact hp.sdiff (Set.finite_singleton 2)
  have heval : full = sparse := by
    refine eq_of_infinite_eval_eq full sparse ?_
    have himage : ((fun p : ℕ => (p : ℚ)) '' primes).Infinite :=
      hprimes.image (by intro x _ y _ h; exact Rat.natCast_injective h)
    refine himage.mono ?_
    rintro _ ⟨p, ⟨hp, htwo⟩, rfl⟩
    exact (hfull p hp (hp.odd_of_ne_two htwo)).trans (hsparse p hp (hp.odd_of_ne_two htwo)).symm
  have oddCoeff (j : ℕ) (hj : j ∈ range r) : full.coeff (oddIndex j) = 1 := by
    have hodd : oddPart.coeff (oddIndex j) = 1 := by
      simp only [oddPart, finsetSum_coeff]
      rw [sum_eq_single_of_mem j hj]
      · exact coeff_monomial_same _ _
      · intro l _ hlj
        exact coeff_monomial_of_ne _ (by dsimp [oddIndex]; omega)
    have heven : evenPart.coeff (oddIndex j) = 0 := by
      simp only [evenPart, finsetSum_coeff]
      refine sum_eq_zero fun l _ => ?_
      exact coeff_monomial_of_ne _ (by dsimp [oddIndex]; omega)
    simp only [full, coeff_add, coeff_sub, hodd, heven, sub_zero]
    rw [coeff_monomial_of_ne _ (by dsimp [oddIndex]; omega), add_zero]
  have hincl : (range r).image oddIndex ⊆ univ.image idx := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
    by_contra habsent
    have hzero : sparse.coeff (oddIndex j) = 0 := by
      simp only [sparse, finsetSum_coeff]
      refine sum_eq_zero fun i hi => coeff_monomial_of_ne _ ?_
      exact fun heq => habsent (mem_image.mpr ⟨i, hi, heq.symm⟩)
    rw [← heval, oddCoeff j hj] at hzero
    exact one_ne_zero hzero
  have hleft : ((range r).image oddIndex).card = r := by
    rw [card_image_of_injective _ (by intro x y h; dsimp [oddIndex] at h; omega), card_range]
  have hright : (univ.image idx).card ≤ k := by
    simpa using (card_image_le : (univ.image idx).card ≤ (univ : Finset (Fin k)).card)
  have hle := card_le_card hincl
  omega

end OMA.SquareZeroCounting

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218830.main) := by
  intro h
  obtain ⟨k, a, e, _, hformula⟩ := h 2
  apply OMA.SquareZeroCounting.evenCount_not_uniformly_sparse
    (fun p n => OMA.S_mo_218830.squareZeroCount p n 2)
    (fun p r hp ho hr => OMA.SquareZeroForms.even_square_zero_count p r hp ho hr)
  exact ⟨k, a, fun i n => e i (n : ℤ), hformula⟩
