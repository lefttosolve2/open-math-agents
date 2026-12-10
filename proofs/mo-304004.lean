import OMAStatements.S_mo_304004
import Mathlib

-- Crux. There are degrees d : Fin 5 → ℕ and, for each group D₈ and Q₈,
-- a bijection c : ConjClasses G ≃ Fin 5 and monoid homomorphisms
-- ρ i : G →* Matrix (Fin (d i)) (Fin (d i)) ℂ for every i : Fin 5,
-- such that c (ConjClasses.mk 1) = 0 and 0 < d i for every i,
-- ∑ i, d i ^ 2 = 8, and for every i, j : Fin 5,
-- ∑ g : G, trace (ρ i g) * star (trace (ρ j g)) = if i = j then 8 else 0.
-- Moreover there is a single χ : Fin 5 → Fin 5 → ℤ such that for both
-- groups, every i : Fin 5 and every g : G satisfy
-- trace (ρ i g) = (χ i (c (ConjClasses.mk g)) : ℂ).

open OMA.S_mo_304004
open scoped BigOperators

namespace OMA
namespace Proof304004


private def baseMul (q : Bool) (x y : Fin 8) : Fin 8 :=
  ⟨4 * ((x.val / 4 + y.val / 4) % 2) +
    ((if y.val < 4 then x.val % 4 + y.val % 4
      else 4 + y.val % 4 - x.val % 4 + if q && 4 ≤ x.val then 2 else 0) % 4),
    by have := x.isLt; have := y.isLt; omega⟩

private def toD (x : Fin 8) : DihedralGroup 4 :=
  if x.val < 4 then .r (x.val : ZMod 4) else .sr (x.val : ZMod 4)

private def toQ (x : Fin 8) : QuaternionGroup 2 :=
  if x.val < 4 then .a (x.val : ZMod 4) else .xa (x.val : ZMod 4)

private theorem toD_mul : ∀ x y, toD (baseMul false x y) = toD x * toD y := by
  decide

private theorem toQ_mul : ∀ x y, toQ (baseMul true x y) = toQ x * toQ y := by
  decide

private theorem toD_inj : Function.Injective toD := by
  change ∀ x y : Fin 8, toD x = toD y → x = y
  decide

private theorem toQ_inj : Function.Injective toQ := by
  change ∀ x y : Fin 8, toQ x = toQ y → x = y
  decide

private def baseDeg (i : Fin 5) : ℕ := if i = 4 then 2 else 1

private def baseClass (x : Fin 8) : Fin 5 :=
  if x = 0 then 0 else if x = 2 then 1 else if x.val < 4 then 2
  else if x.val % 2 = 0 then 3 else 4

private def baseRepr (i : Fin 5) : Fin 8 :=
  ![0, 2, 1, 4, 5] i

private def baseSign (i : Fin 5) (x : Fin 8) : ℤ :=
  (-1) ^ (i.val % 2 * (x.val % 2) + i.val / 2 * (x.val / 4))

private def baseValue (i : Fin 5) (x : Fin 8) : ℤ :=
  if i = 4 then
    if x = 0 then 2 else if x = 2 then -2 else 0
  else baseSign i x

private def phase (x : Fin 8) : GaussianInt :=
  if x.val % 4 = 0 then 1 else if x.val % 4 = 1 then ⟨0, 1⟩
  else if x.val % 4 = 2 then -1 else ⟨0, -1⟩

private def baseMatrix (q : Bool) (i : Fin 5) (x : Fin 8) :
    Matrix (Fin (baseDeg i)) (Fin (baseDeg i)) GaussianInt :=
  fun j k =>
    if i = 4 then
      if x.val < 4 then
        if j.val = k.val then
          if j.val = 0 then phase x else star (phase x)
        else 0
      else
        if j.val = k.val then 0
        else if j.val = 0 then star (phase x)
        else if q then -phase x else phase x
    else (baseSign i x : GaussianInt)

private theorem baseMatrix_one : ∀ q i, baseMatrix q i 0 = 1 := by
  decide

private theorem baseMatrix_mul :
    ∀ q i x y, baseMatrix q i (baseMul q x y) = baseMatrix q i x * baseMatrix q i y := by
  decide

private theorem baseMatrix_trace :
    ∀ q i x, (baseMatrix q i x).trace = (baseValue i x : GaussianInt) := by
  decide

private theorem baseClass_spec : ∀ q x y, baseClass x = baseClass y ↔
    ∃ z, baseMul q z x = baseMul q y z := by
  decide

private theorem baseClass_repr : ∀ i, baseClass (baseRepr i) = i := by
  decide

private theorem baseValue_class : ∀ i x, baseValue i x = baseValue i (baseRepr (baseClass x)) := by
  decide

private theorem baseOrth : ∀ i j : Fin 5,
    ∑ x : Fin 8, baseValue i x * baseValue j x = if i = j then 8 else 0 := by
  decide

private noncomputable def baseD : Fin 8 ≃ DihedralGroup 4 :=
  Equiv.ofBijective toD ((Fintype.bijective_iff_injective_and_card _).2
    ⟨toD_inj, by simp [DihedralGroup.card]⟩)

private noncomputable def baseQ : Fin 8 ≃ QuaternionGroup 2 :=
  Equiv.ofBijective toQ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨toQ_inj, by simp [QuaternionGroup.card]⟩)

private theorem conj_mul_iff {G : Type*} [Group G] {a b : G} :
    IsConj a b ↔ ∃ z : G, z * a = b * z := by
  simp only [isConj_iff, mul_inv_eq_iff_eq_mul]

private theorem baseConj {G : Type} [Group G] (q : Bool) (e : Fin 8 ≃ G)
    (hm : ∀ x y, e (baseMul q x y) = e x * e y) (x y : Fin 8) :
    IsConj (e x) (e y) ↔ baseClass x = baseClass y := by
  rw [conj_mul_iff, baseClass_spec q]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    exact ⟨z, e.injective (by simpa only [hm] using hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨e z, by simpa only [hm] using congrArg e hz⟩

private noncomputable def baseClasses {G : Type} [Group G] (q : Bool) (e : Fin 8 ≃ G)
    (hm : ∀ x y, e (baseMul q x y) = e x * e y) : ConjClasses G ≃ Fin 5 := by
  let f : ConjClasses G → Fin 5 := Quotient.lift (fun g => baseClass (e.symm g)) (by
    intro a b h
    change IsConj a b at h
    simpa only [e.apply_symm_apply] using
      (baseConj q e hm (e.symm a) (e.symm b)).mp (by simpa only [e.apply_symm_apply] using h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective b
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    simpa only [e.apply_symm_apply] using
      (baseConj q e hm (e.symm a) (e.symm b)).mpr hab
  · intro i
    refine ⟨ConjClasses.mk (e (baseRepr i)), ?_⟩
    change baseClass (e.symm (e (baseRepr i))) = i
    simp [baseClass_repr]

private theorem baseClasses_apply {G : Type} [Group G] (q : Bool) (e : Fin 8 ≃ G)
    (hm : ∀ x y, e (baseMul q x y) = e x * e y) (x : Fin 8) :
    baseClasses q e hm (ConjClasses.mk (e x)) = baseClass x := by
  change baseClass (e.symm (e x)) = baseClass x
  rw [e.symm_apply_apply]

private noncomputable def baseRep {G : Type} [Group G] (q : Bool) (e : Fin 8 ≃ G)
    (hm : ∀ x y, e (baseMul q x y) = e x * e y) (h1 : e 0 = 1) (i : Fin 5) :
    G →* Matrix (Fin (baseDeg i)) (Fin (baseDeg i)) ℂ where
  toFun g := (baseMatrix q i (e.symm g)).map GaussianInt.toComplex
  map_one' := by
    rw [← h1, e.symm_apply_apply, baseMatrix_one]
    ext j k
    simp [Matrix.one_apply]
  map_mul' g h := by
    obtain ⟨x, rfl⟩ := e.surjective g
    obtain ⟨y, rfl⟩ := e.surjective h
    rw [← hm, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply,
      baseMatrix_mul, Matrix.map_mul]

private theorem baseRep_char {G : Type} [Group G] (q : Bool) (e : Fin 8 ≃ G)
    (hm : ∀ x y, e (baseMul q x y) = e x * e y) (h1 : e 0 = 1) (i : Fin 5) (x : Fin 8) :
    repChar (baseRep q e hm h1 i) (e x) = (baseValue i x : ℂ) := by
  change ((baseMatrix q i (e.symm (e x))).map GaussianInt.toComplex).trace = _
  rw [e.symm_apply_apply]
  have h := congrArg GaussianInt.toComplex (baseMatrix_trace q i x)
  simpa only [Matrix.trace, Matrix.diag_apply, map_sum, map_intCast, Matrix.map_apply] using h

private noncomputable def baseTable {G : Type} [Group G] [Fintype G] (q : Bool) (e : Fin 8 ≃ G)
    (hm : ∀ x y, e (baseMul q x y) = e x * e y) (h1 : e 0 = 1) : CharacterTable G where
  I := Fin 5
  instFintype := inferInstance
  instDecidableEq := inferInstance
  deg := baseDeg
  deg_pos := by change ∀ i : Fin 5, 0 < baseDeg i; decide
  rep := baseRep q e hm h1
  equivConjClasses := ⟨(baseClasses q e hm).symm⟩
  orthonormal := by
    intro i j
    have hc : Fintype.card G = 8 := by simpa using (Fintype.card_congr e).symm
    rw [← e.sum_comp, hc]
    simp only [baseRep_char, map_intCast]
    have h := congrArg (Int.castRingHom ℂ) (baseOrth i j)
    split_ifs with hij
    · simpa [hij, map_sum, map_mul] using h
    · simpa [hij, map_sum, map_mul] using h
  sum_sq_deg := by
    have hc : Fintype.card G = 8 := by simpa using (Fintype.card_congr e).symm
    rw [hc]
    decide

private theorem baseSame {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (q r : Bool) (e : Fin 8 ≃ G) (f : Fin 8 ≃ H)
    (he : ∀ x y, e (baseMul q x y) = e x * e y)
    (hf : ∀ x y, f (baseMul r x y) = f x * f y)
    (he1 : e 0 = 1) (hf1 : f 0 = 1) : SameCharacterTable G H := by
  refine ⟨baseTable q e he he1, baseTable r f hf hf1, Equiv.refl _,
    (baseClasses q e he).trans (baseClasses r f hf).symm, ?_, ?_⟩
  · rw [← he1, ← hf1]
    apply (baseClasses r f hf).injective
    change (baseClasses r f hf) ((baseClasses r f hf).symm
      (baseClasses q e he (ConjClasses.mk (e 0)))) = _
    rw [Equiv.apply_symm_apply, baseClasses_apply, baseClasses_apply]
  · intro i g h hgh
    obtain ⟨x, rfl⟩ := e.surjective g
    obtain ⟨y, rfl⟩ := f.surjective h
    have hc := congrArg (baseClasses r f hf) hgh
    change (baseClasses r f hf) ((baseClasses r f hf).symm
      (baseClasses q e he (ConjClasses.mk (e x)))) = _ at hc
    rw [Equiv.apply_symm_apply, baseClasses_apply, baseClasses_apply] at hc
    change repChar (baseRep q e he he1 i) (e x) = repChar (baseRep r f hf hf1 i) (f y)
    change Fin 5 at i
    rw [baseRep_char q e he he1 i x, baseRep_char r f hf hf1 i y,
      baseValue_class i x, baseValue_class i y, hc]

private theorem sameDQ : SameCharacterTable (DihedralGroup 4) (QuaternionGroup 2) :=
  baseSame false true baseD baseQ toD_mul toQ_mul rfl rfl

private theorem prod_conj_iff {G H : Type} [Group G] [Group H] {a b : G × H} :
    IsConj a b ↔ IsConj a.1 b.1 ∧ IsConj a.2 b.2 := by
  simp only [conj_mul_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨⟨z.1, congrArg Prod.fst hz⟩, ⟨z.2, congrArg Prod.snd hz⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨(u, v), Prod.ext hu hv⟩

private noncomputable def prodClasses (G H : Type) [Group G] [Group H] :
    ConjClasses (G × H) ≃ ConjClasses G × ConjClasses H := by
  let f : ConjClasses (G × H) → ConjClasses G × ConjClasses H :=
    fun c => (ConjClasses.map (MonoidHom.fst G H) c, ConjClasses.map (MonoidHom.snd G H) c)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective b
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    exact prod_conj_iff.mpr
      ⟨ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Prod.fst h),
        ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Prod.snd h)⟩
  · rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective b
    exact ⟨ConjClasses.mk (a, b), rfl⟩

private noncomputable def productRep {G H : Type} [Group G] [Group H] {d e : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (σ : H →* Matrix (Fin e) (Fin e) ℂ) :
    G × H →* Matrix (Fin (d * e)) (Fin (d * e)) ℂ := by
  let R : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ ≃ₐ[ℂ]
      Matrix (Fin (d * e)) (Fin (d * e)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivOfCardEq (by simp))
  refine R.toAlgHom.toMonoidHom.comp
    { toFun := fun x => Matrix.kroneckerMap (· * ·) (ρ x.1) (σ x.2)
      map_one' := ?_
      map_mul' := ?_ }
  · change Matrix.kroneckerMap (· * ·) (ρ 1) (σ 1) = 1
    rw [map_one, map_one, Matrix.one_kronecker_one]
  · intro x y
    change Matrix.kroneckerMap (· * ·) (ρ (x.1 * y.1)) (σ (x.2 * y.2)) = _
    rw [map_mul, map_mul, Matrix.mul_kronecker_mul]

private theorem productRep_char {G H : Type} [Group G] [Group H] {d e : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (σ : H →* Matrix (Fin e) (Fin e) ℂ) (x : G × H) :
    repChar (productRep ρ σ) x = repChar ρ x.1 * repChar σ x.2 := by
  let R : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ ≃ₐ[ℂ]
      Matrix (Fin (d * e)) (Fin (d * e)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivOfCardEq (by simp))
  change (R (Matrix.kroneckerMap (· * ·) (ρ x.1) (σ x.2))).trace = _
  rw [Matrix.trace_map, Matrix.trace_kronecker]
  rfl

private theorem sum_prod_mul {G H R : Type} [Fintype G] [Fintype H] [Semiring R]
    (f : G → R) (g : H → R) :
    ∑ x : G × H, f x.1 * g x.2 = (∑ x, f x) * (∑ y, g y) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

private noncomputable def productTable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (T : CharacterTable G) (U : CharacterTable H) : CharacterTable (G × H) := by
  letI := T.instFintype
  letI := U.instFintype
  letI := T.instDecidableEq
  letI := U.instDecidableEq
  refine
    { I := T.I × U.I
      instFintype := inferInstance
      instDecidableEq := inferInstance
      deg := fun i => T.deg i.1 * U.deg i.2
      deg_pos := fun i => Nat.mul_pos (T.deg_pos i.1) (U.deg_pos i.2)
      rep := fun i => productRep (T.rep i.1) (U.rep i.2)
      equivConjClasses := ⟨(T.equivConjClasses.some.prodCongr U.equivConjClasses.some).trans
        (prodClasses G H).symm⟩
      orthonormal := ?_
      sum_sq_deg := ?_ }
  · intro i j
    let f : G → ℂ := fun x => repChar (T.rep i.1) x * starRingEnd ℂ (repChar (T.rep j.1) x)
    let g : H → ℂ := fun y => repChar (U.rep i.2) y * starRingEnd ℂ (repChar (U.rep j.2) y)
    calc
      _ = ∑ x : G × H, f x.1 * g x.2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [productRep_char, productRep_char, (starRingEnd ℂ).map_mul]
        dsimp only [f, g]
        ac_rfl
      _ = _ := by
        rw [sum_prod_mul f g]
        dsimp only [f, g]
        rw [T.orthonormal, U.orthonormal]
        by_cases hi : i.1 = j.1 <;> by_cases hj : i.2 = j.2 <;>
          simp [Prod.ext_iff, hi, hj, Fintype.card_prod, Nat.cast_mul]
  · simp only [mul_pow, Fintype.card_prod]
    rw [sum_prod_mul (fun i => T.deg i ^ 2) (fun j => U.deg j ^ 2), T.sum_sq_deg, U.sum_sq_deg]

private theorem sameProduct {G H K L : Type} [Group G] [Group H] [Group K] [Group L]
    [Fintype G] [Fintype H] [Fintype K] [Fintype L]
    (h₁ : SameCharacterTable G H) (h₂ : SameCharacterTable K L) :
    SameCharacterTable (G × K) (H × L) := by
  obtain ⟨TG, TH, e, c, c1, hc⟩ := h₁
  obtain ⟨TK, TL, f, d, d1, hd⟩ := h₂
  refine ⟨productTable TG TK, productTable TH TL, e.prodCongr f,
    (prodClasses G K).trans ((c.prodCongr d).trans (prodClasses H L).symm), ?_, ?_⟩
  · apply (prodClasses H L).injective
    change (prodClasses H L) ((prodClasses H L).symm
      (c (ConjClasses.mk (1 : G)), d (ConjClasses.mk (1 : K)))) =
      (ConjClasses.mk (1 : H), ConjClasses.mk (1 : L))
    rw [Equiv.apply_symm_apply, c1, d1]
  · intro i g h hgh
    have hh := congrArg (prodClasses H L) hgh
    change (prodClasses H L) ((prodClasses H L).symm
      (c (ConjClasses.mk g.1), d (ConjClasses.mk g.2))) =
      (ConjClasses.mk h.1, ConjClasses.mk h.2) at hh
    rw [Equiv.apply_symm_apply] at hh
    change repChar (productRep (TG.rep i.1) (TK.rep i.2)) g =
      repChar (productRep (TH.rep (e i.1)) (TL.rep (f i.2))) h
    rw [productRep_char, productRep_char,
      hc i.1 g.1 h.1 (congrArg Prod.fst hh), hd i.2 g.2 h.2 (congrArg Prod.snd hh)]

private def isoClasses {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (e.symm (e g)) = _
    rw [e.symm_apply_apply]
  right_inv := by
    intro c
    obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (e (e.symm h)) = _
    rw [e.apply_symm_apply]

private noncomputable def pullTable {G H : Type} [Group G] [Group H]
    [Fintype G] [Fintype H] (e : G ≃* H) (T : CharacterTable H) : CharacterTable G where
  I := T.I
  instFintype := T.instFintype
  instDecidableEq := T.instDecidableEq
  deg := T.deg
  deg_pos := T.deg_pos
  rep i := (T.rep i).comp e.toMonoidHom
  equivConjClasses := ⟨T.equivConjClasses.some.trans (isoClasses e).symm⟩
  orthonormal := by
    intro i j
    change (∑ g : G, repChar (T.rep i) (e g) * starRingEnd ℂ (repChar (T.rep j) (e g))) = _
    calc
      _ = ∑ h : H, repChar (T.rep i) h * starRingEnd ℂ (repChar (T.rep j) h) :=
        e.toEquiv.sum_comp _
      _ = _ := by rw [T.orthonormal, Fintype.card_congr e.toEquiv]
  sum_sq_deg := T.sum_sq_deg.trans (Fintype.card_congr e.toEquiv).symm

private theorem samePull {G H K L : Type} [Group G] [Group H] [Group K] [Group L]
    [Fintype G] [Fintype H] [Fintype K] [Fintype L]
    (e : G ≃* K) (f : H ≃* L) (h : SameCharacterTable K L) : SameCharacterTable G H := by
  obtain ⟨T, U, a, c, c1, hc⟩ := h
  refine ⟨pullTable e T, pullTable f U, a,
    (isoClasses e).trans (c.trans (isoClasses f).symm), ?_, ?_⟩
  · apply (isoClasses f).injective
    change (isoClasses f) ((isoClasses f).symm (c (ConjClasses.mk (e 1)))) =
      ConjClasses.mk (f 1)
    rw [map_one, map_one, Equiv.apply_symm_apply, c1]
  · intro i g h hgh
    have hh := congrArg (isoClasses f) hgh
    change (isoClasses f) ((isoClasses f).symm (c (ConjClasses.mk (e g)))) =
      ConjClasses.mk (f h) at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hc i (e g) (f h) hh

private theorem sameSymm {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (h : SameCharacterTable G H) : SameCharacterTable H G := by
  obtain ⟨T, U, e, c, c1, hc⟩ := h
  refine ⟨U, T, e.symm, c.symm, c.symm_apply_eq.mpr c1.symm, ?_⟩
  intro i g h hgh
  have he := (hc (e.symm i) h g (c.symm_apply_eq.mp hgh).symm).symm
  rwa [e.apply_symm_apply] at he

private theorem sameSelf {G : Type} [Group G] [Fintype G] (T : CharacterTable G)
    (h : ∀ i g h, ConjClasses.mk g = ConjClasses.mk h → repChar (T.rep i) g = repChar (T.rep i) h) :
    SameCharacterTable G G :=
  ⟨T, T, Equiv.refl _, Equiv.refl _, rfl, h⟩

private noncomputable def trivialTable (G : Type) [Group G] [Fintype G] [Subsingleton G] :
    CharacterTable G where
  I := Unit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  deg := fun _ => 1
  deg_pos := by simp
  rep := fun _ => 1
  equivConjClasses := ⟨Equiv.ofBijective (fun _ : Unit => ConjClasses.mk (1 : G)) ⟨
    fun i j _ => Subsingleton.elim i j, by
      intro c
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
      exact ⟨(), congrArg ConjClasses.mk (Subsingleton.elim 1 g)⟩⟩⟩
  orthonormal := by
    rintro ⟨⟩ ⟨⟩
    simp [repChar, Matrix.trace_one]
  sum_sq_deg := by
    letI : Unique G := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
    simp [Fintype.card_unique]

private theorem sameDD : SameCharacterTable (DihedralGroup 4) (DihedralGroup 4) :=
  baseSame false false baseD baseD toD_mul toD_mul rfl rfl

private theorem sameQQ : SameCharacterTable (QuaternionGroup 2) (QuaternionGroup 2) :=
  baseSame true true baseQ baseQ toQ_mul toQ_mul rfl rfl

private def finFunCongr {n m : ℕ} {G : Type} [Group G] (h : n = m) :
    (Fin n → G) ≃* (Fin m → G) := by
  subst m
  exact MulEquiv.refl _

private def finFunSucc {G : Type} [Group G] (n : ℕ) :
    (Fin (n + 1) → G) ≃* G × (Fin n → G) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp
  map_mul' _ _ := rfl

private def prodLeftSwap (G H K : Type) [Group G] [Group H] [Group K] :
    G × (H × K) ≃* H × (G × K) where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem familyStep (n : ℕ) (a : Fin (n + 2)) :
    (∃ a' : Fin (n + 1), Nonempty (GroupFamily (n + 1) a ≃* DihedralGroup 4 × GroupFamily n a')) ∨
    (∃ a' : Fin (n + 1), Nonempty (GroupFamily (n + 1) a ≃* QuaternionGroup 2 × GroupFamily n a')) := by
  have ha := a.isLt
  by_cases hz : a.val = 0
  · right
    have he : a = 0 := Fin.ext hz
    subst a
    refine ⟨0, ⟨?_⟩⟩
    exact ((MulEquiv.refl (Fin 0 → DihedralGroup 4)).prodCongr (finFunSucc n)).trans
      (prodLeftSwap _ _ _)
  · left
    let a' : Fin (n + 1) := ⟨a.val - 1, by omega⟩
    have hD : a.val = a'.val + 1 := by dsimp [a']; omega
    have hQ : n + 1 - a.val = n - a'.val := by dsimp [a']; omega
    refine ⟨a', ⟨?_⟩⟩
    exact ((finFunCongr hD).prodCongr (finFunCongr hQ)).trans
      (((finFunSucc a'.val).prodCongr (MulEquiv.refl _)).trans (MulEquiv.prodAssoc))

private theorem familySame (n : ℕ) :
    ∀ a b : Fin (n + 1), SameCharacterTable (GroupFamily n a) (GroupFamily n b) := by
  induction n with
  | zero =>
      intro a b
      have ha : a = 0 := Fin.ext (by have := a.isLt; change a.val = 0; omega)
      have hb : b = 0 := Fin.ext (by have := b.isLt; change b.val = 0; omega)
      subst a
      subst b
      letI : Subsingleton (GroupFamily 0 (0 : Fin 1)) :=
        ⟨fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)⟩
      exact sameSelf (trivialTable _) (by
        intro i g h _
        rw [Subsingleton.elim g h])
  | succ n ih =>
      intro a b
      rcases familyStep n a with ⟨a', ⟨e⟩⟩ | ⟨a', ⟨e⟩⟩ <;>
        rcases familyStep n b with ⟨b', ⟨f⟩⟩ | ⟨b', ⟨f⟩⟩
      · exact samePull e f (sameProduct sameDD (ih a' b'))
      · exact samePull e f (sameProduct sameDQ (ih a' b'))
      · exact samePull e f (sameProduct (sameSymm sameDQ) (ih a' b'))
      · exact samePull e f (sameProduct sameQQ (ih a' b'))

private def SquareRoots (G : Type) [Group G] := {x : G // x * x = 1}

private def squareIso {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    SquareRoots G ≃ SquareRoots H where
  toFun x := ⟨e x.1, by rw [← map_mul, x.2, map_one]⟩
  invFun x := ⟨e.symm x.1, by rw [← map_mul, x.2, map_one]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)

private def squareProd (G H : Type) [Group G] [Group H] :
    SquareRoots (G × H) ≃ SquareRoots G × SquareRoots H where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def squareFun (ι G : Type) [Group G] :
    SquareRoots (ι → G) ≃ (ι → SquareRoots G) where
  toFun x i := ⟨x.1 i, congrFun x.2 i⟩
  invFun f := ⟨fun i => (f i).1, funext fun i => (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem squareD : Nat.card (SquareRoots (DihedralGroup 4)) = 6 := by
  unfold SquareRoots
  rw [Nat.card_eq_fintype_card]
  decide

private theorem squareQ : Nat.card (SquareRoots (QuaternionGroup 2)) = 2 := by
  unfold SquareRoots
  rw [Nat.card_eq_fintype_card]
  decide

private theorem nonisoDQ : IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2) := by
  refine ⟨fun e => ?_⟩
  have h := Nat.card_congr (squareIso e)
  rw [squareD, squareQ] at h
  omega

private theorem familyCard (n : ℕ) (a : Fin (n + 1)) :
    Fintype.card (GroupFamily n a) = 8 ^ n := by
  have h : a.val ≤ n := Nat.le_of_lt_succ a.isLt
  simp only [GroupFamily, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    DihedralGroup.card, QuaternionGroup.card]
  change 8 ^ a.val * 8 ^ (n - a.val) = 8 ^ n
  rw [← pow_add, Nat.add_sub_of_le h]

private theorem familySquare (n : ℕ) (a : Fin (n + 1)) :
    Nat.card (SquareRoots (GroupFamily n a)) = 2 ^ n * 3 ^ a.val := by
  have h : a.val ≤ n := Nat.le_of_lt_succ a.isLt
  calc
    _ = Nat.card (SquareRoots (Fin a.val → DihedralGroup 4)) *
        Nat.card (SquareRoots (Fin (n - a.val) → QuaternionGroup 2)) := by
      rw [Nat.card_congr (squareProd _ _), Nat.card_prod]
    _ = 6 ^ a.val * 2 ^ (n - a.val) := by
      rw [Nat.card_congr (squareFun _ _), Nat.card_congr (squareFun _ _)]
      simp only [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
        squareD, squareQ]
    _ = 2 ^ n * 3 ^ a.val := by
      calc
        6 ^ a.val * 2 ^ (n - a.val) = (2 ^ a.val * 2 ^ (n - a.val)) * 3 ^ a.val := by
          rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
          exact mul_right_comm (2 ^ a.val) (3 ^ a.val) (2 ^ (n - a.val))
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]

private theorem familyNoniso (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) :
    IsEmpty (GroupFamily n a ≃* GroupFamily n b) := by
  refine ⟨fun e => hab (Fin.ext ?_)⟩
  have h := Nat.card_congr (squareIso e)
  rw [familySquare n a, familySquare n b] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) (Nat.eq_of_mul_eq_mul_left (by positivity) h)

private theorem repChar_one {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : repChar ρ 1 = (d : ℂ) := by
  simp [repChar, Matrix.trace_one]

private theorem sameCard {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (h : SameCharacterTable G H) : Fintype.card H = Fintype.card G := by
  obtain ⟨T, U, e, c, c1, hc⟩ := h
  letI := T.instFintype
  letI := U.instFintype
  have hd (i : T.I) : T.deg i = U.deg (e i) := by
    have he := hc i 1 1 c1
    rw [repChar_one, repChar_one] at he
    exact_mod_cast he
  rw [← T.sum_sq_deg, ← U.sum_sq_deg]
  exact (Fintype.sum_equiv e (fun i => T.deg i ^ 2) (fun j => U.deg j ^ 2)
    (fun i => congrArg (fun x : ℕ => x ^ 2) (hd i))).symm

private theorem tableBound (G : Type) [Group G] [Fintype G]
    (k : ℕ) (H : Fin k → Type) [∀ r, Group (H r)] [∀ r, Fintype (H r)]
    (h : ∀ r, SameCharacterTable G (H r)) (hne : ∀ r s, r ≠ s → IsEmpty (H r ≃* H s)) :
    k ≤ Fintype.card G ^ (Fintype.card G * Fintype.card G) := by
  let N := Fintype.card G
  let e (r : Fin k) : H r ≃ Fin N :=
    Fintype.equivOfCardEq ((sameCard (h r)).trans (Fintype.card_fin N).symm)
  let t (r : Fin k) (p : Fin N × Fin N) : Fin N :=
    e r ((e r).symm p.1 * (e r).symm p.2)
  have ht : Function.Injective t := by
    intro r s hrs
    by_contra hdiff
    apply (hne r s hdiff).false
    refine ⟨(e r).trans (e s).symm, ?_⟩
    intro x y
    apply (e s).injective
    change e s ((e s).symm (e r (x * y))) =
      e s ((e s).symm (e r x) * (e s).symm (e r y))
    rw [Equiv.apply_symm_apply]
    have he := congrFun hrs (e r x, e r y)
    simpa only [t, Equiv.symm_apply_apply] using he
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, N] using
    Fintype.card_le_of_injective t ht

end Proof304004
end OMA

open OMA.Proof304004 in
theorem OMA.solution : type_of% @OMA.S_mo_304004.main := by
  exact ⟨⟨sameDQ, nonisoDQ⟩,
    fun n => ⟨familyCard n, familyNoniso n, familySame n⟩,
    fun G _ _ => ⟨fun _ _ _ => sameCard, tableBound G⟩⟩

