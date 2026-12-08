import OMAStatements.S_mo_361964
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Data.Finsupp.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Sheaves.SheafCondition.OpensLeCover
import Mathlib.Topology.Sheaves.Stalks

/-!
# Disproof of MathOverflow 361964: Colimits in the category of formal schemes

We construct an admissible topological ring `A = k[[X]]` (over `k = ULift ℚ` with the
`(X)`-adic topology) exhibited as the cofiltered limit in `TopCommRing` of discrete rings
`A_n = B_n[X]/(X^{n+1})`, where `B_n` is a descending chain of Jouanolou-shifted Laurent
polynomial subalgebras intersecting in `k`, together with the full EGA I formal spectrum
functor `Spf` and its adjunction `SpfAdjunction`, a compatible cocone from `Spec(A_n)` to the
formal scheme `P^1_k` separating two `k`-points of `Spec(A_0)`, and deduce that `Spf(A)`
(whose underlying space is a singleton) is not the colimit of `Spec(A_n)` in `FormalScheme`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  OMA.S_mo_361964

universe u

namespace Mo361964Proof

/-- Base field `k = ULift.{u} ℚ` in universe `u`. -/
private def BaseField : Type u := ULift.{u} ℚ

private noncomputable instance baseFieldField : Field BaseField.{u} :=
  (inferInstance : Field (ULift.{u} ℚ))

/-- Exponent index type: `inl ()` for `t`, `inr (m, false)` for `s_m`,
`inr (m, true)` for `u_m`. -/
private abbrev VarIdx : Type := Unit ⊕ (ℕ × Bool)

/-- Exponent lattice `(VarIdx →₀ ℤ)` viewed as a multiplicative group via `Multiplicative`. -/
private abbrev ExpGrp : Type := Multiplicative (VarIdx →₀ ℤ)

/-- Ambient Laurent polynomial ring over `BaseField` in `Type u`. -/
private abbrev AmbRing : Type u := MonoidAlgebra BaseField ExpGrp

private noncomputable def mono (i : VarIdx) (e : ℤ) : AmbRing.{u} :=
  MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i e)) 1

private lemma mono_mul_same (i : VarIdx) (e₁ e₂ : ℤ) :
    mono.{u} i e₁ * mono.{u} i e₂ = mono.{u} i (e₁ + e₂) := by
  simp [mono, MonoidAlgebra.single_mul_single, ← ofAdd_add, Finsupp.single_add]

private lemma mono_zero (i : VarIdx) : mono.{u} i 0 = 1 := by
  simp [mono, MonoidAlgebra.one_def]

private noncomputable def varT : AmbRing.{u} := mono (Sum.inl ()) 1
private noncomputable def varS (m : ℕ) : AmbRing.{u} := mono (Sum.inr (m, false)) 1
private noncomputable def varSInv (m : ℕ) : AmbRing.{u} := mono (Sum.inr (m, false)) (-1)
private noncomputable def varU (m : ℕ) : AmbRing.{u} := mono (Sum.inr (m, true)) 1

private lemma varS_mul_inv (m : ℕ) : varS.{u} m * varSInv.{u} m = 1 := by
  rw [varS, varSInv, mono_mul_same, add_neg_cancel, mono_zero]

private lemma varSInv_mul_varS (m : ℕ) : varSInv.{u} m * varS.{u} m = 1 := by
  rw [mul_comm, varS_mul_inv]

/-- The four Jouanolou-shifted generators at level `m`:
`genA m = s_m t`, `genB m = s_m`, `genU m = u_m`, `genV m = s_m⁻¹ - u_m t`. -/
private noncomputable def genA (m : ℕ) : AmbRing.{u} := varS m * varT
private noncomputable def genB (m : ℕ) : AmbRing.{u} := varS m
private noncomputable def genU (m : ℕ) : AmbRing.{u} := varU m
private noncomputable def genV (m : ℕ) : AmbRing.{u} := varSInv m - varU m * varT

private lemma gen_bezout (m : ℕ) :
    genU.{u} m * genA.{u} m + genV.{u} m * genB.{u} m = 1 := by
  simp only [genU, genA, genV, genB]
  calc
    varU m * (varS m * varT) + (varSInv m - varU m * varT) * varS m
        = varSInv m * varS m := by ring
    _ = 1 := varSInv_mul_varS m

private lemma gen_prop (m m' : ℕ) :
    genA.{u} m * genB.{u} m' = genB.{u} m * genA.{u} m' := by
  simp only [genA, genB]
  ring

private def genSet (n : ℕ) : Set AmbRing.{u} :=
  {x | ∃ m ≥ n, x = genA m ∨ x = genB m ∨ x = genU m ∨ x = genV m}

/-- Decreasing chain of `BaseField`-subalgebras `subB n ⊆ AmbRing`. -/
private noncomputable def subB (n : ℕ) : Subalgebra BaseField.{u} AmbRing.{u} :=
  Algebra.adjoin BaseField.{u} (genSet n)

private lemma subB_antitone : Antitone subB.{u} := fun _ _ h =>
  Algebra.adjoin_mono fun _ ⟨m, hm, hx⟩ => ⟨m, le_trans h hm, hx⟩

private lemma genA_mem {n m : ℕ} (h : n ≤ m) : genA.{u} m ∈ subB.{u} n :=
  Algebra.subset_adjoin ⟨m, h, Or.inl rfl⟩

private lemma genB_mem {n m : ℕ} (h : n ≤ m) : genB.{u} m ∈ subB.{u} n :=
  Algebra.subset_adjoin ⟨m, h, Or.inr (Or.inl rfl)⟩

private lemma genU_mem {n m : ℕ} (h : n ≤ m) : genU.{u} m ∈ subB.{u} n :=
  Algebra.subset_adjoin ⟨m, h, Or.inr (Or.inr (Or.inl rfl))⟩

private lemma genV_mem {n m : ℕ} (h : n ≤ m) : genV.{u} m ∈ subB.{u} n :=
  Algebra.subset_adjoin ⟨m, h, Or.inr (Or.inr (Or.inr rfl))⟩

/-- First specialization `evHigh N`: fixes `t` and all indices `< N`, and sets
`s_m ↦ 1, u_m ↦ 1` for all `m ≥ N` (mapping `subB N` into `BaseField[varT]`). -/
private noncomputable def projExp (N : ℕ) : (VarIdx →₀ ℤ) →+ (VarIdx →₀ ℤ) :=
  Finsupp.liftAddHom fun i =>
    match i with
    | Sum.inl () => Finsupp.singleAddHom (Sum.inl ())
    | Sum.inr (m, b) =>
        if m < N then Finsupp.singleAddHom (Sum.inr (m, b)) else 0

private noncomputable def projGrp (N : ℕ) : ExpGrp →* ExpGrp :=
  AddMonoidHom.toMultiplicative (projExp N)

private noncomputable def evHigh (N : ℕ) : AmbRing.{u} →ₐ[BaseField.{u}] AmbRing.{u} :=
  MonoidAlgebra.mapDomainAlgHom BaseField.{u} BaseField.{u} (projGrp N)

private lemma evHigh_mono_t (N : ℕ) (e : ℤ) :
    evHigh.{u} N (mono (Sum.inl ()) e) = mono (Sum.inl ()) e := by
  simp [evHigh, mono, projGrp, projExp]

private lemma evHigh_mono_ge {N m : ℕ} (hm : N ≤ m) (b : Bool) (e : ℤ) :
    evHigh.{u} N (mono (Sum.inr (m, b)) e) = 1 := by
  have hlt : ¬ m < N := not_lt.mpr hm
  simp [evHigh, mono, projGrp, projExp, hlt, MonoidAlgebra.one_def]

private lemma projGrp_eq_self_of_bound {N : ℕ} {g : ExpGrp}
    (h : ∀ m b, Multiplicative.toAdd g (Sum.inr (m, b)) ≠ 0 → m < N) :
    projGrp N g = g := by
  apply Multiplicative.toAdd.injective
  change projExp N (Multiplicative.toAdd g) = Multiplicative.toAdd g
  set d : VarIdx →₀ ℤ := Multiplicative.toAdd g
  rw [projExp, Finsupp.liftAddHom_apply, Finsupp.sum]
  conv_rhs => rw [← Finsupp.sum_single d]
  refine Finset.sum_congr rfl fun i hi => ?_
  cases i with
  | inl u => cases u; simp
  | inr p =>
      rcases p with ⟨m, b⟩
      have hlt : m < N := h m b (Finsupp.mem_support_iff.mp hi)
      simp [hlt]

private lemma evHigh_eq_self_of_bound {N : ℕ} {f : AmbRing.{u}}
    (h : ∀ g ∈ f.coeff.support, ∀ m b,
      Multiplicative.toAdd g (Sum.inr (m, b)) ≠ 0 → m < N) :
    evHigh.{u} N f = f := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single f]
  change (evHigh.{u} N) (∑ g ∈ f.coeff.support, MonoidAlgebra.single g (f.coeff g)) =
    ∑ g ∈ f.coeff.support, MonoidAlgebra.single g (f.coeff g)
  rw [map_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp [evHigh, projGrp_eq_self_of_bound (h g hg)]

private lemma exists_index_bound (f : AmbRing.{u}) :
    ∃ N : ℕ, ∀ g ∈ f.coeff.support, ∀ m b,
      Multiplicative.toAdd g (Sum.inr (m, b)) ≠ 0 → m < N := by
  classical
  let idxOf : VarIdx → ℕ
    | Sum.inl () => 0
    | Sum.inr (m, _) => m + 1
  refine ⟨f.coeff.support.sup fun g => (Multiplicative.toAdd g).support.sup idxOf, ?_⟩
  intro g hg m b hne
  have h1 : idxOf (Sum.inr (m, b)) ≤ (Multiplicative.toAdd g).support.sup idxOf :=
    Finset.le_sup (f := idxOf) (Finsupp.mem_support_iff.mpr hne)
  have h2 : (Multiplicative.toAdd g).support.sup idxOf ≤
      f.coeff.support.sup fun g' => (Multiplicative.toAdd g').support.sup idxOf :=
    Finset.le_sup (f := fun g' => (Multiplicative.toAdd g').support.sup idxOf) hg
  exact Nat.lt_of_succ_le (le_trans h1 h2)

private lemma evHigh_mem_adjoin_varT (N : ℕ) {f : AmbRing.{u}} (hf : f ∈ subB.{u} N) :
    evHigh.{u} N f ∈ Algebra.adjoin BaseField.{u} ({varT.{u}} : Set AmbRing.{u}) := by
  set T : Subalgebra BaseField.{u} AmbRing.{u} :=
    Algebra.adjoin BaseField.{u} ({varT.{u}} : Set AmbRing.{u})
  have hsub : subB.{u} N ≤ T.comap (evHigh.{u} N) := by
    rw [subB, Algebra.adjoin_le_iff]
    rintro _ ⟨m, hm, rfl | rfl | rfl | rfl⟩
    · change evHigh.{u} N (varS m * varT) ∈ T
      rw [map_mul, varS, evHigh_mono_ge hm, one_mul, varT, evHigh_mono_t]
      exact Algebra.subset_adjoin rfl
    · change evHigh.{u} N (varS m) ∈ T
      rw [varS, evHigh_mono_ge hm]
      exact T.one_mem
    · change evHigh.{u} N (varU m) ∈ T
      rw [varU, evHigh_mono_ge hm]
      exact T.one_mem
    · change evHigh.{u} N (varSInv m - varU m * varT) ∈ T
      rw [map_sub, map_mul, varSInv, evHigh_mono_ge hm, varU, evHigh_mono_ge hm,
        one_mul, varT, evHigh_mono_t]
      exact T.sub_mem T.one_mem (Algebra.subset_adjoin rfl)
  exact hsub hf

/-- Second specialization `evInf`: sends `t ↦ T`, `s_m ↦ T⁻¹`, `u_m ↦ 1`, mapping
`subB 0` into the nonpositive-degree subalgebra `BaseField[T⁻¹]`. -/
private abbrev Laur1 : Type u := MonoidAlgebra BaseField.{u} (Multiplicative ℤ)

private noncomputable def infExp : (VarIdx →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i =>
    match i with
    | Sum.inl () => AddMonoidHom.id ℤ
    | Sum.inr (_, false) => -AddMonoidHom.id ℤ
    | Sum.inr (_, true) => 0

private noncomputable def evInf : AmbRing.{u} →ₐ[BaseField.{u}] Laur1.{u} :=
  MonoidAlgebra.mapDomainAlgHom BaseField.{u} BaseField.{u}
    (AddMonoidHom.toMultiplicative infExp)

private noncomputable def nonposSubalg : Subalgebra BaseField.{u} Laur1.{u} where
  carrier := {p | ∀ d : ℤ, 0 < d → p.coeff (Multiplicative.ofAdd d) = 0}
  mul_mem' {p q} hp hq d hd := by
    classical
    rw [MonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    dsimp only
    split_ifs with hab
    · have hsum : Multiplicative.toAdd a + Multiplicative.toAdd b = d := by
        have := congrArg Multiplicative.toAdd hab
        simpa [toAdd_mul] using this
      by_cases ha : 0 < Multiplicative.toAdd a
      · have hpa : p.coeff a = 0 := by simpa using hp (Multiplicative.toAdd a) ha
        rw [hpa, zero_mul]
      · have hb : 0 < Multiplicative.toAdd b := by omega
        have hqb : q.coeff b = 0 := by simpa using hq (Multiplicative.toAdd b) hb
        rw [hqb, mul_zero]
    · rfl
  one_mem' d hd := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have : (0 : ℤ) = d := congrArg Multiplicative.toAdd h
      omega
    · rfl
  add_mem' {p q} hp hq d hd := by
    change p.coeff _ + q.coeff _ = 0
    rw [hp d hd, hq d hd, add_zero]
  zero_mem' _ _ := rfl
  algebraMap_mem' r d hd := by
    change (MonoidAlgebra.single 1 r : Laur1.{u}).coeff (Multiplicative.ofAdd d) = 0
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have : (0 : ℤ) = d := congrArg Multiplicative.toAdd h
      omega
    · rfl

private lemma evInf_mono (i : VarIdx) (e : ℤ) :
    evInf.{u} (mono i e) =
      MonoidAlgebra.single (Multiplicative.ofAdd (infExp (Finsupp.single i e))) 1 := by
  simp [evInf, mono]

private lemma evInf_mem_nonpos {f : AmbRing.{u}} (hf : f ∈ subB.{u} 0) :
    evInf.{u} f ∈ nonposSubalg.{u} := by
  have hsub : subB.{u} 0 ≤ nonposSubalg.{u}.comap evInf.{u} := by
    rw [subB, Algebra.adjoin_le_iff]
    rintro _ ⟨m, -, rfl | rfl | rfl | rfl⟩
    · change evInf.{u} (varS m * varT) ∈ nonposSubalg.{u}
      have h1 : evInf.{u} (varS m * varT) = 1 := by
        rw [map_mul, varS, varT, evInf_mono, evInf_mono, MonoidAlgebra.single_mul_single,
          one_mul, ← ofAdd_add]
        simp [infExp, MonoidAlgebra.one_def]
      rw [h1]; exact nonposSubalg.one_mem
    · change evInf.{u} (varS m) ∈ nonposSubalg.{u}
      have h1 : evInf.{u} (varS m) =
          MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1 := by
        rw [varS, evInf_mono]; simp [infExp]
      rw [h1]
      intro d hd
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · have : (-1 : ℤ) = d := congrArg Multiplicative.toAdd h
        omega
      · rfl
    · change evInf.{u} (varU m) ∈ nonposSubalg.{u}
      have h1 : evInf.{u} (varU m) = 1 := by
        rw [varU, evInf_mono]; simp [infExp, MonoidAlgebra.one_def]
      rw [h1]; exact nonposSubalg.one_mem
    · change evInf.{u} (varSInv m - varU m * varT) ∈ nonposSubalg.{u}
      have h1 : evInf.{u} (varSInv m - varU m * varT) = 0 := by
        rw [map_sub, map_mul, varSInv, varU, varT, evInf_mono, evInf_mono, evInf_mono,
          MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
        have he1 : infExp (Finsupp.single (Sum.inr (m, false)) (-1)) = 1 := by
          rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, Finsupp.single_neg, map_neg]
          simp [infExp]
        have he2 : infExp (Finsupp.single (Sum.inr (m, true)) 1) +
            infExp (Finsupp.single (Sum.inl ()) 1) = 1 := by
          simp [infExp]
        rw [he1, he2, sub_self]
      rw [h1]; exact nonposSubalg.zero_mem
  exact hsub hf

private lemma evInf_varT_pow (k : ℕ) :
    evInf.{u} (varT.{u} ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd (k : ℤ)) 1 := by
  induction k with
  | zero => rw [pow_zero, map_one]; rfl
  | succ k ih =>
      rw [pow_succ, map_mul, ih, varT, evInf_mono]
      simp only [infExp, Finsupp.liftAddHom_apply, Finsupp.sum_single_index,
        AddMonoidHom.id_apply, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
      push_cast; rfl

/-- Core intersection theorem: `⋂_{n : ℕ} subB n = BaseField`. -/
private theorem mem_bot_of_forall_mem_subB {f : AmbRing.{u}}
    (hf : ∀ n : ℕ, f ∈ subB.{u} n) :
    ∃ c : BaseField.{u}, f = algebraMap BaseField.{u} AmbRing.{u} c := by
  obtain ⟨N, hN⟩ := exists_index_bound f
  have hpol : f ∈ Algebra.adjoin BaseField.{u} ({varT.{u}} : Set AmbRing.{u}) := by
    rw [← evHigh_eq_self_of_bound hN]
    exact evHigh_mem_adjoin_varT N (hf N)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hpol
  obtain ⟨p, rfl⟩ := hpol
  have hnp : evInf.{u} (Polynomial.aeval varT.{u} p) ∈ nonposSubalg.{u} :=
    evInf_mem_nonpos (hf 0)
  have hcoeff : ∀ k : ℕ, 0 < k → p.coeff k = 0 := by
    intro k hk
    have h0 : (evInf.{u} (Polynomial.aeval varT.{u} p)).coeff
        (Multiplicative.ofAdd (k : ℤ)) = 0 := hnp (k : ℤ) (Int.natCast_pos.mpr hk)
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h0
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h0
    simp_rw [map_smul, evInf_varT_pow] at h0
    have hsm : ∀ (r : BaseField.{u}) (a x : Multiplicative ℤ),
        (r • (MonoidAlgebra.single a 1 : Laur1.{u})).coeff x =
          r * if a = x then 1 else 0 := fun r a x => by
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp_rw [hsm] at h0
    by_cases hlt : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k] at h0
      · simpa using h0
      · intro j _ hjk
        split_ifs with h
        · exfalso; exact hjk (Int.ofNat.inj (congrArg Multiplicative.toAdd h))
        · simp
      · intro hk'; exact absurd (Finset.mem_range.mpr hlt) hk'
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨p.coeff 0, ?_⟩
  have hp : p = Polynomial.C (p.coeff 0) := by
    ext k
    cases k with
    | zero => simp
    | succ k => simp [hcoeff (k + 1) (Nat.succ_pos k)]
  conv_lhs => rw [hp]
  exact Polynomial.aeval_C varT.{u} (p.coeff 0)

private lemma varT_pow_eq_mono (k : ℕ) :
    varT.{u} ^ k = mono (Sum.inl ()) (k : ℤ) := by
  induction k with
  | zero => simp [mono_zero]
  | succ m ih => rw [pow_succ, ih, varT, mono_mul_same]; push_cast; rfl

/-- First separating point `evalZeroHom : subB 0 →+* BaseField` (corresponding to
`[0 : 1] ∈ ℙ¹_k`): sends `genA 0 ↦ 0` and `genB 0 ↦ 1`. -/
private noncomputable def evalZeroHom : subB.{u} 0 →+* BaseField.{u} where
  toFun x := (evHigh.{u} 0 x.1).coeff 1
  map_one' := by
    change (evHigh.{u} 0 1).coeff 1 = 1
    rw [_root_.map_one (evHigh.{u} 0), MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    have hx : evHigh.{u} 0 x.1 ∈
        Set.range (Polynomial.aeval (R := BaseField.{u}) varT.{u}) := by
      exact (Algebra.adjoin_singleton_eq_range_aeval BaseField.{u} varT.{u} ▸
        evHigh_mem_adjoin_varT 0 x.2 : evHigh.{u} 0 x.1 ∈ (Polynomial.aeval varT.{u}).range)
    have hy : evHigh.{u} 0 y.1 ∈
        Set.range (Polynomial.aeval (R := BaseField.{u}) varT.{u}) := by
      exact (Algebra.adjoin_singleton_eq_range_aeval BaseField.{u} varT.{u} ▸
        evHigh_mem_adjoin_varT 0 y.2 : evHigh.{u} 0 y.1 ∈ (Polynomial.aeval varT.{u}).range)
    obtain ⟨px, hpx⟩ := hx
    obtain ⟨py, hpy⟩ := hy
    have hval : ∀ p : Polynomial BaseField.{u},
        (Polynomial.aeval varT.{u} p).coeff 1 = p.coeff 0 := by
      intro p
      rw [Polynomial.aeval_eq_sum_range]
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
      · change (p.coeff 0 • (1 : AmbRing.{u})).coeff 1 = p.coeff 0
        simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
      · intro k _ hk
        have hsm : (p.coeff k • varT.{u} ^ k).coeff 1 = p.coeff k * (varT.{u} ^ k).coeff 1 := rfl
        rw [hsm, varT_pow_eq_mono, mono, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exfalso
          have h0 : (k : ℤ) = 0 := by
            have := DFunLike.congr_fun (congrArg Multiplicative.toAdd h) (Sum.inl ())
            simpa using this
          omega
        · simp
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    change (evHigh.{u} 0 (x.1 * y.1)).coeff 1 = _
    rw [map_mul, ← hpx, ← hpy, ← map_mul, hval, hval, hval, Polynomial.mul_coeff_zero]

private lemma evalZeroHom_genA : evalZeroHom.{u} ⟨genA 0, genA_mem le_rfl⟩ = 0 := by
  change (evHigh.{u} 0 (varS 0 * varT)).coeff 1 = 0
  rw [map_mul, varS, evHigh_mono_ge (le_refl 0), one_mul, varT, evHigh_mono_t,
    mono, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · have := DFunLike.congr_fun (congrArg Multiplicative.toAdd h) (Sum.inl ())
    simp at this
  · rfl

private lemma evalZeroHom_genB : evalZeroHom.{u} ⟨genB 0, genB_mem le_rfl⟩ = 1 := by
  change (evHigh.{u} 0 (varS 0)).coeff 1 = 1
  rw [varS, evHigh_mono_ge (le_refl 0), MonoidAlgebra.one_def]
  simp

/-- Second separating point `evalInfHom : subB 0 →+* BaseField` (corresponding to
`[1 : 0] ∈ ℙ¹_k`): sends `genA 0 ↦ 1` and `genB 0 ↦ 0`. -/
private noncomputable def evalInfHom : subB.{u} 0 →+* BaseField.{u} where
  toFun x := (evInf.{u} x.1).coeff 1
  map_one' := by
    change (evInf.{u} 1).coeff 1 = 1
    rw [_root_.map_one evInf.{u}, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    classical
    have hx := evInf_mem_nonpos x.2
    have hy := evInf_mem_nonpos y.2
    change (evInf.{u} (x.1 * y.1)).coeff 1 = (evInf.{u} x.1).coeff 1 * (evInf.{u} y.1).coeff 1
    rw [map_mul]
    rw [MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb
        split_ifs with h
        · exfalso; exact hb (by simpa using h)
        · rfl
      · intro h1
        have hb0 : (evInf.{u} y.1).coeff 1 = 0 :=
          Finsupp.notMem_support_iff.mp h1
        simp [hb0]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · have hsum : Multiplicative.toAdd a + Multiplicative.toAdd b = 0 := by
          have := congrArg Multiplicative.toAdd hab
          simpa [toAdd_mul] using this
        have hna : Multiplicative.toAdd a ≠ 0 := fun h0 =>
          ha (Multiplicative.toAdd.injective (by simpa using h0))
        by_cases hpos : 0 < Multiplicative.toAdd a
        · have h0 : (evInf.{u} x.1).coeff a = 0 := by simpa using hx _ hpos
          rw [h0, zero_mul]
        · have hbpos : 0 < Multiplicative.toAdd b := by omega
          have h0 : (evInf.{u} y.1).coeff b = 0 := by simpa using hy _ hbpos
          rw [h0, mul_zero]
      · rfl
    · intro h1
      have ha0 : (evInf.{u} x.1).coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1
      simp [ha0]

private lemma evalInfHom_genA : evalInfHom.{u} ⟨genA 0, genA_mem le_rfl⟩ = 1 := by
  change (evInf.{u} (varS 0 * varT)).coeff 1 = 1
  rw [map_mul, varS, varT, evInf_mono, evInf_mono, MonoidAlgebra.single_mul_single,
    one_mul, ← ofAdd_add]
  simp [infExp]

private lemma evalInfHom_genB : evalInfHom.{u} ⟨genB 0, genB_mem le_rfl⟩ = 0 := by
  change (evInf.{u} (varS 0)).coeff 1 = 0
  rw [varS, evInf_mono, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · have := congrArg Multiplicative.toAdd h
    simp [infExp] at this
  · rfl

section TruncPoly

variable {R S : Type u} [CommRing R] [CommRing S]

private abbrev TruncPoly (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  Polynomial R ⧸ Ideal.span ({(Polynomial.X : Polynomial R) ^ (n + 1)} : Set (Polynomial R))

private lemma mem_span_X_pow_iff {m : ℕ} (p : Polynomial R) :
    p ∈ Ideal.span ({(Polynomial.X : Polynomial R) ^ m} : Set (Polynomial R)) ↔
      ∀ k < m, p.coeff k = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

private noncomputable def truncCoeff {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    TruncPoly R n →+ R :=
  QuotientAddGroup.lift _
    ((Polynomial.lcoeff R k).toAddMonoidHom)
    (fun p hp => (mem_span_X_pow_iff p).mp hp k (Nat.lt_succ_of_le hk))

private lemma truncCoeff_mk {n k : ℕ} (hk : k ≤ n) (p : Polynomial R) :
    truncCoeff k hk (Ideal.Quotient.mk _ p) = p.coeff k := rfl

private lemma truncPoly_ext {n : ℕ} {x y : TruncPoly R n}
    (h : ∀ k (hk : k ≤ n), truncCoeff k hk x = truncCoeff k hk y) : x = y := by
  obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨py, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, mem_span_X_pow_iff]
  intro k hk
  rw [Polynomial.coeff_sub, sub_eq_zero]
  exact h k (Nat.le_of_lt_succ hk)

private noncomputable def truncMap (φ : R →+* S) {n m : ℕ} (h : n ≤ m) :
    TruncPoly R m →+* TruncPoly S n :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom φ))
    (fun p hp => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_X_pow_iff]
      intro k hk
      change (Polynomial.map φ p).coeff k = 0
      rw [Polynomial.coeff_map,
        (mem_span_X_pow_iff p).mp hp k (lt_of_lt_of_le hk (Nat.succ_le_succ h)), map_zero])

private lemma truncMap_mk (φ : R →+* S) {n m : ℕ} (h : n ≤ m) (p : Polynomial R) :
    truncMap φ h (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (Polynomial.map φ p) := rfl

private lemma truncCoeff_truncMap (φ : R →+* S) {n m k : ℕ} (h : n ≤ m) (hk : k ≤ n)
    (x : TruncPoly R m) :
    truncCoeff k hk (truncMap φ h x) = φ (truncCoeff k (le_trans hk h) x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [truncMap_mk, truncCoeff_mk]

private lemma truncMap_id (n : ℕ) :
    truncMap (RingHom.id R) (le_refl n) = RingHom.id (TruncPoly R n) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [truncMap_mk]

private lemma truncMap_comp {T : Type u} [CommRing T] (ψ : S →+* T) (φ : R →+* S)
    {n m l : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ l) :
    (truncMap ψ h₁).comp (truncMap φ h₂) = truncMap (ψ.comp φ) (le_trans h₁ h₂) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [truncMap_mk, Polynomial.map_map]

private noncomputable def truncC (n : ℕ) : R →+* TruncPoly R n :=
  (Ideal.Quotient.mk _).comp Polynomial.C

private lemma truncMap_truncC (φ : R →+* S) {n m : ℕ} (h : n ≤ m) (r : R) :
    truncMap φ h (truncC m r) = truncC n (φ r) := by
  simp [truncC, truncMap_mk]

private lemma psTruncPoly_coeff (n : ℕ) (f : PowerSeries R) {k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ Finset.range (n + 1),
      Polynomial.monomial i (PowerSeries.coeff i f)).coeff k =
      PowerSeries.coeff k f := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; rw [Polynomial.coeff_monomial]; exact if_neg hj
  · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'

private noncomputable def psTrunc (R : Type u) [CommRing R] (n : ℕ) :
    PowerSeries R →+* TruncPoly R n where
  toFun f := Ideal.Quotient.mk _
    (∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (PowerSeries.coeff i f))
  map_zero' := by simp
  map_one' := by
    apply truncPoly_ext
    intro k hk
    change truncCoeff k hk (Ideal.Quotient.mk _ _) = truncCoeff k hk (Ideal.Quotient.mk _ 1)
    rw [truncCoeff_mk, psTruncPoly_coeff n 1 hk, truncCoeff_mk,
      PowerSeries.coeff_one, Polynomial.coeff_one]
  map_add' f g := by
    apply truncPoly_ext
    intro k hk
    rw [map_add, truncCoeff_mk, truncCoeff_mk, truncCoeff_mk,
      psTruncPoly_coeff n (f + g) hk, psTruncPoly_coeff n f hk, psTruncPoly_coeff n g hk,
      map_add]
  map_mul' f g := by
    apply truncPoly_ext
    intro k hk
    rw [← map_mul, truncCoeff_mk, truncCoeff_mk, psTruncPoly_coeff n (f * g) hk,
      PowerSeries.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    rw [psTruncPoly_coeff n f (by omega), psTruncPoly_coeff n g (by omega)]

private lemma truncCoeff_psTrunc {n k : ℕ} (hk : k ≤ n) (f : PowerSeries R) :
    truncCoeff k hk (psTrunc R n f) = PowerSeries.coeff k f :=
  psTruncPoly_coeff n f hk

private lemma truncMap_psTrunc (φ : R →+* S) {n m : ℕ} (h : n ≤ m) (f : PowerSeries R) :
    truncMap φ h (psTrunc R m f) = truncMap φ (le_refl n) (psTrunc R n f) := by
  apply truncPoly_ext
  intro k hk
  rw [truncCoeff_truncMap, truncCoeff_truncMap, truncCoeff_psTrunc, truncCoeff_psTrunc]

private lemma mem_ker_psTrunc_iff (n : ℕ) (f : PowerSeries R) :
    psTrunc R n f = 0 ↔
      f ∈ (Ideal.span ({(PowerSeries.X : PowerSeries R)} : Set (PowerSeries R))) ^ (n + 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  refine ⟨fun h k hk => ?_, fun h => truncPoly_ext fun k hk => ?_⟩
  · rw [← truncCoeff_psTrunc (Nat.le_of_lt_succ hk) f, h, map_zero]
  · rw [truncCoeff_psTrunc hk, map_zero, h k (Nat.lt_succ_of_le hk)]

section ProjLine

/-- Helper: canonical isomorphism `(Spec R)|_{D(r)} ≅ Spec (Localization.Away r)`. -/
private noncomputable def specBO {R : Type u} [CommRing R] (r : R) :
    (Spec (CommRingCat.of R)).Opens :=
  PrimeSpectrum.basicOpen r

private noncomputable def basicOpenIsoSpec {R : Type u} [CommRing R] (r : R) :
    (specBO r).toScheme ≅ Spec (CommRingCat.of (Localization.Away r)) :=
  let _ : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away r) r
  IsOpenImmersion.isoOfRangeEq (specBO r).ι
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))
    ((Scheme.Opens.range_ι (specBO r)).trans
      (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm)

private lemma basicOpenIsoSpec_inv_ι {R : Type u} [CommRing R] (r : R) :
    (basicOpenIsoSpec r).inv ≫ (specBO r).ι =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) :=
  let _ : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away r) r
  IsOpenImmersion.isoOfRangeEq_inv_fac (specBO r).ι
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))
    ((Scheme.Opens.range_ι (specBO r)).trans
      (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm)

private lemma basicOpenIsoSpec_hom_spec {R : Type u} [CommRing R] (r : R) :
    (basicOpenIsoSpec r).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) =
      (specBO r).ι :=
  let _ : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away r) r
  IsOpenImmersion.isoOfRangeEq_hom_fac (specBO r).ι
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))
    ((Scheme.Opens.range_ι (specBO r)).trans
      (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm)

private noncomputable def awayLift {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (hr : IsUnit (f r)) :
    Localization.Away r →+* S :=
  let _ : Algebra R S := f.toAlgebra
  IsLocalization.Away.lift (S := Localization.Away r) r (show IsUnit (algebraMap R S r) from hr)

private lemma awayLift_eq {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (hr : IsUnit (f r)) (x : R) :
    awayLift f r hr (algebraMap R (Localization.Away r) x) = f x := by
  let _ : Algebra R S := f.toAlgebra
  exact IsLocalization.Away.lift_eq (S := Localization.Away r) r hr x

private lemma awayLift_comp {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (hr : IsUnit (f r)) :
    (awayLift f r hr).comp (algebraMap R (Localization.Away r)) = f :=
  RingHom.ext (awayLift_eq f r hr)

private lemma awayLift_invSelf_mul {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (hr : IsUnit (f r)) :
    awayLift f r hr (IsLocalization.Away.invSelf (S := Localization.Away r) r) * f r = 1 := by
  rw [← awayLift_eq f r hr r, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]

private abbrev p1Laur (K : Type u) [CommRing K] : Type u :=
  Localization.Away (Polynomial.X : Polynomial K)

private noncomputable abbrev p1Chart (K : Type u) [CommRing K] : Scheme.{u} :=
  Spec (CommRingCat.of (Polynomial K))

private noncomputable abbrev p1Overlap (K : Type u) [CommRing K] : (p1Chart K).Opens :=
  specBO (Polynomial.X : Polynomial K)

private noncomputable def p1InvBase (K : Type u) [CommRing K] :
    Polynomial K →+* p1Laur K :=
  Polynomial.eval₂RingHom
    ((algebraMap (Polynomial K) (p1Laur K)).comp Polynomial.C)
    (IsLocalization.Away.invSelf (S := p1Laur K) (Polynomial.X : Polynomial K))

private lemma p1InvBase_X_isUnit (K : Type u) [CommRing K] :
    IsUnit (p1InvBase K Polynomial.X) := by
  simp only [p1InvBase, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact IsUnit.of_mul_eq_one (algebraMap (Polynomial K) (p1Laur K) Polynomial.X)
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial K))

private noncomputable def p1InvHom (K : Type u) [CommRing K] :
    p1Laur K →+* p1Laur K :=
  awayLift (p1InvBase K) (Polynomial.X : Polynomial K) (p1InvBase_X_isUnit K)

private lemma p1InvHom_involutive (K : Type u) [CommRing K] :
    (p1InvHom K).comp (p1InvHom K) = RingHom.id (p1Laur K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
  apply Polynomial.ringHom_ext'
  · ext c
    simp [p1InvHom, awayLift_eq, p1InvBase]
  · have hX : p1InvHom K (algebraMap (Polynomial K) (p1Laur K) Polynomial.X) =
        IsLocalization.Away.invSelf (S := p1Laur K) (Polynomial.X : Polynomial K) := by
      simp [p1InvHom, awayLift_eq, p1InvBase]
    have h1 : p1InvHom K (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) *
        IsLocalization.Away.invSelf (S := p1Laur K) (Polynomial.X : Polynomial K) = 1 :=
      by simpa [p1InvHom, p1InvBase] using
        awayLift_invSelf_mul (p1InvBase K) (Polynomial.X : Polynomial K) (p1InvBase_X_isUnit K)
    have h2 : algebraMap (Polynomial K) (p1Laur K) Polynomial.X *
        IsLocalization.Away.invSelf (S := p1Laur K) (Polynomial.X : Polynomial K) = 1 :=
      IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial K)
    have hinv : p1InvHom K (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) =
        algebraMap (Polynomial K) (p1Laur K) Polynomial.X :=
      (p1InvBase_X_isUnit K).mul_right_cancel (by
        simpa [p1InvBase] using h1.trans h2.symm)
    simp [hX, hinv]

private noncomputable def p1SwapIso (K : Type u) [CommRing K] :
    (p1Overlap K).toScheme ≅ (p1Overlap K).toScheme :=
  basicOpenIsoSpec (Polynomial.X : Polynomial K) ≪≫
    { hom := Spec.map (CommRingCat.ofHom (p1InvHom K))
      inv := Spec.map (CommRingCat.ofHom (p1InvHom K))
      hom_inv_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, p1InvHom_involutive,
          CommRingCat.ofHom_id, Spec.map_id]
      inv_hom_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, p1InvHom_involutive,
          CommRingCat.ofHom_id, Spec.map_id] } ≪≫
    (basicOpenIsoSpec (Polynomial.X : Polynomial K)).symm

private lemma p1SwapIso_involutive (K : Type u) [CommRing K] :
    (p1SwapIso K).hom ≫ (p1SwapIso K).hom = 𝟙 _ := by
  change ((basicOpenIsoSpec (Polynomial.X : Polynomial K)).hom ≫
      Spec.map (CommRingCat.ofHom (p1InvHom K)) ≫
      (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv) ≫
    ((basicOpenIsoSpec (Polynomial.X : Polynomial K)).hom ≫
      Spec.map (CommRingCat.ofHom (p1InvHom K)) ≫
      (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (Spec.map (CommRingCat.ofHom (p1InvHom K))), ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, p1InvHom_involutive, CommRingCat.ofHom_id, Spec.map_id,
    Category.id_comp, Iso.hom_inv_id]

private noncomputable def p1VOpen (K : Type u) [CommRing K] :
    ULift.{u} Bool → ULift.{u} Bool → (p1Chart K).Opens
  | ⟨false⟩, ⟨false⟩ => ⊤
  | ⟨true⟩, ⟨true⟩ => ⊤
  | ⟨false⟩, ⟨true⟩ => p1Overlap K
  | ⟨true⟩, ⟨false⟩ => p1Overlap K

private noncomputable def p1Trans (K : Type u) [CommRing K] :
    (i j : ULift.{u} Bool) → (p1VOpen K i j).toScheme ⟶ (p1VOpen K j i).toScheme
  | ⟨false⟩, ⟨false⟩ => 𝟙 _
  | ⟨true⟩, ⟨true⟩ => 𝟙 _
  | ⟨false⟩, ⟨true⟩ => (p1SwapIso K).hom
  | ⟨true⟩, ⟨false⟩ => (p1SwapIso K).hom

private lemma p1Top_ι_isIso (K : Type u) [CommRing K] :
    IsIso (⊤ : (p1Chart K).Opens).ι := by
  change IsIso (p1Chart K).topIso.hom; infer_instance

private noncomputable def p1Triple (K : Type u) [CommRing K] :
    (i j k : ULift.{u} Bool) →
      pullback (p1VOpen K i j).ι (p1VOpen K i k).ι ⟶
        pullback (p1VOpen K j k).ι (p1VOpen K j i).ι
  | ⟨false⟩, ⟨false⟩, ⟨false⟩ =>
      pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  | ⟨false⟩, ⟨false⟩, ⟨true⟩ =>
      pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  | ⟨true⟩, ⟨true⟩, ⟨false⟩ =>
      pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  | ⟨true⟩, ⟨true⟩, ⟨true⟩ =>
      pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  | ⟨false⟩, ⟨true⟩, ⟨false⟩ =>
      pullback.lift (pullback.fst _ _ ≫ (p1SwapIso K).hom)
        (pullback.fst _ _ ≫ (p1SwapIso K).hom) rfl
  | ⟨true⟩, ⟨false⟩, ⟨true⟩ =>
      pullback.lift (pullback.fst _ _ ≫ (p1SwapIso K).hom)
        (pullback.fst _ _ ≫ (p1SwapIso K).hom) rfl
  | ⟨false⟩, ⟨true⟩, ⟨true⟩ =>
      pullback.lift
        (pullback.fst _ _ ≫ (p1SwapIso K).hom ≫ (p1Overlap K).ι ≫
          (p1Chart K).topIso.inv)
        (pullback.fst _ _ ≫ (p1SwapIso K).hom)
        (by
          have h : (p1Chart K).topIso.inv ≫ (⊤ : (p1Chart K).Opens).ι = 𝟙 _ :=
            (p1Chart K).topIso.inv_hom_id
          simp [p1VOpen, Category.assoc, h])
  | ⟨true⟩, ⟨false⟩, ⟨false⟩ =>
      pullback.lift
        (pullback.fst _ _ ≫ (p1SwapIso K).hom ≫ (p1Overlap K).ι ≫
          (p1Chart K).topIso.inv)
        (pullback.fst _ _ ≫ (p1SwapIso K).hom)
        (by
          have h : (p1Chart K).topIso.inv ≫ (⊤ : (p1Chart K).Opens).ι = 𝟙 _ :=
            (p1Chart K).topIso.inv_hom_id
          simp [p1VOpen, Category.assoc, h])

private noncomputable def p1GlueData (K : Type u) [CommRing K] : Scheme.GlueData.{u} where
  J := ULift.{u} Bool
  U _ := p1Chart K
  V p := (p1VOpen K p.1 p.2).toScheme
  f i j := (p1VOpen K i j).ι
  f_id := by rintro ⟨_ | _⟩ <;> exact p1Top_ι_isIso K
  f_hasPullback _ _ _ := inferInstance
  f_open _ _ := inferInstance
  t := p1Trans K
  t_id := by rintro ⟨_ | _⟩ <;> rfl
  t' := p1Triple K
  t_fac := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> exact pullback.lift_snd _ _ _
  cocycle := by
    let f : (i j : ULift.{u} Bool) → (p1VOpen K i j).toScheme ⟶ p1Chart K :=
      fun i j => (p1VOpen K i j).ι
    have hsnd : ∀ i j k,
        p1Triple K i j k ≫ pullback.snd (f j k) (f j i) =
          pullback.fst (f i j) (f i k) ≫ p1Trans K i j := by
      rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> exact pullback.lift_snd _ _ _
    have hfst_eq : ∀ b k,
        p1Triple K ⟨b⟩ ⟨b⟩ k ≫ pullback.fst (f ⟨b⟩ k) (f ⟨b⟩ ⟨b⟩) =
          pullback.snd (f ⟨b⟩ ⟨b⟩) (f ⟨b⟩ k) := by
      rintro (_ | _) ⟨_ | _⟩ <;> exact pullback.lift_fst _ _ _
    have hfst_aba : ∀ (b : Bool),
        p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ pullback.fst (f ⟨!b⟩ ⟨b⟩) (f ⟨!b⟩ ⟨b⟩) =
          pullback.fst (f ⟨b⟩ ⟨!b⟩) (f ⟨b⟩ ⟨b⟩) ≫ p1Trans K ⟨b⟩ ⟨!b⟩ := by
      rintro (_ | _) <;> exact pullback.lift_fst _ _ _
    have hfst_abb : ∀ (b : Bool),
        p1Triple K ⟨b⟩ ⟨!b⟩ ⟨!b⟩ ≫ pullback.fst (f ⟨!b⟩ ⟨!b⟩) (f ⟨!b⟩ ⟨b⟩) ≫ f ⟨!b⟩ ⟨!b⟩ =
          pullback.fst (f ⟨b⟩ ⟨!b⟩) (f ⟨b⟩ ⟨!b⟩) ≫ p1Trans K ⟨b⟩ ⟨!b⟩ ≫ f ⟨!b⟩ ⟨b⟩ := fun b => by
      rw [pullback.condition, ← Category.assoc, hsnd, Category.assoc]
    have htrans_inv : ∀ (b : Bool), p1Trans K ⟨b⟩ ⟨!b⟩ ≫ p1Trans K ⟨!b⟩ ⟨b⟩ = 𝟙 _ := by
      rintro (_ | _) <;> exact p1SwapIso_involutive K
    have htrans_id : ∀ (b : Bool), p1Trans K ⟨b⟩ ⟨b⟩ = 𝟙 _ := by rintro (_ | _) <;> rfl
    have h1 : ∀ (b : Bool),
        p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ = 𝟙 _ := by
      intro b; apply pullback.hom_ext
      · apply (cancel_mono (f ⟨b⟩ ⟨b⟩)).mp
        calc
          (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩) ≫
              pullback.fst _ _ ≫ f ⟨b⟩ ⟨b⟩
              = p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫
                  (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.fst _ _) ≫ f ⟨b⟩ ⟨b⟩ := by
                simp only [Category.assoc]
          _ = p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫
                (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.snd _ _) ≫ f ⟨b⟩ ⟨b⟩ := by
                rw [hfst_eq, ← Category.assoc (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩) (pullback.snd _ _)]
          _ = (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.fst _ _) ≫ f ⟨b⟩ ⟨b⟩ := by
                rw [hsnd, htrans_id, Category.comp_id, ← Category.assoc]
          _ = pullback.fst _ _ ≫ f ⟨b⟩ ⟨b⟩ := by
                rw [hfst_eq]; exact pullback.condition.symm
          _ = (𝟙 _ ≫ pullback.fst _ _) ≫ f ⟨b⟩ ⟨b⟩ := by simp only [Category.id_comp]
      · apply (cancel_mono (f ⟨b⟩ ⟨b⟩)).mp
        calc
          (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩) ≫
              pullback.snd _ _ ≫ f ⟨b⟩ ⟨b⟩
              = p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫
                  (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.snd _ _) ≫ f ⟨b⟩ ⟨b⟩ := by
                simp only [Category.assoc]
          _ = p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫
                (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.fst _ _) ≫ f ⟨b⟩ ⟨b⟩ := by
                rw [hsnd, htrans_id, Category.comp_id,
                  ← Category.assoc (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩) (pullback.fst _ _)]
          _ = (p1Triple K ⟨b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.snd _ _) ≫ f ⟨b⟩ ⟨b⟩ := by
                rw [hfst_eq, ← Category.assoc]
          _ = pullback.snd _ _ ≫ f ⟨b⟩ ⟨b⟩ := by
                rw [hsnd, htrans_id, Category.comp_id]; exact pullback.condition
          _ = (𝟙 _ ≫ pullback.snd _ _) ≫ f ⟨b⟩ ⟨b⟩ := by simp only [Category.id_comp]
    have h2 : ∀ (b : Bool),
        p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ = 𝟙 _ := by
      intro b
      have hstep : p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.fst (f ⟨b⟩ ⟨b⟩) (f ⟨b⟩ ⟨!b⟩) ≫ f ⟨b⟩ ⟨b⟩ =
          pullback.fst (f ⟨!b⟩ ⟨b⟩) (f ⟨!b⟩ ⟨b⟩) ≫ p1Trans K ⟨!b⟩ ⟨b⟩ ≫ f ⟨b⟩ ⟨!b⟩ := by
        cases b <;> [exact hfst_abb true; exact hfst_abb false]
      apply pullback.hom_ext
      · apply (cancel_mono (f ⟨b⟩ ⟨b⟩)).mp
        calc
          (p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩) ≫
              pullback.fst _ _ ≫ f ⟨b⟩ ⟨b⟩
              = p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫
                  (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ pullback.fst _ _) ≫
                    p1Trans K ⟨!b⟩ ⟨b⟩ ≫ f ⟨b⟩ ⟨!b⟩ := by
                simp only [Category.assoc]; rw [hstep, ← Category.assoc (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩)]
          _ = (p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ pullback.fst _ _) ≫ f ⟨b⟩ ⟨!b⟩ := by
                rw [hfst_aba, Category.assoc, ← Category.assoc (p1Trans K ⟨b⟩ ⟨!b⟩),
                  htrans_inv, Category.id_comp, ← Category.assoc]
          _ = (𝟙 _ ≫ pullback.fst _ _) ≫ f ⟨b⟩ ⟨b⟩ := by
                rw [hfst_eq, Category.id_comp]; exact pullback.condition.symm
      · calc
          (p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩) ≫
              pullback.snd _ _
              = p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ pullback.fst _ _) ≫
                  p1Trans K ⟨!b⟩ ⟨b⟩ := by
                simp only [Category.assoc]; rw [hsnd, ← Category.assoc (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩)]
          _ = p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ pullback.fst _ _ := by
                rw [hfst_aba, Category.assoc, htrans_inv, Category.comp_id]
          _ = 𝟙 _ ≫ pullback.snd _ _ := by rw [hfst_eq, Category.id_comp]
    have h3 : ∀ (b : Bool),
        p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ = 𝟙 _ := by
      intro b
      have hstep : p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.fst (f ⟨b⟩ ⟨b⟩) (f ⟨b⟩ ⟨!b⟩) ≫ f ⟨b⟩ ⟨b⟩ =
          pullback.fst (f ⟨!b⟩ ⟨b⟩) (f ⟨!b⟩ ⟨b⟩) ≫ p1Trans K ⟨!b⟩ ⟨b⟩ ≫ f ⟨b⟩ ⟨!b⟩ := by
        cases b <;> [exact hfst_abb true; exact hfst_abb false]
      apply pullback.hom_ext
      · calc
          (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩) ≫
              pullback.fst _ _
              = p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.snd _ _ := by
                simp only [Category.assoc]; rw [hfst_eq]
          _ = (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ pullback.fst _ _) ≫ p1Trans K ⟨!b⟩ ⟨b⟩ := by
                rw [hsnd, ← Category.assoc]
          _ = 𝟙 _ ≫ pullback.fst _ _ := by
                rw [hfst_aba, Category.assoc, htrans_inv, Category.comp_id, Category.id_comp]
      · apply (cancel_mono (f ⟨b⟩ ⟨b⟩)).mp
        calc
          (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩) ≫
              pullback.snd _ _ ≫ f ⟨b⟩ ⟨b⟩
              = p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫
                  (p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.fst _ _ ≫ f ⟨b⟩ ⟨b⟩) := by
                simp only [Category.assoc]
                rw [← Category.assoc (p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩), hsnd, htrans_id, Category.comp_id]
          _ = (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ ≫ pullback.fst _ _) ≫
                p1Trans K ⟨!b⟩ ⟨b⟩ ≫ f ⟨b⟩ ⟨!b⟩ := by
                rw [hstep, ← Category.assoc]
          _ = (𝟙 _ ≫ pullback.snd _ _) ≫ f ⟨b⟩ ⟨b⟩ := by
                rw [hfst_aba, Category.assoc, ← Category.assoc (p1Trans K ⟨b⟩ ⟨!b⟩),
                  htrans_inv, Category.id_comp, Category.id_comp]
                exact pullback.condition
    have h4 : ∀ (b : Bool),
        p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩ = 𝟙 _ := by
      intro b
      have hinv' : p1Trans K ⟨!b⟩ ⟨b⟩ ≫ p1Trans K ⟨b⟩ ⟨!b⟩ = 𝟙 _ := by
        cases b <;> [exact htrans_inv true; exact htrans_inv false]
      apply pullback.hom_ext
      · apply (cancel_mono (f ⟨!b⟩ ⟨b⟩)).mp
        calc
          (p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩) ≫
              pullback.fst _ _ ≫ f ⟨!b⟩ ⟨b⟩
              = p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ (p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ pullback.fst _ _) ≫
                  p1Trans K ⟨b⟩ ⟨!b⟩ ≫ f ⟨!b⟩ ⟨b⟩ := by
                simp only [Category.assoc]
                rw [← Category.assoc (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩), hfst_aba, Category.assoc]
          _ = (p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.snd _ _) ≫
                p1Trans K ⟨b⟩ ⟨!b⟩ ≫ f ⟨!b⟩ ⟨b⟩ := by rw [hfst_eq, ← Category.assoc]
          _ = (𝟙 _ ≫ pullback.fst _ _) ≫ f ⟨!b⟩ ⟨b⟩ := by
                rw [hsnd, Category.assoc, ← Category.assoc (p1Trans K ⟨!b⟩ ⟨b⟩), hinv',
                  Category.id_comp, Category.id_comp]
      · apply (cancel_mono (f ⟨!b⟩ ⟨b⟩)).mp
        calc
          (p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩) ≫
              pullback.snd _ _ ≫ f ⟨!b⟩ ⟨b⟩
              = p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ (p1Triple K ⟨b⟩ ⟨b⟩ ⟨!b⟩ ≫ pullback.fst _ _) ≫
                  p1Trans K ⟨b⟩ ⟨!b⟩ ≫ f ⟨!b⟩ ⟨b⟩ := by
                simp only [Category.assoc]
                rw [← Category.assoc (p1Triple K ⟨b⟩ ⟨!b⟩ ⟨b⟩), hsnd, Category.assoc]
          _ = (p1Triple K ⟨!b⟩ ⟨b⟩ ⟨b⟩ ≫ pullback.snd _ _) ≫
                p1Trans K ⟨b⟩ ⟨!b⟩ ≫ f ⟨!b⟩ ⟨b⟩ := by rw [hfst_eq, ← Category.assoc]
          _ = (𝟙 _ ≫ pullback.snd _ _) ≫ f ⟨!b⟩ ⟨b⟩ := by
                rw [hsnd, Category.assoc, ← Category.assoc (p1Trans K ⟨!b⟩ ⟨b⟩), hinv',
                  Category.id_comp, Category.id_comp]
                exact pullback.condition
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩
    · exact h1 false
    · exact h2 false
    · exact h3 false
    · exact h4 true
    · exact h4 false
    · exact h3 true
    · exact h2 true
    · exact h1 true

private noncomputable def p1Scheme (K : Type u) [CommRing K] : Scheme.{u} :=
  (p1GlueData K).glued

private noncomputable def ratioRingHom {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (num den : R) : Polynomial K →+* Localization.Away den :=
  Polynomial.eval₂RingHom
    ((algebraMap R (Localization.Away den)).comp (algebraMap K R))
    (algebraMap R (Localization.Away den) num *
      IsLocalization.Away.invSelf (S := Localization.Away den) den)

private noncomputable def chartMor {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (num den : R) (b : Bool) :
    (specBO den).toScheme ⟶ p1Scheme K :=
  (basicOpenIsoSpec den).hom ≫
    Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) num den)) ≫
    (p1GlueData K).ι ⟨b⟩

private lemma isUnit_left_of_mul {R : Type u} [CommRing R] (α β : R) :
    IsUnit (algebraMap R (Localization.Away (α * β)) α) :=
  IsUnit.of_mul_eq_one
    (algebraMap R (Localization.Away (α * β)) β *
      IsLocalization.Away.invSelf (S := Localization.Away (α * β)) (α * β))
    (by rw [← mul_assoc, ← map_mul]; exact IsLocalization.Away.mul_invSelf (α * β))

private lemma isUnit_right_of_mul {R : Type u} [CommRing R] (α β : R) :
    IsUnit (algebraMap R (Localization.Away (α * β)) β) :=
  IsUnit.of_mul_eq_one
    (algebraMap R (Localization.Away (α * β)) α *
      IsLocalization.Away.invSelf (S := Localization.Away (α * β)) (α * β))
    (by rw [← mul_assoc, ← map_mul, mul_comm β α]; exact IsLocalization.Away.mul_invSelf (α * β))

private lemma chartMor_overlap {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (α β : R) :
    (Spec (CommRingCat.of R)).homOfLE
        (inf_le_left : specBO β ⊓ specBO α ≤ specBO β) ≫
      chartMor (K := K) α β false =
    (Spec (CommRingCat.of R)).homOfLE
        (inf_le_right : specBO β ⊓ specBO α ≤ specBO α) ≫
      chartMor (K := K) β α true := by
  let X := Spec (CommRingCat.of R)
  have hmul : specBO (α * β) = specBO β ⊓ specBO α := by
    change (PrimeSpectrum.basicOpen (α * β) : X.Opens) = _
    rw [mul_comm, PrimeSpectrum.basicOpen_mul]; rfl
  let isoAB : (specBO β ⊓ specBO α).toScheme ≅
      Spec (CommRingCat.of (Localization.Away (α * β))) :=
    X.isoOfEq hmul.symm ≪≫ basicOpenIsoSpec (α * β)
  apply (cancel_epi isoAB.inv).mp
  have hαu := isUnit_left_of_mul α β
  have hβu := isUnit_right_of_mul α β
  let liftF := awayLift (algebraMap R (Localization.Away (α * β))) β hβu
  let liftT := awayLift (algebraMap R (Localization.Away (α * β))) α hαu
  have hfacF : isoAB.inv ≫ X.homOfLE inf_le_left ≫ (basicOpenIsoSpec β).hom =
      Spec.map (CommRingCat.ofHom liftF) := by
    have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away β)))) :=
      IsOpenImmersion.of_isLocalization (S := Localization.Away β) β
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away β))))]
    simp only [isoAB, Iso.trans_inv, Category.assoc, basicOpenIsoSpec_hom_spec,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [awayLift_comp, Scheme.homOfLE_ι, Scheme.isoOfEq_inv_ι, basicOpenIsoSpec_inv_ι]
  have hfacT : isoAB.inv ≫ X.homOfLE inf_le_right ≫ (basicOpenIsoSpec α).hom =
      Spec.map (CommRingCat.ofHom liftT) := by
    have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away α)))) :=
      IsOpenImmersion.of_isLocalization (S := Localization.Away α) α
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away α))))]
    simp only [isoAB, Iso.trans_inv, Category.assoc, basicOpenIsoSpec_hom_spec,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [awayLift_comp, Scheme.homOfLE_ι, Scheme.isoOfEq_inv_ι, basicOpenIsoSpec_inv_ι]
  let gF : Polynomial K →+* Localization.Away (α * β) := liftF.comp (ratioRingHom α β)
  let gT : Polynomial K →+* Localization.Away (α * β) := liftT.comp (ratioRingHom β α)
  have hgFX : gF Polynomial.X =
      algebraMap R _ α * liftF (IsLocalization.Away.invSelf β) := by
    simp [gF, ratioRingHom, liftF, awayLift_eq]
  have hgTX : gT Polynomial.X =
      algebraMap R _ β * liftT (IsLocalization.Away.invSelf α) := by
    simp [gT, ratioRingHom, liftT, awayLift_eq]
  have hprod : gT Polynomial.X * gF Polynomial.X = 1 := by
    rw [hgFX, hgTX]
    have hiβ := awayLift_invSelf_mul (algebraMap R (Localization.Away (α * β))) β hβu
    have hiα := awayLift_invSelf_mul (algebraMap R (Localization.Away (α * β))) α hαu
    calc
      (algebraMap R _ β * liftT (IsLocalization.Away.invSelf α)) *
          (algebraMap R _ α * liftF (IsLocalization.Away.invSelf β))
          = (liftT (IsLocalization.Away.invSelf α) * algebraMap R _ α) *
            (liftF (IsLocalization.Away.invSelf β) * algebraMap R _ β) := by ring
      _ = 1 := by rw [hiα, hiβ, one_mul]
  have hXF : IsUnit (gF Polynomial.X) :=
    IsUnit.of_mul_eq_one (gT Polynomial.X)
      ((mul_comm (gF Polynomial.X) (gT Polynomial.X)).trans hprod)
  have hXT : IsUnit (gT Polynomial.X) :=
    IsUnit.of_mul_eq_one (gF Polynomial.X) hprod
  let lF : p1Laur K →+* Localization.Away (α * β) :=
    awayLift gF (Polynomial.X : Polynomial K) hXF
  let lT : p1Laur K →+* Localization.Away (α * β) :=
    awayLift gT (Polynomial.X : Polynomial K) hXT
  have hlcomp : lF.comp (p1InvHom K) = lT := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
    apply Polynomial.ringHom_ext'
    · ext c
      simp [lF, lT, p1InvHom, p1InvBase, awayLift_eq, gF, gT, ratioRingHom, liftF, liftT]
    · simp only [RingHom.comp_apply, p1InvHom, awayLift_eq, p1InvBase,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, lT]
      have h1 : lF (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) *
          gF Polynomial.X = 1 :=
        awayLift_invSelf_mul gF (Polynomial.X : Polynomial K) hXF
      exact hXF.mul_right_cancel (h1.trans hprod.symm)
  let ιF : p1Chart K ⟶ p1Scheme K := (p1GlueData K).ι ⟨false⟩
  let ιT : p1Chart K ⟶ p1Scheme K := (p1GlueData K).ι ⟨true⟩
  have hgl : (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι ≫ ιF =
      Spec.map (CommRingCat.ofHom (p1InvHom K)) ≫
        (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι ≫ ιT := by
    have hc : (p1SwapIso K).hom ≫ (p1Overlap K).ι ≫ ιT = (p1Overlap K).ι ≫ ιF :=
      (p1GlueData K).glue_condition ⟨false⟩ ⟨true⟩
    rw [← hc]
    dsimp only [p1SwapIso, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hlhs : isoAB.inv ≫ X.homOfLE inf_le_left ≫ chartMor (K := K) α β false =
      Spec.map (CommRingCat.ofHom lF) ≫
        (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι ≫ ιF := by
    have h1 : (isoAB.inv ≫ X.homOfLE inf_le_left ≫ (basicOpenIsoSpec β).hom ≫
        Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) α β))) ≫ ιF =
        (Spec.map (CommRingCat.ofHom lF) ≫
          (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι) ≫ ιF :=
      congrArg (· ≫ ιF) (calc
        isoAB.inv ≫ X.homOfLE inf_le_left ≫ (basicOpenIsoSpec β).hom ≫
            Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) α β))
            = (isoAB.inv ≫ X.homOfLE inf_le_left ≫ (basicOpenIsoSpec β).hom) ≫
                Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) α β)) := by
              simp only [Category.assoc]
        _ = Spec.map (CommRingCat.ofHom gF) := by
              rw [hfacF, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        _ = Spec.map (CommRingCat.ofHom lF) ≫
              Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (p1Laur K))) := by
              rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, awayLift_comp]
        _ = Spec.map (CommRingCat.ofHom lF) ≫
              (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι := by
              rw [← basicOpenIsoSpec_inv_ι])
    dsimp only [chartMor]
    change isoAB.inv ≫ X.homOfLE inf_le_left ≫ (basicOpenIsoSpec β).hom ≫
        Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) α β)) ≫ ιF = _
    simpa only [Category.assoc] using h1
  have hrhs : isoAB.inv ≫ X.homOfLE inf_le_right ≫ chartMor (K := K) β α true =
      Spec.map (CommRingCat.ofHom lT) ≫
        (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι ≫ ιT := by
    have h1 : (isoAB.inv ≫ X.homOfLE inf_le_right ≫ (basicOpenIsoSpec α).hom ≫
        Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) β α))) ≫ ιT =
        (Spec.map (CommRingCat.ofHom lT) ≫
          (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι) ≫ ιT :=
      congrArg (· ≫ ιT) (calc
        isoAB.inv ≫ X.homOfLE inf_le_right ≫ (basicOpenIsoSpec α).hom ≫
            Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) β α))
            = (isoAB.inv ≫ X.homOfLE inf_le_right ≫ (basicOpenIsoSpec α).hom) ≫
                Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) β α)) := by
              simp only [Category.assoc]
        _ = Spec.map (CommRingCat.ofHom gT) := by
              rw [hfacT, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        _ = Spec.map (CommRingCat.ofHom lT) ≫
              Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (p1Laur K))) := by
              rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, awayLift_comp]
        _ = Spec.map (CommRingCat.ofHom lT) ≫
              (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι := by
              rw [← basicOpenIsoSpec_inv_ι])
    dsimp only [chartMor]
    change isoAB.inv ≫ X.homOfLE inf_le_right ≫ (basicOpenIsoSpec α).hom ≫
        Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) β α)) ≫ ιT = _
    simpa only [Category.assoc] using h1
  have hmid : Spec.map (CommRingCat.ofHom lF) ≫
      (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι ≫ ιF =
      Spec.map (CommRingCat.ofHom lT) ≫
        (basicOpenIsoSpec (Polynomial.X : Polynomial K)).inv ≫ (p1Overlap K).ι ≫ ιT := by
    rw [hgl, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hlcomp]
  exact (Category.assoc _ _ _).trans
    ((hlhs.trans (hmid.trans hrhs.symm)).trans (Category.assoc _ _ _).symm)

private noncomputable def bezoutOpen {R : Type u} [CommRing R] (α β : R) :
    ULift.{u} Bool → (Spec (CommRingCat.of R)).Opens
  | ⟨false⟩ => specBO β
  | ⟨true⟩ => specBO α

private noncomputable def bezoutCover {R : Type u} [CommRing R]
    (α β u v : R) (hbez : u * α + v * β = 1) :
    (Spec (CommRingCat.of R)).OpenCover where
  I₀ := ULift.{u} Bool
  X b := (bezoutOpen α β b).toScheme
  f b := (bezoutOpen α β b).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => inferInstance⟩
    by_cases hβ : β ∈ x.asIdeal
    · refine ⟨⟨true⟩, ⟨x, fun (hα : α ∈ x.asIdeal) =>
        x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)⟩, rfl⟩
      exact hbez ▸ x.asIdeal.add_mem (x.asIdeal.mul_mem_left u hα)
        (x.asIdeal.mul_mem_left v hβ)
    · exact ⟨⟨false⟩, ⟨x, hβ⟩, rfl⟩

private lemma pullback_chartMor_eq {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (α β : R) :
    pullback.fst (specBO β).ι (specBO α).ι ≫ chartMor (K := K) α β false =
      pullback.snd (specBO β).ι (specBO α).ι ≫ chartMor (K := K) β α true := by
  let X := Spec (CommRingCat.of R)
  have hrange : Set.range (pullback.fst (specBO β).ι (specBO α).ι ≫ (specBO β).ι).base =
      Set.range (specBO β ⊓ specBO α).ι.base := by
    rw [IsOpenImmersion.range_pullback_to_base_of_left,
      Scheme.Opens.range_ι, Scheme.Opens.range_ι, Scheme.Opens.range_ι]; rfl
  let e : pullback (specBO β).ι (specBO α).ι ≅ (specBO β ⊓ specBO α).toScheme :=
    IsOpenImmersion.isoOfRangeEq _ _ hrange
  have he1 : e.inv ≫ pullback.fst (specBO β).ι (specBO α).ι = X.homOfLE inf_le_left := by
    apply (cancel_mono (specBO β).ι).mp
    rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac, Scheme.homOfLE_ι]
  have he2 : e.inv ≫ pullback.snd (specBO β).ι (specBO α).ι = X.homOfLE inf_le_right := by
    apply (cancel_mono (specBO α).ι).mp
    rw [Category.assoc, ← pullback.condition,
      IsOpenImmersion.isoOfRangeEq_inv_fac, Scheme.homOfLE_ι]
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc, he1, ← Category.assoc, he2]
  exact chartMor_overlap (K := K) α β

private noncomputable def bezoutBranch {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (α β : R) : (b : ULift.{u} Bool) → (bezoutOpen α β b).toScheme ⟶ p1Scheme K
  | ⟨false⟩ => chartMor (K := K) α β false
  | ⟨true⟩ => chartMor (K := K) β α true

private noncomputable def specToP1 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (α β u v : R) (hbez : u * α + v * β = 1) :
    Spec (CommRingCat.of R) ⟶ p1Scheme K :=
  (bezoutCover α β u v hbez).glueMorphisms (bezoutBranch (K := K) α β) (by
    have hpb : ∀ (b₁ b₂ : Bool),
        pullback.fst (bezoutOpen α β ⟨b₁⟩).ι (bezoutOpen α β ⟨b₂⟩).ι ≫
          bezoutBranch (K := K) α β ⟨b₁⟩ =
        pullback.snd (bezoutOpen α β ⟨b₁⟩).ι (bezoutOpen α β ⟨b₂⟩).ι ≫
          bezoutBranch (K := K) α β ⟨b₂⟩ := by
      rintro (_ | _) (_ | _)
      · exact congrArg (· ≫ chartMor (K := K) α β false)
          ((cancel_mono (specBO β).ι).mp pullback.condition)
      · exact pullback_chartMor_eq (K := K) α β
      · have hsymm : pullback.fst (specBO α).ι (specBO β).ι ≫ chartMor (K := K) β α true =
            pullback.snd (specBO α).ι (specBO β).ι ≫ chartMor (K := K) α β false := by
          have := congrArg ((pullbackSymmetry (specBO α).ι (specBO β).ι).hom ≫ ·)
            (pullback_chartMor_eq (K := K) α β).symm
          simpa [Category.assoc] using this
        exact hsymm
      · exact congrArg (· ≫ chartMor (K := K) β α true)
          ((cancel_mono (specBO α).ι).mp pullback.condition)
    rintro ⟨b₁⟩ ⟨b₂⟩
    exact hpb b₁ b₂)

private lemma specToP1_ι_false {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (α β u v : R) (hbez : u * α + v * β = 1) :
    (specBO β).ι ≫ specToP1 (K := K) α β u v hbez = chartMor (K := K) α β false :=
  (bezoutCover α β u v hbez).ι_glueMorphisms _ _ ⟨false⟩

private lemma specToP1_ι_true {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (α β u v : R) (hbez : u * α + v * β = 1) :
    (specBO α).ι ≫ specToP1 (K := K) α β u v hbez = chartMor (K := K) β α true :=
  (bezoutCover α β u v hbez).ι_glueMorphisms _ _ ⟨true⟩

/-- Compatibility of `specToP1` along any `K`-algebra map `φ : R →ₐ[K] S` satisfying
`α₂ * φ β₁ = β₂ * φ α₁` (together with `u₁ α₁ + v₁ β₁ = 1` and `u₂ α₂ + v₂ β₂ = 1`). -/
private lemma specToP1_comp {K R S : Type u} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S)
    (α₁ β₁ u₁ v₁ : R) (hbez₁ : u₁ * α₁ + v₁ * β₁ = 1)
    (α₂ β₂ u₂ v₂ : S) (hbez₂ : u₂ * α₂ + v₂ * β₂ = 1)
    (hprop : α₂ * φ β₁ = β₂ * φ α₁) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ specToP1 (K := K) α₁ β₁ u₁ v₁ hbez₁ =
      specToP1 (K := K) α₂ β₂ u₂ v₂ hbez₂ := by
  have hcheck : ∀ (num₁ den₁ : R) (num₂ den₂ : S) (b : Bool)
      (hp : num₂ * φ den₁ = den₂ * φ num₁)
      (hd : ∃ w : S, den₂ = w * φ den₁),
      (specBO den₂).ι ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
        (basicOpenIsoSpec den₂).hom ≫
          Spec.map (CommRingCat.ofHom
            (awayLift ((algebraMap S (Localization.Away den₂)).comp φ.toRingHom) den₁
              (let ⟨w, hw⟩ := hd
              IsUnit.of_mul_eq_one
                (algebraMap S (Localization.Away den₂) w *
                  IsLocalization.Away.invSelf (S := Localization.Away den₂) den₂)
                (by
                  change algebraMap S _ (φ den₁) *
                    (algebraMap S _ w * IsLocalization.Away.invSelf den₂) = 1
                  rw [← mul_assoc, ← map_mul, mul_comm (φ den₁) w, ← hw]
                  exact IsLocalization.Away.mul_invSelf den₂)))) ≫
          (basicOpenIsoSpec den₁).inv ≫ (specBO den₁).ι := by
    intro num₁ den₁ num₂ den₂ b hp hd
    rw [basicOpenIsoSpec_inv_ι, ← Spec.map_comp, ← CommRingCat.ofHom_comp, awayLift_comp,
      CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc, basicOpenIsoSpec_hom_spec]
  have hchart : ∀ (num₁ den₁ : R) (num₂ den₂ : S) (b : Bool)
      (hp : num₂ * φ den₁ = den₂ * φ num₁)
      (hd : ∃ w : S, den₂ = w * φ den₁)
      (g : Spec (CommRingCat.of R) ⟶ p1Scheme K)
      (hg : (specBO den₁).ι ≫ g = chartMor (K := K) num₁ den₁ b),
      (specBO den₂).ι ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g =
        chartMor (K := K) num₂ den₂ b := by
    intro num₁ den₁ num₂ den₂ b hp hd g hg
    have hu : IsUnit (((algebraMap S (Localization.Away den₂)).comp φ.toRingHom) den₁) := by
      obtain ⟨w, hw⟩ := hd
      refine IsUnit.of_mul_eq_one
        (algebraMap S (Localization.Away den₂) w *
          IsLocalization.Away.invSelf (S := Localization.Away den₂) den₂) ?_
      change algebraMap S _ (φ den₁) *
        (algebraMap S _ w * IsLocalization.Away.invSelf den₂) = 1
      rw [← mul_assoc, ← map_mul, mul_comm (φ den₁) w, ← hw]
      exact IsLocalization.Away.mul_invSelf den₂
    let ψ := awayLift ((algebraMap S (Localization.Away den₂)).comp φ.toRingHom) den₁ hu
    have hrat : ψ.comp (ratioRingHom (K := K) num₁ den₁) = ratioRingHom (K := K) num₂ den₂ := by
      apply Polynomial.ringHom_ext'
      · ext c
        simp [ψ, ratioRingHom, awayLift_eq, AlgHom.commutes]
      · simp only [RingHom.comp_apply, ratioRingHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, map_mul, ψ, awayLift_eq]
        have hi₁ : ψ (IsLocalization.Away.invSelf den₁) *
            algebraMap S (Localization.Away den₂) (φ den₁) = 1 :=
          awayLift_invSelf_mul ((algebraMap S (Localization.Away den₂)).comp φ.toRingHom) den₁ hu
        have hi₂ : algebraMap S (Localization.Away den₂) den₂ *
            IsLocalization.Away.invSelf (S := Localization.Away den₂) den₂ = 1 :=
          IsLocalization.Away.mul_invSelf den₂
        apply hu.mul_right_cancel
        change (algebraMap S _ (φ num₁) * ψ (IsLocalization.Away.invSelf den₁)) *
            algebraMap S _ (φ den₁) =
          (algebraMap S _ num₂ * IsLocalization.Away.invSelf den₂) *
            algebraMap S _ (φ den₁)
        calc
          (algebraMap S _ (φ num₁) * ψ (IsLocalization.Away.invSelf den₁)) *
              algebraMap S _ (φ den₁)
              = algebraMap S _ (φ num₁) *
                  (ψ (IsLocalization.Away.invSelf den₁) * algebraMap S _ (φ den₁)) := by ring
          _ = algebraMap S _ (φ num₁) := by rw [hi₁, mul_one]
          _ = algebraMap S _ (φ num₁) *
                (algebraMap S _ den₂ * IsLocalization.Away.invSelf den₂) := by rw [hi₂, mul_one]
          _ = algebraMap S _ (den₂ * φ num₁) * IsLocalization.Away.invSelf den₂ := by
                rw [map_mul]; ring
          _ = (algebraMap S _ num₂ * IsLocalization.Away.invSelf den₂) *
                algebraMap S _ (φ den₁) := by rw [← hp, map_mul]; ring
    rw [← Category.assoc, hcheck num₁ den₁ num₂ den₂ b hp hd]
    simp only [Category.assoc, hg, chartMor, Iso.inv_hom_id_assoc]
    have hsm : Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) num₁ den₁)) =
        Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) num₂ den₂)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hrat]
    have hassoc : Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) num₁ den₁)) ≫
        ((p1GlueData K).ι (⟨b⟩ : (p1GlueData K).J)) =
        Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) num₂ den₂)) ≫
        ((p1GlueData K).ι (⟨b⟩ : (p1GlueData K).J)) :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (p1GlueData K).ι (⟨b⟩ : (p1GlueData K).J)) hsm)
    exact congrArg ((basicOpenIsoSpec den₂).hom ≫ ·) hassoc
  refine (bezoutCover α₂ β₂ u₂ v₂ hbez₂).hom_ext _ _ ?_
  rintro ⟨_ | _⟩
  · change (specBO β₂).ι ≫ _ = (specBO β₂).ι ≫ _
    rw [specToP1_ι_false]
    refine hchart α₁ β₁ α₂ β₂ false hprop ⟨φ u₁ * α₂ + φ v₁ * β₂, ?_⟩ _
      (specToP1_ι_false α₁ β₁ u₁ v₁ hbez₁)
    calc
      β₂ = β₂ * φ (u₁ * α₁ + v₁ * β₁) := by rw [hbez₁, map_one, mul_one]
      _ = φ u₁ * (β₂ * φ α₁) + φ v₁ * β₂ * φ β₁ := by rw [map_add, map_mul, map_mul]; ring
      _ = (φ u₁ * α₂ + φ v₁ * β₂) * φ β₁ := by rw [← hprop]; ring
  · change (specBO α₂).ι ≫ _ = (specBO α₂).ι ≫ _
    rw [specToP1_ι_true]
    refine hchart β₁ α₁ β₂ α₂ true hprop.symm ⟨φ u₁ * α₂ + φ v₁ * β₂, ?_⟩ _
      (specToP1_ι_true α₁ β₁ u₁ v₁ hbez₁)
    calc
      α₂ = α₂ * φ (u₁ * α₁ + v₁ * β₁) := by rw [hbez₁, map_one, mul_one]
      _ = φ u₁ * α₂ * φ α₁ + φ v₁ * (α₂ * φ β₁) := by rw [map_add, map_mul, map_mul]; ring
      _ = (φ u₁ * α₂ + φ v₁ * β₂) * φ α₁ := by rw [hprop]; ring

/-- Two field-valued points `p₀, p_∞ : R →+* K` (`[Field K]`) with `p₀ α = 0, p₀ β = 1`
and `p_∞ α = 1, p_∞ β = 0` have distinct images in `ℙ¹_K` under `specToP1 α β u v hbez`! -/
private lemma specToP1_points_ne {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    (α β u v : R) (hbez : u * α + v * β = 1)
    (p₀ p₁ : R →+* K)
    (hp₀β : p₀ β = 1)
    (hp₁α : p₁ α = 1) (hp₁β : p₁ β = 0) :
    (specToP1 (K := K) α β u v hbez).base (PrimeSpectrum.comap p₀ ⊥) ≠
      (specToP1 (K := K) α β u v hbez).base (PrimeSpectrum.comap p₁ ⊥) := by
  set x₀ : Spec (CommRingCat.of R) := PrimeSpectrum.comap p₀ ⊥
  set x₁ : Spec (CommRingCat.of R) := PrimeSpectrum.comap p₁ ⊥
  have hx₀ : x₀ ∈ specBO β := by
    change p₀ β ≠ 0
    rw [hp₀β]
    exact one_ne_zero
  have hx₁ : x₁ ∈ specBO α := by
    change p₁ α ≠ 0
    rw [hp₁α]
    exact one_ne_zero
  let y₀ : (specBO β).toScheme := ⟨x₀, hx₀⟩
  let y₁ : (specBO α).toScheme := ⟨x₁, hx₁⟩
  let z₀ : p1Chart K :=
    (Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) α β))).base
      ((basicOpenIsoSpec β).hom.base y₀)
  let z₁ : p1Chart K :=
    (Spec.map (CommRingCat.ofHom (ratioRingHom (K := K) β α))).base
      ((basicOpenIsoSpec α).hom.base y₁)
  have hz₀_eq : (specToP1 (K := K) α β u v hbez).base x₀ =
      ((p1GlueData K).ι ⟨false⟩).base z₀ := by
    exact congrArg (fun k => k.base y₀) (specToP1_ι_false (K := K) α β u v hbez)
  have hz₁_eq : (specToP1 (K := K) α β u v hbez).base x₁ =
      ((p1GlueData K).ι ⟨true⟩).base z₁ := by
    exact congrArg (fun k => k.base y₁) (specToP1_ι_true (K := K) α β u v hbez)
  have hz₁_mem_X : (Polynomial.X : Polynomial K) ∈ z₁.asIdeal := by
    let q₁ : Localization.Away α →+* K :=
      awayLift p₁ α (by rw [hp₁α]; exact isUnit_one)
    have hq₁_pt : (basicOpenIsoSpec α).hom.base y₁ = PrimeSpectrum.comap q₁ ⊥ := by
      have hinj : Function.Injective
          (PrimeSpectrum.comap (algebraMap R (Localization.Away α))) :=
        PrimeSpectrum.localization_comap_injective (Localization.Away α) (Submonoid.powers α)
      apply hinj
      have hlhs : PrimeSpectrum.comap (algebraMap R (Localization.Away α))
          ((basicOpenIsoSpec α).hom.base y₁) = x₁ := by
        have := congrArg (fun f : (specBO α).toScheme ⟶ Spec (CommRingCat.of R) => f.base y₁)
          (basicOpenIsoSpec_hom_spec α)
        exact this
      have hrhs : PrimeSpectrum.comap (algebraMap R (Localization.Away α))
          (PrimeSpectrum.comap q₁ ⊥) = x₁ := by
        exact PrimeSpectrum.ext (Ideal.ext fun r => by
          change q₁ (algebraMap _ _ r) = 0 ↔ p₁ r = 0; rw [awayLift_eq])
      exact hlhs.trans hrhs.symm
    change Polynomial.X ∈
      (PrimeSpectrum.comap (ratioRingHom (K := K) β α)
        ((basicOpenIsoSpec α).hom.base y₁)).asIdeal
    rw [hq₁_pt]
    change q₁ (ratioRingHom (K := K) β α Polynomial.X) = 0
    simp [ratioRingHom, q₁, awayLift_eq, hp₁β]
  intro heq
  rw [hz₀_eq, hz₁_eq] at heq
  have hmem : ((p1GlueData K).ι ⟨true⟩).base z₁ ∈
      Set.range ((p1GlueData K).ι ⟨false⟩).base ∩
        Set.range ((p1GlueData K).ι ⟨true⟩).base :=
    ⟨⟨z₀, heq⟩, ⟨z₁, rfl⟩⟩
  have _ : IsOpenImmersion ((p1GlueData K).ι ⟨true⟩) :=
    (p1GlueData K).ι_isOpenImmersion ⟨true⟩
  have _ : IsOpenImmersion ((p1GlueData K).ι ⟨false⟩) :=
    (p1GlueData K).ι_isOpenImmersion ⟨false⟩
  have hpt : ((p1GlueData K).ι ⟨true⟩).base z₁ ∈
      Set.range (pullback.fst ((p1GlueData K).ι ⟨true⟩) ((p1GlueData K).ι ⟨false⟩) ≫
        (p1GlueData K).ι ⟨true⟩).base := by
    rw [IsOpenImmersion.range_pullback_to_base_of_left]
    exact ⟨hmem.2, hmem.1⟩
  obtain ⟨q, hq⟩ := hpt
  let pb := (p1GlueData K).vPullbackConeIsLimit ⟨true⟩ ⟨false⟩
  let iso := limit.isoLimitCone ⟨_, pb⟩
  let w : (p1VOpen K ⟨true⟩ ⟨false⟩).toScheme := iso.hom.base q
  have hfac : iso.hom ≫ (p1GlueData K).f ⟨true⟩ ⟨false⟩ =
      pullback.fst ((p1GlueData K).ι ⟨true⟩) ((p1GlueData K).ι ⟨false⟩) :=
    limit.isoLimitCone_hom_π ⟨_, pb⟩ WalkingCospan.left
  have hw : ((p1GlueData K).f ⟨true⟩ ⟨false⟩ ≫ (p1GlueData K).ι ⟨true⟩).base w =
      ((p1GlueData K).ι ⟨true⟩).base z₁ :=
    (congrArg (fun k => (k ≫ (p1GlueData K).ι ⟨true⟩).base q) hfac).trans hq
  have hinj : Function.Injective ((p1GlueData K).ι ⟨true⟩).base :=
    ((p1GlueData K).ι ⟨true⟩).isOpenEmbedding.injective
  have hwz : ((p1GlueData K).f ⟨true⟩ ⟨false⟩).base w = z₁ := hinj hw
  have hnotmem : (Polynomial.X : Polynomial K) ∉ z₁.asIdeal := by
    rw [← hwz]; exact w.2
  exact hnotmem hz₁_mem_X

/-! ### Part 1: General EGA I Formal Spectrum Functor and Right-Adjoint Property -/

private lemma topCommRingHom_ext {R S : TopCommRing.{u}} {f g : R ⟶ S}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

end ProjLine

end TruncPoly

private lemma topLRSHom_ext {X Y : TopLocallyRingedSpace.{u}} {f g : X ⟶ Y}
    (h : f.toLRSHom = g.toLRSHom) : f = g := by
  cases f; cases g; cases h; rfl

private lemma isOpen_of_ideal_le {R : Type u} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {I J : Ideal R} (hI : IsOpen (I : Set R)) (hle : I ≤ J) :
    IsOpen (J : Set R) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine mem_nhds_iff.mpr ⟨(· + x) '' (I : Set R), ?_,
    (Homeomorph.addRight x).isOpenMap _ hI, ⟨0, I.zero_mem, zero_add x⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact J.add_mem (hle hy) hx

private lemma isClosed_ideal_of_isOpen {R : Type u} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {I : Ideal R} (hI : IsOpen (I : Set R)) :
    IsClosed (I : Set R) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  refine mem_nhds_iff.mpr ⟨(· + x) '' (I : Set R), ?_,
    (Homeomorph.addRight x).isOpenMap _ hI, ⟨0, I.zero_mem, zero_add x⟩⟩
  rintro _ ⟨y, hy, rfl⟩ hyx
  apply hx
  have hsub := I.sub_mem hyx hy
  rwa [add_sub_cancel_left] at hsub

private lemma continuous_ringHom_to_bot_iff {R S : Type u} [CommRing R] [CommRing S]
    [tR : TopologicalSpace R] [IsTopologicalRing R] (f : R →+* S) :
    @Continuous R S tR ⊥ f ↔ (RingHom.ker f : Set R) ∈ nhds (0 : R) := by
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  refine ⟨fun hf => (@IsOpen.preimage R S tR ⊥ f hf {(0 : S)} trivial).mem_nhds (map_zero f),
    fun hker => continuous_iff_continuousAt.mpr fun x => ?_⟩
  rw [ContinuousAt, @nhds_discrete S ⊥ ⟨rfl⟩, Filter.tendsto_pure]
  have hc : ContinuousAt (fun y : R => y + -x) x := (continuous_add_const (-x)).continuousAt
  rw [ContinuousAt, add_neg_cancel] at hc
  refine Filter.mem_of_superset (hc hker) fun y hy => ?_
  change f (y + -x) = 0 at hy
  rw [← sub_eq_add_neg, map_sub] at hy
  exact sub_eq_zero.mp hy

private lemma inducedTopCommRing_continuous_iff {R : TopCommRing.{u}}
    {S : Type u} [CommRing S] {ι : Type u} {T : ι → Type u} [∀ i, CommRing (T i)]
    {φ : (i : ι) → S →+* T i} (g : R.carrier →+* S) :
    @Continuous R.carrier S R.topSpace (inducedTopCommRing S T φ).topSpace g ↔
      ∀ i : ι, (RingHom.ker ((φ i).comp g) : Set R.carrier) ∈ nhds (0 : R.carrier) := by
  change @Continuous R.carrier S R.topSpace (⨅ i, TopologicalSpace.induced (φ i) ⊥) g ↔ _
  simp only [continuous_iInf_rng, continuous_induced_rng]
  exact forall_congr' fun i => continuous_ringHom_to_bot_iff ((φ i).comp g)

private lemma inducedTopCommRing_ker_mem_nhds {S : Type u} [CommRing S] {ι : Type u}
    {T : ι → Type u} [∀ i, CommRing (T i)] (φ : (i : ι) → S →+* T i) (i : ι) :
    ((RingHom.ker (φ i) : Set S) : Set (inducedTopCommRing S T φ).carrier) ∈
      nhds (0 : (inducedTopCommRing S T φ).carrier) :=
  (inducedTopCommRing_continuous_iff (R := inducedTopCommRing S T φ)
    (RingHom.id S)).mp continuous_id i

private lemma inducedTopCommRing_nhds_zero_mem {S : Type u} [CommRing S] {ι : Type u}
    {T : ι → Type u} [∀ i, CommRing (T i)] (φ : (i : ι) → S →+* T i)
    {W : Set S}
    (hW : W ∈ @nhds S (inducedTopCommRing S T φ).topSpace 0) :
    ∃ F : Finset ι, (⋂ i ∈ F, (RingHom.ker (φ i) : Set S)) ⊆ W := by
  have hnhds : @nhds S (⨅ i, TopologicalSpace.induced (φ i) ⊥) 0 =
      ⨅ i, Filter.comap (φ i) (@nhds (T i) ⊥ 0) := by
    simp only [nhds_iInf, nhds_induced]
    exact iInf_congr fun i => by rw [map_zero]
  change W ∈ @nhds S (⨅ i, TopologicalSpace.induced (φ i) ⊥) 0 at hW
  rw [hnhds] at hW
  have hpure : ∀ i : ι, Filter.comap (φ i) (@nhds (T i) ⊥ 0) =
      Filter.principal (RingHom.ker (φ i) : Set S) := fun i => by
    let _ : TopologicalSpace (T i) := ⊥
    have _ : DiscreteTopology (T i) := ⟨rfl⟩
    rw [nhds_discrete, Filter.comap_pure]
    rfl
  simp_rw [hpure] at hW
  by_cases hne : Nonempty ι
  · rw [Filter.mem_iInf_finite] at hW
    obtain ⟨F, hF⟩ := hW
    refine ⟨F, fun x hx => ?_⟩
    have hmem : ∀ i ∈ F, x ∈ (RingHom.ker (φ i) : Set S) := fun i hi =>
      (Set.mem_iInter₂.mp hx) i hi
    have hF' : (⋂ i ∈ F, (RingHom.ker (φ i) : Set S)) ⊆ W := by
      have hind : ∀ G : Finset ι,
          (⨅ i ∈ G, Filter.principal (RingHom.ker (φ i) : Set S)) =
            Filter.principal (⋂ i ∈ G, (RingHom.ker (φ i) : Set S)) := fun G => by
        classical
        refine Finset.induction_on G (by simp) fun a s _ ih => ?_
        rw [Finset.iInf_insert, ih, Filter.inf_principal, Finset.set_biInter_insert]
      rwa [hind F, Filter.mem_principal] at hF
    exact hF' (Set.mem_iInter₂.mpr hmem)
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    have htop : (⨅ i : ι, Filter.principal (RingHom.ker (φ i) : Set S)) = ⊤ := iInf_of_empty _
    have hW' : W = Set.univ := Filter.mem_top.mp (htop ▸ hW)
    rw [hW']; exact ⟨∅, by simp⟩

/-- General criterion lifting `IsSheaf (P ⋙ forgetTop)` to `IsSheaf P` in `TopCommRing.{u}`. -/
private lemma isTopSheaf_of_isRingSheaf {X : TopCat.{u}} (P : (Opens X)ᵒᵖ ⥤ TopCommRing.{u})
    (hR : TopCat.Presheaf.IsSheaf (P ⋙ forgetTop))
    (hsub : ∀ (U : Opens X) {ι : Type u} (V : ι → Opens X) (hV : ∀ i, V i ≤ U),
      U ≤ iSup V →
      ∀ (R : TopCommRing.{u}) (g : R.carrier →+* (P.obj (op U)).carrier),
        (∀ i : ι, @Continuous R.carrier (P.obj (op (V i))).carrier
          R.topSpace (P.obj (op (V i))).topSpace ((P.map (homOfLE (hV i)).op).hom.comp g)) →
        @Continuous R.carrier (P.obj (op U)).carrier R.topSpace (P.obj (op U)).topSpace g) :
    TopCat.Presheaf.IsSheaf P := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover] at hR ⊢
  intro ι U
  let lR : IsLimit ((P ⋙ forgetTop).mapCone
      (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U).op) :=
    Nonempty.some (hR U)
  refine ⟨{
    lift := fun s =>
      let g : s.pt.carrier →+* (P.obj (op (iSup U))).carrier :=
        (lR.lift (forgetTop.mapCone s)).hom
      have hfac : ∀ W : ObjectProperty.FullSubcategory (fun V : Opens X => ∃ i, V ≤ U i),
          (P.map (homOfLE (let ⟨i, hi⟩ := W.property; hi.trans (le_iSup U i))).op).hom.comp g =
            (s.π.app (op W)).hom := fun W =>
        CommRingCat.hom_ext_iff.mp (lR.fac (forgetTop.mapCone s) (op W))
      { hom := g
        continuous_hom := hsub (iSup U) U (le_iSup U) le_rfl s.pt g fun i => by
          rw [hfac ⟨U i, ⟨i, le_rfl⟩⟩]
          exact (s.π.app (op ⟨U i, ⟨i, le_rfl⟩⟩)).continuous_hom }
    fac := fun s j =>
      topCommRingHom_ext (CommRingCat.hom_ext_iff.mp (lR.fac (forgetTop.mapCone s) j))
    uniq := fun s m hm =>
      topCommRingHom_ext (CommRingCat.hom_ext_iff.mp
        (lR.uniq (forgetTop.mapCone s) (forgetTop.map m) fun j =>
          congrArg forgetTop.map (hm j))) }⟩

/-! #### Basic properties of `DefIdeal A` and `spfCarrier A` -/

private lemma defIdeal_nonempty (A : AdmissibleRing.{u}) : Nonempty (DefIdeal A) :=
  let ⟨I, hI⟩ := A.property.2.2.1; ⟨⟨I, hI⟩⟩

private lemma ideal_pow_mono {R : Type u} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => by simp only [pow_zero, le_rfl]
  | n + 1 => by
      simp only [pow_succ]
      exact Ideal.mul_mono (ideal_pow_mono h n) h

private def defIdealInf {A : AdmissibleRing.{u}} (I J : DefIdeal A) : DefIdeal A :=
  ⟨I.1 ⊓ J.1, I.2.1.inter J.2.1, fun U hU =>
    let ⟨n, hn, hsub⟩ := I.2.2 U hU
    ⟨n, hn, Set.Subset.trans (ideal_pow_mono inf_le_left n) hsub⟩⟩

private lemma defIdealInf_le_left {A : AdmissibleRing.{u}} (I J : DefIdeal A) :
    (defIdealInf I J).1 ≤ I.1 := fun _ hx => hx.1

private lemma defIdealInf_le_right {A : AdmissibleRing.{u}} (I J : DefIdeal A) :
    (defIdealInf I J).1 ≤ J.1 := fun _ hx => hx.2

private def defIdealOfOpen {A : AdmissibleRing.{u}} (I₀ : DefIdeal A)
    {J : Ideal A.obj.carrier} (hJ : IsOpen (J : Set A.obj.carrier)) : DefIdeal A :=
  ⟨J ⊓ I₀.1, hJ.inter I₀.2.1, fun U hU =>
    let ⟨n, hn, hsub⟩ := I₀.2.2 U hU
    ⟨n, hn, Set.Subset.trans (ideal_pow_mono inf_le_right n) hsub⟩⟩

private lemma defIdealOfOpen_le {A : AdmissibleRing.{u}} (I₀ : DefIdeal A)
    {J : Ideal A.obj.carrier} (hJ : IsOpen (J : Set A.obj.carrier)) :
    (defIdealOfOpen I₀ hJ).1 ≤ J := fun _ hx => hx.1

private lemma defIdealOfOpen_mono {A : AdmissibleRing.{u}} (I₀ : DefIdeal A)
    {J₁ J₂ : Ideal A.obj.carrier} (h₁ : IsOpen (J₁ : Set A.obj.carrier))
    (h₂ : IsOpen (J₂ : Set A.obj.carrier)) (h : J₁ ≤ J₂) :
    (defIdealOfOpen I₀ h₁).1 ≤ (defIdealOfOpen I₀ h₂).1 :=
  fun _ hx => ⟨h hx.1, hx.2⟩

private lemma defIdeal_le_open_prime {A : AdmissibleRing.{u}} (I : DefIdeal A)
    (x : spfCarrier A) : I.1 ≤ x.1.asIdeal := by
  obtain ⟨n, -, hsub⟩ := I.2.2 (x.1.asIdeal : Set A.obj.carrier)
    (x.2.mem_nhds x.1.asIdeal.zero_mem)
  intro a ha
  exact x.1.isPrime.mem_of_pow_mem n (hsub (Ideal.pow_mem_pow ha n))

private lemma quotToSpf_bijective {A : AdmissibleRing.{u}} (I : DefIdeal A) :
    Function.Bijective (quotToSpf I) := by
  refine ⟨fun q₁ q₂ h => ?_, fun x => ?_⟩
  · have hc : PrimeSpectrum.comap (Ideal.Quotient.mk I.1) q₁ =
        PrimeSpectrum.comap (Ideal.Quotient.mk I.1) q₂ := congrArg Subtype.val h
    exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective hc
  · have hle : I.1 ≤ x.1.asIdeal := defIdeal_le_open_prime I x
    let qI : Ideal (A.obj.carrier ⧸ I.1) := Ideal.map (Ideal.Quotient.mk I.1) x.1.asIdeal
    have hcomap : Ideal.comap (Ideal.Quotient.mk I.1) qI = x.1.asIdeal := by
      have hc := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I.1)
        Ideal.Quotient.mk_surjective x.1.asIdeal
      have hker : Ideal.comap (Ideal.Quotient.mk I.1) ⊥ = I.1 := by
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      rw [hker, sup_eq_left.mpr hle] at hc
      exact hc
    have hprime : qI.IsPrime := by
      refine ⟨fun htop => x.1.isPrime.ne_top ?_, fun {b₁ b₂} hb => ?_⟩
      · rw [← hcomap, htop]; rfl
      · obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
        obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
        have hmem : a₁ * a₂ ∈ x.1.asIdeal := by
          rw [← hcomap]; change Ideal.Quotient.mk I.1 (a₁ * a₂) ∈ qI; rwa [map_mul]
        exact (x.1.isPrime.mem_or_mem hmem).imp
          (fun h1 => Ideal.mem_map_of_mem _ h1) (fun h2 => Ideal.mem_map_of_mem _ h2)
    exact ⟨⟨qI, hprime⟩, Subtype.ext (PrimeSpectrum.ext hcomap)⟩

private def spfBasicOpen (A : AdmissibleRing.{u}) (f : A.obj.carrier) :
    Opens (spfCarrier A) :=
  (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).obj
    (PrimeSpectrum.basicOpen f)

private lemma spfQuotOpen_basicOpen {A : AdmissibleRing.{u}} (I : DefIdeal A)
    (f : A.obj.carrier) :
    spfQuotOpen I (spfBasicOpen A f) =
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk I.1 f) := rfl

private lemma spfQuotOpen_top {A : AdmissibleRing.{u}} (I : DefIdeal A) :
    spfQuotOpen I ⊤ = ⊤ := rfl

private lemma spfBasicOpen_le_iff {A : AdmissibleRing.{u}} (I : DefIdeal A)
    (f : A.obj.carrier) (U : Opens (spfCarrier A)) :
    spfBasicOpen A f ≤ U ↔
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I.1 f) :
        Opens (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier) ≤ spfQuotOpen I U := by
  refine ⟨fun h q hq => h hq, fun h x hx => ?_⟩
  obtain ⟨q, rfl⟩ := (quotToSpf_bijective I).2 x
  exact h hx

private lemma spfQuotTrans_res {A : AdmissibleRing.{u}}
    {U₁ U₂ : Opens (spfCarrier A)} (hle : U₂ ≤ U₁) {I J : DefIdeal A} (h : I.1 ≤ J.1)
    (s : (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj (op (spfQuotOpen I U₁))) :
    spfQuotTrans U₂ h
      ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
        (homOfLE (fun _ hq => hle hq)).op s) =
      (Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))).presheaf.map
        (homOfLE (fun _ hq => hle hq)).op (spfQuotTrans U₁ h s) := by
  let φ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))
  let XJ := Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))
  have hI : spfQuotOpen I U₂ ≤ spfQuotOpen I U₁ := fun _ hq => hle hq
  have hJ : spfQuotOpen J U₂ ≤ spfQuotOpen J U₁ := fun _ hq => hle hq
  have hnat := ConcreteCategory.congr_hom (φ.c.naturality (homOfLE hI).op) s
  have hc1 := ConcreteCategory.congr_hom
    (XJ.presheaf.map_comp
      (homOfLE (fun _ hq => hI hq :
        (Opens.map φ.base).obj (spfQuotOpen I U₂) ≤
          (Opens.map φ.base).obj (spfQuotOpen I U₁))).op
      (homOfLE (spfQuotTrans.spfQuotSub U₂ h)).op)
    (φ.app (spfQuotOpen I U₁) s)
  have hc2 := ConcreteCategory.congr_hom
    (XJ.presheaf.map_comp (homOfLE (spfQuotTrans.spfQuotSub U₁ h)).op (homOfLE hJ).op)
    (φ.app (spfQuotOpen I U₁) s)
  exact (congrArg (XJ.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub U₂ h)).op) hnat.symm).trans
    (hc1.symm.trans hc2)

private lemma topHom_congr {R S : TopCommRing.{u}} {f g : R ⟶ S} (h : f = g) (x : R.carrier) :
    f.hom x = g.hom x :=
  RingHom.congr_fun (congrArg TopCommRingHom.hom h) x

private lemma tlrs_hom_ext {X Y : TopLocallyRingedSpace.{u}} {f g : X ⟶ Y}
    (hb : f.toLRSHom.base = g.toLRSHom.base)
    (hc : ∀ (U : Opens Y.carrier) (s : (Y.presheaf.obj (op U)).carrier),
      (X.presheaf.map (homOfLE (le_of_eq
        (congrArg (fun k => (Opens.map k).obj U) hb.symm))).op).hom
        ((f.appTop U).hom s) = (g.appTop U).hom s) :
    f = g := by
  cases f with | mk fL fc =>
  cases g with | mk gL gc =>
  dsimp only at hb hc
  congr 1
  cases fL with | mk fP fp =>
  cases gL with | mk gP gp =>
  congr 1
  cases fP with | mk fb fn =>
  cases gP with | mk gb gn =>
  dsimp only at hb hc
  cases hb
  congr 1
  ext U s
  have h1 := hc U s
  have hid := ConcreteCategory.congr_hom
    (X.toLRS.presheaf.map_id (op ((Opens.map fb).obj U)))
    ((fn.app (op U)).hom s)
  exact hid.symm.trans h1

private lemma presheaf_map_comp₂ {T : TopCat.{u}} {C : Type (u + 1)} [Category.{u} C]
    (P : TopCat.Presheaf C T) {U₁ U₂ U₃ : Opens T}
    (f : op U₁ ⟶ op U₂) (g : op U₂ ⟶ op U₃) (k : op U₁ ⟶ op U₃) :
    P.map f ≫ P.map g = P.map k :=
  (P.map_comp f g).symm.trans (congrArg P.map (Subsingleton.elim _ _))

private lemma presheaf_map_comp₃ {T : TopCat.{u}} {C : Type (u + 1)} [Category.{u} C]
    (P : TopCat.Presheaf C T) {U₁ U₂ U₃ U₄ : Opens T}
    (f : op U₁ ⟶ op U₂) (g : op U₂ ⟶ op U₃) (h : op U₃ ⟶ op U₄) (k : op U₁ ⟶ op U₄) :
    P.map f ≫ P.map g ≫ P.map h = P.map k :=
  (congrArg (P.map f ≫ ·) (P.map_comp g h).symm).trans
    ((P.map_comp f (g ≫ h)).symm.trans (congrArg P.map (Subsingleton.elim _ _)))

private lemma isLocal_of_eq {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) (hf : IsLocalHom f) {r : R₁} {s : R₂} (h : f r = s) (hu : IsUnit s) :
    IsUnit r :=
  hf.map_nonunit r (h.symm ▸ hu)

private lemma commRing_germ_res {T : TopCat.{u}} (P : TopCat.Presheaf CommRingCat.{u} T)
    {U V : Opens T} (hle : V ≤ U) (x : T) (hx : x ∈ V) (s : P.obj (op U)) :
    (P.germ V x hx).hom ((P.map (homOfLE hle).op).hom s) =
      (P.germ U x (hle hx)).hom s :=
  ConcreteCategory.congr_hom (P.germ_res (homOfLE hle) x hx) s

private lemma presheaf_section_ext {T : TopCat.{u}} {P : TopCat.Presheaf CommRingCat.{u} T}
    (hP : TopCat.Presheaf.IsSheaf P) (W : Opens T) (s₁ s₂ : P.obj (op W))
    (h : ∀ q ∈ W, ∃ (V : Opens T) (hle : V ≤ W), q ∈ V ∧
      (P.map (homOfLE hle).op).hom s₁ = (P.map (homOfLE hle).op).hom s₂) :
    s₁ = s₂ :=
  TopCat.Presheaf.IsSheaf.section_ext hP h

private lemma scheme_section_ext {X : Scheme.{u}} (W : X.Opens)
    (s₁ s₂ : X.presheaf.obj (op W))
    (h : ∀ q ∈ W, ∃ (V : X.Opens) (hle : V ≤ W), q ∈ V ∧
      (X.presheaf.map (homOfLE hle).op).hom s₁ = (X.presheaf.map (homOfLE hle).op).hom s₂) :
    s₁ = s₂ :=
  presheaf_section_ext X.sheaf.2 W s₁ s₂ h

private lemma scheme_section_eq_zero {X : Scheme.{u}} (W : X.Opens)
    (s : X.presheaf.obj (op W))
    (h : ∀ q ∈ W, ∃ (V : X.Opens) (hle : V ≤ W), q ∈ V ∧
      (X.presheaf.map (homOfLE hle).op).hom s = 0) :
    s = 0 :=
  scheme_section_ext W s 0 fun q hq =>
    let ⟨V, hle, hqV, hs⟩ := h q hq
    ⟨V, hle, hqV, hs.trans (map_zero (X.presheaf.map (homOfLE hle).op).hom).symm⟩

private lemma gammaSpecIso_inv_nat {R S : CommRingCat.{u}} (f : R ⟶ S) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
  have h1 := congrArg ((Scheme.ΓSpecIso R).inv ≫ · ≫ (Scheme.ΓSpecIso S).inv)
    (Scheme.ΓSpecIso_naturality f)
  simp only [← Category.assoc] at h1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h1

private def mkRingCatHom {R S : CommRingCat.{u}} (f : R.carrier →+* S.carrier) : R ⟶ S :=
  CommRingCat.ofHom f

private noncomputable def evalAtIdealHom {A : AdmissibleRing.{u}} (I : DefIdeal A)
    (U : Opens (spfCarrier A)) :
    (spfPresheaf A ⋙ forgetTop).obj (op U) ⟶
      (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj (op (spfQuotOpen I U)) :=
  mkRingCatHom
    { toFun := fun s => s.1 I
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-! #### Sheaf conditions for `spfPresheaf A` -/

private lemma spfPresheaf_isRingSheaf (A : AdmissibleRing.{u}) :
    TopCat.Presheaf.IsSheaf (spfPresheaf A ⋙ forgetTop) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover]
  intro ι U
  have hlimI : ∀ I : DefIdeal A,
      IsLimit ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.mapCone
        (TopCat.Presheaf.SheafCondition.opensLeCoverCocone
          (fun i => spfQuotOpen I (U i))).op) := fun I => by
    have hS : TopCat.Presheaf.IsSheaf (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf :=
      (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).sheaf.2
    rw [TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover] at hS
    exact Classical.choice (hS (fun i => spfQuotOpen I (U i)))
  have hsupI : ∀ I : DefIdeal A,
      spfQuotOpen I (iSup U) = iSup (fun i => spfQuotOpen I (U i)) := fun I => by
    ext q
    change quotToSpf I q ∈ iSup U ↔ q ∈ iSup (fun i => spfQuotOpen I (U i))
    simp only [Opens.mem_iSup]; rfl
  have hconeI : ∀ (I : DefIdeal A)
      (s : Cone ((ObjectProperty.ι (fun V : Opens (spfCarrier A) => ∃ i, V ≤ U i)).op ⋙
        (spfPresheaf A ⋙ forgetTop))),
      ∃! g : s.pt →+*
          ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj
            (op (spfQuotOpen I (iSup U)))).carrier,
        ∀ (W : Opens (spfCarrier A)) (hW : ∃ i, W ≤ U i) (r : s.pt),
          (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
            (homOfLE (fun _ hq => (let ⟨i, hi⟩ := hW; hi.trans (le_iSup U i)) hq)).op (g r) =
            ((s.π.app (op ⟨W, hW⟩)).hom r).1 I := by
    intro I s
    let XI := Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))
    let UI : ι → Opens XI.carrier := fun i => spfQuotOpen I (U i)
    have hbij := quotToSpf_bijective I
    have hWlift : ∀ V : Opens XI.carrier,
        (∃ i, V ≤ UI i) →
        ∃ W : Opens (spfCarrier A), (∃ i, W ≤ U i) ∧ spfQuotOpen I W = V := by
      rintro V ⟨i, hVi⟩
      have hopen : IsOpen ((quotToSpf I) '' (V : Set XI.carrier)) := by
        have hemb : IsClosedMap (quotToSpf I) := by
          intro Z hZ
          obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
          have himg : (quotToSpf I) '' (PrimeSpectrum.zeroLocus (S : Set _) : Set XI.carrier) =
              Subtype.val ⁻¹' (PrimeSpectrum.zeroLocus
                ((Ideal.Quotient.mk I.1) ⁻¹' (S : Set _)) :
                  Set (PrimeSpectrum A.obj.carrier)) := by
            ext x
            constructor
            · rintro ⟨q, hq, rfl⟩ a ha
              exact hq ha
            · intro hx
              obtain ⟨q, rfl⟩ := hbij.2 x
              refine ⟨q, fun b hb => ?_, rfl⟩
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
              exact hx hb
          rw [himg]
          exact (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val
        have hcompl : ((quotToSpf I) '' (V : Set XI.carrier))ᶜ =
            (quotToSpf I) '' (V : Set XI.carrier)ᶜ := by
          ext x
          obtain ⟨q, rfl⟩ := hbij.2 x
          simp [hbij.1.eq_iff]
        rw [← isClosed_compl_iff, hcompl]
        exact hemb _ V.isOpen.isClosed_compl
      let W : Opens (spfCarrier A) := ⟨(quotToSpf I) '' (V : Set XI.carrier), hopen⟩
      refine ⟨W, ⟨i, ?_⟩, ?_⟩
      · rintro _ ⟨q, hq, rfl⟩; exact hVi hq
      · ext q; change quotToSpf I q ∈ (quotToSpf I) '' (V : Set XI.carrier) ↔ q ∈ V
        simp [hbij.1.eq_iff]
    let cI : Cone ((ObjectProperty.ι (fun V : Opens XI.carrier => ∃ i, V ≤ UI i)).op ⋙
        XI.presheaf) :=
      { pt := s.pt
        π :=
          { app := fun j =>
              let chosen := Classical.indefiniteDescription _ (hWlift j.unop.obj j.unop.property)
              have heqV : op (spfQuotOpen I chosen.1) = op j.unop.obj :=
                congrArg op chosen.2.2
              s.π.app (op ⟨chosen.1, chosen.2.1⟩) ≫
                evalAtIdealHom I chosen.1 ≫
                XI.presheaf.map (eqToHom heqV)
            naturality := fun {j₁ j₂} f => by
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                Functor.comp_map, ObjectProperty.ι_map]
              let ch₁ := Classical.indefiniteDescription _ (hWlift j₁.unop.obj j₁.unop.property)
              let ch₂ := Classical.indefiniteDescription _ (hWlift j₂.unop.obj j₂.unop.property)
              have hleW : ch₂.1 ≤ ch₁.1 := by
                intro x hx
                obtain ⟨q, rfl⟩ := hbij.2 x
                have hq₂ : q ∈ j₂.unop.obj := by
                  have h1 : q ∈ spfQuotOpen I ch₂.1 := hx; rwa [ch₂.2.2] at h1
                have hq₁ : q ∈ j₁.unop.obj := leOfHom f.unop.hom hq₂
                have h2 : q ∈ spfQuotOpen I ch₁.1 := by rwa [ch₁.2.2]
                exact h2
              have hw := s.w (ObjectProperty.homMk (homOfLE hleW) :
                (⟨ch₂.1, ch₂.2.1⟩ : ObjectProperty.FullSubcategory
                  (fun V : Opens (spfCarrier A) => ∃ k, V ≤ U k)) ⟶
                ⟨ch₁.1, ch₁.2.1⟩).op
              ext r
              have hwr : (XI.presheaf.map (homOfLE (fun _ hq => hleW hq :
                  spfQuotOpen I ch₂.1 ≤ spfQuotOpen I ch₁.1)).op).hom
                  (((s.π.app (op ⟨ch₁.1, ch₁.2.1⟩)).hom r).1 I) =
                  (((s.π.app (op ⟨ch₂.1, ch₂.2.1⟩)).hom r).1 I) :=
                congrArg (fun z => z.1 I) (ConcreteCategory.congr_hom hw r)
              have heq₁ : op (spfQuotOpen I ch₁.1) = op j₁.unop.obj := congrArg op ch₁.2.2
              have heq₂ : op (spfQuotOpen I ch₂.1) = op j₂.unop.obj := congrArg op ch₂.2.2
              have hcomp : XI.presheaf.map (homOfLE (fun _ hq => hleW hq :
                  spfQuotOpen I ch₂.1 ≤ spfQuotOpen I ch₁.1)).op ≫
                  XI.presheaf.map (eqToHom heq₂) =
                  XI.presheaf.map (eqToHom heq₁) ≫
                    XI.presheaf.map (homOfLE (leOfHom f.unop.hom)).op := by
                rw [← XI.presheaf.map_comp, ← XI.presheaf.map_comp]
                exact congrArg XI.presheaf.map (Subsingleton.elim _ _)
              exact (congrArg (XI.presheaf.map (eqToHom heq₂)).hom
                hwr.symm).trans (ConcreteCategory.congr_hom hcomp
                (((s.π.app (op ⟨ch₁.1, ch₁.2.1⟩)).hom r).1 I)) } }
    let liftHom := (hlimI I).lift cI ≫ XI.presheaf.map (eqToHom (congrArg op (hsupI I).symm))
    have hfac : ∀ (W : Opens (spfCarrier A)) (hW : ∃ i, W ≤ U i) (r : s.pt),
        XI.presheaf.map
          (homOfLE (fun _ hq => (let ⟨i, hi⟩ := hW; hi.trans (le_iSup U i)) hq)).op
          (liftHom.hom r) = ((s.π.app (op ⟨W, hW⟩)).hom r).1 I := by
      intro W hW r
      let jW : ObjectProperty.FullSubcategory (fun V : Opens XI.carrier => ∃ i, V ≤ UI i) :=
        ⟨spfQuotOpen I W, let ⟨i, hi⟩ := hW; ⟨i, fun _ hq => hi hq⟩⟩
      have hf := ConcreteCategory.congr_hom ((hlimI I).fac cI (op jW)) r
      let ch := Classical.indefiniteDescription _ (hWlift jW.obj jW.property)
      have hchW : ch.1 = W := by
        ext x; obtain ⟨q, rfl⟩ := hbij.2 x
        change q ∈ spfQuotOpen I ch.1 ↔ q ∈ spfQuotOpen I W
        rw [ch.2.2]
      have hlhs : XI.presheaf.map
          (homOfLE (fun _ hq => (let ⟨i, hi⟩ := hW; hi.trans (le_iSup U i)) hq)).op
          (liftHom.hom r) =
          (cI.π.app (op jW)).hom r := by
        have hle_sup : jW.obj ≤ iSup UI :=
          let ⟨i, hi⟩ := jW.property; hi.trans (le_iSup UI i)
        have hle_u : jW.obj ≤ spfQuotOpen I (iSup U) :=
          fun _ hq => (let ⟨i, hi⟩ := hW; hi.trans (le_iSup U i)) hq
        have hmc : XI.presheaf.map (eqToHom (congrArg op (hsupI I).symm)) ≫
            XI.presheaf.map (homOfLE hle_u).op = XI.presheaf.map (homOfLE hle_sup).op :=
          (XI.presheaf.map_comp _ _).symm.trans
            (congrArg XI.presheaf.map (Subsingleton.elim _ _))
        exact ConcreteCategory.congr_hom
          (((Category.assoc _ _ _).trans (congrArg ((hlimI I).lift cI ≫ ·) hmc)).trans
            ((hlimI I).fac cI (op jW))) r
      rw [hlhs]
      have hw := s.w (ObjectProperty.homMk (homOfLE (le_of_eq hchW)) :
        (⟨ch.1, ch.2.1⟩ : ObjectProperty.FullSubcategory
          (fun V : Opens (spfCarrier A) => ∃ k, V ≤ U k)) ⟶ ⟨W, hW⟩).op
      have hwr : (XI.presheaf.map (homOfLE (fun _ hq => (le_of_eq hchW) hq :
          spfQuotOpen I ch.1 ≤ spfQuotOpen I W)).op).hom
          (((s.π.app (op ⟨W, hW⟩)).hom r).1 I) =
          (((s.π.app (op ⟨ch.1, ch.2.1⟩)).hom r).1 I) :=
        congrArg (fun z => z.1 I) (ConcreteCategory.congr_hom hw r)
      have heqW : op (spfQuotOpen I ch.1) = op jW.obj := congrArg op ch.2.2
      have hmc : XI.presheaf.map (homOfLE (fun _ hq => (le_of_eq hchW) hq :
          spfQuotOpen I ch.1 ≤ spfQuotOpen I W)).op ≫
          XI.presheaf.map (eqToHom heqW) = 𝟙 _ := by
        rw [← XI.presheaf.map_comp, ← XI.presheaf.map_id]
        exact congrArg XI.presheaf.map (Subsingleton.elim _ _)
      exact (congrArg (XI.presheaf.map (eqToHom heqW)).hom hwr.symm).trans
        (ConcreteCategory.congr_hom hmc (((s.π.app (op ⟨W, hW⟩)).hom r).1 I))
    refine ⟨liftHom.hom, hfac, fun g' hg' => ?_⟩
    ext r
    refine scheme_section_ext (spfQuotOpen I (iSup U)) (g' r) (liftHom.hom r) fun q hq => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show quotToSpf I q ∈ iSup U from hq)
    exact ⟨spfQuotOpen I (U i), fun _ h => le_iSup U i h, hi,
      (hg' (U i) ⟨i, le_rfl⟩ r).trans (hfac (U i) ⟨i, le_rfl⟩ r).symm⟩
  -- Separate section-level uniqueness over the cover `(U i)`
  have hsep : ∀ (I : DefIdeal A)
      (x y : (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj
        (op (spfQuotOpen I (iSup U)))),
      (∀ i : ι,
        (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
          (homOfLE (fun _ hq => le_iSup U i hq :
            spfQuotOpen I (U i) ≤ spfQuotOpen I (iSup U))).op x =
        (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
          (homOfLE (fun _ hq => le_iSup U i hq :
            spfQuotOpen I (U i) ≤ spfQuotOpen I (iSup U))).op y) → x = y := by
    intro I x y hxy
    refine scheme_section_ext (spfQuotOpen I (iSup U)) x y fun q hq => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show quotToSpf I q ∈ iSup U from hq)
    exact ⟨spfQuotOpen I (U i), fun _ h => le_iSup U i h, hi, hxy i⟩
  refine ⟨{
    lift := fun s =>
      let gI : ∀ I : DefIdeal A, s.pt →+*
          ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj
            (op (spfQuotOpen I (iSup U)))).carrier :=
        fun I => (hconeI I s).choose
      have hgI : ∀ (I : DefIdeal A) (W : Opens (spfCarrier A)) (hW : ∃ i, W ≤ U i) (r : s.pt),
          (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
            (homOfLE (fun _ hq => (let ⟨i, hi⟩ := hW; hi.trans (le_iSup U i)) hq)).op
            (gI I r) = ((s.π.app (op ⟨W, hW⟩)).hom r).1 I :=
        fun I => (hconeI I s).choose_spec.1
      have hcoh : ∀ (r : s.pt) ⦃I J : DefIdeal A⦄ (h : I.1 ≤ J.1),
          spfQuotTrans (iSup U) h (gI I r) = gI J r := fun r I J h =>
        hsep J _ _ fun i => by
          rw [← spfQuotTrans_res (le_iSup U i) h (gI I r),
            hgI I (U i) ⟨i, le_rfl⟩ r, hgI J (U i) ⟨i, le_rfl⟩ r]
          exact ((s.π.app (op ⟨U i, ⟨i, le_rfl⟩⟩)).hom r).2 h
      CommRingCat.ofHom
        { toFun := fun r => ⟨fun I => gI I r, hcoh r⟩
          map_one' := Subtype.ext (funext fun I => map_one (gI I))
          map_mul' := fun x y => Subtype.ext (funext fun I => map_mul (gI I) x y)
          map_zero' := Subtype.ext (funext fun I => map_zero (gI I))
          map_add' := fun x y => Subtype.ext (funext fun I => map_add (gI I) x y) }
    fac := fun s j => by
      ext r
      exact Subtype.ext (funext fun I => (hconeI I s).choose_spec.1 j.unop.obj j.unop.property r)
    uniq := fun s m hm => by
      ext r
      refine Subtype.ext (funext fun I => ?_)
      apply hsep I
      intro i
      have hmi := congrArg (fun z => z.1 I)
        (ConcreteCategory.congr_hom (hm (op ⟨U i, ⟨i, le_rfl⟩⟩)) r)
      exact hmi.trans ((hconeI I s).choose_spec.1 (U i) ⟨i, le_rfl⟩ r).symm }⟩

private lemma finset_mem_nhds_zero {X : Type u} [tX : TopologicalSpace X] (x₀ : X)
    {α : Type u} (F : Finset α) (S : α → Set X)
    (hS : ∀ a ∈ F, S a ∈ @nhds X tX x₀) :
    ∀ᶠ r in @nhds X tX x₀, ∀ a ∈ F, r ∈ S a :=
  (Filter.eventually_all_finset F).mpr hS

private lemma spfQuotOpen_restrict_zero {A : AdmissibleRing.{u}}
    {U : Opens (spfCarrier A)} {ι : Type u} {V : ι → Opens (spfCarrier A)}
    (hV : ∀ i, V i ≤ U) (hcov : U ≤ iSup V) (I : DefIdeal A)
    {W : Opens (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier}
    (hWK : IsCompact (W : Set (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier))
    (hWU : W ≤ spfQuotOpen I U)
    {R : TopCommRing.{u}} (g : R.carrier →+* spfSectionSubring A U)
    (hg : ∀ (i : ι) (B : Opens (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier),
      IsCompact (B : Set (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier) →
      ∀ hBV : B ≤ spfQuotOpen I (V i),
        {r : R.carrier |
          ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map (homOfLE hBV).op).hom
            (((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
              (homOfLE (fun _ h => hV i h)).op).hom ((g r).1 I)) = 0} ∈
          @nhds R.carrier R.topSpace 0) :
    {r : R.carrier |
      ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map (homOfLE hWU).op).hom
        ((g r).1 I) = 0} ∈ @nhds R.carrier R.topSpace 0 := by
  let RI := A.obj.carrier ⧸ I.1
  let XI := Spec (CommRingCat.of RI)
  have hcover : ∀ q : W,
      ∃ (i : ι) (B : XI.Opens), IsCompact (B : Set XI.carrier) ∧
        q.1 ∈ B ∧ B ≤ W ∧ B ≤ spfQuotOpen I (V i) := by
    intro q
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show quotToSpf I q.1 ∈ iSup V from hcov (hWU q.2))
    have hq' : q.1 ∈ (W ⊓ spfQuotOpen I (V i) : XI.Opens) := ⟨q.2, hi⟩
    obtain ⟨_, ⟨a, rfl⟩, hqB, hBW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hq'
    exact ⟨i, PrimeSpectrum.basicOpen a, PrimeSpectrum.isCompact_basicOpen a, hqB,
      hBW.trans inf_le_left, hBW.trans inf_le_right⟩
  choose iFn BFn hBK hqB hleW hleV using hcover
  obtain ⟨F, hF⟩ := hWK.elim_finite_subcover
    (fun q : W => (BFn q : Set XI.carrier))
    (fun q => (BFn q).isOpen)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqB ⟨q, hq⟩⟩)
  have hev := @finset_mem_nhds_zero R.carrier R.topSpace 0 W F
    (fun q => {r : R.carrier |
      (XI.presheaf.map (homOfLE (hleV q)).op).hom
        ((XI.presheaf.map (homOfLE (fun _ h => hV (iFn q) h)).op).hom ((g r).1 I)) = 0})
    (fun q _ => hg (iFn q) (BFn q) (hBK q) (hleV q))
  refine Filter.mem_of_superset hev fun r hr => ?_
  refine scheme_section_eq_zero (X := XI) W
    ((XI.presheaf.map (homOfLE hWU).op).hom ((g r).1 I)) fun q hq => ?_
  obtain ⟨w, hwF, hqw⟩ := Set.mem_iUnion₂.mp (hF hq)
  refine ⟨BFn w, hleW w, hqw, ?_⟩
  have hmc : XI.presheaf.map (homOfLE hWU).op ≫ XI.presheaf.map (homOfLE (hleW w)).op =
      XI.presheaf.map (homOfLE (fun _ h => hV (iFn w) h)).op ≫
        XI.presheaf.map (homOfLE (hleV w)).op := by
    rw [← XI.presheaf.map_comp, ← XI.presheaf.map_comp]
    exact congrArg XI.presheaf.map (Subsingleton.elim _ _)
  exact (ConcreteCategory.congr_hom hmc ((g r).1 I)).trans (hr w hwF)

private lemma spfPresheaf_isTopSheaf (A : AdmissibleRing.{u}) :
    TopCat.Presheaf.IsSheaf (spfPresheaf A) :=
  isTopSheaf_of_isRingSheaf (spfPresheaf A) (spfPresheaf_isRingSheaf A)
    fun _ _ _ hV hcov R g hg =>
      (inducedTopCommRing_continuous_iff (R := R) g).mpr fun ⟨I, ⟨_, hWK, hWU⟩⟩ =>
        spfQuotOpen_restrict_zero hV hcov I hWK hWU g fun i B hBK hBV =>
          (inducedTopCommRing_continuous_iff (R := R) _).mp (hg i) ⟨I, ⟨B, hBK, hBV⟩⟩

/-! #### Local stalks of `spfPresheaf A` (EGA I, Prop. 10.1.4) -/

private lemma isUnit_of_map_surjective_nilpotent {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (ψ : R₁ →+* R₂) (hsurj : Function.Surjective ψ)
    (hnil : ∀ x : R₁, ψ x = 0 → IsNilpotent x) {a : R₁} (ha : IsUnit (ψ a)) :
    IsUnit a := by
  obtain ⟨b, hb⟩ := hsurj (↑ha.unit⁻¹ : R₂)
  have h0 : ψ (a * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hb, ha.mul_val_inv, sub_self]
  obtain ⟨n, hn⟩ := hnil (a * b - 1) h0
  have hab : IsUnit (a * b) := by
    have h1 : IsNilpotent (a * b - 1) := ⟨n, hn⟩
    simpa using h1.isUnit_add_one
  exact isUnit_of_mul_isUnit_left hab

private lemma isUnit_locAway_of_surjective_nilpotent {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (ψ : R₁ →+* R₂) (hsurj : Function.Surjective ψ)
    (hnil : ∀ x : R₁, ψ x = 0 → IsNilpotent x) (f : R₁)
    (L₁ : Type u) [CommRing L₁] [Algebra R₁ L₁] [IsLocalization.Away f L₁]
    (L₂ : Type u) [CommRing L₂] [Algebra R₂ L₂] [IsLocalization.Away (ψ f) L₂]
    (Φ : L₁ →+* L₂)
    (hΦ : Φ.comp (algebraMap R₁ L₁) = (algebraMap R₂ L₂).comp ψ)
    {u : L₁} (hu : IsUnit (Φ u)) : IsUnit u := by
  refine isUnit_of_map_surjective_nilpotent Φ ?_ ?_ hu
  · intro y
    obtain ⟨⟨r₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (ψ f)) y
    obtain ⟨k, hk⟩ := s₂.2
    obtain ⟨r₁, rfl⟩ := hsurj r₂
    refine ⟨IsLocalization.mk' L₁ r₁ ⟨f ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers f) k⟩, ?_⟩
    apply (IsLocalization.map_units L₂ s₂).mul_right_cancel
    have hs₂ : algebraMap R₂ L₂ s₂.1 = Φ (algebraMap R₁ L₁ (f ^ k)) := by
      have h1 : s₂.1 = (ψ f) ^ k := hk.symm
      rw [h1, ← map_pow]; exact (RingHom.congr_fun hΦ (f ^ k)).symm
    rw [IsLocalization.mk'_spec, hs₂, ← map_mul, IsLocalization.mk'_spec]
    exact RingHom.congr_fun hΦ r₁
  · intro z hz
    obtain ⟨⟨r₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) z
    obtain ⟨k, hk⟩ := s₁.2
    have hmul : Φ (algebraMap R₁ L₁ r₁) = 0 := by
      have := congrArg (· * Φ (algebraMap R₁ L₁ s₁.1)) hz
      rw [zero_mul, ← map_mul, IsLocalization.mk'_spec] at this
      exact this
    have hmul' : algebraMap R₂ L₂ (ψ r₁) = 0 :=
      (RingHom.congr_fun hΦ r₁).symm.trans hmul
    obtain ⟨s₂, hm⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (ψ f)) L₂ (ψ r₁)).mp hmul'
    obtain ⟨m, hm'⟩ := s₂.2
    have hmf : (ψ f) ^ m * ψ r₁ = 0 := by simpa only [hm'] using hm
    rw [← map_pow, ← map_mul] at hmf
    obtain ⟨n, hn⟩ := hnil (f ^ m * r₁) hmf
    refine ⟨n, ?_⟩
    let smk : Submonoid.powers f :=
      ⟨f ^ (m + k), Submonoid.pow_mem _ (Submonoid.mem_powers f) (m + k)⟩
    have hrew : IsLocalization.mk' L₁ r₁ s₁ = IsLocalization.mk' L₁ (f ^ m * r₁) smk := by
      rw [IsLocalization.mk'_eq_iff_eq]
      have hs₁ : s₁.1 = f ^ k := hk.symm
      have hsmk : smk.1 = f ^ (m + k) := rfl
      rw [hs₁, hsmk, pow_add]; ring
    change (IsLocalization.mk' L₁ r₁ s₁) ^ n = 0
    have hpow : ∀ d : ℕ, (IsLocalization.mk' L₁ (f ^ m * r₁) smk) ^ d =
        IsLocalization.mk' L₁ ((f ^ m * r₁) ^ d) (smk ^ d) := fun d => by
      induction d with
      | zero => simp only [pow_zero, IsLocalization.mk'_one, map_one]
      | succ d ih => rw [pow_succ, ih, ← IsLocalization.mk'_mul, pow_succ, pow_succ]
    rw [hrew, hpow n, hn, IsLocalization.mk'_zero]

private lemma spfQuotTrans_basicOpen_isUnit {A : AdmissibleRing.{u}}
    {I J : DefIdeal A} (h : I.1 ≤ J.1) (f : A.obj.carrier)
    {s : (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj
      (op (spfQuotOpen I (spfBasicOpen A f)))}
    (hs : IsUnit (spfQuotTrans (spfBasicOpen A f) h s)) :
    IsUnit s := by
  let RI := A.obj.carrier ⧸ I.1
  let RJ := A.obj.carrier ⧸ J.1
  let ψ : RI →+* RJ := Ideal.Quotient.factor h
  have hsurj : Function.Surjective ψ := by
    intro y; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I.1 a, rfl⟩
  obtain ⟨N, -, hN⟩ := J.2.2 (I.1 : Set A.obj.carrier) (I.2.1.mem_nhds I.1.zero_mem)
  have hnil : ∀ x : RI, ψ x = 0 → IsNilpotent x := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have haJ : a ∈ J.1 := Ideal.Quotient.eq_zero_iff_mem.mp hx
    refine ⟨N, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hN (Ideal.pow_mem_pow haJ N)
  let fI : RI := Ideal.Quotient.mk I.1 f
  let fJ : RJ := ψ fI
  let XI := Spec (CommRingCat.of RI)
  let XJ := Spec (CommRingCat.of RJ)
  let eI := XI.isoOfEq (rfl : spfQuotOpen I (spfBasicOpen A f) = PrimeSpectrum.basicOpen fI)
  let _ := eI
  have hlocI : IsLocalization.Away fI (Localization.Away fI) := inferInstance
  have hlocJ : IsLocalization.Away fJ (Localization.Away fJ) := inferInstance
  let bI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap RI (Localization.Away fI)))) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away fI) fI
  let bJ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap RJ (Localization.Away fJ)))) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away fJ) fJ
  let boI : XI.Opens := PrimeSpectrum.basicOpen fI
  let boJ : XJ.Opens := PrimeSpectrum.basicOpen fJ
  let isoI : boI.toScheme ≅ Spec (CommRingCat.of (Localization.Away fI)) :=
    IsOpenImmersion.isoOfRangeEq boI.ι
      (Spec.map (CommRingCat.ofHom (algebraMap RI (Localization.Away fI))))
      ((Scheme.Opens.range_ι boI).trans
        (PrimeSpectrum.localization_away_comap_range (Localization.Away fI) fI).symm)
  let isoJ : boJ.toScheme ≅ Spec (CommRingCat.of (Localization.Away fJ)) :=
    IsOpenImmersion.isoOfRangeEq boJ.ι
      (Spec.map (CommRingCat.ofHom (algebraMap RJ (Localization.Away fJ))))
      ((Scheme.Opens.range_ι boJ).trans
        (PrimeSpectrum.localization_away_comap_range (Localization.Away fJ) fJ).symm)
  let rIsoI : XI.presheaf.obj (op (spfQuotOpen I (spfBasicOpen A f))) ≅
      CommRingCat.of (Localization.Away fI) :=
    boI.topIso.symm ≪≫
      (Scheme.Γ.mapIso isoI.op).symm ≪≫ Scheme.ΓSpecIso (CommRingCat.of (Localization.Away fI))
  let rIsoJ : XJ.presheaf.obj (op (spfQuotOpen J (spfBasicOpen A f))) ≅
      CommRingCat.of (Localization.Away fJ) :=
    boJ.topIso.symm ≪≫
      (Scheme.Γ.mapIso isoJ.op).symm ≪≫ Scheme.ΓSpecIso (CommRingCat.of (Localization.Away fJ))
  let trMor : XI.presheaf.obj (op (spfQuotOpen I (spfBasicOpen A f))) ⟶
      XJ.presheaf.obj (op (spfQuotOpen J (spfBasicOpen A f))) :=
    (Spec.map (CommRingCat.ofHom ψ)).app (spfQuotOpen I (spfBasicOpen A f)) ≫
      XJ.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub (spfBasicOpen A f) h)).op
  let Φ : Localization.Away fI →+* Localization.Away fJ :=
    (rIsoI.inv ≫ trMor ≫ rIsoJ.hom).hom
  have hs' : IsUnit (Φ (rIsoI.hom.hom s)) := by
    have heq : Φ (rIsoI.hom.hom s) = rIsoJ.hom.hom (spfQuotTrans (spfBasicOpen A f) h s) :=
      ConcreteCategory.congr_hom (Iso.hom_inv_id_assoc rIsoI (trMor ≫ rIsoJ.hom)) s
    rw [heq]; exact hs.map rIsoJ.hom.hom
  have hu' : IsUnit (rIsoI.hom.hom s) := by
    refine isUnit_locAway_of_surjective_nilpotent ψ hsurj hnil fI
      (Localization.Away fI) (Localization.Away fJ) Φ ?_ hs'
    have hrI : CommRingCat.ofHom (algebraMap RI (Localization.Away fI)) =
        (Scheme.ΓSpecIso (CommRingCat.of RI)).inv ≫
          XI.presheaf.map (homOfLE le_top).op ≫ rIsoI.hom := by
      have hfac : isoI.inv ≫ boI.ι =
          Spec.map (CommRingCat.ofHom (algebraMap RI (Localization.Away fI))) :=
        IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
      have happ := congrArg (fun k => k.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away fI))).hom) hfac
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (algebraMap RI (Localization.Away fI)))
      have happ' : (boI.ι.appTop ≫ isoI.inv.appTop) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away fI))).hom =
          (Scheme.ΓSpecIso (CommRingCat.of RI)).hom ≫
            CommRingCat.ofHom (algebraMap RI (Localization.Away fI)) :=
        happ.trans hnat
      have happ2 := congrArg ((Scheme.ΓSpecIso (CommRingCat.of RI)).inv ≫ ·) happ'.symm
      rw [Iso.inv_hom_id_assoc] at happ2
      exact happ2.trans (by
        dsimp only [rIsoI, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
          Scheme.Γ_map, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop, Category.assoc]
        rfl)
    have hrJ : CommRingCat.ofHom (algebraMap RJ (Localization.Away fJ)) =
        (Scheme.ΓSpecIso (CommRingCat.of RJ)).inv ≫
          XJ.presheaf.map (homOfLE le_top).op ≫ rIsoJ.hom := by
      have hfac : isoJ.inv ≫ boJ.ι =
          Spec.map (CommRingCat.ofHom (algebraMap RJ (Localization.Away fJ))) :=
        IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
      have happ' : (boJ.ι.appTop ≫ isoJ.inv.appTop) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away fJ))).hom =
          (Scheme.ΓSpecIso (CommRingCat.of RJ)).hom ≫
            CommRingCat.ofHom (algebraMap RJ (Localization.Away fJ)) :=
        (congrArg (fun k => k.appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away fJ))).hom) hfac).trans
          (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap RJ (Localization.Away fJ))))
      have happ2 := congrArg ((Scheme.ΓSpecIso (CommRingCat.of RJ)).inv ≫ ·) happ'.symm
      rw [Iso.inv_hom_id_assoc] at happ2
      exact happ2.trans (by
        dsimp only [rIsoJ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
          Scheme.Γ_map, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop, Category.assoc]
        rfl)
    suffices hcat : CommRingCat.ofHom (algebraMap RI (Localization.Away fI)) ≫
        (rIsoI.inv ≫ trMor ≫ rIsoJ.hom) =
        CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap RJ (Localization.Away fJ)) from
      CommRingCat.hom_ext_iff.mp hcat
    rw [hrI, hrJ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    suffices hmid : (Scheme.ΓSpecIso (CommRingCat.of RI)).inv ≫
        XI.presheaf.map (homOfLE le_top).op ≫ trMor =
        CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of RJ)).inv ≫
        XJ.presheaf.map (homOfLE le_top).op by
      simpa only [Category.assoc] using congrArg (· ≫ rIsoJ.hom) hmid
    dsimp only [trMor]
    have hnat := (Spec.map (CommRingCat.ofHom ψ)).c.naturality
      (homOfLE (le_top : spfQuotOpen I (spfBasicOpen A f) ≤ ⊤)).op
    rw [← Category.assoc (XI.presheaf.map _), hnat, Category.assoc]
    have hmc : XJ.presheaf.map
          (homOfLE (fun _ _ => trivial :
            (Opens.map (Spec.map (CommRingCat.ofHom ψ)).base).obj
              (spfQuotOpen I (spfBasicOpen A f)) ≤
              (Opens.map (Spec.map (CommRingCat.ofHom ψ)).base).obj ⊤)).op ≫
        XJ.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub (spfBasicOpen A f) h)).op =
        XJ.presheaf.map (homOfLE le_top).op := by
      rw [← XJ.presheaf.map_comp]
      exact congrArg XJ.presheaf.map (Subsingleton.elim _ _)
    exact (congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) (congrArg (_ ≫ ·) hmc)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (gammaSpecIso_inv_nat (CommRingCat.ofHom ψ))).trans
          (Category.assoc _ _ _)))
  have hs_back : s = rIsoI.inv.hom (rIsoI.hom.hom s) :=
    (ConcreteCategory.congr_hom rIsoI.hom_inv_id s).symm
  rw [hs_back]; exact hu'.map rIsoI.inv.hom

private noncomputable def spfEvalNat {A : AdmissibleRing.{u}} (I : DefIdeal A) :
    spfPresheaf A ⋙ forgetTop ⟶
      (Opens.map (quotToSpf I)).op ⋙
        (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf where
  app U := evalAtIdealHom I U.unop
  naturality _ _ _ := rfl

private noncomputable def spfStalkEval {A : AdmissibleRing.{u}} (I : DefIdeal A)
    {x : spfCarrier A} {q : (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier}
    (hq : quotToSpf I q = x) :
    TopCat.Presheaf.stalk (C := CommRingCat.{u}) (spfPresheaf A ⋙ forgetTop) x ⟶
      (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.stalk q :=
  eqToHom (congrArg (TopCat.Presheaf.stalk (C := CommRingCat.{u})
    (spfPresheaf A ⋙ forgetTop)) hq.symm) ≫
    (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (quotToSpf I q)).map (spfEvalNat I) ≫
    TopCat.Presheaf.stalkPushforward CommRingCat.{u} (quotToSpf I)
      (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf q

private lemma presheaf_map_push_germ {X Y : TopCat.{u}} (f : X ⟶ Y)
    (P : TopCat.Presheaf CommRingCat.{u} Y) (Q : TopCat.Presheaf CommRingCat.{u} X)
    (α : P ⟶ (Opens.map f).op ⋙ Q) (U : Opens Y) (x : X) (hx : f x ∈ U) (s : P.obj (op U)) :
    (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f x)).map α ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} f Q x).hom
      ((P.germ U (f x) hx).hom s)) =
      (Q.germ ((Opens.map f).obj U) x hx).hom ((α.app (op U)).hom s) := by
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ U (f x) hx α
  have h2 := TopCat.Presheaf.stalkPushforward_germ CommRingCat.{u} f Q U x hx
  have hm : P.germ U (f x) hx ≫
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f x)).map α ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} f Q x) =
      α.app (op U) ≫ Q.germ ((Opens.map f).obj U) x hx :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans
      ((Category.assoc _ _ _).trans (congrArg (α.app (op U) ≫ ·) h2))
  exact ConcreteCategory.congr_hom hm s

private lemma spfStalkEval_germ {A : AdmissibleRing.{u}} (I : DefIdeal A)
    {x : spfCarrier A} {q : (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier}
    (hq : quotToSpf I q = x) (U : Opens (spfCarrier A)) (hx : x ∈ U)
    (s : spfSectionSubring A U) :
    (spfStalkEval I hq).hom
      ((TopCat.Presheaf.germ (spfPresheaf A ⋙ forgetTop) U x hx).hom s) =
      ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.germ
        (spfQuotOpen I U) q (show quotToSpf I q ∈ U from hq.symm ▸ hx)).hom (s.1 I) := by
  subst hq
  dsimp only [spfStalkEval, eqToHom_refl, Category.id_comp]
  exact presheaf_map_push_germ (quotToSpf I) (spfPresheaf A ⋙ forgetTop)
    (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf (spfEvalNat I) U q hx s

private lemma spfStalk_isUnit_iff {A : AdmissibleRing.{u}} (I₀ : DefIdeal A)
    {x : spfCarrier A} {q₀ : (Spec (CommRingCat.of (A.obj.carrier ⧸ I₀.1))).carrier}
    (hq₀ : quotToSpf I₀ q₀ = x)
    (z : TopCat.Presheaf.stalk (C := CommRingCat.{u}) (spfPresheaf A ⋙ forgetTop) x) :
    IsUnit z ↔ IsUnit ((spfStalkEval I₀ hq₀).hom z) := by
  refine ⟨fun hz => hz.map (spfStalkEval I₀ hq₀).hom, fun hz => ?_⟩
  obtain ⟨U, hxU, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := CommRingCat.{u}) (spfPresheaf A ⋙ forgetTop) z
  rw [spfStalkEval_germ I₀ hq₀ U hxU s] at hz
  let X₀ := Spec (CommRingCat.of (A.obj.carrier ⧸ I₀.1))
  obtain ⟨u₀, hu₀⟩ := hz
  obtain ⟨V, hqV, t₀, ht₀⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := CommRingCat.{u}) X₀.presheaf
      (↑u₀⁻¹ : X₀.presheaf.stalk q₀)
  have hqU : q₀ ∈ spfQuotOpen I₀ U := show quotToSpf I₀ q₀ ∈ U from hq₀.symm ▸ hxU
  have hqUV : q₀ ∈ spfQuotOpen I₀ U ⊓ V := ⟨hqU, hqV⟩
  have hmul_germ : (X₀.presheaf.germ (spfQuotOpen I₀ U ⊓ V) q₀ hqUV).hom
      ((X₀.presheaf.map (homOfLE inf_le_left).op).hom (s.1 I₀) *
        (X₀.presheaf.map (homOfLE inf_le_right).op).hom t₀) =
      (X₀.presheaf.germ (spfQuotOpen I₀ U ⊓ V) q₀ hqUV).hom 1 := by
    rw [map_mul, map_one,
      X₀.presheaf.germ_res_apply (homOfLE inf_le_left) q₀ hqUV (s.1 I₀),
      X₀.presheaf.germ_res_apply (homOfLE inf_le_right) q₀ hqUV t₀,
      ht₀, ← hu₀, Units.mul_inv]
  obtain ⟨W, hqW, iWU, iWU', hW1⟩ :=
    TopCat.Presheaf.germ_eq X₀.presheaf q₀ hqUV hqUV _ 1 hmul_germ
  have hWU : W ≤ spfQuotOpen I₀ U ⊓ V := leOfHom iWU
  let _ := iWU'
  obtain ⟨_, ⟨b, rfl⟩, hqB, hBW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hqW
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hleU : spfBasicOpen A f ≤ U :=
    (spfBasicOpen_le_iff I₀ f U).mpr (hBW.trans (hWU.trans inf_le_left))
  have hxf : x ∈ spfBasicOpen A f := hq₀ ▸ hqB
  let sf : spfSectionSubring A (spfBasicOpen A f) := spfResRingHom A hleU s
  have hsf₀ : IsUnit (sf.1 I₀) := by
    refine IsUnit.of_mul_eq_one
      ((X₀.presheaf.map (homOfLE (hBW.trans (hWU.trans inf_le_right))).op).hom t₀) ?_
    have h1 : ((X₀.presheaf.map iWU.op ≫ X₀.presheaf.map (homOfLE hBW).op).hom)
        ((X₀.presheaf.map (homOfLE inf_le_left).op).hom (s.1 I₀) *
          (X₀.presheaf.map (homOfLE inf_le_right).op).hom t₀) =
        ((X₀.presheaf.map iWU.op ≫ X₀.presheaf.map (homOfLE hBW).op).hom) 1 :=
      congrArg (X₀.presheaf.map (homOfLE hBW).op).hom hW1
    rw [map_mul, map_one] at h1
    let bo₀ : X₀.Opens := PrimeSpectrum.basicOpen (Ideal.Quotient.mk I₀.1 f)
    have hBW' : bo₀ ≤ W := hBW
    have hc1 : X₀.presheaf.map (homOfLE (inf_le_left : spfQuotOpen I₀ U ⊓ V ≤ _)).op ≫
        X₀.presheaf.map iWU.op ≫ X₀.presheaf.map (homOfLE hBW').op =
        X₀.presheaf.map (homOfLE (hBW'.trans (hWU.trans inf_le_left))).op :=
      presheaf_map_comp₃ X₀.presheaf _ _ _ _
    have hc2 : X₀.presheaf.map (homOfLE (inf_le_right : spfQuotOpen I₀ U ⊓ V ≤ _)).op ≫
        X₀.presheaf.map iWU.op ≫ X₀.presheaf.map (homOfLE hBW').op =
        X₀.presheaf.map (homOfLE (hBW'.trans (hWU.trans inf_le_right))).op :=
      presheaf_map_comp₃ X₀.presheaf _ _ _ _
    exact (congrArg₂ (· * ·) (ConcreteCategory.congr_hom hc1 (s.1 I₀)).symm
      (ConcreteCategory.congr_hom hc2 t₀).symm).trans h1
  have hsf_all : ∀ I : DefIdeal A, IsUnit (sf.1 I) := fun I => by
    let K := defIdealInf I I₀
    have hK₀ : K.1 ≤ I₀.1 := defIdealInf_le_right I I₀
    have hKI : K.1 ≤ I.1 := defIdealInf_le_left I I₀
    have huK : IsUnit (sf.1 K) :=
      spfQuotTrans_basicOpen_isUnit hK₀ f (by rw [sf.2 hK₀]; exact hsf₀)
    rw [← sf.2 hKI]
    exact huK.map (spfQuotTrans (spfBasicOpen A f) hKI)
  let invSf : spfSectionSubring A (spfBasicOpen A f) :=
    ⟨fun I => ↑(hsf_all I).unit⁻¹, fun I J h => by
      apply (hsf_all J).mul_left_cancel
      rw [(hsf_all J).mul_val_inv, ← sf.2 h, ← map_mul, (hsf_all I).mul_val_inv, map_one]⟩
  have hmul1 : sf * invSf = 1 :=
    Subtype.ext (funext fun I => (hsf_all I).mul_val_inv)
  have hsf_unit : IsUnit sf := IsUnit.of_mul_eq_one invSf hmul1
  have hgerm_eq : (TopCat.Presheaf.germ (spfPresheaf A ⋙ forgetTop) U x hxU).hom s =
      (TopCat.Presheaf.germ (spfPresheaf A ⋙ forgetTop) (spfBasicOpen A f) x hxf).hom sf :=
    (ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res (spfPresheaf A ⋙ forgetTop) (homOfLE hleU) x hxf) s).symm
  rw [hgerm_eq]
  exact hsf_unit.map _

private lemma spfPresheaf_isLocal (A : AdmissibleRing.{u}) (x : spfCarrier A) :
    IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (spfPresheaf A ⋙ forgetTop) x) := by
  obtain ⟨I₀⟩ := defIdeal_nonempty A
  obtain ⟨q₀, hq₀⟩ := (quotToSpf_bijective I₀).2 x
  have _ : Nontrivial
      (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (spfPresheaf A ⋙ forgetTop) x) :=
    ⟨⟨0, 1, fun h01 => by
      have := congrArg (spfStalkEval I₀ hq₀).hom h01
      rw [map_zero, map_one] at this
      exact zero_ne_one this⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  change ¬ IsUnit a at ha
  change ¬ IsUnit b at hb
  change ¬ IsUnit (a + b)
  rw [spfStalk_isUnit_iff I₀ hq₀] at ha hb ⊢
  rw [map_add]
  exact (IsLocalRing.mem_maximalIdeal _).mp
    (Ideal.add_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr ha)
      ((IsLocalRing.mem_maximalIdeal _).mpr hb))

/-- The affine formal scheme `Spf(A)` as a topologically locally ringed space. -/
private noncomputable def spfTLRS (A : AdmissibleRing.{u}) : TopLocallyRingedSpace.{u} where
  carrier := spfCarrier A
  presheaf := spfPresheaf A
  isTopSheaf := spfPresheaf_isTopSheaf A
  isRingSheaf := spfPresheaf_isRingSheaf A
  isLocal := spfPresheaf_isLocal A

private lemma spfTLRS_isFormalScheme (A : AdmissibleRing.{u}) :
    IsFormalScheme (spfTLRS A) := fun x =>
  ⟨A, spfPresheaf_isTopSheaf A, spfPresheaf_isRingSheaf A, spfPresheaf_isLocal A,
    𝟙 (spfTLRS A),
    ⟨Topology.IsOpenEmbedding.id, fun V => by
      let idHom : spfTLRS A ⟶ spfTLRS A := 𝟙 (spfTLRS A)
      let imV : Opens (spfCarrier A) :=
        ⟨idHom.toLRSHom.base '' (V : Set (spfCarrier A)),
          Topology.IsOpenEmbedding.id.isOpenMap _ V.isOpen⟩
      have himV : imV = V := by ext y; exact ⟨fun ⟨_, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
      let isoMor : (spfPresheaf A).obj (op imV) ⟶ (spfPresheaf A).obj (op V) :=
        (spfPresheaf A).map (homOfLE (le_of_eq himV.symm)).op
      have hiso : IsIso isoMor :=
        ⟨⟨(spfPresheaf A).map (homOfLE (le_of_eq himV)).op,
          by rw [← (spfPresheaf A).map_comp]; exact (spfPresheaf A).map_id _,
          by rw [← (spfPresheaf A).map_comp]; exact (spfPresheaf A).map_id _⟩⟩
      suffices heq : TopLocallyRingedSpaceHom.appTop idHom imV ≫
          (spfPresheaf A).map (homOfLE (fun y hy => ⟨y, hy, rfl⟩ :
            V ≤ (Opens.map idHom.toLRSHom.base).obj imV)).op = isoMor by
        exact heq ▸ hiso
      apply topCommRingHom_ext
      ext s; refine Subtype.ext (funext fun I => ?_)
      exact ConcreteCategory.congr_hom
        (congrArg (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
          (Subsingleton.elim _ _)) (s.1 I)⟩,
    ⟨x, rfl⟩⟩

private noncomputable def spfFormalObj (A : AdmissibleRing.{u}) : FormalScheme.{u} :=
  ⟨spfTLRS A, spfTLRS_isFormalScheme A⟩

/-! #### Global sections isomorphism `A ≅ Γ(Spf(A), 𝒪_{Spf(A)})` -/

private noncomputable def spfGlobalHom (A : AdmissibleRing.{u}) :
    A.obj ⟶ (spfPresheaf A).obj (op ⊤) where
  hom :=
    (show A.obj.carrier →+* spfSectionSubring A ⊤ from
    { toFun := fun a =>
        ⟨fun I => (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom
          (Ideal.Quotient.mk I.1 a),
          fun I J h => by
            let ψ := CommRingCat.ofHom (Ideal.Quotient.factor h)
            have hnat := gammaSpecIso_inv_nat ψ
            have hm : (Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))).presheaf.map
                (homOfLE (spfQuotTrans.spfQuotSub ⊤ h)).op = 𝟙 _ :=
              (Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))).presheaf.map_id _
            have h1 : (spfQuotTrans ⊤ h)
                ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom
                  (Ideal.Quotient.mk I.1 a)) =
                ((Spec.map ψ).appTop).hom
                  ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom
                    (Ideal.Quotient.mk I.1 a)) :=
              ConcreteCategory.congr_hom hm _
            exact h1.trans (ConcreteCategory.congr_hom hnat (Ideal.Quotient.mk I.1 a))⟩
      map_one' := Subtype.ext (funext fun I : DefIdeal A =>
        map_one ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom.comp
          (Ideal.Quotient.mk I.1)))
      map_mul' := fun x y => Subtype.ext (funext fun I : DefIdeal A =>
        map_mul ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom.comp
          (Ideal.Quotient.mk I.1)) x y)
      map_zero' := Subtype.ext (funext fun I : DefIdeal A =>
        map_zero ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom.comp
          (Ideal.Quotient.mk I.1)))
      map_add' := fun x y => Subtype.ext (funext fun I : DefIdeal A =>
        map_add ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom.comp
          (Ideal.Quotient.mk I.1)) x y) })
  continuous_hom := by
    refine (inducedTopCommRing_continuous_iff (R := A.obj) _).mpr ?_
    rintro ⟨I, ⟨V, -, hV⟩⟩
    refine Filter.mem_of_superset (I.2.1.mem_nhds I.1.zero_mem) fun a ha => ?_
    let XI := Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))
    have h0 : (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom
        (Ideal.Quotient.mk I.1 a) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    change (XI.presheaf.map (homOfLE hV).op).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom
        (Ideal.Quotient.mk I.1 a) : XI.presheaf.obj (op ⊤)) = 0
    rw [h0]; exact map_zero (XI.presheaf.map (homOfLE hV).op).hom

private noncomputable def spfGlobalIso (A : AdmissibleRing.{u}) :
    A.obj ≅ (spfPresheaf A).obj (op ⊤) := by
  let I₀ : DefIdeal A := Classical.choice (defIdeal_nonempty A)
  have hbij : Function.Bijective (spfGlobalHom A).hom := by
    refine ⟨fun a₁ a₂ h => ?_, fun s => ?_⟩
    · have h0 : a₁ - a₂ = 0 := by
        by_contra hne
        have _ : T2Space A.obj.carrier := A.property.2.2.2.1
        have hopen : ({(0 : A.obj.carrier)}ᶜ : Set A.obj.carrier) ∈
            nhds (a₁ - a₂) :=
          (@isClosed_singleton A.obj.carrier A.obj.topSpace inferInstance 0).isOpen_compl.mem_nhds
            hne
        have hshift : (fun y : A.obj.carrier => y + (a₁ - a₂)) ⁻¹'
            ({(0 : A.obj.carrier)}ᶜ : Set A.obj.carrier) ∈ nhds (0 : A.obj.carrier) := by
          have hc := (continuous_add_const (a₁ - a₂)).continuousAt (x := 0)
          rw [ContinuousAt, zero_add] at hc
          exact hc hopen
        obtain ⟨J, hJo, hJsub⟩ := A.property.2.1 _ hshift
        let K := defIdealOfOpen I₀ hJo
        have hsub : (spfGlobalHom A).hom (a₁ - a₂) = 0 := by rw [map_sub, h, sub_self]
        have hK : ((spfGlobalHom A).hom (a₁ - a₂)).1 K = 0 := by rw [hsub]; rfl
        have hmk : Ideal.Quotient.mk K.1 (a₁ - a₂) = 0 := by
          let gK := (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K.1))).hom.hom
          have h1 : gK (((spfGlobalHom A).hom (a₁ - a₂)).1 K) = 0 := by
            exact (congrArg gK hK).trans (map_zero gK)
          exact (ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K.1))).inv_hom_id
            (Ideal.Quotient.mk K.1 (a₁ - a₂))).symm.trans h1
        have hmemK : a₁ - a₂ ∈ K.1 := Ideal.Quotient.eq_zero_iff_mem.mp hmk
        have hmemJ : -(a₁ - a₂) ∈ J := J.neg_mem (defIdealOfOpen_le I₀ hJo hmemK)
        have := hJsub hmemJ
        simp at this
      exact sub_eq_zero.mp h0
    · let fam : (J : {J : Ideal A.obj.carrier // IsOpen (J : Set A.obj.carrier)}) →
          A.obj.carrier ⧸ J.1 := fun J =>
        let K := defIdealOfOpen I₀ J.2
        Ideal.Quotient.factor (defIdealOfOpen_le I₀ J.2)
          ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K.1))).hom.hom (s.1 K))
      have hfam : ∀ ⦃J₁ J₂ : {J : Ideal A.obj.carrier // IsOpen (J : Set A.obj.carrier)}⦄
          (h : J₁.1 ≤ J₂.1), Ideal.Quotient.factor h (fam J₁) = fam J₂ := by
        intro J₁ J₂ h
        let K₁ := defIdealOfOpen I₀ J₁.2
        let K₂ := defIdealOfOpen I₀ J₂.2
        have hK : K₁.1 ≤ K₂.1 := defIdealOfOpen_mono I₀ J₁.2 J₂.2 h
        have hsK : spfQuotTrans ⊤ hK (s.1 K₁) = s.1 K₂ := s.2 hK
        have htr : (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K₂.1))).hom.hom
            (spfQuotTrans ⊤ hK (s.1 K₁)) =
            Ideal.Quotient.factor hK
              ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K₁.1))).hom.hom (s.1 K₁)) := by
          let ψ := CommRingCat.ofHom (Ideal.Quotient.factor hK)
          change ((Spec.map ψ).appTop ≫ (Spec _).presheaf.map (𝟙 (op ⊤)) ≫
            (Scheme.ΓSpecIso _).hom).hom (s.1 K₁) =
            ((Scheme.ΓSpecIso _).hom ≫ ψ).hom (s.1 K₁)
          rw [(Spec _).presheaf.map_id, Category.id_comp, Scheme.ΓSpecIso_naturality]
        dsimp only [fam]
        rw [← hsK, htr]
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
          ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K₁.1))).hom.hom (s.1 K₁))
        rw [← ha]; rfl
      obtain ⟨a, ha⟩ := A.property.2.2.2.2 fam hfam
      refine ⟨a, Subtype.ext (funext fun I => ?_)⟩
      have haI := ha ⟨I.1, I.2.1⟩
      let K := defIdealOfOpen I₀ I.2.1
      have hKI : K.1 ≤ I.1 := defIdealOfOpen_le I₀ I.2.1
      have hsK : spfQuotTrans ⊤ hKI (s.1 K) = s.1 I := s.2 hKI
      have htr : Ideal.Quotient.factor hKI
          ((Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K.1))).hom.hom (s.1 K)) =
          (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).hom.hom (s.1 I) := by
        rw [← hsK]
        let ψ := CommRingCat.ofHom (Ideal.Quotient.factor hKI)
        change ((Scheme.ΓSpecIso _).hom ≫ ψ).hom (s.1 K) =
          ((Spec.map ψ).appTop ≫ (Spec _).presheaf.map (𝟙 (op ⊤)) ≫
            (Scheme.ΓSpecIso _).hom).hom (s.1 K)
        rw [(Spec _).presheaf.map_id, Category.id_comp, Scheme.ΓSpecIso_naturality]
      dsimp only [fam] at haI
      rw [htr] at haI
      change (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv.hom
        (Ideal.Quotient.mk I.1 a) = s.1 I
      rw [haI]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id (s.1 I)
  let e : A.obj.carrier ≃+* ((spfPresheaf A).obj (op ⊤)).carrier :=
    RingEquiv.ofBijective (spfGlobalHom A).hom hbij
  have hinv_cont : Continuous e.symm.toRingHom := by
    let _ : IsTopologicalRing A.obj.carrier := A.obj.isTopRing
    let _ : IsTopologicalRing ((spfPresheaf A).obj (op ⊤)).carrier :=
      ((spfPresheaf A).obj (op ⊤)).isTopRing
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt]
    intro W hW
    have hshift : (fun a : A.obj.carrier => a + e.symm s) ⁻¹' W ∈ nhds (0 : A.obj.carrier) := by
      have hc := (continuous_add_const (e.symm s)).continuousAt (x := 0)
      rw [ContinuousAt, zero_add] at hc
      exact hc hW
    obtain ⟨J, hJo, hJsub⟩ := A.property.2.1 _ hshift
    let K := defIdealOfOpen I₀ hJo
    let pK : SpfBasisIdx A ⊤ :=
      ⟨K, ⟨⊤, @isCompact_univ (PrimeSpectrum (A.obj.carrier ⧸ K.1)) _ inferInstance, le_rfl⟩⟩
    have hker : ((RingHom.ker (spfProjRes pK) : Set (spfSectionSubring A ⊤)) :
        Set ((spfPresheaf A).obj (op ⊤)).carrier) ∈
        nhds (0 : ((spfPresheaf A).obj (op ⊤)).carrier) :=
      inducedTopCommRing_ker_mem_nhds spfProjRes pK
    have hker_s : (fun t : ((spfPresheaf A).obj (op ⊤)).carrier => t + -s) ⁻¹'
        ((RingHom.ker (spfProjRes pK) : Set (spfSectionSubring A ⊤)) :
          Set ((spfPresheaf A).obj (op ⊤)).carrier) ∈ nhds s := by
      have hc := (continuous_add_const (-s)).continuousAt (x := s)
      rw [ContinuousAt, add_neg_cancel] at hc
      exact hc hker
    refine @Filter.mem_of_superset ((spfPresheaf A).obj (op ⊤)).carrier _ _ _ hker_s fun t ht => ?_
    have hdiff : (t - s).1 K = 0 := by
      have hts : t - s = t + -s := sub_eq_add_neg t s
      let XK := Spec (CommRingCat.of (A.obj.carrier ⧸ K.1))
      have h1 : (XK.presheaf.map (𝟙 (op ⊤))).hom ((t + -s).1 K) = 0 := ht
      have h2 : (t + -s).1 K = 0 :=
        (ConcreteCategory.congr_hom (XK.presheaf.map_id (op (spfQuotOpen K ⊤)))
          ((t + -s).1 K)).symm.trans h1
      exact (congrArg (fun z : spfSectionSubring A ⊤ => z.1 K) hts).trans h2
    have heval : e (e.symm (t - s)) = t - s := e.apply_symm_apply (t - s)
    have hmk : Ideal.Quotient.mk K.1 (e.symm (t - s)) = 0 := by
      let gK := (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K.1))).hom.hom
      have h2 := congrArg (fun z : spfSectionSubring A ⊤ => gK (z.1 K)) heval
      have h3 : gK ((e (e.symm (t - s))).1 K) = 0 :=
        h2.trans ((congrArg gK hdiff).trans (map_zero gK))
      exact (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ K.1))).inv_hom_id _).symm.trans h3
    have hmemJ : e.symm t - e.symm s ∈ J := by
      rw [← map_sub]
      exact defIdealOfOpen_le I₀ hJo (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    have := hJsub hmemJ
    simpa using this
  exact
    { hom := spfGlobalHom A
      inv := ⟨e.symm.toRingHom, hinv_cont⟩
      hom_inv_id := topCommRingHom_ext (RingHom.ext e.symm_apply_apply)
      inv_hom_id := topCommRingHom_ext (RingHom.ext e.apply_symm_apply) }

/-! #### Functoriality `spfFunctor : AdmissibleRingᵒᵖ ⥤ FormalScheme` -/

private def spfMapBase {A B : AdmissibleRing.{u}} (φ : A ⟶ B) :
    spfCarrier B ⟶ spfCarrier A :=
  TopCat.ofHom
    { toFun := fun q =>
        ⟨PrimeSpectrum.comap φ.hom.hom q.1, q.2.preimage φ.hom.continuous_hom⟩
      continuous_toFun :=
        ((PrimeSpectrum.continuous_comap φ.hom.hom).comp continuous_subtype_val).subtype_mk _ }

private def spfPullIdeal {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (I₀ : DefIdeal A) (J : DefIdeal B) : DefIdeal A :=
  @defIdealOfOpen A I₀ (Ideal.comap φ.hom.hom J.1) (J.2.1.preimage φ.hom.continuous_hom)

private lemma spfPullIdeal_le {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (I₀ : DefIdeal A) (J : DefIdeal B) :
    (spfPullIdeal φ I₀ J).1 ≤ Ideal.comap φ.hom.hom J.1 :=
  defIdealOfOpen_le I₀ (J.2.1.preimage φ.hom.continuous_hom)

private def spfFactorHom {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    {I : DefIdeal A} {J : DefIdeal B} (hIJ : I.1 ≤ Ideal.comap φ.hom.hom J.1) :
    A.obj.carrier ⧸ I.1 →+* B.obj.carrier ⧸ J.1 :=
  Ideal.Quotient.lift I.1 ((Ideal.Quotient.mk J.1).comp φ.hom.hom)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ ha))

private lemma scheme_comp_app_res {X Y Z : Scheme.{u}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z)
    (g₃ : X ⟶ Z) (hg : g₁ ≫ g₂ = g₃) (V : Z.Opens) (W : X.Opens)
    (h₃ : W ≤ (Opens.map g₃.base).obj V)
    (h₁₂ : W ≤ (Opens.map g₁.base).obj ((Opens.map g₂.base).obj V)) :
    g₃.app V ≫ X.presheaf.map (homOfLE h₃).op =
      g₂.app V ≫ g₁.app ((Opens.map g₂.base).obj V) ≫ X.presheaf.map (homOfLE h₁₂).op := by
  subst hg
  exact (Category.assoc (g₂.app V) (g₁.app ((Opens.map g₂.base).obj V)) _).trans
    (congrArg _ (congrArg _ (congrArg X.presheaf.map (Subsingleton.elim _ _))))

private noncomputable def spfFactorMor {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (U : Opens (spfCarrier A)) {I : DefIdeal A} {J : DefIdeal B}
    (hIJ : I.1 ≤ Ideal.comap φ.hom.hom J.1) :
    (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj (op (spfQuotOpen I U)) ⟶
      (Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.obj
        (op (spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U))) :=
  (Spec.map (CommRingCat.ofHom (spfFactorHom φ hIJ))).app (spfQuotOpen I U) ≫
    (Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.map
      (homOfLE (fun q hq =>
        have hpt : quotToSpf I
            ((Spec.map (CommRingCat.ofHom (spfFactorHom φ hIJ))).base q) =
            spfMapBase φ (quotToSpf J q) :=
          Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
        show quotToSpf I
            ((Spec.map (CommRingCat.ofHom (spfFactorHom φ hIJ))).base q) ∈ U from
          hpt.symm ▸ hq)).op

private noncomputable def spfFactorApp {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (U : Opens (spfCarrier A)) {I : DefIdeal A} {J : DefIdeal B}
    (hIJ : I.1 ≤ Ideal.comap φ.hom.hom J.1) :
    ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj (op (spfQuotOpen I U))).carrier
      →+*
    ((Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.obj
      (op (spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U)))).carrier :=
  (spfFactorMor φ U hIJ).hom

private lemma spfFactorApp_indep {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (U : Opens (spfCarrier A)) (s : spfSectionSubring A U)
    {I₁ I₂ : DefIdeal A} {J : DefIdeal B}
    (h₁ : I₁.1 ≤ Ideal.comap φ.hom.hom J.1) (h₂ : I₂.1 ≤ Ideal.comap φ.hom.hom J.1) :
    spfFactorApp φ U h₁ (s.1 I₁) = spfFactorApp φ U h₂ (s.1 I₂) := by
  have hle : ∀ {K I : DefIdeal A} (hKI : K.1 ≤ I.1)
      (hI : I.1 ≤ Ideal.comap φ.hom.hom J.1),
      spfFactorApp φ U (hKI.trans hI) (s.1 K) = spfFactorApp φ U hI (s.1 I) := by
    intro K I hKI hI
    rw [← s.2 hKI]
    have hcomp : (spfFactorHom φ hI).comp (Ideal.Quotient.factor hKI) =
        spfFactorHom φ (hKI.trans hI) := by
      refine RingHom.ext fun x => ?_; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    let f₁ := CommRingCat.ofHom (Ideal.Quotient.factor hKI)
    let f₂ := CommRingCat.ofHom (spfFactorHom φ hI)
    let f₃ := CommRingCat.ofHom (spfFactorHom φ (hKI.trans hI))
    have hf₁₂ : f₁ ≫ f₂ = f₃ := CommRingCat.hom_ext hcomp
    have hspec : Spec.map f₂ ≫ Spec.map f₁ = Spec.map f₃ := by
      rw [← Spec.map_comp, hf₁₂]
    let XJ := Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))
    have h₁₂ : spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U) ≤
        (Opens.map (Spec.map f₂).base).obj
          ((Opens.map (Spec.map f₁).base).obj (spfQuotOpen K U)) := fun q hq => by
      have hpt : quotToSpf K ((Spec.map f₁).base ((Spec.map f₂).base q)) =
          spfMapBase φ (quotToSpf J q) :=
        Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
      exact show quotToSpf K ((Spec.map f₁).base ((Spec.map f₂).base q)) ∈ U from hpt.symm ▸ hq
    have hmor : spfFactorMor φ U (hKI.trans hI) =
        ((Spec.map f₁).app (spfQuotOpen K U) ≫
          (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
            (homOfLE (spfQuotTrans.spfQuotSub U hKI)).op) ≫
          spfFactorMor φ U hI := by
      dsimp only [spfFactorMor]
      rw [Category.assoc, ← Category.assoc _ ((Spec.map f₂).app _),
        (Spec.map f₂).c.naturality (homOfLE (spfQuotTrans.spfQuotSub U hKI)).op,
        Category.assoc]
      change _ = _ ≫ _ ≫ (XJ.presheaf.map _ ≫ XJ.presheaf.map _)
      rw [← XJ.presheaf.map_comp]
      exact (scheme_comp_app_res (Spec.map f₂) (Spec.map f₁) (Spec.map f₃) hspec
        (spfQuotOpen K U) _ _ h₁₂).trans
        (congrArg _ (congrArg _ (congrArg XJ.presheaf.map (Subsingleton.elim _ _))))
    exact ConcreteCategory.congr_hom hmor (s.1 K)
  exact (hle (defIdealInf_le_left I₁ I₂) h₁).symm.trans (hle (defIdealInf_le_right I₁ I₂) h₂)

private lemma spfFactorApp_trans {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (U : Opens (spfCarrier A)) (s : spfSectionSubring A U)
    {I : DefIdeal A} {J₁ J₂ : DefIdeal B} (hJ : J₁.1 ≤ J₂.1)
    (h₁ : I.1 ≤ Ideal.comap φ.hom.hom J₁.1) :
    spfQuotTrans ((Opens.map (spfMapBase φ)).obj U) hJ (spfFactorApp φ U h₁ (s.1 I)) =
      spfFactorApp φ U (h₁.trans (Ideal.comap_mono hJ)) (s.1 I) := by
  have hcomp : (Ideal.Quotient.factor hJ).comp (spfFactorHom φ h₁) =
      spfFactorHom φ (h₁.trans (Ideal.comap_mono hJ)) := by
    refine RingHom.ext fun x => ?_; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  let f₁ := CommRingCat.ofHom (spfFactorHom φ h₁)
  let f₂ := CommRingCat.ofHom (Ideal.Quotient.factor hJ)
  let f₃ := CommRingCat.ofHom (spfFactorHom φ (h₁.trans (Ideal.comap_mono hJ)))
  have hf₁₂ : f₁ ≫ f₂ = f₃ := CommRingCat.hom_ext hcomp
  have hspec : Spec.map f₂ ≫ Spec.map f₁ = Spec.map f₃ := by
    rw [← Spec.map_comp, hf₁₂]
  let XJ₂ := Spec (CommRingCat.of (B.obj.carrier ⧸ J₂.1))
  let W₂ := spfQuotOpen J₂ ((Opens.map (spfMapBase φ)).obj U)
  have h₁₂ : W₂ ≤ (Opens.map (Spec.map f₂).base).obj
      ((Opens.map (Spec.map f₁).base).obj (spfQuotOpen I U)) := fun q hq => by
    have hpt : quotToSpf I ((Spec.map f₁).base ((Spec.map f₂).base q)) =
        spfMapBase φ (quotToSpf J₂ q) :=
      Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
    exact show quotToSpf I ((Spec.map f₁).base ((Spec.map f₂).base q)) ∈ U from hpt.symm ▸ hq
  have hmor : spfFactorMor φ U h₁ ≫
      ((Spec.map f₂).app _ ≫
        XJ₂.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub _ hJ)).op) =
      spfFactorMor φ U (h₁.trans (Ideal.comap_mono hJ)) := by
    dsimp only [spfFactorMor]
    rw [Category.assoc, ← Category.assoc _ ((Spec.map f₂).app _),
      (Spec.map f₂).c.naturality, Category.assoc]
    change _ ≫ _ ≫ (XJ₂.presheaf.map _ ≫ XJ₂.presheaf.map _) = _
    rw [← XJ₂.presheaf.map_comp]
    exact (congrArg _ (congrArg _ (congrArg XJ₂.presheaf.map (Subsingleton.elim _ _)))).trans
      (scheme_comp_app_res (Spec.map f₂) (Spec.map f₁) (Spec.map f₃)
        hspec (spfQuotOpen I U) W₂ _ h₁₂).symm
  exact ConcreteCategory.congr_hom hmor (s.1 I)

private noncomputable def spfMapAppRing {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (I₀ : DefIdeal A) (U : Opens (spfCarrier A)) :
    spfSectionSubring A U →+*
      spfSectionSubring B ((Opens.map (spfMapBase φ)).obj U) where
  toFun s :=
    ⟨fun J => spfFactorApp φ U (spfPullIdeal_le φ I₀ J) (s.1 (spfPullIdeal φ I₀ J)),
      fun _ _ hJ =>
        (spfFactorApp_trans φ U s hJ _).trans (spfFactorApp_indep φ U s _ _)⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

private lemma spfMapAppRing_ker_mem {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (I₀ : DefIdeal A) (U : Opens (spfCarrier A)) (J : DefIdeal B)
    {W : Opens (Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).carrier}
    (hWK : IsCompact (W : Set (Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).carrier))
    (hWU : W ≤ spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U)) :
    {s : ((spfPresheaf A).obj (op U)).carrier |
      ((Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.map (homOfLE hWU).op).hom
        ((spfFactorMor φ U (spfPullIdeal_le φ I₀ J)).hom
          (s.1 (spfPullIdeal φ I₀ J))) = 0} ∈
      @nhds ((spfPresheaf A).obj (op U)).carrier
        ((spfPresheaf A).obj (op U)).topSpace 0 := by
  let I := spfPullIdeal φ I₀ J
  let fhom := spfFactorHom φ (spfPullIdeal_le φ I₀ J)
  let ψ := Spec.map (CommRingCat.ofHom fhom)
  let XI := Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))
  let XJ := Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))
  have hcov : ∀ q : W,
      ∃ a : (A.obj.carrier ⧸ I.1),
        (PrimeSpectrum.basicOpen a : XI.Opens) ≤ spfQuotOpen I U ∧
        q.1 ∈ (PrimeSpectrum.basicOpen (fhom a) : XJ.Opens) := by
    intro q
    have hψq : ψ.base q.1 ∈ spfQuotOpen I U := by
      have hpt : quotToSpf I (ψ.base q.1) = spfMapBase φ (quotToSpf J q.1) :=
        Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
      exact show quotToSpf I (ψ.base q.1) ∈ U from hpt.symm ▸ hWU q.2
    obtain ⟨_, ⟨a, rfl⟩, hqa, hBU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hψq
    exact ⟨a, hBU, hqa⟩
  choose aFn haU hqa using hcov
  let bI : W → XI.Opens := fun q => PrimeSpectrum.basicOpen (aFn q)
  let bJ : W → XJ.Opens := fun q => PrimeSpectrum.basicOpen (fhom (aFn q))
  obtain ⟨F, hF⟩ := hWK.elim_finite_subcover
    (fun q : W => (bJ q : Set XJ.carrier))
    (fun q => (bJ q).isOpen)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqa ⟨q, hq⟩⟩)
  have hev := @finset_mem_nhds_zero ((spfPresheaf A).obj (op U)).carrier
    ((spfPresheaf A).obj (op U)).topSpace 0 W F
    (fun q => {s : ((spfPresheaf A).obj (op U)).carrier |
      (XI.presheaf.map (homOfLE (haU q)).op).hom (s.1 I) = 0})
    (fun q _ => inducedTopCommRing_ker_mem_nhds spfProjRes
      ⟨I, ⟨bI q, PrimeSpectrum.isCompact_basicOpen (aFn q), haU q⟩⟩)
  refine Filter.mem_of_superset hev fun s hs => ?_
  refine scheme_section_eq_zero (X := XJ) W
    ((XJ.presheaf.map (homOfLE hWU).op).hom
      ((spfFactorMor φ U (spfPullIdeal_le φ I₀ J)).hom (s.1 I)))
    fun q hq => ?_
  obtain ⟨w, hwF, hqw⟩ := Set.mem_iUnion₂.mp (hF hq)
  let Vw : XJ.Opens := W ⊓ bJ w
  refine ⟨Vw, inf_le_left, ⟨hq, hqw⟩, ?_⟩
  have hsw : (XI.presheaf.map (homOfLE (haU w)).op).hom (s.1 I) = 0 := hs w hwF
  have hleψ : Vw ≤ (Opens.map ψ.base).obj (bI w) := fun _ hz => hz.2
  have hmc : (spfFactorMor φ U (spfPullIdeal_le φ I₀ J) ≫ XJ.presheaf.map (homOfLE hWU).op) ≫
      XJ.presheaf.map (homOfLE (inf_le_left : Vw ≤ W)).op =
      XI.presheaf.map (homOfLE (haU w)).op ≫
        (ψ.app (bI w) ≫ XJ.presheaf.map (homOfLE hleψ).op) := by
    have hnat : XI.presheaf.map (homOfLE (haU w)).op ≫ ψ.app (bI w) =
        ψ.app (spfQuotOpen I U) ≫
          XJ.presheaf.map (homOfLE (fun _ hq => haU w hq)).op :=
      ψ.c.naturality (homOfLE (haU w)).op
    have hrhs : XI.presheaf.map (homOfLE (haU w)).op ≫
        (ψ.app (bI w) ≫ XJ.presheaf.map (homOfLE hleψ).op) =
        ψ.app (spfQuotOpen I U) ≫
          (XJ.presheaf.map (homOfLE (fun _ hq => haU w hq)).op ≫
            XJ.presheaf.map (homOfLE hleψ).op) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hnat)).trans (Category.assoc _ _ _)
    have hsubF : spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U) ≤
        (Opens.map ψ.base).obj (spfQuotOpen I U) := fun q hq => by
      have hpt : quotToSpf I (ψ.base q) = spfMapBase φ (quotToSpf J q) :=
        Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
      exact show quotToSpf I (ψ.base q) ∈ U from hpt.symm ▸ hq
    have hVW : Vw ≤ (Opens.map ψ.base).obj (spfQuotOpen I U) := fun _ hz => haU w hz.2
    have htail : XJ.presheaf.map (homOfLE hsubF).op ≫
        (XJ.presheaf.map (homOfLE hWU).op ≫
          XJ.presheaf.map (homOfLE (inf_le_left : Vw ≤ W)).op) =
        XJ.presheaf.map (homOfLE (fun _ hq => haU w hq)).op ≫
          XJ.presheaf.map (homOfLE hleψ).op :=
      (presheaf_map_comp₃ XJ.presheaf _ _ _ (homOfLE hVW).op).trans
        (presheaf_map_comp₂ XJ.presheaf _ _ (homOfLE hVW).op).symm
    exact ((Category.assoc _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg _ htail))).trans hrhs.symm
  refine (ConcreteCategory.congr_hom hmc (s.1 I)).trans ?_
  let tail := (ψ.app (bI w) ≫ XJ.presheaf.map (homOfLE hleψ).op).hom
  exact (congrArg tail hsw).trans (map_zero tail)

private lemma spfMapAppRing_continuous {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (I₀ : DefIdeal A) (U : Opens (spfCarrier A)) :
    @Continuous ((spfPresheaf A).obj (op U)).carrier
      ((spfPresheaf B).obj (op ((Opens.map (spfMapBase φ)).obj U))).carrier
      ((spfPresheaf A).obj (op U)).topSpace
      ((spfPresheaf B).obj (op ((Opens.map (spfMapBase φ)).obj U))).topSpace
      (spfMapAppRing φ I₀ U) :=
  (inducedTopCommRing_continuous_iff
    (R := (spfPresheaf A).obj (op U)) (spfMapAppRing φ I₀ U)).mpr
    fun ⟨J, ⟨_, hWK, hWU⟩⟩ => spfMapAppRing_ker_mem φ I₀ U J hWK hWU

private lemma spfMapAppRing_nat {A B : AdmissibleRing.{u}} (φ : A ⟶ B) (I₀ : DefIdeal A)
    {U₁ U₂ : Opens (spfCarrier A)} (hle : U₂ ≤ U₁) (s : spfSectionSubring A U₁) :
    spfMapAppRing φ I₀ U₂ (spfResRingHom A hle s) =
      spfResRingHom B (fun _ hq => hle hq) (spfMapAppRing φ I₀ U₁ s) := by
  refine Subtype.ext (funext fun J => ?_)
  let I := spfPullIdeal φ I₀ J
  let ψ := Spec.map (CommRingCat.ofHom (spfFactorHom φ (spfPullIdeal_le φ I₀ J)))
  let XI := Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))
  let XJ := Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))
  have hUI : spfQuotOpen I U₂ ≤ spfQuotOpen I U₁ := fun _ hq => hle hq
  have hUJ : spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U₂) ≤
      spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U₁) := fun _ hq => hle hq
  have hmor : XI.presheaf.map (homOfLE hUI).op ≫
      spfFactorMor φ U₂ (spfPullIdeal_le φ I₀ J) =
      spfFactorMor φ U₁ (spfPullIdeal_le φ I₀ J) ≫ XJ.presheaf.map (homOfLE hUJ).op := by
    dsimp only [spfFactorMor]
    rw [← Category.assoc _ (ψ.app _), ψ.c.naturality (homOfLE hUI).op,
      Category.assoc, Category.assoc]
    exact congrArg (ψ.app (spfQuotOpen I U₁) ≫ ·)
      (((XJ.presheaf.map_comp _ _).symm.trans
        (congrArg XJ.presheaf.map (Subsingleton.elim _ _))).trans (XJ.presheaf.map_comp _ _))
  exact ConcreteCategory.congr_hom hmor (s.1 I)

private noncomputable def spfMapCNat {A B : AdmissibleRing.{u}} (φ : A ⟶ B) (I₀ : DefIdeal A) :
    (spfTLRS A).toLRS.presheaf ⟶ (Opens.map (spfMapBase φ)).op ⋙ (spfTLRS B).toLRS.presheaf where
  app U := CommRingCat.ofHom (spfMapAppRing φ I₀ U.unop)
  naturality _ _ i := CommRingCat.hom_ext (RingHom.ext (spfMapAppRing_nat φ I₀ (leOfHom i.unop)))

private lemma spfMapHom_isLocal {A B : AdmissibleRing.{u}} (φ : A ⟶ B) (I₀ : DefIdeal A)
    (x : spfCarrier B) :
    IsLocalHom (({ base := spfMapBase φ, c := spfMapCNat φ I₀ } :
      (spfTLRS B).toLRS.toPresheafedSpace ⟶ (spfTLRS A).toLRS.toPresheafedSpace).stalkMap
      x).hom := by
  refine ⟨fun z hz => ?_⟩
  obtain ⟨J₀⟩ := defIdeal_nonempty B
  obtain ⟨qB, hqB⟩ := (quotToSpf_bijective J₀).2 x
  let I := spfPullIdeal φ I₀ J₀
  let fhom := spfFactorHom φ (spfPullIdeal_le φ I₀ J₀)
  let ψ := Spec.map (CommRingCat.ofHom fhom)
  let qA := ψ.base qB
  have hqA : quotToSpf I qA = spfMapBase φ x := by
    rw [← hqB]; exact Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
  let z' : TopCat.Presheaf.stalk (C := CommRingCat.{u})
    (spfPresheaf A ⋙ forgetTop) (spfMapBase φ x) := z
  change IsUnit z'
  rw [spfStalk_isUnit_iff I hqA]
  obtain ⟨U, hxU, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := CommRingCat.{u}) (spfPresheaf A ⋙ forgetTop) z'
  rw [spfStalkEval_germ I hqA U hxU s]
  have hsg := presheaf_map_push_germ (spfMapBase φ) (spfPresheaf A ⋙ forgetTop)
    (spfPresheaf B ⋙ forgetTop) (spfMapCNat φ I₀) U x hxU s
  have hz' : IsUnit ((TopCat.Presheaf.germ (spfPresheaf B ⋙ forgetTop)
      ((Opens.map (spfMapBase φ)).obj U) x hxU).hom (spfMapAppRing φ I₀ U s)) :=
    hsg ▸ hz
  rw [spfStalk_isUnit_iff J₀ hqB, spfStalkEval_germ J₀ hqB _ hxU] at hz'
  apply (ψ.toLRSHom.prop qB).map_nonunit
  let XI := Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))
  let XJ₀ := Spec (CommRingCat.of (B.obj.carrier ⧸ J₀.1))
  have hqBU : qB ∈ spfQuotOpen J₀ ((Opens.map (spfMapBase φ)).obj U) :=
    show quotToSpf J₀ qB ∈ (Opens.map (spfMapBase φ)).obj U from hqB.symm ▸ hxU
  have hqAU : ψ.base qB ∈ spfQuotOpen I U :=
    show quotToSpf I (ψ.base qB) ∈ U from hqA.symm ▸ hxU
  have hsubψ : spfQuotOpen J₀ ((Opens.map (spfMapBase φ)).obj U) ≤
      (Opens.map ψ.base).obj (spfQuotOpen I U) := fun q hq => by
    have hpt : quotToSpf I (ψ.base q) = spfMapBase φ (quotToSpf J₀ q) :=
      Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
    exact show quotToSpf I (ψ.base q) ∈ U from hpt.symm ▸ hq
  have hψg1 := presheaf_map_push_germ ψ.base XI.presheaf XJ₀.presheaf ψ.c
    (spfQuotOpen I U) qB hqAU (s.1 I)
  have hψg2 := commRing_germ_res XJ₀.presheaf hsubψ qB hqBU
    ((ψ.app (spfQuotOpen I U)).hom (s.1 I))
  have hψg := hψg1.trans hψg2.symm
  exact hψg.symm ▸ hz'

private noncomputable def spfMapHom {A B : AdmissibleRing.{u}} (φ : A ⟶ B) :
    spfTLRS B ⟶ spfTLRS A :=
  let I₀ : DefIdeal A := Classical.choice (defIdeal_nonempty A)
  { toLRSHom :=
      { base := spfMapBase φ
        c := spfMapCNat φ I₀
        prop := spfMapHom_isLocal φ I₀ }
    continuous_app := spfMapAppRing_continuous φ I₀ }

/-! #### Functor `spfFunctor : AdmissibleRingᵒᵖ ⥤ FormalScheme` -/

private lemma spfMapHom_app_val {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (U : Opens (spfCarrier A)) (s : spfSectionSubring A U)
    {I : DefIdeal A} {J : DefIdeal B} (hIJ : I.1 ≤ Ideal.comap φ.hom.hom J.1) :
    ((((spfMapHom φ).appTop U).hom s :
      spfSectionSubring B ((Opens.map (spfMapBase φ)).obj U)).1 J) =
      spfFactorApp φ U hIJ (s.1 I) :=
  spfFactorApp_indep φ U s _ hIJ

private lemma scheme_id_app_res {X : Scheme.{u}} (V : X.Opens)
    (hsub : V ≤ (Opens.map (𝟙 X : X ⟶ X).base).obj V) :
    (𝟙 X : X ⟶ X).app V ≫ X.presheaf.map (homOfLE hsub).op = 𝟙 (X.presheaf.obj (op V)) :=
  (Category.id_comp (X.presheaf.map (homOfLE hsub).op)).trans
    ((congrArg X.presheaf.map (Subsingleton.elim _ (𝟙 (op V)))).trans (X.presheaf.map_id (op V)))

private lemma scheme_eq_id_app_res {X : Scheme.{u}} (g : X ⟶ X) (hg : g = 𝟙 X)
    (V : X.Opens) (hsub : V ≤ (Opens.map g.base).obj V) :
    g.app V ≫ X.presheaf.map (homOfLE hsub).op = 𝟙 (X.presheaf.obj (op V)) := by
  subst hg; exact scheme_id_app_res V hsub

private lemma spfResRingHom_self {A : AdmissibleRing.{u}} (U : Opens (spfCarrier A))
    (hle : U ≤ U) (s : spfSectionSubring A U) :
    spfResRingHom A hle s = s :=
  Subtype.ext (funext fun I =>
    ConcreteCategory.congr_hom
      ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map_id (op (spfQuotOpen I U)))
      (s.1 I))

private lemma spfMapHom_app_nat {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    {U₁ U₂ : Opens (spfCarrier A)} (hle : U₂ ≤ U₁) (s : spfSectionSubring A U₁) :
    (((spfMapHom φ).appTop U₂).hom (spfResRingHom A hle s) :
      spfSectionSubring B ((Opens.map (spfMapBase φ)).obj U₂)) =
      spfResRingHom B (fun _ hq => hle hq) (((spfMapHom φ).appTop U₁).hom s) :=
  spfMapAppRing_nat φ _ hle s

private lemma spfFactorMor_id {A : AdmissibleRing.{u}} (U : Opens (spfCarrier A))
    (J : DefIdeal A) (hJJ : J.1 ≤ Ideal.comap (𝟙 A : A ⟶ A).hom.hom J.1) :
    spfFactorMor (𝟙 A) U hJJ =
      𝟙 ((Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))).presheaf.obj (op (spfQuotOpen J U))) := by
  have hid : spfFactorHom (𝟙 A) hJJ = RingHom.id (A.obj.carrier ⧸ J.1) := by
    refine RingHom.ext fun x => ?_; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  have hsid : Spec.map (CommRingCat.ofHom (spfFactorHom (𝟙 A) hJJ)) =
      𝟙 (Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))) :=
    (congrArg Spec.map (CommRingCat.hom_ext hid)).trans (Spec.map_id _)
  exact scheme_eq_id_app_res _ hsid (spfQuotOpen J U) _

private lemma spfMapHom_id_val (A : AdmissibleRing.{u}) (U : Opens (spfCarrier A))
    (s : spfSectionSubring A U) :
    (((spfMapHom (𝟙 A)).appTop U).hom s : spfSectionSubring A U) = s :=
  Subtype.ext (funext fun J =>
    (spfMapHom_app_val (𝟙 A) U s (fun _ ha => ha)).trans
      (ConcreteCategory.congr_hom (spfFactorMor_id U J (fun _ ha => ha)) (s.1 J)))

private lemma spfMapHom_id (A : AdmissibleRing.{u}) :
    spfMapHom (𝟙 A) = 𝟙 (spfTLRS A) :=
  have hb : (spfMapHom (𝟙 A)).toLRSHom.base =
      (𝟙 (spfTLRS A) : spfTLRS A ⟶ spfTLRS A).toLRSHom.base :=
    TopCat.ext fun _ => rfl
  tlrs_hom_ext hb fun U s =>
    (spfResRingHom_self U (le_of_eq (congrArg (fun k => (Opens.map k).obj U) hb.symm))
      (((spfMapHom (𝟙 A)).appTop U).hom s)).trans (spfMapHom_id_val A U s)

private lemma spfMapHom_comp {A B C : AdmissibleRing.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) :
    spfMapHom (φ ≫ ψ) = spfMapHom ψ ≫ spfMapHom φ := by
  have hb : (spfMapHom (φ ≫ ψ)).toLRSHom.base =
      (spfMapHom ψ ≫ spfMapHom φ).toLRSHom.base := TopCat.ext fun _ => rfl
  refine tlrs_hom_ext hb fun U s => ?_
  refine (spfResRingHom_self ((Opens.map (spfMapBase (φ ≫ ψ))).obj U)
    (le_of_eq (congrArg (fun k => (Opens.map k).obj U) hb.symm))
    (((spfMapHom (φ ≫ ψ)).appTop U).hom s)).trans ?_
  obtain ⟨I₀⟩ := defIdeal_nonempty A
  obtain ⟨J₀⟩ := defIdeal_nonempty B
  refine Subtype.ext (funext fun K => ?_)
  let J := spfPullIdeal ψ J₀ K
  let I := spfPullIdeal φ I₀ J
  have hJK : J.1 ≤ Ideal.comap ψ.hom.hom K.1 := spfPullIdeal_le ψ J₀ K
  have hIJ : I.1 ≤ Ideal.comap φ.hom.hom J.1 := spfPullIdeal_le φ I₀ J
  have hIK : I.1 ≤ Ideal.comap (φ ≫ ψ).hom.hom K.1 := fun _ ha => hJK (hIJ ha)
  have hl := spfMapHom_app_val (φ ≫ ψ) U s hIK
  have hr1 := spfMapHom_app_val ψ ((Opens.map (spfMapBase φ)).obj U)
    (((spfMapHom φ).appTop U).hom s) hJK
  have hr2 := spfMapHom_app_val φ U s hIJ
  have hmid : spfFactorApp (φ ≫ ψ) U hIK (s.1 I) =
      spfFactorApp ψ ((Opens.map (spfMapBase φ)).obj U) hJK
        (spfFactorApp φ U hIJ (s.1 I)) := by
    have hcomp : (spfFactorHom ψ hJK).comp (spfFactorHom φ hIJ) =
        spfFactorHom (φ ≫ ψ) hIK := by
      refine RingHom.ext fun x => ?_; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    let f₁ := CommRingCat.ofHom (spfFactorHom φ hIJ)
    let f₂ := CommRingCat.ofHom (spfFactorHom ψ hJK)
    let f₃ := CommRingCat.ofHom (spfFactorHom (φ ≫ ψ) hIK)
    have hf₁₂ : f₁ ≫ f₂ = f₃ := CommRingCat.hom_ext hcomp
    have hspec : Spec.map f₂ ≫ Spec.map f₁ = Spec.map f₃ := by rw [← Spec.map_comp, hf₁₂]
    let XK := Spec (CommRingCat.of (C.obj.carrier ⧸ K.1))
    let WK := spfQuotOpen K ((Opens.map (spfMapBase (φ ≫ ψ))).obj U)
    have h₁₂ : WK ≤ (Opens.map (Spec.map f₂).base).obj
        ((Opens.map (Spec.map f₁).base).obj (spfQuotOpen I U)) := fun q hq => by
      have hpt : quotToSpf I ((Spec.map f₁).base ((Spec.map f₂).base q)) =
          spfMapBase (φ ≫ ψ) (quotToSpf K q) :=
        Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
      exact show quotToSpf I ((Spec.map f₁).base ((Spec.map f₂).base q)) ∈ U from hpt.symm ▸ hq
    have hmor : spfFactorMor (φ ≫ ψ) U hIK =
        spfFactorMor φ U hIJ ≫ spfFactorMor ψ ((Opens.map (spfMapBase φ)).obj U) hJK := by
      let UJ := spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U)
      have hsub1 : UJ ≤ (Opens.map (Spec.map f₁).base).obj (spfQuotOpen I U) := fun q hq => by
        have hpt : quotToSpf I ((Spec.map f₁).base q) = spfMapBase φ (quotToSpf J q) :=
          Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
        exact show quotToSpf I ((Spec.map f₁).base q) ∈ U from hpt.symm ▸ hq
      have hsub2 : WK ≤ (Opens.map (Spec.map f₂).base).obj UJ := fun q hq => by
        have hpt : quotToSpf J ((Spec.map f₂).base q) = spfMapBase ψ (quotToSpf K q) :=
          Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
        exact show spfMapBase φ (quotToSpf J ((Spec.map f₂).base q)) ∈ U from
          (congrArg (spfMapBase φ) hpt).symm ▸ hq
      have hnat : (Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.map (homOfLE hsub1).op ≫
          (Spec.map f₂).app UJ =
          (Spec.map f₂).app ((Opens.map (Spec.map f₁).base).obj (spfQuotOpen I U)) ≫
            XK.presheaf.map (homOfLE (fun _ hq => hsub1 hq)).op :=
        (Spec.map f₂).c.naturality (homOfLE hsub1).op
      have hmc : XK.presheaf.map (homOfLE (fun _ hq => hsub1 hq)).op ≫
          XK.presheaf.map (homOfLE hsub2).op = XK.presheaf.map (homOfLE h₁₂).op :=
        (XK.presheaf.map_comp _ _).symm.trans
          (congrArg XK.presheaf.map (Subsingleton.elim _ _))
      refine (scheme_comp_app_res (Spec.map f₂) (Spec.map f₁) (Spec.map f₃) hspec
        (spfQuotOpen I U) WK _ h₁₂).trans ?_
      have hrhs : spfFactorMor φ U hIJ ≫ spfFactorMor ψ ((Opens.map (spfMapBase φ)).obj U) hJK =
          (Spec.map f₁).app (spfQuotOpen I U) ≫
            ((Spec.map f₂).app ((Opens.map (Spec.map f₁).base).obj (spfQuotOpen I U)) ≫
              XK.presheaf.map (homOfLE h₁₂).op) :=
        (Category.assoc _ _ _).trans (congrArg ((Spec.map f₁).app (spfQuotOpen I U) ≫ ·)
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hnat)).trans
            ((Category.assoc _ _ _).trans (congrArg _ hmc))))
      exact hrhs.symm
    exact ConcreteCategory.congr_hom hmor (s.1 I)
  exact hl.trans (hmid.trans (hr1.trans (congrArg (spfFactorApp ψ _ hJK) hr2)).symm)

private noncomputable def spfFunctor : AdmissibleRing.{u}ᵒᵖ ⥤ FormalScheme.{u} where
  obj A := spfFormalObj A.unop
  map φ := ObjectProperty.homMk (spfMapHom φ.unop)
  map_id A := ObjectProperty.hom_ext _ (spfMapHom_id A.unop)
  map_comp f g := ObjectProperty.hom_ext _ (spfMapHom_comp g.unop f.unop)

private lemma spfMapHom_global {A B : AdmissibleRing.{u}} (φ : A ⟶ B) :
    spfGlobalHom A ≫ (spfMapHom φ).appTop ⊤ = φ.hom ≫ spfGlobalHom B := by
  apply topCommRingHom_ext
  obtain ⟨I₀⟩ := defIdeal_nonempty A
  ext a
  refine Subtype.ext (funext fun J => ?_)
  let I := spfPullIdeal φ I₀ J
  have hIJ := spfPullIdeal_le φ I₀ J
  refine (spfMapHom_app_val φ ⊤ ((spfGlobalHom A).hom a) hIJ).trans ?_
  let f := CommRingCat.ofHom (spfFactorHom φ hIJ)
  let XJ := Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))
  have hmor : (Scheme.ΓSpecIso (CommRingCat.of (A.obj.carrier ⧸ I.1))).inv ≫
      spfFactorMor φ ⊤ hIJ =
      f ≫ (Scheme.ΓSpecIso (CommRingCat.of (B.obj.carrier ⧸ J.1))).inv := by
    have htail : spfFactorMor φ ⊤ (spfPullIdeal_le φ I₀ J) = (Spec.map f).appTop :=
      (congrArg ((Spec.map f).app (spfQuotOpen I ⊤) ≫ ·)
        ((congrArg XJ.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans
          (XJ.presheaf.map_id _))).trans
        (Category.comp_id _)
    exact (congrArg (_ ≫ ·) htail).trans (gammaSpecIso_inv_nat f)
  exact ConcreteCategory.congr_hom hmor (Ideal.Quotient.mk I.1 a)

/-! #### Right-adjoint universal property `SpfAdjunction spfFunctor` (EGA I, 10.2.2, 10.4.6) -/

private noncomputable def specBasicOpenLocIso (R : Type u) [CommRing R] (f : R) :
    (Spec (CommRingCat.of R)).presheaf.obj
      (op (PrimeSpectrum.basicOpen f : (Spec (CommRingCat.of R)).Opens)) ≅
      CommRingCat.of (Localization.Away f) :=
  let X := Spec (CommRingCat.of R)
  let bo : X.Opens := PrimeSpectrum.basicOpen f
  let _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away f) f
  let iso : bo.toScheme ≅ Spec (CommRingCat.of (Localization.Away f)) :=
    IsOpenImmersion.isoOfRangeEq bo.ι
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
      ((Scheme.Opens.range_ι bo).trans
        (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).symm)
  bo.topIso.symm ≪≫ (Scheme.Γ.mapIso iso.op).symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))

private lemma specBasicOpenLocIso_algebraMap (R : Type u) [CommRing R] (f : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (Spec (CommRingCat.of R)).presheaf.map
        (homOfLE (le_top : (PrimeSpectrum.basicOpen f :
          (Spec (CommRingCat.of R)).Opens) ≤ ⊤)).op ≫
      (specBasicOpenLocIso R f).hom =
      CommRingCat.ofHom (algebraMap R (Localization.Away f)) := by
  let X := Spec (CommRingCat.of R)
  let bo : X.Opens := PrimeSpectrum.basicOpen f
  let _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away f) f
  let iso : bo.toScheme ≅ Spec (CommRingCat.of (Localization.Away f)) :=
    IsOpenImmersion.isoOfRangeEq bo.ι
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
      ((Scheme.Opens.range_ι bo).trans
        (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).symm)
  have hfac : iso.inv ≫ bo.ι =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) :=
    IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  have happ' : (bo.ι.appTop ≫ iso.inv.appTop) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
        CommRingCat.ofHom (algebraMap R (Localization.Away f)) :=
    (congrArg (fun k => k.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom) hfac).trans
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
  have happ2 := congrArg ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ·) happ'
  rw [Iso.inv_hom_id_assoc] at happ2
  exact (by
    dsimp only [specBasicOpenLocIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
      Scheme.Γ_map, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop, Category.assoc]
    exact happ2)

private lemma spfGlobal_res_basicOpen_loc {A : AdmissibleRing.{u}} (I : DefIdeal A)
    (f a : A.obj.carrier) :
    (specBasicOpenLocIso (A.obj.carrier ⧸ I.1) (Ideal.Quotient.mk I.1 f)).hom.hom
      ((spfResRingHom A (le_top : spfBasicOpen A f ≤ ⊤) ((spfGlobalHom A).hom a)).1 I) =
      algebraMap (A.obj.carrier ⧸ I.1)
        (Localization.Away (Ideal.Quotient.mk I.1 f)) (Ideal.Quotient.mk I.1 a) :=
  ConcreteCategory.congr_hom
    (specBasicOpenLocIso_algebraMap (A.obj.carrier ⧸ I.1) (Ideal.Quotient.mk I.1 f))
    (Ideal.Quotient.mk I.1 a)

private lemma spfGlobal_res_basicOpen_isUnit (A : AdmissibleRing.{u}) (f : A.obj.carrier) :
    IsUnit (spfResRingHom A (le_top : spfBasicOpen A f ≤ ⊤) ((spfGlobalHom A).hom f)) := by
  let sf := spfResRingHom A (le_top : spfBasicOpen A f ≤ ⊤) ((spfGlobalHom A).hom f)
  have hall : ∀ I : DefIdeal A, IsUnit (sf.1 I) := fun I => by
    let eI := specBasicOpenLocIso (A.obj.carrier ⧸ I.1) (Ideal.Quotient.mk I.1 f)
    have hu : IsUnit (eI.hom.hom (sf.1 I)) := by
      rw [spfGlobal_res_basicOpen_loc I f f]
      exact IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I.1 f)
    have hback : sf.1 I = eI.inv.hom (eI.hom.hom (sf.1 I)) :=
      (ConcreteCategory.congr_hom eI.hom_inv_id (sf.1 I)).symm
    rw [hback]; exact hu.map eI.inv.hom
  let invSf : spfSectionSubring A (spfBasicOpen A f) :=
    ⟨fun I => ↑(hall I).unit⁻¹, fun I J h => by
      apply (hall J).mul_left_cancel
      rw [(hall J).mul_val_inv, ← sf.2 h, ← map_mul, (hall I).mul_val_inv, map_one]⟩
  exact IsUnit.of_mul_eq_one invSf (Subtype.ext (funext fun I => (hall I).mul_val_inv))

private lemma exists_finsetDefIdealInf {A : AdmissibleRing.{u}} {α : Type u}
    (I₀ : DefIdeal A) (F : Finset α) (d : α → DefIdeal A) :
    ∃ I : DefIdeal A, ∀ x ∈ F, I.1 ≤ (d x).1 := by
  classical
  refine Finset.induction_on F ⟨I₀, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
    fun a G _ ⟨J, hJ⟩ => ⟨defIdealInf (d a) J, fun x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hxG
  · exact defIdealInf_le_left (d x) J
  · exact (defIdealInf_le_right (d a) J).trans (hJ x hxG)

/-- Two continuous ring homomorphisms from `𝒪_{Spf(A)}(D(f))` into any discrete ring `T`
that agree on the canonical image of `A` are equal! -/
private lemma spfSection_ker_finset {A : AdmissibleRing.{u}} {U : Opens (spfCarrier A)}
    {T : Type u} [CommRing T] (θ : spfSectionSubring A U →+* T)
    (hθ : {s : spfSectionSubring A U | θ s = 0} ∈
      @nhds (spfSectionSubring A U) (spfSectionTopRing A U).topSpace 0) :
    ∃ F : Finset (SpfBasisIdx A U),
      ∀ s : spfSectionSubring A U, (∀ p ∈ F, spfProjRes p s = 0) → θ s = 0 := by
  obtain ⟨F, hF⟩ := inducedTopCommRing_nhds_zero_mem (spfProjRes (A := A) (U := U)) hθ
  exact ⟨F, fun s hs => hF (Set.mem_iInter₂.mpr hs)⟩

private noncomputable def spfGlobalToBasic (A : AdmissibleRing.{u}) (f : A.obj.carrier)
    (a : A.obj.carrier) : spfSectionSubring A (spfBasicOpen A f) :=
  spfResRingHom A (le_top : spfBasicOpen A f ≤ ⊤) ((spfGlobalHom A).hom a)

private lemma spfBasicOpen_approx {A : AdmissibleRing.{u}} (I : DefIdeal A)
    (f : A.obj.carrier) (uf : (spfSectionSubring A (spfBasicOpen A f))ˣ)
    (huf : uf.val = spfGlobalToBasic A f f)
    (s : spfSectionSubring A (spfBasicOpen A f)) :
    ∃ (a : A.obj.carrier) (k : ℕ),
      (s - spfGlobalToBasic A f a * (uf⁻¹).val ^ k).1 I = 0 := by
  let R₀ := A.obj.carrier ⧸ I.1
  let fI : R₀ := Ideal.Quotient.mk I.1 f
  let eI := specBasicOpenLocIso R₀ fI
  let φ : ((Spec (CommRingCat.of R₀)).presheaf.obj (op (PrimeSpectrum.basicOpen fI))).carrier →+*
    Localization.Away fI := eI.hom.hom
  have hφ_inj : Function.Injective φ := fun x y h =>
    (ConcreteCategory.congr_hom eI.hom_inv_id x).symm.trans
      ((congrArg eI.inv.hom h).trans (ConcreteCategory.congr_hom eI.hom_inv_id y))
  obtain ⟨⟨b, sb⟩, hsb⟩ := IsLocalization.mk'_surjective (Submonoid.powers fI) (φ (s.1 I))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨k, hk⟩ := sb.2
  refine ⟨a, k, hφ_inj ?_⟩
  let ar : spfSectionSubring A (spfBasicOpen A f) :=
    spfResRingHom A (le_top : spfBasicOpen A f ≤ ⊤) ((spfGlobalHom A).hom a)
  let ufv : spfSectionSubring A (spfBasicOpen A f) := uf.val
  let ufiv : spfSectionSubring A (spfBasicOpen A f) := (uf⁻¹).val
  have hpow1 : ufiv ^ k * ufv ^ k = 1 :=
    (mul_pow ufiv ufv k).symm.trans ((congrArg (· ^ k) uf.inv_val).trans (one_pow k))
  have hmul : (ar * ufiv ^ k) * ufv ^ k = ar :=
    (mul_assoc ar (ufiv ^ k) (ufv ^ k)).trans ((congrArg (ar * ·) hpow1).trans (mul_one ar))
  have hlocF : φ (ufv.1 I) = algebraMap R₀ (Localization.Away fI) fI :=
    (congrArg (fun z : spfSectionSubring A (spfBasicOpen A f) => φ (z.1 I)) huf).trans
      (spfGlobal_res_basicOpen_loc I f f)
  have hlocA : φ (ar.1 I) = algebraMap R₀ (Localization.Away fI) (Ideal.Quotient.mk I.1 a) :=
    spfGlobal_res_basicOpen_loc I f a
  have hsb_eq : algebraMap R₀ (Localization.Away fI) sb.1 = φ ((ufv ^ k).1 I) := by
    have h1 : sb.1 = fI ^ k := hk.symm
    have h2 : φ ((ufv ^ k).1 I) = (φ (ufv.1 I)) ^ k := map_pow φ (ufv.1 I) k
    rw [h1, map_pow, h2, hlocF]
  have hprod : φ ((ar * ufiv ^ k).1 I) * algebraMap R₀ (Localization.Away fI) sb.1 =
      algebraMap R₀ (Localization.Away fI) (Ideal.Quotient.mk I.1 a) :=
    (congrArg (φ ((ar * ufiv ^ k).1 I) * ·) hsb_eq).trans
      ((map_mul φ ((ar * ufiv ^ k).1 I) ((ufv ^ k).1 I)).symm.trans
        ((congrArg φ (congrArg (fun z => z.1 I) hmul)).trans hlocA))
  have hmk : φ (s.1 I) * algebraMap R₀ (Localization.Away fI) sb.1 =
      algebraMap R₀ (Localization.Away fI) (Ideal.Quotient.mk I.1 a) := by
    have hsb' : IsLocalization.mk' (Localization.Away fI) (Ideal.Quotient.mk I.1 a) sb =
        φ (s.1 I) := hsb
    rw [← hsb', IsLocalization.mk'_spec]
  have heq : φ (s.1 I) = φ ((ar * ufiv ^ k).1 I) :=
    (IsLocalization.map_units (Localization.Away fI) sb).mul_right_cancel (hmk.trans hprod.symm)
  exact (map_sub φ (s.1 I) ((ar * ufiv ^ k).1 I)).trans
    ((sub_eq_zero.mpr heq).trans (map_zero φ).symm)

private lemma spfBasicOpen_hom_eq {A : AdmissibleRing.{u}} (f : A.obj.carrier)
    {T : Type u} [CommRing T]
    (θ₁ θ₂ : spfSectionSubring A (spfBasicOpen A f) →+* T)
    (h₁ : ∃ F : Finset (SpfBasisIdx A (spfBasicOpen A f)),
      ∀ s, (∀ p ∈ F, spfProjRes p s = 0) → θ₁ s = 0)
    (h₂ : ∃ F : Finset (SpfBasisIdx A (spfBasicOpen A f)),
      ∀ s, (∀ p ∈ F, spfProjRes p s = 0) → θ₂ s = 0)
    (hA : ∀ a : A.obj.carrier,
      θ₁ (spfResRingHom A le_top ((spfGlobalHom A).hom a)) =
        θ₂ (spfResRingHom A le_top ((spfGlobalHom A).hom a))) :
    θ₁ = θ₂ := by
  classical
  obtain ⟨I₀⟩ := defIdeal_nonempty A
  obtain ⟨F₁, hF₁⟩ := h₁
  obtain ⟨F₂, hF₂⟩ := h₂
  obtain ⟨I, hI⟩ := exists_finsetDefIdealInf I₀ (F₁ ∪ F₂) (fun p => p.1)
  have hzero : ∀ t : spfSectionSubring A (spfBasicOpen A f),
      t.1 I = 0 → θ₁ t = 0 ∧ θ₂ t = 0 := fun t ht => by
    have hp : ∀ p ∈ F₁ ∪ F₂, spfProjRes p t = 0 := fun p hp => by
      have htp : t.1 p.1 = 0 := by
        rw [← t.2 (hI p hp), ht, map_zero]
      change ((Spec (CommRingCat.of (A.obj.carrier ⧸ p.1.1))).presheaf.map
        (homOfLE p.2.2.2).op).hom (t.1 p.1) = 0
      rw [htp, map_zero]
    exact ⟨hF₁ t fun p hp1 => hp p (Finset.mem_union_left F₂ hp1),
      hF₂ t fun p hp2 => hp p (Finset.mem_union_right F₁ hp2)⟩
  have huf_unit : IsUnit (spfResRingHom A (le_top : spfBasicOpen A f ≤ ⊤)
      ((spfGlobalHom A).hom f) : spfSectionSubring A (spfBasicOpen A f)) :=
    spfGlobal_res_basicOpen_isUnit A f
  let uf : (spfSectionSubring A (spfBasicOpen A f))ˣ := huf_unit.unit
  have huf : (uf : spfSectionSubring A (spfBasicOpen A f)) =
      spfResRingHom A le_top ((spfGlobalHom A).hom f) := rfl
  let ufv : spfSectionSubring A (spfBasicOpen A f) := uf.val
  let ufiv : spfSectionSubring A (spfBasicOpen A f) := (uf⁻¹).val
  have huf_mul : ufv * ufiv = 1 := uf.val_inv
  have hθinv : θ₁ ufiv = θ₂ ufiv := by
    have hu1 : IsUnit (θ₂ ufv) := (spfGlobal_res_basicOpen_isUnit A f).map θ₂
    have hm1 : θ₁ ufv * θ₁ ufiv = 1 :=
      (map_mul θ₁ ufv ufiv).symm.trans ((congrArg θ₁ huf_mul).trans (map_one θ₁))
    have hm2 : θ₂ ufv * θ₂ ufiv = 1 :=
      (map_mul θ₂ ufv ufiv).symm.trans ((congrArg θ₂ huf_mul).trans (map_one θ₂))
    exact hu1.mul_left_cancel
      (((congrArg (· * θ₁ ufiv) (hA f).symm).trans hm1).trans hm2.symm)
  ext s
  let fI := Ideal.Quotient.mk I.1 f
  let eI := specBasicOpenLocIso (A.obj.carrier ⧸ I.1) fI
  obtain ⟨a, k, hdiffI⟩ := spfBasicOpen_approx I f uf huf s
  let s' : spfSectionSubring A (spfBasicOpen A f) := spfGlobalToBasic A f a * ufiv ^ k
  obtain ⟨hd1, hd2⟩ := hzero (s - s') hdiffI
  have h1 : θ₁ s = θ₁ (spfGlobalToBasic A f a) * (θ₁ ufiv) ^ k :=
    (sub_eq_zero.mp ((map_sub θ₁ s s').symm.trans hd1)).trans
      ((map_mul θ₁ _ _).trans (congrArg _ (map_pow θ₁ ufiv k)))
  have h2 : θ₂ s = θ₂ (spfGlobalToBasic A f a) * (θ₂ ufiv) ^ k :=
    (sub_eq_zero.mp ((map_sub θ₂ s s').symm.trans hd2)).trans
      ((map_mul θ₂ _ _).trans (congrArg _ (map_pow θ₂ ufiv k)))
  exact h1.trans ((congrArg₂ (· * ·) (hA a) (congrArg (· ^ k) hθinv)).trans h2.symm)

private lemma spfGlobal_germ_isUnit_iff {A : AdmissibleRing.{u}}
    (x : spfCarrier A) (a : A.obj.carrier) :
    IsUnit ((TopCat.Presheaf.germ (spfPresheaf A ⋙ forgetTop) ⊤ x trivial).hom
      ((spfGlobalHom A).hom a)) ↔ a ∉ x.1.asIdeal := by
  obtain ⟨I₀⟩ := defIdeal_nonempty A
  obtain ⟨q₀, hq₀⟩ := (quotToSpf_bijective I₀).2 x
  rw [spfStalk_isUnit_iff I₀ hq₀,
    spfStalkEval_germ I₀ hq₀ ⊤ trivial ((spfGlobalHom A).hom a)]
  let R₀ := A.obj.carrier ⧸ I₀.1
  let X₀ := Spec (CommRingCat.of R₀)
  let a₀ : R₀ := Ideal.Quotient.mk I₀.1 a
  have hmem : a ∈ x.1.asIdeal ↔ a₀ ∈ q₀.asIdeal := by
    rw [← hq₀]; rfl
  rw [hmem]
  refine ⟨fun hu ha₀ => ?_, fun hna₀ => ?_⟩
  · obtain ⟨u, hu'⟩ := hu
    obtain ⟨V, hqV, t, ht⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := CommRingCat.{u}) X₀.presheaf
        (↑u⁻¹ : X₀.presheaf.stalk q₀)
    have hg : (X₀.presheaf.germ V q₀ hqV).hom
        ((X₀.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom
          (((spfGlobalHom A).hom a).1 I₀) * t) =
        (X₀.presheaf.germ V q₀ hqV).hom 1 := by
      have hgr := commRing_germ_res X₀.presheaf (le_top : V ≤ spfQuotOpen I₀ ⊤) q₀ hqV
        (((spfGlobalHom A).hom a).1 I₀)
      exact (map_mul _ _ _).trans
        ((congrArg₂ (· * ·) hgr ht).trans ((congrArg (· * _) hu'.symm).trans
          (u.val_inv.trans (map_one _).symm)))
    obtain ⟨W, hqW, iWV, _, hW1⟩ := TopCat.Presheaf.germ_eq X₀.presheaf q₀ hqV hqV _ 1 hg
    obtain ⟨_, ⟨b, rfl⟩, hqB, hBW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hqW
    have hb : b ∉ q₀.asIdeal := hqB
    let bo : X₀.Opens := PrimeSpectrum.basicOpen b
    let eB := specBasicOpenLocIso R₀ b
    have hunit : IsUnit (algebraMap R₀ (Localization.Away b) a₀) := by
      have heq : algebraMap R₀ (Localization.Away b) a₀ =
          eB.hom.hom ((X₀.presheaf.map (homOfLE (le_top : bo ≤ ⊤)).op).hom
            (((spfGlobalHom A).hom a).1 I₀)) :=
        (ConcreteCategory.congr_hom (specBasicOpenLocIso_algebraMap R₀ b) a₀).symm
      rw [heq]
      refine (IsUnit.of_mul_eq_one
        ((X₀.presheaf.map (homOfLE (hBW.trans (leOfHom iWV))).op).hom t) ?_).map eB.hom.hom
      have h1 := congrArg (X₀.presheaf.map (homOfLE hBW).op).hom hW1
      have h1' : ((X₀.presheaf.map iWV.op ≫ X₀.presheaf.map (homOfLE hBW).op).hom)
          ((X₀.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom
            (((spfGlobalHom A).hom a).1 I₀) * t) =
          ((X₀.presheaf.map iWV.op ≫ X₀.presheaf.map (homOfLE hBW).op).hom) 1 := h1
      rw [map_mul, map_one] at h1'
      have hBW' : bo ≤ W := hBW
      have hc1 : X₀.presheaf.map (homOfLE (le_top : V ≤ spfQuotOpen I₀ ⊤)).op ≫
          X₀.presheaf.map iWV.op ≫ X₀.presheaf.map (homOfLE hBW').op =
          X₀.presheaf.map (homOfLE (le_top : bo ≤ spfQuotOpen I₀ ⊤)).op :=
        presheaf_map_comp₃ X₀.presheaf _ _ _ _
      have hc2 : X₀.presheaf.map iWV.op ≫ X₀.presheaf.map (homOfLE hBW').op =
          X₀.presheaf.map (homOfLE (hBW'.trans (leOfHom iWV))).op :=
        presheaf_map_comp₂ X₀.presheaf _ _ _
      exact (congrArg₂ (· * ·)
        (ConcreteCategory.congr_hom hc1 (((spfGlobalHom A).hom a).1 I₀)).symm
        (ConcreteCategory.congr_hom hc2 t).symm).trans h1'
    obtain ⟨v, hv⟩ := hunit
    obtain ⟨⟨r, s⟩, hrs⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers b) (↑v⁻¹ : Localization.Away b)
    obtain ⟨k, hk⟩ := s.2
    have hmul1 : algebraMap R₀ (Localization.Away b) (a₀ * r) =
        algebraMap R₀ (Localization.Away b) s.1 := by
      have hrs' : IsLocalization.mk' (Localization.Away b) r s = (↑v⁻¹ : Localization.Away b) :=
        hrs
      have h1 : algebraMap R₀ (Localization.Away b) a₀ *
          IsLocalization.mk' (Localization.Away b) r s = 1 := by
        rw [hrs', ← hv, Units.mul_inv]
      have h2 := congrArg (· * algebraMap R₀ (Localization.Away b) s.1) h1
      rw [one_mul, mul_assoc, IsLocalization.mk'_spec, ← map_mul] at h2
      exact h2
    have h0 : algebraMap R₀ (Localization.Away b) (a₀ * r - s.1) = 0 := by
      rw [map_sub, hmul1, sub_self]
    obtain ⟨s', hs'⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers b) (Localization.Away b) _).mp h0
    obtain ⟨m, hm⟩ := s'.2
    have hpow : b ^ (m + k) = a₀ * (b ^ m * r) := by
      have heq : b ^ m * (a₀ * r - b ^ k) = 0 := by
        have h1 : s'.1 = b ^ m := hm.symm
        have h2 : s.1 = b ^ k := hk.symm
        rwa [h1, h2] at hs'
      have hsub := eq_of_sub_eq_zero (by rw [mul_sub] at heq; exact heq)
      rw [pow_add]; exact hsub.symm.trans (by ring)
    have hbm : b ^ (m + k) ∈ q₀.asIdeal := by
      rw [hpow]; exact q₀.asIdeal.mul_mem_right _ ha₀
    exact hb (q₀.isPrime.mem_of_pow_mem (m + k) hbm)
  · let bo : X₀.Opens := PrimeSpectrum.basicOpen a₀
    have hqbo : q₀ ∈ bo := hna₀
    let eA := specBasicOpenLocIso R₀ a₀
    have hu : IsUnit ((X₀.presheaf.map (homOfLE (le_top : bo ≤ ⊤)).op).hom
        (((spfGlobalHom A).hom a).1 I₀)) := by
      have h1 : eA.hom.hom ((X₀.presheaf.map (homOfLE (le_top : bo ≤ ⊤)).op).hom
          (((spfGlobalHom A).hom a).1 I₀)) =
          algebraMap R₀ (Localization.Away a₀) a₀ :=
        ConcreteCategory.congr_hom (specBasicOpenLocIso_algebraMap R₀ a₀) a₀
      have h2 : (X₀.presheaf.map (homOfLE (le_top : bo ≤ ⊤)).op).hom
          (((spfGlobalHom A).hom a).1 I₀) =
          eA.inv.hom (algebraMap R₀ (Localization.Away a₀) a₀) :=
        (ConcreteCategory.congr_hom eA.hom_inv_id
          ((X₀.presheaf.map (homOfLE (le_top : bo ≤ ⊤)).op).hom
            (((spfGlobalHom A).hom a).1 I₀))).symm.trans (congrArg eA.inv.hom h1)
      rw [h2]
      exact (IsLocalization.Away.algebraMap_isUnit a₀).map eA.inv.hom
    have hgr := commRing_germ_res X₀.presheaf (le_top : bo ≤ spfQuotOpen I₀ ⊤) q₀ hqbo
      (((spfGlobalHom A).hom a).1 I₀)
    exact hgr ▸ hu.map _

private lemma spfSection_ext_basicOpen {A : AdmissibleRing.{u}}
    (U : Opens (spfCarrier A)) (s₁ s₂ : spfSectionSubring A U)
    (h : ∀ (f : A.obj.carrier) (hf : spfBasicOpen A f ≤ U),
      spfResRingHom A hf s₁ = spfResRingHom A hf s₂) :
    s₁ = s₂ := by
  refine Subtype.ext (funext fun I => ?_)
  refine scheme_section_ext (spfQuotOpen I U) (s₁.1 I) (s₂.1 I) fun q hq => ?_
  obtain ⟨_, ⟨b, rfl⟩, hqB, hBU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hq
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hf : spfBasicOpen A f ≤ U := (spfBasicOpen_le_iff I f U).mpr hBU
  exact ⟨PrimeSpectrum.basicOpen (Ideal.Quotient.mk I.1 f), hBU, hqB,
    congrArg (fun z => z.1 I) (h f hf)⟩

/-- EGA I, Prop. 10.2.2: any morphism `g : spfTLRS B ⟶ spfTLRS A` equals `spfMapHom φ`
for the unique `φ : A ⟶ B` induced on global sections. -/
private lemma spfHom_eq_spfMapHom {A B : AdmissibleRing.{u}} (g : spfTLRS B ⟶ spfTLRS A) :
    g = spfMapHom (ObjectProperty.homMk
      (spfGlobalHom A ≫ g.appTop ⊤ ≫ (spfGlobalIso B).inv) : A ⟶ B) := by
  let φ : A ⟶ B := ObjectProperty.homMk (spfGlobalHom A ≫ g.appTop ⊤ ≫ (spfGlobalIso B).inv)
  have hglob : ∀ a : A.obj.carrier,
      (g.appTop ⊤).hom ((spfGlobalHom A).hom a) = (spfGlobalHom B).hom (φ.hom.hom a) := fun a => by
    have hmor : (spfGlobalHom A ≫ g.appTop ⊤) ≫
        ((spfGlobalIso B).inv ≫ (spfGlobalIso B).hom) = spfGlobalHom A ≫ g.appTop ⊤ :=
      (congrArg (_ ≫ ·) (spfGlobalIso B).inv_hom_id).trans (Category.comp_id _)
    exact (topHom_congr hmor a).symm
  have hbase : g.toLRSHom.base = spfMapBase φ := by
    ext y : 1
    apply Subtype.ext; apply PrimeSpectrum.ext; ext a
    have hnot : a ∉ (g.toLRSHom.base y).1.asIdeal ↔ a ∉ (spfMapBase φ y).1.asIdeal := by
      rw [← spfGlobal_germ_isUnit_iff (g.toLRSHom.base y) a]
      change IsUnit ((TopCat.Presheaf.germ (spfPresheaf A ⋙ forgetTop) ⊤
        (g.toLRSHom.base y) trivial).hom ((spfGlobalHom A).hom a)) ↔
        φ.hom.hom a ∉ y.1.asIdeal
      rw [← spfGlobal_germ_isUnit_iff y (φ.hom.hom a), ← hglob a]
      have hsg := presheaf_map_push_germ g.toLRSHom.base (spfPresheaf A ⋙ forgetTop)
        (spfPresheaf B ⋙ forgetTop) g.toLRSHom.c ⊤ y trivial ((spfGlobalHom A).hom a)
      exact ⟨fun hu => hsg ▸ hu.map _,
        fun hu => isLocal_of_eq _ (g.toLRSHom.prop y) hsg hu⟩
    exact not_iff_not.mp hnot
  have happ_eq : ∀ (U : Opens (spfCarrier A)) (s : spfSectionSubring A U),
      spfResRingHom B (le_of_eq (congrArg (fun k => (Opens.map k).obj U) hbase.symm))
        ((g.appTop U).hom s) =
        (((spfMapHom φ).appTop U).hom s :
          spfSectionSubring B ((Opens.map (spfMapBase φ)).obj U)) := by
    have hbasic : ∀ (f : A.obj.carrier) (s : spfSectionSubring A (spfBasicOpen A f)),
        spfResRingHom B
          (le_of_eq (congrArg (fun k => (Opens.map k).obj (spfBasicOpen A f)) hbase.symm))
          ((g.appTop (spfBasicOpen A f)).hom s) =
          (((spfMapHom φ).appTop (spfBasicOpen A f)).hom s :
            spfSectionSubring B ((Opens.map (spfMapBase φ)).obj (spfBasicOpen A f))) := by
      intro f
      let Uf := spfBasicOpen A f
      let hle : (Opens.map (spfMapBase φ)).obj Uf ≤ (Opens.map g.toLRSHom.base).obj Uf :=
        le_of_eq (congrArg (fun k => (Opens.map k).obj Uf) hbase.symm)
      let β₁ : (spfPresheaf A).obj (op Uf) ⟶
          (spfPresheaf B).obj (op ((Opens.map (spfMapBase φ)).obj Uf)) :=
        g.appTop Uf ≫ (spfPresheaf B).map (homOfLE hle).op
      let β₂ : (spfPresheaf A).obj (op Uf) ⟶
          (spfPresheaf B).obj (op ((Opens.map (spfMapBase φ)).obj Uf)) :=
        (spfMapHom φ).appTop Uf
      have hβA : ∀ a : A.obj.carrier,
          β₁.hom (spfResRingHom A le_top ((spfGlobalHom A).hom a)) =
            β₂.hom (spfResRingHom A le_top ((spfGlobalHom A).hom a)) := fun a => by
        have h1 : β₁.hom (spfResRingHom A le_top ((spfGlobalHom A).hom a)) =
            spfResRingHom B le_top ((g.appTop ⊤).hom ((spfGlobalHom A).hom a)) := by
          have htop_g : (Opens.map g.toLRSHom.base).obj Uf ≤
              (Opens.map g.toLRSHom.base).obj ⊤ := fun _ _ => trivial
          have hn : (g.appTop Uf).hom (spfResRingHom A le_top ((spfGlobalHom A).hom a)) =
              spfResRingHom B htop_g ((g.appTop ⊤).hom ((spfGlobalHom A).hom a)) :=
            ConcreteCategory.congr_hom
              (g.toLRSHom.c.naturality (homOfLE (le_top : Uf ≤ ⊤)).op) ((spfGlobalHom A).hom a)
          have hrc : spfResRingHom B hle
              (spfResRingHom B htop_g ((g.appTop ⊤).hom ((spfGlobalHom A).hom a))) =
              spfResRingHom B le_top ((g.appTop ⊤).hom ((spfGlobalHom A).hom a)) :=
            Subtype.ext (funext fun J =>
              ConcreteCategory.congr_hom
                ((Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.map_comp
                  (homOfLE (fun _ h => htop_g h)).op (homOfLE (fun _ h => hle h)).op).symm
                (((g.appTop ⊤).hom ((spfGlobalHom A).hom a)).1 J))
          exact (congrArg (spfResRingHom B hle) hn).trans hrc
        have h2 : β₂.hom (spfResRingHom A le_top ((spfGlobalHom A).hom a)) =
            spfResRingHom B le_top (((spfMapHom φ).appTop ⊤).hom ((spfGlobalHom A).hom a)) :=
          spfMapHom_app_nat φ (le_top : Uf ≤ ⊤) ((spfGlobalHom A).hom a)
        rw [h1, h2, hglob a]
        exact congrArg (spfResRingHom B le_top) (topHom_congr (spfMapHom_global φ).symm a)
      intro s
      refine Subtype.ext (funext fun J => ?_)
      let WJ := spfQuotOpen J ((Opens.map (spfMapBase φ)).obj Uf)
      refine scheme_section_ext WJ ((β₁.hom s).1 J) ((β₂.hom s).1 J) fun q hq => ?_
      obtain ⟨_, ⟨b, rfl⟩, hqB, hBW⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hq
      let p : SpfBasisIdx B ((Opens.map (spfMapBase φ)).obj Uf) :=
        ⟨J, ⟨PrimeSpectrum.basicOpen b, PrimeSpectrum.isCompact_basicOpen b, hBW⟩⟩
      have hθ := spfBasicOpen_hom_eq f ((spfProjRes p).comp β₁.hom)
        ((spfProjRes p).comp β₂.hom)
        (spfSection_ker_finset _ ((inducedTopCommRing_continuous_iff
          (R := (spfPresheaf A).obj (op Uf)) (φ := spfProjRes) β₁.hom).mp β₁.continuous_hom p))
        (spfSection_ker_finset _ ((inducedTopCommRing_continuous_iff
          (R := (spfPresheaf A).obj (op Uf)) (φ := spfProjRes) β₂.hom).mp β₂.continuous_hom p))
        (fun a => congrArg (spfProjRes p) (hβA a))
      exact ⟨PrimeSpectrum.basicOpen b, hBW, hqB, RingHom.congr_fun hθ s⟩
    intro U s
    let hleU : (Opens.map (spfMapBase φ)).obj U ≤ (Opens.map g.toLRSHom.base).obj U :=
      le_of_eq (congrArg (fun k => (Opens.map k).obj U) hbase.symm)
    refine spfSection_ext_basicOpen ((Opens.map (spfMapBase φ)).obj U) _ _ fun b hb => ?_
    refine Subtype.ext (funext fun J => ?_)
    refine scheme_section_ext (spfQuotOpen J (spfBasicOpen B b)) _ _ fun q hq => ?_
    have hφq : spfMapBase φ (quotToSpf J q) ∈ U := hb hq
    obtain ⟨I₀⟩ := defIdeal_nonempty A
    obtain ⟨qA, hqA⟩ := (quotToSpf_bijective I₀).2 (spfMapBase φ (quotToSpf J q))
    obtain ⟨_, ⟨a₀, rfl⟩, hqa₀, ha₀U⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens
        (show qA ∈ spfQuotOpen I₀ U from show quotToSpf I₀ qA ∈ U from hqA.symm ▸ hφq)
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a₀
    have hfU : spfBasicOpen A f ≤ U := (spfBasicOpen_le_iff I₀ f U).mpr ha₀U
    have hqUf : q ∈ spfQuotOpen J ((Opens.map (spfMapBase φ)).obj (spfBasicOpen A f)) :=
      show spfMapBase φ (quotToSpf J q) ∈ spfBasicOpen A f from hqA ▸ hqa₀
    let Vq := spfQuotOpen J (spfBasicOpen B b) ⊓
      spfQuotOpen J ((Opens.map (spfMapBase φ)).obj (spfBasicOpen A f))
    refine ⟨Vq, inf_le_left, ⟨hq, hqUf⟩, ?_⟩
    have hbf := hbasic f (spfResRingHom A hfU s)
    let hleUf : (Opens.map (spfMapBase φ)).obj (spfBasicOpen A f) ≤
        (Opens.map g.toLRSHom.base).obj (spfBasicOpen A f) :=
      le_of_eq (congrArg (fun k => (Opens.map k).obj (spfBasicOpen A f)) hbase.symm)
    have hlhs : ((Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.map
          (homOfLE (inf_le_left : Vq ≤ _)).op).hom
        ((spfResRingHom B hb (spfResRingHom B hleU ((g.appTop U).hom s))).1 J) =
        ((Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.map
          (homOfLE (inf_le_right : Vq ≤ _)).op).hom
        ((spfResRingHom B hleUf ((g.appTop (spfBasicOpen A f)).hom
          (spfResRingHom A hfU s))).1 J) := by
      have hn := ConcreteCategory.congr_hom (g.toLRSHom.c.naturality (homOfLE hfU).op) s
      have h1 : (g.appTop (spfBasicOpen A f)).hom (spfResRingHom A hfU s) =
          spfResRingHom B (fun _ h => hfU h) ((g.appTop U).hom s) := hn
      rw [h1]
      let XJ := Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))
      have hs1 : spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U) ≤
          spfQuotOpen J ((Opens.map g.toLRSHom.base).obj U) := fun _ h => hleU h
      have hs2 : spfQuotOpen J (spfBasicOpen B b) ≤
          spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U) := fun _ h => hb h
      have hs3 : spfQuotOpen J ((Opens.map g.toLRSHom.base).obj (spfBasicOpen A f)) ≤
          spfQuotOpen J ((Opens.map g.toLRSHom.base).obj U) := fun _ h => hfU h
      have hs4 : spfQuotOpen J ((Opens.map (spfMapBase φ)).obj (spfBasicOpen A f)) ≤
          spfQuotOpen J ((Opens.map g.toLRSHom.base).obj (spfBasicOpen A f)) := fun _ h => hleUf h
      have hVtop : Vq ≤ spfQuotOpen J ((Opens.map g.toLRSHom.base).obj U) :=
        fun _ h => hs1 (hs2 h.1)
      have hmc : XJ.presheaf.map (homOfLE hs1).op ≫
          XJ.presheaf.map (homOfLE hs2).op ≫
          XJ.presheaf.map (homOfLE (inf_le_left : Vq ≤ _)).op =
          XJ.presheaf.map (homOfLE hs3).op ≫
            XJ.presheaf.map (homOfLE hs4).op ≫
            XJ.presheaf.map (homOfLE (inf_le_right : Vq ≤ _)).op :=
        (presheaf_map_comp₃ XJ.presheaf _ _ _ (homOfLE hVtop).op).trans
          (presheaf_map_comp₃ XJ.presheaf _ _ _ (homOfLE hVtop).op).symm
      exact ConcreteCategory.congr_hom hmc (((g.appTop U).hom s).1 J)
    have hrhs : ((Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.map
          (homOfLE (inf_le_left : Vq ≤ _)).op).hom
        ((spfResRingHom B hb (((spfMapHom φ).appTop U).hom s)).1 J) =
        ((Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))).presheaf.map
          (homOfLE (inf_le_right : Vq ≤ _)).op).hom
        ((((spfMapHom φ).appTop (spfBasicOpen A f)).hom (spfResRingHom A hfU s)).1 J) := by
      have hn : ((spfMapHom φ).appTop (spfBasicOpen A f)).hom (spfResRingHom A hfU s) =
          spfResRingHom B (fun _ h => hfU h) (((spfMapHom φ).appTop U).hom s) :=
        spfMapHom_app_nat φ hfU s
      rw [hn]
      let XJ := Spec (CommRingCat.of (B.obj.carrier ⧸ J.1))
      have ht1 : spfQuotOpen J (spfBasicOpen B b) ≤
          spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U) := fun _ h => hb h
      have ht2 : spfQuotOpen J ((Opens.map (spfMapBase φ)).obj (spfBasicOpen A f)) ≤
          spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U) := fun _ h => hfU h
      have hVU : Vq ≤ spfQuotOpen J ((Opens.map (spfMapBase φ)).obj U) := fun _ h => ht1 h.1
      have hmc : XJ.presheaf.map (homOfLE ht1).op ≫
          XJ.presheaf.map (homOfLE (inf_le_left : Vq ≤ _)).op =
          XJ.presheaf.map (homOfLE ht2).op ≫
            XJ.presheaf.map (homOfLE (inf_le_right : Vq ≤ _)).op :=
        (presheaf_map_comp₂ XJ.presheaf _ _ (homOfLE hVU).op).trans
          (presheaf_map_comp₂ XJ.presheaf _ _ (homOfLE hVU).op).symm
      exact ConcreteCategory.congr_hom hmc ((((spfMapHom φ).appTop U).hom s).1 J)
    exact hlhs.trans ((congrArg _ (congrArg (fun z => z.1 J) hbf)).trans hrhs.symm)
  exact tlrs_hom_ext hbase happ_eq

/-! #### Open-immersion helpers and chart gluing for `SpfAdjunction` -/

private def immImg {W X : TopLocallyRingedSpace.{u}} (j : W ⟶ X)
    (hj : TopLocallyRingedSpace.IsOpenImmersion j) (V : Opens W.carrier) : Opens X.carrier :=
  ⟨j.toLRSHom.base '' (V : Set W.carrier), hj.1.isOpenMap _ V.isOpen⟩

private def immRange {W X : TopLocallyRingedSpace.{u}} (j : W ⟶ X)
    (hj : TopLocallyRingedSpace.IsOpenImmersion j) : Opens X.carrier :=
  ⟨Set.range j.toLRSHom.base, hj.1.isOpenMap.isOpen_range⟩

private lemma immImg_preimage {W X : TopLocallyRingedSpace.{u}} (j : W ⟶ X)
    (hj : TopLocallyRingedSpace.IsOpenImmersion j) {U : Opens X.carrier}
    (hU : U ≤ immRange j hj) :
    immImg j hj ((Opens.map j.toLRSHom.base).obj U) = U := by
  ext x
  refine ⟨fun ⟨w, hw, hwx⟩ => hwx ▸ hw, fun hx => ?_⟩
  obtain ⟨w, rfl⟩ := hU hx
  exact ⟨w, hx, rfl⟩

private noncomputable def immIso {W X : TopLocallyRingedSpace.{u}} (j : W ⟶ X)
    (hj : TopLocallyRingedSpace.IsOpenImmersion j) (V : Opens W.carrier) :
    X.presheaf.obj (op (immImg j hj V)) ≅ W.presheaf.obj (op V) :=
  @asIso _ _ _ _
    (j.appTop (immImg j hj V) ≫
      W.presheaf.map (homOfLE (fun y hy => ⟨y, hy, rfl⟩)).op)
    (hj.2 V)

private lemma immIso_appTop {W X : TopLocallyRingedSpace.{u}} (j : W ⟶ X)
    (hj : TopLocallyRingedSpace.IsOpenImmersion j) (U : Opens X.carrier)
    (V : Opens W.carrier) (hVU : immImg j hj V ≤ U) :
    X.presheaf.map (homOfLE hVU).op ≫ (immIso j hj V).hom =
      j.appTop U ≫ W.presheaf.map (homOfLE (fun y hy => hVU ⟨y, hy, rfl⟩)).op := by
  apply topCommRingHom_ext
  have hcat : (X.toLRS.presheaf.map (homOfLE hVU).op ≫
      j.toLRSHom.c.app (op (immImg j hj V))) ≫
      W.toLRS.presheaf.map (homOfLE (fun y hy => ⟨y, hy, rfl⟩)).op =
      j.toLRSHom.c.app (op U) ≫
        W.toLRS.presheaf.map (homOfLE (fun y hy => hVU ⟨y, hy, rfl⟩)).op := by
    exact ((congrArg (· ≫ _) (j.toLRSHom.c.naturality (homOfLE hVU).op)).trans
      (Category.assoc _ _ _)).trans
      (congrArg _ ((W.toLRS.presheaf.map_comp _ _).symm.trans
        (congrArg W.toLRS.presheaf.map (Subsingleton.elim _ _))))
  exact CommRingCat.hom_ext_iff.mp hcat

private lemma imm_comp_eq {W X Y : TopLocallyRingedSpace.{u}} (j : W ⟶ X)
    (hj : TopLocallyRingedSpace.IsOpenImmersion j) (g : X ⟶ Y)
    (U : Opens Y.carrier) (U₀ : Opens X.carrier)
    (hU₀ : U₀ ≤ (Opens.map g.toLRSHom.base).obj U) (hUr : U₀ ≤ immRange j hj) :
    g.appTop U ≫ X.presheaf.map (homOfLE hU₀).op =
      (j ≫ g).appTop U ≫
        W.presheaf.map (homOfLE (fun _ hw => hU₀ hw :
          (Opens.map j.toLRSHom.base).obj U₀ ≤
            (Opens.map (j ≫ g).toLRSHom.base).obj U)).op ≫
        (immIso j hj ((Opens.map j.toLRSHom.base).obj U₀)).inv ≫
        X.presheaf.map (homOfLE (le_of_eq (immImg_preimage j hj hUr).symm)).op := by
  let V := (Opens.map j.toLRSHom.base).obj U₀
  have hVU : immImg j hj V ≤ (Opens.map g.toLRSHom.base).obj U :=
    (le_of_eq (immImg_preimage j hj hUr)).trans hU₀
  have heq : (g.appTop U ≫ X.presheaf.map (homOfLE hU₀).op) ≫
      X.presheaf.map (homOfLE (le_of_eq (immImg_preimage j hj hUr))).op ≫
      (immIso j hj V).hom =
      (j ≫ g).appTop U ≫ W.presheaf.map (homOfLE (fun w hw => hU₀ hw)).op := by
    rw [Category.assoc, ← Category.assoc (X.presheaf.map (homOfLE hU₀).op),
      ← X.presheaf.map_comp,
      show (homOfLE hU₀).op ≫ (homOfLE (le_of_eq (immImg_preimage j hj hUr))).op =
        (homOfLE hVU).op from Subsingleton.elim _ _,
      immIso_appTop j hj ((Opens.map g.toLRSHom.base).obj U) V hVU]
    rfl
  have heq2 := congrArg (· ≫ (immIso j hj V).inv ≫
    X.presheaf.map (homOfLE (le_of_eq (immImg_preimage j hj hUr).symm)).op) heq
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, ← X.presheaf.map_comp,
    show (homOfLE (le_of_eq (immImg_preimage j hj hUr))).op ≫
      (homOfLE (le_of_eq (immImg_preimage j hj hUr).symm)).op = 𝟙 (op U₀) from
      Subsingleton.elim _ _,
    X.presheaf.map_id, Category.comp_id] using heq2

private lemma tlrs_section_ext {X : TopLocallyRingedSpace.{u}} (U : Opens X.carrier)
    (s₁ s₂ : (X.presheaf.obj (op U)).carrier)
    (h : ∀ x ∈ U, ∃ (V : Opens X.carrier) (hle : V ≤ U), x ∈ V ∧
      (X.presheaf.map (homOfLE hle).op).hom s₁ = (X.presheaf.map (homOfLE hle).op).hom s₂) :
    s₁ = s₂ :=
  presheaf_section_ext X.isRingSheaf U s₁ s₂ h

private structure AffineChart (X : TopLocallyRingedSpace.{u}) where
  ring : AdmissibleRing.{u}
  mor : spfTLRS ring ⟶ X
  isOpen : TopLocallyRingedSpace.IsOpenImmersion mor

private noncomputable def chartAt (X : FormalScheme.{u}) (x : X.obj.carrier) :
    {C : AffineChart X.obj // x ∈ Set.range C.mor.toLRSHom.base} :=
  let h := Classical.indefiniteDescription _ (X.property x)
  let h2 := Classical.indefiniteDescription _ h.2
  let h3 := Classical.indefiniteDescription _ h2.2
  let h4 := Classical.indefiniteDescription _ h3.2
  let h5 := Classical.indefiniteDescription _ h4.2
  ⟨⟨h.1, h5.1, h5.2.1⟩, h5.2.2⟩

private noncomputable def chartRingHom {X : TopLocallyRingedSpace.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.presheaf.obj (op ⊤)) (C : AffineChart X) : A ⟶ C.ring :=
  ObjectProperty.homMk (ψ ≫ C.mor.appTop ⊤ ≫ (spfGlobalIso C.ring).inv)

private noncomputable def adjPrime {X : TopLocallyRingedSpace.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.presheaf.obj (op ⊤)) (x : X.carrier) : PrimeSpectrum A.obj.carrier :=
  let g : A.obj.carrier →+* X.toLRS.presheaf.stalk x :=
    (X.toLRS.presheaf.germ ⊤ x trivial).hom.comp ψ.hom
  let _ : IsLocalRing (X.toLRS.presheaf.stalk x) := X.isLocal x
  ⟨Ideal.comap g (IsLocalRing.maximalIdeal (X.toLRS.presheaf.stalk x)),
    Ideal.IsPrime.comap g⟩

private lemma adjPrime_chart_eq {X : TopLocallyRingedSpace.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.presheaf.obj (op ⊤)) (C : AffineChart X) (w : spfCarrier C.ring) :
    adjPrime ψ (C.mor.toLRSHom.base w) = (spfMapBase (chartRingHom ψ C) w).1 := by
  apply PrimeSpectrum.ext; ext a
  let x := C.mor.toLRSHom.base w
  let _ : IsLocalRing (X.toLRS.presheaf.stalk x) := X.isLocal x
  change (X.toLRS.presheaf.germ ⊤ x trivial).hom (ψ.hom a) ∈
      IsLocalRing.maximalIdeal (X.toLRS.presheaf.stalk x) ↔
    (chartRingHom ψ C).hom.hom a ∈ w.1.asIdeal
  rw [IsLocalRing.mem_maximalIdeal]
  apply not_iff_not.mp
  rw [mem_nonunits_iff, not_not, ← spfGlobal_germ_isUnit_iff w ((chartRingHom ψ C).hom.hom a)]
  have hglob : (spfGlobalHom C.ring).hom ((chartRingHom ψ C).hom.hom a) =
      (C.mor.appTop ⊤).hom (ψ.hom a) := by
    have hmor : (ψ ≫ C.mor.appTop ⊤) ≫ ((spfGlobalIso C.ring).inv ≫ (spfGlobalIso C.ring).hom) =
        ψ ≫ C.mor.appTop ⊤ :=
      (congrArg (_ ≫ ·) (spfGlobalIso C.ring).inv_hom_id).trans (Category.comp_id _)
    exact topHom_congr hmor a
  rw [hglob]
  have hsg := presheaf_map_push_germ C.mor.toLRSHom.base X.toLRS.presheaf
    (spfPresheaf C.ring ⋙ forgetTop) C.mor.toLRSHom.c ⊤ w trivial (ψ.hom a)
  exact ⟨fun hu => hsg ▸ hu.map _,
    fun hu => isLocal_of_eq _ (C.mor.toLRSHom.prop w) hsg hu⟩

private lemma adjPrime_isOpen {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (x : X.obj.carrier) :
    IsOpen ((adjPrime ψ x).asIdeal : Set A.obj.carrier) := by
  obtain ⟨C, w, rfl⟩ := chartAt X x
  rw [adjPrime_chart_eq ψ C w]
  exact (spfMapBase (chartRingHom ψ C) w).2

private noncomputable def adjBase {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) : X.obj.carrier ⟶ spfCarrier A :=
  TopCat.ofHom
    { toFun := fun x => ⟨adjPrime ψ x, adjPrime_isOpen ψ x⟩
      continuous_toFun := by
        rw [continuous_def]
        intro U hU
        rw [isOpen_iff_forall_mem_open]
        intro x hx
        obtain ⟨C, w, rfl⟩ := chartAt X x
        let V : Set (spfCarrier C.ring) := (spfMapBase (chartRingHom ψ C)) ⁻¹' U
        have hVo : IsOpen V :=
          (spfMapBase (chartRingHom ψ C)).hom.continuous_toFun.isOpen_preimage U hU
        have hwV : w ∈ V := by
          change spfMapBase (chartRingHom ψ C) w ∈ U
          have heq : (⟨adjPrime ψ (C.mor.toLRSHom.base w),
              adjPrime_isOpen ψ (C.mor.toLRSHom.base w)⟩ : spfCarrier A) =
              spfMapBase (chartRingHom ψ C) w := Subtype.ext (adjPrime_chart_eq ψ C w)
          exact heq ▸ hx
        refine ⟨C.mor.toLRSHom.base '' V, ?_, C.isOpen.1.isOpenMap V hVo, ⟨w, hwV, rfl⟩⟩
        rintro _ ⟨w', hw', rfl⟩
        have heq : (⟨adjPrime ψ (C.mor.toLRSHom.base w'),
            adjPrime_isOpen ψ (C.mor.toLRSHom.base w')⟩ : spfCarrier A) =
            spfMapBase (chartRingHom ψ C) w' := Subtype.ext (adjPrime_chart_eq ψ C w')
        show (⟨adjPrime ψ (C.mor.toLRSHom.base w'),
          adjPrime_isOpen ψ (C.mor.toLRSHom.base w')⟩ : spfCarrier A) ∈ U
        rw [heq]; exact hw' }

private lemma adjBase_chart {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (C : AffineChart X.obj) :
    C.mor.toLRSHom.base ≫ adjBase ψ = spfMapBase (chartRingHom ψ C) := by
  ext w : 1
  exact Subtype.ext (adjPrime_chart_eq ψ C w)

private noncomputable def adjChartMor {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (C : AffineChart X.obj)
    (U : Opens (spfCarrier A)) (W : Opens X.obj.carrier)
    (hWU : W ≤ (Opens.map (adjBase ψ)).obj U) (hWC : W ≤ immRange C.mor C.isOpen) :
    (spfPresheaf A).obj (op U) ⟶ X.obj.presheaf.obj (op W) :=
  let V : Opens (spfCarrier C.ring) := (Opens.map C.mor.toLRSHom.base).obj W
  have hVU : V ≤ (Opens.map (spfMapHom (chartRingHom ψ C)).toLRSHom.base).obj U := fun w hw => by
    have h1 : adjBase ψ (C.mor.toLRSHom.base w) ∈ U := hWU hw
    rwa [show adjBase ψ (C.mor.toLRSHom.base w) = spfMapBase (chartRingHom ψ C) w from
      ConcreteCategory.congr_hom (adjBase_chart ψ C) w] at h1
  (spfMapHom (chartRingHom ψ C)).appTop U ≫
    (spfPresheaf C.ring).map (homOfLE hVU).op ≫
    (immIso C.mor C.isOpen V).inv ≫
    X.obj.presheaf.map (homOfLE (le_of_eq (immImg_preimage C.mor C.isOpen hWC).symm)).op

private lemma adjChartMor_res_W {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (C : AffineChart X.obj)
    (U : Opens (spfCarrier A)) {W₁ W₂ : Opens X.obj.carrier} (hW : W₂ ≤ W₁)
    (hWU : W₁ ≤ (Opens.map (adjBase ψ)).obj U) (hWC : W₁ ≤ immRange C.mor C.isOpen) :
    adjChartMor ψ C U W₁ hWU hWC ≫ X.obj.presheaf.map (homOfLE hW).op =
      adjChartMor ψ C U W₂ (hW.trans hWU) (hW.trans hWC) := by
  let V₁ := (Opens.map C.mor.toLRSHom.base).obj W₁
  let V₂ := (Opens.map C.mor.toLRSHom.base).obj W₂
  have hIm : immImg C.mor C.isOpen V₂ ≤ immImg C.mor C.isOpen V₁ :=
    fun _ ⟨w, hw, hwx⟩ => ⟨w, hW hw, hwx⟩
  have himg : X.obj.presheaf.map (homOfLE hIm).op ≫ (immIso C.mor C.isOpen V₂).hom =
      (immIso C.mor C.isOpen V₁).hom ≫
        (spfPresheaf C.ring).map (homOfLE (fun _ hw => hW hw : V₂ ≤ V₁)).op := by
    rw [immIso_appTop C.mor C.isOpen (immImg C.mor C.isOpen V₁) V₂ hIm]
    dsimp only [immIso, asIso_hom]
    have hsub1 : V₁ ≤ (Opens.map C.mor.toLRSHom.base).obj (immImg C.mor C.isOpen V₁) :=
      Set.subset_preimage_image C.mor.toLRSHom.base _
    have hmc : (spfPresheaf C.ring).map (homOfLE hsub1).op ≫
        (spfPresheaf C.ring).map (homOfLE (fun _ hw => hW hw : V₂ ≤ V₁)).op =
        (spfPresheaf C.ring).map (homOfLE (fun y hy => hIm ⟨y, hy, rfl⟩)).op :=
      ((spfPresheaf C.ring).map_comp _ _).symm.trans
        (congrArg (spfPresheaf C.ring).map (Subsingleton.elim _ _))
    exact ((Category.assoc _ _ _).trans (congrArg _ hmc)).symm
  let i₁ := immIso C.mor C.isOpen V₁
  let i₂ := immIso C.mor C.isOpen V₂
  let rV : (spfPresheaf C.ring).obj (op V₁) ⟶ (spfPresheaf C.ring).obj (op V₂) :=
    (spfPresheaf C.ring).map (homOfLE (fun _ hw => hW hw : V₂ ≤ V₁)).op
  have himg_inv : i₁.inv ≫ X.obj.presheaf.map (homOfLE hIm).op = rV ≫ i₂.inv := by
    have h1 : i₁.inv ≫ (X.obj.presheaf.map (homOfLE hIm).op ≫ i₂.hom) ≫ i₂.inv =
        i₁.inv ≫ (i₁.hom ≫ rV) ≫ i₂.inv :=
      congrArg (fun k => i₁.inv ≫ k ≫ i₂.inv) himg
    have hl : i₁.inv ≫ (X.obj.presheaf.map (homOfLE hIm).op ≫ i₂.hom) ≫ i₂.inv =
        i₁.inv ≫ X.obj.presheaf.map (homOfLE hIm).op :=
      congrArg (i₁.inv ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) i₂.hom_inv_id).trans (Category.comp_id _)))
    have hr : i₁.inv ≫ (i₁.hom ≫ rV) ≫ i₂.inv = rV ≫ i₂.inv :=
      (congrArg (i₁.inv ≫ ·) (Category.assoc _ _ _)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) i₁.inv_hom_id)).trans
          (Category.id_comp _))
    exact hl.symm.trans (h1.trans hr)
  let e₂ := X.obj.presheaf.map
    (homOfLE (le_of_eq (immImg_preimage C.mor C.isOpen (hW.trans hWC)).symm)).op
  have hW21 : W₂ ≤ immImg C.mor C.isOpen V₁ :=
    hW.trans (le_of_eq (immImg_preimage C.mor C.isOpen hWC).symm)
  have hres : X.obj.presheaf.map
        (homOfLE (le_of_eq (immImg_preimage C.mor C.isOpen hWC).symm)).op ≫
      X.obj.presheaf.map (homOfLE hW).op =
      X.obj.presheaf.map (homOfLE hIm).op ≫ e₂ :=
    (presheaf_map_comp₂ X.obj.presheaf _ _ (homOfLE hW21).op).trans
      (presheaf_map_comp₂ X.obj.presheaf _ _ (homOfLE hW21).op).symm
  have htail : i₁.inv ≫ (X.obj.presheaf.map
        (homOfLE (le_of_eq (immImg_preimage C.mor C.isOpen hWC).symm)).op ≫
      X.obj.presheaf.map (homOfLE hW).op) = rV ≫ (i₂.inv ≫ e₂) :=
    (congrArg (i₁.inv ≫ ·) hres).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₂) himg_inv)).trans
        (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (congrArg ((spfMapHom (chartRingHom ψ C)).appTop U ≫ ·) ?_)
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans htail))).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (i₂.inv ≫ e₂)) (presheaf_map_comp₂ (spfPresheaf C.ring) _ _ _)))

private lemma adjChartMor_res_U {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (C : AffineChart X.obj)
    {U₁ U₂ : Opens (spfCarrier A)} (hU : U₂ ≤ U₁) (W : Opens X.obj.carrier)
    (hWU : W ≤ (Opens.map (adjBase ψ)).obj U₂) (hWC : W ≤ immRange C.mor C.isOpen) :
    (spfPresheaf A).map (homOfLE hU).op ≫ adjChartMor ψ C U₂ W hWU hWC =
      adjChartMor ψ C U₁ W (hWU.trans fun _ h => hU h) hWC := by
  have hnat : (spfPresheaf A).map (homOfLE hU).op ≫
      (spfMapHom (chartRingHom ψ C)).appTop U₂ =
      (spfMapHom (chartRingHom ψ C)).appTop U₁ ≫
        (spfPresheaf C.ring).map (homOfLE (fun _ h => hU h)).op :=
    topCommRingHom_ext (RingHom.ext (spfMapHom_app_nat (chartRingHom ψ C) hU))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hnat)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg ((spfMapHom (chartRingHom ψ C)).appTop U₁ ≫ ·) ?_)
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (presheaf_map_comp₂ (spfPresheaf C.ring) _ _ _)))

private lemma adjChartMor_global {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (C : AffineChart X.obj)
    (W : Opens X.obj.carrier) (hWC : W ≤ immRange C.mor C.isOpen) :
    spfGlobalHom A ≫ adjChartMor ψ C ⊤ W le_top hWC =
      ψ ≫ X.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
  let V : Opens (spfCarrier C.ring) := (Opens.map C.mor.toLRSHom.base).obj W
  have hcancel : spfGlobalHom A ≫ (spfMapHom (chartRingHom ψ C)).appTop ⊤ =
      ψ ≫ C.mor.appTop ⊤ :=
    (spfMapHom_global (chartRingHom ψ C)).trans ((Category.assoc _ _ _).trans
      (congrArg (ψ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (spfGlobalIso C.ring).inv_hom_id).trans (Category.comp_id _)))))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcancel)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) ?_)
  have hi := (immIso_appTop C.mor C.isOpen ⊤ V le_top).symm
  let iV := immIso C.mor C.isOpen V
  let eW := X.obj.presheaf.map (homOfLE (le_of_eq (immImg_preimage C.mor C.isOpen hWC).symm)).op
  have hmid : (X.obj.presheaf.map (homOfLE le_top).op ≫ iV.hom) ≫ (iV.inv ≫ eW) =
      X.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ eW) iV.hom_inv_id)).trans (Category.id_comp _))).trans
        (presheaf_map_comp₂ X.obj.presheaf _ _ _))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (iV.inv ≫ eW)) hi)).trans hmid

private lemma adjChartMor_eq {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (C₁ C₂ : AffineChart X.obj)
    (U : Opens (spfCarrier A)) (W : Opens X.obj.carrier)
    (hWU : W ≤ (Opens.map (adjBase ψ)).obj U)
    (hW₁ : W ≤ immRange C₁.mor C₁.isOpen) (hW₂ : W ≤ immRange C₂.mor C₂.isOpen) :
    adjChartMor ψ C₁ U W hWU hW₁ = adjChartMor ψ C₂ U W hWU hW₂ := by
  have hbasic : ∀ (f : A.obj.carrier) (W' : Opens X.obj.carrier)
      (hWf : W' ≤ (Opens.map (adjBase ψ)).obj (spfBasicOpen A f))
      (h₁ : W' ≤ immRange C₁.mor C₁.isOpen) (h₂ : W' ≤ immRange C₂.mor C₂.isOpen),
      adjChartMor ψ C₁ (spfBasicOpen A f) W' hWf h₁ =
        adjChartMor ψ C₂ (spfBasicOpen A f) W' hWf h₂ := by
    intro f W' hWf h₁ h₂
    let V₁ := (Opens.map C₁.mor.toLRSHom.base).obj W'
    let toV₁ : X.obj.presheaf.obj (op W') ⟶ (spfPresheaf C₁.ring).obj (op V₁) :=
      X.obj.presheaf.map (homOfLE (le_of_eq (immImg_preimage C₁.mor C₁.isOpen h₁))).op ≫
        (immIso C₁.mor C₁.isOpen V₁).hom
    let fromV₁ : (spfPresheaf C₁.ring).obj (op V₁) ⟶ X.obj.presheaf.obj (op W') :=
      (immIso C₁.mor C₁.isOpen V₁).inv ≫
        X.obj.presheaf.map (homOfLE (le_of_eq (immImg_preimage C₁.mor C₁.isOpen h₁).symm)).op
    have htoFrom : toV₁ ≫ fromV₁ = 𝟙 (X.obj.presheaf.obj (op W')) :=
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (immIso C₁.mor C₁.isOpen V₁).hom_inv_id)).trans
          (Category.id_comp _))).trans
          ((presheaf_map_comp₂ X.obj.presheaf _ _ (𝟙 (op W'))).trans
            (X.obj.presheaf.map_id (op W'))))
    let β₁ := adjChartMor ψ C₁ (spfBasicOpen A f) W' hWf h₁ ≫ toV₁
    let β₂ := adjChartMor ψ C₂ (spfBasicOpen A f) W' hWf h₂ ≫ toV₁
    suffices hβ : β₁ = β₂ by
      have hkill : ∀ m : (spfPresheaf A).obj (op (spfBasicOpen A f)) ⟶ X.obj.presheaf.obj (op W'),
          (m ≫ toV₁) ≫ fromV₁ = m := fun m =>
        (Category.assoc m toV₁ fromV₁).trans
          ((congrArg (m ≫ ·) htoFrom).trans (Category.comp_id m))
      exact (hkill _).symm.trans ((congrArg (· ≫ fromV₁) hβ).trans (hkill _))
    have hβA : ∀ a : A.obj.carrier,
        β₁.hom (spfResRingHom A le_top ((spfGlobalHom A).hom a)) =
          β₂.hom (spfResRingHom A le_top ((spfGlobalHom A).hom a)) := fun a => by
      have heq : (spfGlobalHom A ≫ (spfPresheaf A).map (homOfLE le_top).op) ≫ β₁ =
          (spfGlobalHom A ≫ (spfPresheaf A).map (homOfLE le_top).op) ≫ β₂ := by
        simp only [β₁, β₂, Category.assoc]
        rw [← Category.assoc ((spfPresheaf A).map _), adjChartMor_res_U,
          ← Category.assoc ((spfPresheaf A).map _), adjChartMor_res_U,
          ← Category.assoc (spfGlobalHom A), adjChartMor_global,
          ← Category.assoc (spfGlobalHom A), adjChartMor_global]
      exact topHom_congr heq a
    apply topCommRingHom_ext; ext s; refine Subtype.ext (funext fun J => ?_)
    refine scheme_section_ext (spfQuotOpen J V₁) ((β₁.hom s).1 J) ((β₂.hom s).1 J) fun q hq => ?_
    obtain ⟨_, ⟨b, rfl⟩, hqB, hBV⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hq
    let p : SpfBasisIdx C₁.ring V₁ :=
      ⟨J, ⟨PrimeSpectrum.basicOpen b, PrimeSpectrum.isCompact_basicOpen b, hBV⟩⟩
    have hθ := spfBasicOpen_hom_eq f ((spfProjRes p).comp β₁.hom) ((spfProjRes p).comp β₂.hom)
      (spfSection_ker_finset _ ((inducedTopCommRing_continuous_iff
        (R := (spfPresheaf A).obj (op (spfBasicOpen A f)))
        (φ := spfProjRes) β₁.hom).mp β₁.continuous_hom p))
      (spfSection_ker_finset _ ((inducedTopCommRing_continuous_iff
        (R := (spfPresheaf A).obj (op (spfBasicOpen A f)))
        (φ := spfProjRes) β₂.hom).mp β₂.continuous_hom p))
      (fun a => congrArg (spfProjRes p) (hβA a))
    exact ⟨PrimeSpectrum.basicOpen b, hBV, hqB, RingHom.congr_fun hθ s⟩
  apply topCommRingHom_ext; ext s
  refine tlrs_section_ext W _ _ fun z hz => ?_
  have hzU : adjBase ψ z ∈ U := hWU hz
  obtain ⟨I₀⟩ := defIdeal_nonempty A
  obtain ⟨q₀, hq₀⟩ := (quotToSpf_bijective I₀).2 (adjBase ψ z)
  obtain ⟨_, ⟨a₀, rfl⟩, hqa₀, ha₀U⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens
      (show q₀ ∈ spfQuotOpen I₀ U from show quotToSpf I₀ q₀ ∈ U from hq₀.symm ▸ hzU)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a₀
  have hfU : spfBasicOpen A f ≤ U := (spfBasicOpen_le_iff I₀ f U).mpr ha₀U
  let W' : Opens X.obj.carrier := W ⊓ (Opens.map (adjBase ψ)).obj (spfBasicOpen A f)
  have hzW' : z ∈ W' := ⟨hz, show adjBase ψ z ∈ spfBasicOpen A f from hq₀ ▸ hqa₀⟩
  refine ⟨W', inf_le_left, hzW', ?_⟩
  have hmor : adjChartMor ψ C₁ U W hWU hW₁ ≫
      X.obj.presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op =
      adjChartMor ψ C₂ U W hWU hW₂ ≫
        X.obj.presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op :=
    (adjChartMor_res_W ψ C₁ U (inf_le_left : W' ≤ W) hWU hW₁).trans
      ((adjChartMor_res_U ψ C₁ hfU W' inf_le_right (inf_le_left.trans hW₁)).symm.trans
        ((congrArg ((spfPresheaf A).map (homOfLE hfU).op ≫ ·)
          (hbasic f W' inf_le_right (inf_le_left.trans hW₁) (inf_le_left.trans hW₂))).trans
          ((adjChartMor_res_U ψ C₂ hfU W' inf_le_right (inf_le_left.trans hW₂)).trans
            (adjChartMor_res_W ψ C₂ U (inf_le_left : W' ≤ W) hWU hW₂).symm)))
  exact topHom_congr hmor s

private noncomputable def adjWcov {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (U : Opens (spfCarrier A))
    (x : X.obj.carrier) : Opens X.obj.carrier :=
  (Opens.map (adjBase ψ)).obj U ⊓
    immRange (chartAt X x).1.mor (chartAt X x).1.isOpen

private lemma adjWcov_iSup {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (U : Opens (spfCarrier A)) :
    iSup (adjWcov ψ U) = (Opens.map (adjBase ψ)).obj U :=
  le_antisymm (iSup_le fun _ => inf_le_left)
    (fun z hz => Opens.mem_iSup.mpr ⟨z, hz, (chartAt X z).2⟩)

private noncomputable def adjConeOf {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (U : Opens (spfCarrier A)) :
    Cone ((ObjectProperty.ι (fun V : Opens X.obj.carrier => ∃ x, V ≤ adjWcov ψ U x)).op ⋙
      X.obj.presheaf) where
  pt := (spfPresheaf A).obj (op U)
  π :=
    { app := fun j =>
        let ix := Classical.choose j.unop.property
        have hix : j.unop.obj ≤ adjWcov ψ U ix := Classical.choose_spec j.unop.property
        adjChartMor ψ (chartAt X ix).1 U j.unop.obj
          (hix.trans inf_le_left) (hix.trans inf_le_right)
      naturality := fun {j₁ j₂} f => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Functor.comp_map, ObjectProperty.ι_map]
        let ix₁ := Classical.choose j₁.unop.property
        let ix₂ := Classical.choose j₂.unop.property
        have h₁ : j₁.unop.obj ≤ adjWcov ψ U ix₁ := Classical.choose_spec j₁.unop.property
        have h₂ : j₂.unop.obj ≤ adjWcov ψ U ix₂ := Classical.choose_spec j₂.unop.property
        have hle : j₂.unop.obj ≤ j₁.unop.obj := leOfHom f.unop.hom
        exact (adjChartMor_eq ψ (chartAt X ix₂).1 (chartAt X ix₁).1 U j₂.unop.obj
          (h₂.trans inf_le_left) (h₂.trans inf_le_right)
          (hle.trans (h₁.trans inf_le_right))).trans
          (adjChartMor_res_W ψ (chartAt X ix₁).1 U hle (h₁.trans inf_le_left)
            (h₁.trans inf_le_right)).symm }

private noncomputable def adjAppTop {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (U : Opens (spfCarrier A)) :
    (spfPresheaf A).obj (op U) ⟶ X.obj.presheaf.obj (op ((Opens.map (adjBase ψ)).obj U)) :=
  let hTS := (TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover X.obj.presheaf).mp X.obj.isTopSheaf
  (Classical.choice (hTS (adjWcov ψ U))).lift (adjConeOf ψ U) ≫
    X.obj.presheaf.map (homOfLE (le_of_eq (adjWcov_iSup ψ U).symm)).op

private lemma adjAppTop_fac_at {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (U : Opens (spfCarrier A)) (x : X.obj.carrier) :
    adjAppTop ψ U ≫ X.obj.presheaf.map (homOfLE (inf_le_left : adjWcov ψ U x ≤ _)).op =
      adjChartMor ψ (chartAt X x).1 U (adjWcov ψ U x) inf_le_left inf_le_right := by
  let hTS := (TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover X.obj.presheaf).mp X.obj.isTopSheaf
  let lim := Classical.choice (hTS (adjWcov ψ U))
  have hf := lim.fac (adjConeOf ψ U) (op ⟨adjWcov ψ U x, ⟨x, le_rfl⟩⟩)
  have hres : X.obj.presheaf.map (homOfLE (le_of_eq (adjWcov_iSup ψ U).symm)).op ≫
      X.obj.presheaf.map (homOfLE (inf_le_left : adjWcov ψ U x ≤ _)).op =
      X.obj.presheaf.map (homOfLE (le_iSup (adjWcov ψ U) x)).op :=
    (X.obj.presheaf.map_comp _ _).symm.trans
      (congrArg X.obj.presheaf.map (Subsingleton.elim _ _))
  have h1 : adjAppTop ψ U ≫ X.obj.presheaf.map (homOfLE inf_le_left).op =
      (adjConeOf ψ U).π.app (op ⟨adjWcov ψ U x, ⟨x, le_rfl⟩⟩) :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hres)).trans hf
  let jx : ObjectProperty.FullSubcategory
    (fun V : Opens X.obj.carrier => ∃ y, V ≤ adjWcov ψ U y) := ⟨adjWcov ψ U x, ⟨x, le_rfl⟩⟩
  let ix := Classical.choose jx.property
  have hix : adjWcov ψ U x ≤ adjWcov ψ U ix := Classical.choose_spec jx.property
  exact h1.trans (adjChartMor_eq ψ (chartAt X ix).1 (chartAt X x).1 U (adjWcov ψ U x)
    inf_le_left (hix.trans inf_le_right) inf_le_right)

private lemma adjAppTop_nat {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤))
    {U₁ U₂ : Opens (spfCarrier A)} (hU : U₂ ≤ U₁) :
    (spfPresheaf A).map (homOfLE hU).op ≫ adjAppTop ψ U₂ =
      adjAppTop ψ U₁ ≫ X.obj.presheaf.map (homOfLE (fun _ h => hU h)).op := by
  apply topCommRingHom_ext; ext s
  refine tlrs_section_ext ((Opens.map (adjBase ψ)).obj U₂) _ _ fun z hz => ?_
  refine ⟨adjWcov ψ U₂ z, inf_le_left, ⟨hz, (chartAt X z).2⟩, ?_⟩
  have hfac1 : adjAppTop ψ U₁ ≫
      X.obj.presheaf.map (homOfLE (fun _ h => hU h.1 : adjWcov ψ U₂ z ≤ _)).op =
      adjChartMor ψ (chartAt X z).1 U₁ (adjWcov ψ U₂ z) (fun _ h => hU h.1) inf_le_right := by
    have hle : adjWcov ψ U₂ z ≤ adjWcov ψ U₁ z := fun _ h => ⟨hU h.1, h.2⟩
    have hmc : X.obj.presheaf.map (homOfLE (inf_le_left : adjWcov ψ U₁ z ≤ _)).op ≫
        X.obj.presheaf.map (homOfLE hle).op =
        X.obj.presheaf.map (homOfLE (fun _ h => hU h.1 : adjWcov ψ U₂ z ≤ _)).op :=
      (X.obj.presheaf.map_comp _ _).symm.trans
        (congrArg X.obj.presheaf.map (Subsingleton.elim _ _))
    exact ((congrArg (_ ≫ ·) hmc.symm).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (adjAppTop_fac_at ψ U₁ z)))).trans
      (adjChartMor_res_W ψ (chartAt X z).1 U₁ hle inf_le_left inf_le_right)
  have hm : ((spfPresheaf A).map (homOfLE hU).op ≫ adjAppTop ψ U₂) ≫
      X.obj.presheaf.map (homOfLE (inf_le_left : adjWcov ψ U₂ z ≤ _)).op =
      (adjAppTop ψ U₁ ≫ X.obj.presheaf.map (homOfLE (fun _ h => hU h)).op) ≫
        X.obj.presheaf.map (homOfLE inf_le_left).op :=
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (adjAppTop_fac_at ψ U₂ z))).trans
      (adjChartMor_res_U ψ (chartAt X z).1 hU (adjWcov ψ U₂ z) inf_le_left inf_le_right)).trans
      (hfac1.symm.trans ((congrArg (adjAppTop ψ U₁ ≫ ·)
        (presheaf_map_comp₂ X.obj.presheaf _ _ _).symm).trans (Category.assoc _ _ _).symm))
  exact topHom_congr hm s

private noncomputable def adjCNat {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) :
    (spfTLRS A).toLRS.presheaf ⟶ (Opens.map (adjBase ψ)).op ⋙ X.obj.toLRS.presheaf where
  app U := forgetTop.map (adjAppTop ψ U.unop)
  naturality _ _ i := congrArg forgetTop.map (adjAppTop_nat ψ (leOfHom i.unop))

private lemma adjHom_isLocal {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (x : X.obj.carrier) :
    IsLocalHom (({ base := adjBase ψ, c := adjCNat ψ } :
      X.obj.toLRS.toPresheafedSpace ⟶ (spfTLRS A).toLRS.toPresheafedSpace).stalkMap x).hom := by
  refine ⟨fun z hz => ?_⟩
  let Cx := (chartAt X x).1
  obtain ⟨w, hwx⟩ : x ∈ immRange Cx.mor Cx.isOpen := (chartAt X x).2
  let φx := chartRingHom ψ Cx
  let z' : TopCat.Presheaf.stalk (C := CommRingCat.{u})
    (spfPresheaf A ⋙ forgetTop) (adjBase ψ x) := z
  change IsUnit z'
  obtain ⟨U, hxU, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := CommRingCat.{u}) (spfPresheaf A ⋙ forgetTop) z'
  have hsg := presheaf_map_push_germ (adjBase ψ) (spfPresheaf A ⋙ forgetTop)
    X.obj.toLRS.presheaf (adjCNat ψ) U x hxU s
  have hzX : IsUnit ((X.obj.toLRS.presheaf.germ ((Opens.map (adjBase ψ)).obj U) x hxU).hom
      ((adjAppTop ψ U).hom s)) := hsg ▸ hz
  let Wx := adjWcov ψ U x
  have hxW : x ∈ Wx := ⟨hxU, (chartAt X x).2⟩
  have hres_s : (X.obj.presheaf.map (homOfLE (inf_le_left : Wx ≤ _)).op).hom
      ((adjAppTop ψ U).hom s) =
      (adjChartMor ψ Cx U Wx inf_le_left inf_le_right).hom s :=
    topHom_congr (adjAppTop_fac_at ψ U x) s
  have hzW : IsUnit ((X.obj.toLRS.presheaf.germ Wx x hxW).hom
      ((adjChartMor ψ Cx U Wx inf_le_left inf_le_right).hom s)) := by
    rw [← hres_s]
    exact (commRing_germ_res X.obj.toLRS.presheaf (inf_le_left : Wx ≤ _) x hxW
      ((adjAppTop ψ U).hom s)).symm ▸ hzX
  let Vx : Opens (spfCarrier Cx.ring) := (Opens.map Cx.mor.toLRSHom.base).obj Wx
  have hwW : w ∈ Vx := show Cx.mor.toLRSHom.base w ∈ Wx from hwx.symm ▸ hxW
  have hsubV : Vx ≤ (Opens.map (spfMapBase φx)).obj U := fun y hy => by
    have h1 : adjBase ψ (Cx.mor.toLRSHom.base y) ∈ U := hy.1
    rwa [show adjBase ψ (Cx.mor.toLRSHom.base y) = spfMapBase φx y from
      ConcreteCategory.congr_hom (adjBase_chart ψ Cx) y] at h1
  have hmapW : (Cx.mor.appTop Wx).hom
      ((adjChartMor ψ Cx U Wx inf_le_left inf_le_right).hom s) =
      spfResRingHom Cx.ring hsubV (((spfMapHom φx).appTop U).hom s) := by
    have hiso : (immIso Cx.mor Cx.isOpen Vx).inv ≫
        (X.obj.presheaf.map
          (homOfLE (le_of_eq (immImg_preimage Cx.mor Cx.isOpen inf_le_right).symm)).op ≫
          Cx.mor.appTop Wx) = 𝟙 _ := by
      suffices h1 : (immIso Cx.mor Cx.isOpen Vx).hom =
          X.obj.presheaf.map
            (homOfLE (le_of_eq (immImg_preimage Cx.mor Cx.isOpen inf_le_right).symm)).op ≫
            Cx.mor.appTop Wx from
        (congrArg ((immIso Cx.mor Cx.isOpen Vx).inv ≫ ·) h1.symm).trans
          (immIso Cx.mor Cx.isOpen Vx).inv_hom_id
      have hi := immIso_appTop Cx.mor Cx.isOpen Wx Vx
        (le_of_eq (immImg_preimage Cx.mor Cx.isOpen inf_le_right))
      have hidV : (spfPresheaf Cx.ring).map
          (homOfLE (fun y hy =>
            (le_of_eq (immImg_preimage Cx.mor Cx.isOpen inf_le_right)) ⟨y, hy, rfl⟩ :
            Vx ≤ Vx)).op = 𝟙 _ :=
        (congrArg (spfPresheaf Cx.ring).map (Subsingleton.elim _ (𝟙 _))).trans
          ((spfPresheaf Cx.ring).map_id _)
      have hi' : X.obj.presheaf.map
          (homOfLE (le_of_eq (immImg_preimage Cx.mor Cx.isOpen inf_le_right))).op ≫
          (immIso Cx.mor Cx.isOpen Vx).hom = Cx.mor.appTop Wx :=
        hi.trans ((congrArg (_ ≫ ·) hidV).trans (Category.comp_id _))
      let eIm := immImg_preimage Cx.mor Cx.isOpen (inf_le_right : Wx ≤ _)
      have hmid : X.obj.presheaf.map (homOfLE (le_of_eq eIm.symm)).op ≫
          X.obj.presheaf.map (homOfLE (le_of_eq eIm)).op =
          𝟙 (X.obj.presheaf.obj (op (immImg Cx.mor Cx.isOpen Vx))) :=
        (presheaf_map_comp₂ X.obj.presheaf _ _
          (𝟙 (op (immImg Cx.mor Cx.isOpen Vx)))).trans
          (X.obj.presheaf.map_id (op (immImg Cx.mor Cx.isOpen Vx)))
      exact ((congrArg (_ ≫ ·) hi'.symm).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmid)).trans
          (Category.id_comp _))).symm
    have hcomp : adjChartMor ψ Cx U Wx inf_le_left inf_le_right ≫ Cx.mor.appTop Wx =
        (spfMapHom φx).appTop U ≫ (spfPresheaf Cx.ring).map (homOfLE hsubV).op :=
      (Category.assoc _ _ _).trans (congrArg ((spfMapHom φx).appTop U ≫ ·)
        ((Category.assoc _ _ _).trans
          ((congrArg ((spfPresheaf Cx.ring).map (homOfLE hsubV).op ≫ ·)
            ((Category.assoc _ _ _).trans hiso)).trans (Category.comp_id _))))
    exact topHom_congr hcomp s
  have hzB : IsUnit ((TopCat.Presheaf.germ (spfPresheaf Cx.ring ⋙ forgetTop)
      Vx w hwW).hom ((Cx.mor.appTop Wx).hom
        ((adjChartMor ψ Cx U Wx inf_le_left inf_le_right).hom s))) := by
    have hsg2 := presheaf_map_push_germ Cx.mor.toLRSHom.base X.obj.toLRS.presheaf
      (spfPresheaf Cx.ring ⋙ forgetTop) Cx.mor.toLRSHom.c Wx w hwW
      ((adjChartMor ψ Cx U Wx inf_le_left inf_le_right).hom s)
    have hzW' : IsUnit ((X.obj.toLRS.presheaf.germ Wx
        (Cx.mor.toLRSHom.base w) hwW).hom
          ((adjChartMor ψ Cx U Wx inf_le_left inf_le_right).hom s)) := by
      have hgen : ∀ (y : X.obj.carrier) (hy : y = x) (hyW : y ∈ Wx),
          IsUnit ((X.obj.toLRS.presheaf.germ Wx y hyW).hom
            ((adjChartMor ψ Cx U Wx inf_le_left inf_le_right).hom s)) := by
        rintro _ rfl _; exact hzW
      exact hgen (Cx.mor.toLRSHom.base w) hwx hwW
    exact hsg2 ▸ hzW'.map _
  have hφw : spfMapBase φx w = adjBase ψ x := by
    rw [← hwx]; exact (ConcreteCategory.congr_hom (adjBase_chart ψ Cx) w).symm
  have hwU : w ∈ (Opens.map (spfMapBase φx)).obj U :=
    show spfMapBase φx w ∈ U from hφw.symm ▸ hxU
  have hzB' : IsUnit ((TopCat.Presheaf.germ (spfPresheaf Cx.ring ⋙ forgetTop)
      ((Opens.map (spfMapBase φx)).obj U) w hwU).hom
        (((spfMapHom φx).appTop U).hom s)) :=
    (commRing_germ_res (spfPresheaf Cx.ring ⋙ forgetTop) hsubV w hwW
      (((spfMapHom φx).appTop U).hom s)) ▸ (hmapW ▸ hzB)
  have hsg3 := presheaf_map_push_germ (spfMapBase φx) (spfPresheaf A ⋙ forgetTop)
    (spfPresheaf Cx.ring ⋙ forgetTop) (spfMapHom φx).toLRSHom.c U w hwU s
  have huA : IsUnit ((TopCat.Presheaf.germ (spfPresheaf A ⋙ forgetTop) U
      (spfMapBase φx w) hwU).hom s) :=
    isLocal_of_eq _ ((spfMapHom φx).toLRSHom.prop w) hsg3 hzB'
  have hgen : ∀ (q : spfCarrier A) (hq : q = spfMapBase φx w) (hqU : q ∈ U),
      IsUnit ((TopCat.Presheaf.germ (spfPresheaf A ⋙ forgetTop) U q hqU).hom s) := by
    rintro _ rfl _; exact huA
  exact hgen (adjBase ψ x) hφw.symm hxU

private noncomputable def adjHom {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) : X ⟶ spfFunctor.obj (op A) :=
  ObjectProperty.homMk
    { toLRSHom :=
        { base := adjBase ψ
          c := adjCNat ψ
          prop := adjHom_isLocal ψ }
      continuous_app := fun U => (adjAppTop ψ U).continuous_hom }

private lemma adjHom_appTop_fac {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) (U : Opens (spfCarrier A)) (x : X.obj.carrier) :
    (adjHom ψ).hom.appTop U ≫
      X.obj.presheaf.map (homOfLE (inf_le_left : adjWcov ψ U x ≤ _)).op =
      adjChartMor ψ (chartAt X x).1 U (adjWcov ψ U x) inf_le_left inf_le_right :=
  adjAppTop_fac_at ψ U x

private lemma adjHom_right_inv {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (ψ : A.obj ⟶ X.obj.presheaf.obj (op ⊤)) :
    spfGlobalHom A ≫ (adjHom ψ).hom.appTop ⊤ = ψ := by
  apply topCommRingHom_ext; ext a
  refine tlrs_section_ext ⊤ _ _ fun x _ => ?_
  let C := (chartAt X x).1
  let W : Opens X.obj.carrier := (Opens.map (adjBase ψ)).obj ⊤ ⊓ immRange C.mor C.isOpen
  refine ⟨W, inf_le_left, ⟨trivial, (chartAt X x).2⟩, ?_⟩
  have hm : (spfGlobalHom A ≫ (adjHom ψ).hom.appTop ⊤) ≫
      X.obj.presheaf.map (homOfLE (inf_le_left : W ≤ ⊤)).op =
      ψ ≫ X.obj.presheaf.map (homOfLE (inf_le_left : W ≤ ⊤)).op :=
    (Category.assoc _ _ _).trans
      ((congrArg (spfGlobalHom A ≫ ·) (adjHom_appTop_fac ψ ⊤ x)).trans
        (adjChartMor_global ψ C W inf_le_right))
  exact topHom_congr hm a

private lemma adjHom_left_inv {X : FormalScheme.{u}} {A : AdmissibleRing.{u}}
    (g : X ⟶ spfFunctor.obj (op A)) :
    adjHom (spfGlobalHom A ≫ g.hom.appTop ⊤) = g := by
  let ψ := spfGlobalHom A ≫ g.hom.appTop ⊤
  have hchart : ∀ C : AffineChart X.obj,
      C.mor ≫ g.hom = spfMapHom (chartRingHom ψ C) := fun C =>
    (spfHom_eq_spfMapHom (C.mor ≫ g.hom)).trans
      (congrArg spfMapHom (ObjectProperty.hom_ext _ (Category.assoc _ _ _).symm))
  have hbase : (adjHom ψ).hom.toLRSHom.base = g.hom.toLRSHom.base := by
    ext x : 1
    obtain ⟨C, w, rfl⟩ := chartAt X x
    have h1 : adjBase ψ (C.mor.toLRSHom.base w) = spfMapBase (chartRingHom ψ C) w :=
      ConcreteCategory.congr_hom (adjBase_chart ψ C) w
    have h2 : g.hom.toLRSHom.base (C.mor.toLRSHom.base w) =
        spfMapBase (chartRingHom ψ C) w :=
      ConcreteCategory.congr_hom (congrArg (fun k => k.toLRSHom.base) (hchart C)) w
    exact h1.trans h2.symm
  have hg_fac : ∀ (U : Opens (spfCarrier A)) (x : X.obj.carrier),
      let C := (chartAt X x).1
      let W := (Opens.map (adjBase ψ)).obj U ⊓ immRange C.mor C.isOpen
      g.hom.appTop U ≫ X.obj.presheaf.map (homOfLE (fun z hz => by
          change g.hom.toLRSHom.base z ∈ U
          rw [← hbase]; exact hz.1 : W ≤ (Opens.map g.hom.toLRSHom.base).obj U)).op =
        adjChartMor ψ C U W inf_le_left inf_le_right := by
    intro U x C W
    rw [imm_comp_eq C.mor C.isOpen g.hom U W _ inf_le_right]
    have hgen : ∀ (k : spfTLRS C.ring ⟶ spfTLRS A) (hk : k = spfMapHom (chartRingHom ψ C))
        (hs : (Opens.map C.mor.toLRSHom.base).obj W ≤ (Opens.map k.toLRSHom.base).obj U),
        k.appTop U ≫ (spfPresheaf C.ring).map (homOfLE hs).op =
          (spfMapHom (chartRingHom ψ C)).appTop U ≫
            (spfPresheaf C.ring).map (homOfLE (fun w hw => by subst hk; exact hs hw)).op := by
      rintro _ rfl _; rfl
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hgen (C.mor ≫ g.hom) (hchart C) _))).trans (Category.assoc _ _ _)
  apply ObjectProperty.hom_ext
  refine tlrs_hom_ext hbase fun U' s => ?_
  let hle : (Opens.map g.hom.toLRSHom.base).obj U' ≤ (Opens.map (adjBase ψ)).obj U' :=
    le_of_eq (congrArg (fun k => (Opens.map k).obj U') hbase.symm)
  refine tlrs_section_ext ((Opens.map g.hom.toLRSHom.base).obj U') _ _ fun x hx => ?_
  let C := (chartAt X x).1
  let W := (Opens.map (adjBase ψ)).obj U' ⊓ immRange C.mor C.isOpen
  have hbase_pt : ∀ z : X.obj.carrier, adjBase ψ z = g.hom.toLRSHom.base z :=
    ConcreteCategory.congr_hom hbase
  have hWg : W ≤ (Opens.map g.hom.toLRSHom.base).obj U' := fun z hz =>
    show g.hom.toLRSHom.base z ∈ U' from (hbase_pt z) ▸ hz.1
  have hxW : x ∈ W := ⟨show adjBase ψ x ∈ U' from (hbase_pt x).symm ▸ hx, (chartAt X x).2⟩
  refine ⟨W, hWg, hxW, ?_⟩
  have hm : ((adjHom ψ).hom.appTop U' ≫ X.obj.presheaf.map (homOfLE hle).op) ≫
      X.obj.presheaf.map (homOfLE hWg).op =
      g.hom.appTop U' ≫ X.obj.presheaf.map (homOfLE hWg).op :=
    ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (presheaf_map_comp₂ X.obj.presheaf _ _ (homOfLE inf_le_left).op))).trans
      ((adjHom_appTop_fac ψ U' x).trans (hg_fac U' x).symm)
  exact topHom_congr hm s

private noncomputable def spfAdjunction : SpfAdjunction spfFunctor.{u} where
  homEquiv _ A :=
    { toFun := fun g => spfGlobalHom A ≫ g.hom.appTop ⊤
      invFun := fun ψ => adjHom ψ
      left_inv := adjHom_left_inv
      right_inv := adjHom_right_inv }
  natural_left f A g := Category.assoc (spfGlobalHom A) (g.hom.appTop ⊤) (f.hom.appTop ⊤)
  natural_right _ {_ _} φ g :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g.hom.appTop ⊤) (spfMapHom_global φ))).trans (Category.assoc _ _ _)

/-! ### Part 2: Embedding of Schemes into Formal Schemes (EGA I, 10.4.2; Stacks 0AHY) -/

private abbrev CompactLe {S : Scheme.{u}} (U : Opens S.carrier) : Type u :=
  {V : Opens S.carrier // IsCompact (V : Set S.carrier) ∧ V ≤ U}

private noncomputable def schemeProjRes (S : Scheme.{u}) {U : Opens S.carrier}
    (V : CompactLe U) : (S.presheaf.obj (op U)).carrier →+* (S.presheaf.obj (op V.1)).carrier :=
  (S.presheaf.map (homOfLE V.2.2).op).hom

private noncomputable def schemeTopRing (S : Scheme.{u}) (U : Opens S.carrier) :
    TopCommRing.{u} :=
  inducedTopCommRing (S.presheaf.obj (op U)).carrier
    (fun V : CompactLe U => (S.presheaf.obj (op V.1)).carrier)
    (schemeProjRes S (U := U))

private noncomputable def schemeTopPresheaf (S : Scheme.{u}) :
    (Opens S.carrier)ᵒᵖ ⥤ TopCommRing.{u} where
  obj U := schemeTopRing S U.unop
  map {U₁ U₂} f :=
    { hom := (S.presheaf.map f).hom
      continuous_hom := by
        refine (inducedTopCommRing_continuous_iff (R := schemeTopRing S U₁.unop)
          (φ := schemeProjRes S (U := U₂.unop)) (S.presheaf.map f).hom).mpr fun V => ?_
        let V' : CompactLe U₁.unop := ⟨V.1, V.2.1, V.2.2.trans (leOfHom f.unop)⟩
        have heq : (schemeProjRes S V).comp (S.presheaf.map f).hom = schemeProjRes S V' :=
          CommRingCat.hom_ext_iff.mp (S.presheaf.map_comp f (homOfLE V.2.2).op).symm
        exact Filter.mem_of_superset
          (inducedTopCommRing_ker_mem_nhds (schemeProjRes S (U := U₁.unop)) V')
          fun s hs => (RingHom.congr_fun heq s).trans hs }
  map_id U := topCommRingHom_ext (CommRingCat.hom_ext_iff.mp (S.presheaf.map_id U))
  map_comp f g := topCommRingHom_ext (CommRingCat.hom_ext_iff.mp (S.presheaf.map_comp f g))

private lemma schemeTopPresheaf_isTopSheaf (S : Scheme.{u}) :
    TopCat.Presheaf.IsSheaf (schemeTopPresheaf S) := by
  refine isTopSheaf_of_isRingSheaf (schemeTopPresheaf S) S.sheaf.2 ?_
  intro U ι V hV hcov R g hg
  refine (inducedTopCommRing_continuous_iff (R := R) (φ := schemeProjRes S (U := U)) g).mpr
    fun ⟨W, hWK, hWU⟩ => ?_
  have hcover : ∀ x : W,
      ∃ (i : ι) (B : S.Opens), IsCompact (B : Set S.carrier) ∧ x.1 ∈ B ∧
        B ≤ W ∧ B ≤ V i := by
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov (hWU x.2))
    obtain ⟨B, hBA, hxB, hBW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
        (show x.1 ∈ (W ⊓ V i : S.Opens) from ⟨x.2, hi⟩)
    exact ⟨i, B, hBA.isCompact, hxB, hBW.trans inf_le_left, hBW.trans inf_le_right⟩
  choose iFn BFn hBK hxB hleW hleV using hcover
  obtain ⟨F, hF⟩ := hWK.elim_finite_subcover
    (fun x : W => (BFn x : Set S.carrier))
    (fun x => (BFn x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩)
  have hev := @finset_mem_nhds_zero R.carrier R.topSpace 0 W F
    (fun x => {r : R.carrier |
      (S.presheaf.map (homOfLE (hleV x)).op).hom
        ((S.presheaf.map (homOfLE (hV (iFn x))).op).hom (g r)) = 0})
    (fun x _ => (inducedTopCommRing_continuous_iff (R := R)
      (φ := schemeProjRes S (U := V (iFn x))) _).mp (hg (iFn x))
      ⟨BFn x, hBK x, hleV x⟩)
  refine Filter.mem_of_superset hev fun r hr => ?_
  refine scheme_section_eq_zero W ((S.presheaf.map (homOfLE hWU).op).hom (g r)) fun x hx => ?_
  obtain ⟨w, hwF, hxw⟩ := Set.mem_iUnion₂.mp (hF hx)
  refine ⟨BFn w, hleW w, hxw, ?_⟩
  have hmc : S.presheaf.map (homOfLE hWU).op ≫ S.presheaf.map (homOfLE (hleW w)).op =
      S.presheaf.map (homOfLE (hV (iFn w))).op ≫
        S.presheaf.map (homOfLE (hleV w)).op := by
    rw [← S.presheaf.map_comp, ← S.presheaf.map_comp]
    exact congrArg S.presheaf.map (Subsingleton.elim _ _)
  have hrw : (S.presheaf.map (homOfLE (hleV w)).op).hom
      ((S.presheaf.map (homOfLE (hV (iFn w))).op).hom (g r)) = 0 := hr w hwF
  exact (ConcreteCategory.congr_hom hmc (g r)).trans hrw

private noncomputable def schemeTLRS (S : Scheme.{u}) : TopLocallyRingedSpace.{u} where
  carrier := S.carrier
  presheaf := schemeTopPresheaf S
  isTopSheaf := schemeTopPresheaf_isTopSheaf S
  isRingSheaf := S.sheaf.2
  isLocal := S.toLocallyRingedSpace.isLocalRing

private noncomputable def schemeTLRSMap {S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₂) :
    schemeTLRS S₁ ⟶ schemeTLRS S₂ where
  toLRSHom := f.toLRSHom
  continuous_app U := by
    refine (inducedTopCommRing_continuous_iff (R := schemeTopRing S₂ U)
      (φ := schemeProjRes S₁ (U := (Opens.map f.base).obj U)) (f.app U).hom).mpr
      fun ⟨W, hWK, hWU⟩ => ?_
    have hcov : ∀ x : W,
        ∃ (A : S₂.Opens) (B : S₁.Opens), IsCompact (A : Set S₂.carrier) ∧ A ≤ U ∧
          x.1 ∈ B ∧ B ≤ W ∧ B ≤ (Opens.map f.base).obj A := by
      intro x
      obtain ⟨A, hAA, hfxA, hAU⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp S₂.isBasis_affineOpens
          (show f.base x.1 ∈ (U : S₂.Opens) from hWU x.2)
      exact ⟨A, W ⊓ (Opens.map f.base).obj A, hAA.isCompact, hAU,
        ⟨x.2, hfxA⟩, inf_le_left, inf_le_right⟩
    choose AFn BFn hAK hAU hxB hleW hleA using hcov
    obtain ⟨F, hF⟩ := hWK.elim_finite_subcover
      (fun x : W => (BFn x : Set S₁.carrier))
      (fun x => (BFn x).isOpen)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩)
    have hev := @finset_mem_nhds_zero (schemeTopRing S₂ U).carrier
      (schemeTopRing S₂ U).topSpace 0 W F
      (fun x => {s : (S₂.presheaf.obj (op U)).carrier |
        (S₂.presheaf.map (homOfLE (hAU x)).op).hom s = 0})
      (fun x _ => inducedTopCommRing_ker_mem_nhds (schemeProjRes S₂ (U := U))
        ⟨AFn x, hAK x, hAU x⟩)
    refine Filter.mem_of_superset hev fun s hs => ?_
    refine scheme_section_eq_zero W
      ((S₁.presheaf.map (homOfLE hWU).op).hom ((f.app U).hom s)) fun x hx => ?_
    obtain ⟨w, hwF, hxw⟩ := Set.mem_iUnion₂.mp (hF hx)
    refine ⟨BFn w, hleW w, hxw, ?_⟩
    have hmc : f.app U ≫ S₁.presheaf.map (homOfLE hWU).op ≫ S₁.presheaf.map (homOfLE (hleW w)).op =
        S₂.presheaf.map (homOfLE (hAU w)).op ≫
          f.app (AFn w) ≫ S₁.presheaf.map (homOfLE (hleA w)).op := by
      have hr : S₂.presheaf.map (homOfLE (hAU w)).op ≫
          (f.app (AFn w) ≫ S₁.presheaf.map (homOfLE (hleA w)).op) =
          f.app U ≫ (S₁.presheaf.map (homOfLE (fun _ h => hAU w h)).op ≫
            S₁.presheaf.map (homOfLE (hleA w)).op) :=
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (f.c.naturality (homOfLE (hAU w)).op))).trans (Category.assoc _ _ _)
      rw [hr, ← S₁.presheaf.map_comp, ← S₁.presheaf.map_comp]
      exact congrArg _ (congrArg S₁.presheaf.map (Subsingleton.elim _ _))
    refine (ConcreteCategory.congr_hom hmc s).trans ?_
    have hsw : (S₂.presheaf.map (homOfLE (hAU w)).op).hom s = 0 := hs w hwF
    change (S₁.presheaf.map (homOfLE (hleA w)).op).hom
      ((f.app (AFn w)).hom ((S₂.presheaf.map (homOfLE (hAU w)).op).hom s)) = 0
    rw [hsw, map_zero, map_zero]

private lemma schemeTLRSMap_isOpenImmersion {S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₂)
    [hf : IsOpenImmersion f] :
    TopLocallyRingedSpace.IsOpenImmersion (schemeTLRSMap f) := by
  refine ⟨hf.base_open, fun V => ?_⟩
  let V' : S₁.Opens := V
  let imV : S₂.Opens := ⟨f.base '' (V' : Set S₁.carrier), hf.base_open.isOpenMap _ V'.isOpen⟩
  have hsubV : V' ≤ (Opens.map f.base).obj imV := fun y hy => ⟨y, hy, rfl⟩
  have hringIso : IsIso (f.app imV ≫ S₁.presheaf.map (homOfLE hsubV).op) := by
    have hh : (f.appIso V').hom = f.app imV ≫ S₁.presheaf.map (homOfLE hsubV).op :=
      Scheme.Hom.appIso_hom' f V'
    rw [← hh]; exact (f.appIso V').isIso_hom
  let rIso := @asIso _ _ _ _ _ hringIso
  have hinv_cont : @Continuous (schemeTopRing S₁ V').carrier (schemeTopRing S₂ imV).carrier
      (schemeTopRing S₁ V').topSpace (schemeTopRing S₂ imV).topSpace rIso.inv.hom := by
    refine (inducedTopCommRing_continuous_iff (R := schemeTopRing S₁ V')
      (φ := schemeProjRes S₂ (U := imV)) rIso.inv.hom).mpr fun ⟨W, hWK, hWim⟩ => ?_
    let WV : Opens S₁.carrier := (Opens.map f.base).obj W ⊓ V
    have hWVK : IsCompact (WV : Set S₁.carrier) := by
      have himg : f.base '' (WV : Set S₁.carrier) = (W : Set S₂.carrier) := by
        ext z; refine ⟨fun ⟨y, hy, hyz⟩ => hyz ▸ hy.1, fun hz => ?_⟩
        obtain ⟨y, hyV, rfl⟩ := hWim hz
        exact ⟨y, ⟨hz, hyV⟩, rfl⟩
      exact hf.base_open.isInducing.isCompact_iff.mpr (himg.symm ▸ hWK)
    have hker := inducedTopCommRing_ker_mem_nhds (schemeProjRes S₁ (U := V))
      ⟨WV, hWVK, inf_le_right⟩
    refine Filter.mem_of_superset hker fun s hs => ?_
    have h1 : (S₁.presheaf.map (homOfLE (inf_le_right : WV ≤ V)).op).hom s = 0 := hs
    have h2 : ((rIso.inv ≫ (f.app imV ≫ S₁.presheaf.map (homOfLE hsubV).op)) ≫
        S₁.presheaf.map (homOfLE (inf_le_right : WV ≤ V)).op).hom s = 0 :=
      (ConcreteCategory.congr_hom
        ((congrArg (· ≫ S₁.presheaf.map (homOfLE (inf_le_right : WV ≤ V)).op)
          rIso.inv_hom_id).trans (Category.id_comp _)) s).trans h1
    have himgW : (⟨f.base '' (WV : Set S₁.carrier),
        hf.base_open.isOpenMap _ WV.isOpen⟩ : S₂.Opens) = W := by
      ext z; refine ⟨fun ⟨y, hy, hyz⟩ => hyz ▸ hy.1, fun hz => ?_⟩
      obtain ⟨y, hyV, rfl⟩ := hWim hz; exact ⟨y, ⟨hz, hyV⟩, rfl⟩
    have hsubIso : IsIso (f.app W ≫ S₁.presheaf.map (homOfLE (inf_le_left : WV ≤ _)).op) := by
      have hgen : ∀ (W' : S₂.Opens)
          (hW' : W' = ⟨f.base '' (WV : Set S₁.carrier), hf.base_open.isOpenMap _ WV.isOpen⟩)
          (hs : WV ≤ (Opens.map f.base).obj W'),
          IsIso (f.app W' ≫ S₁.presheaf.map (homOfLE hs).op) := by
        rintro _ rfl hs
        have hh : (f.appIso WV).hom = f.app _ ≫ S₁.presheaf.map (homOfLE hs).op :=
          Scheme.Hom.appIso_hom' f WV
        rw [← hh]; exact (f.appIso WV).isIso_hom
      exact hgen W himgW.symm inf_le_left
    have hWVim : WV ≤ (Opens.map f.base).obj imV := fun _ hy => hWim hy.1
    have hcomm : S₂.presheaf.map (homOfLE hWim).op ≫
        (f.app W ≫ S₁.presheaf.map (homOfLE (inf_le_left : WV ≤ _)).op) =
        (f.app imV ≫ S₁.presheaf.map (homOfLE hsubV).op) ≫
          S₁.presheaf.map (homOfLE (inf_le_right : WV ≤ V)).op := by
      let mL := S₁.presheaf.map (homOfLE (inf_le_left : WV ≤ _)).op
      have hl := (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ mL) (f.c.naturality (homOfLE hWim).op))).trans (Category.assoc _ _ _)).trans
        (congrArg (f.app imV ≫ ·) (presheaf_map_comp₂ S₁.presheaf _ _ (homOfLE hWVim).op))
      have hr := (Category.assoc (f.app imV) (S₁.presheaf.map (homOfLE hsubV).op)
        (S₁.presheaf.map (homOfLE (inf_le_right : WV ≤ V)).op)).trans
        (congrArg (f.app imV ≫ ·) (presheaf_map_comp₂ S₁.presheaf
          (homOfLE hsubV).op (homOfLE (inf_le_right : WV ≤ V)).op (homOfLE hWVim).op))
      exact hl.trans hr.symm
    let wIso := @asIso _ _ _ _ _ hsubIso
    have hcomm' : rIso.inv ≫ S₂.presheaf.map (homOfLE hWim).op ≫ wIso.hom =
        (rIso.inv ≫ (f.app imV ≫ S₁.presheaf.map (homOfLE hsubV).op)) ≫
          S₁.presheaf.map (homOfLE (inf_le_right : WV ≤ V)).op :=
      (congrArg (rIso.inv ≫ ·) hcomm).trans (Category.assoc _ _ _).symm
    have h3 : wIso.hom.hom ((S₂.presheaf.map (homOfLE hWim).op).hom (rIso.inv.hom s)) = 0 :=
      (ConcreteCategory.congr_hom hcomm' s).trans h2
    have h4 := congrArg wIso.inv.hom h3
    rw [map_zero] at h4
    exact (ConcreteCategory.congr_hom wIso.hom_inv_id _).symm.trans h4
  refine ⟨⟨⟨rIso.inv.hom, hinv_cont⟩,
    topCommRingHom_ext (CommRingCat.hom_ext_iff.mp rIso.hom_inv_id),
    topCommRingHom_ext (CommRingCat.hom_ext_iff.mp rIso.inv_hom_id)⟩⟩

private def discBotIdeal (R : CommRingCat.{u}) : DefIdeal (discreteAdmissible.obj R) :=
  ⟨⊥, trivial, fun _ hU =>
    ⟨1, Nat.one_pos, fun _ hx => by
      have hx0 : _ = (0 : R.carrier) := Ideal.mem_bot.mp (pow_one (⊥ : Ideal R.carrier) ▸ hx)
      exact hx0.symm ▸ mem_of_mem_nhds hU⟩⟩

private noncomputable def discRingIso (R : CommRingCat.{u}) :
    R ≅ CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ (discBotIdeal R).1) :=
  (RingEquiv.ofBijective (Ideal.Quotient.mk (discBotIdeal R).1)
    ⟨fun _ _ h => eq_of_sub_eq_zero (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp h)),
      Ideal.Quotient.mk_surjective⟩).toCommRingCatIso

private noncomputable def discSpecIso (R : CommRingCat.{u}) :
    Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ (discBotIdeal R).1)) ≅
      Spec R where
  hom := Spec.map (discRingIso R).hom
  inv := Spec.map (discRingIso R).inv
  hom_inv_id := (Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map (discRingIso R).inv_hom_id).trans (Spec.map_id _))
  inv_hom_id := (Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map (discRingIso R).hom_inv_id).trans (Spec.map_id _))

private def specToSpfBase (R : CommRingCat.{u}) :
    (Spec R).carrier ⟶ spfCarrier (discreteAdmissible.obj R) :=
  TopCat.ofHom ⟨fun p => ⟨p, trivial⟩, continuous_id.subtype_mk _⟩

private def spfToSpecBase (R : CommRingCat.{u}) :
    spfCarrier (discreteAdmissible.obj R) ⟶ (Spec R).carrier :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private lemma discSpecIso_inv_hom_pt (R : CommRingCat.{u}) (p : (Spec R).carrier) :
    (discSpecIso R).hom.base ((discSpecIso R).inv.base p) = p :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.base) (discSpecIso R).inv_hom_id) p

private lemma discSpecIso_hom_inv_pt (R : CommRingCat.{u})
    (q : (Spec (CommRingCat.of
      ((discreteAdmissible.obj R).obj.carrier ⧸ (discBotIdeal R).1))).carrier) :
    (discSpecIso R).inv.base ((discSpecIso R).hom.base q) = q :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.base) (discSpecIso R).hom_inv_id) q

private lemma specToSpfSub (R : CommRingCat.{u})
    (U : Opens (spfCarrier (discreteAdmissible.obj R))) :
    (Opens.map (specToSpfBase R)).obj U ≤
      (Opens.map (discSpecIso R).inv.base).obj (spfQuotOpen (discBotIdeal R) U) := fun p hp => by
  change specToSpfBase R ((discSpecIso R).hom.base ((discSpecIso R).inv.base p)) ∈ U
  rw [discSpecIso_inv_hom_pt R p]; exact hp

private noncomputable def specToSpfApp (R : CommRingCat.{u})
    (U : Opens (spfCarrier (discreteAdmissible.obj R))) :
    spfSectionSubring (discreteAdmissible.obj R) U →+*
      ((Spec R).presheaf.obj (op ((Opens.map (specToSpfBase R)).obj U))).carrier :=
  ((discSpecIso R).inv.app (spfQuotOpen (discBotIdeal R) U) ≫
    (Spec R).presheaf.map (homOfLE (specToSpfSub R U)).op).hom.comp
    { toFun := fun s => s.1 (discBotIdeal R)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private lemma specToSpfApp_cont (R : CommRingCat.{u})
    (U : Opens (spfCarrier (discreteAdmissible.obj R))) :
    @Continuous ((spfPresheaf (discreteAdmissible.obj R)).obj (op U)).carrier
      ((schemeTopPresheaf (Spec R)).obj (op ((Opens.map (specToSpfBase R)).obj U))).carrier
      ((spfPresheaf (discreteAdmissible.obj R)).obj (op U)).topSpace
      ((schemeTopPresheaf (Spec R)).obj (op ((Opens.map (specToSpfBase R)).obj U))).topSpace
      (specToSpfApp R U) := by
  let A := discreteAdmissible.obj R
  let I0 := discBotIdeal R
  let ψ := discSpecIso R
  refine (inducedTopCommRing_continuous_iff (R := (spfPresheaf A).obj (op U))
    (φ := schemeProjRes (Spec R) (U := (Opens.map (specToSpfBase R)).obj U))
    (specToSpfApp R U)).mpr fun ⟨W, hWK, hWU⟩ => ?_
  let X₀ := Spec (CommRingCat.of (A.obj.carrier ⧸ I0.1))
  let W₀ : Opens X₀.carrier := (Opens.map ψ.hom.base).obj W
  have hW₀K : IsCompact (W₀ : Set X₀.carrier) := by
    have himg : ψ.inv.base '' (W : Set (Spec R).carrier) = (W₀ : Set X₀.carrier) := by
      ext q
      refine ⟨fun ⟨p, hp, hpq⟩ => ?_, fun hq => ⟨ψ.hom.base q, hq, discSpecIso_hom_inv_pt R q⟩⟩
      rw [← hpq]; change ψ.hom.base (ψ.inv.base p) ∈ W
      rwa [discSpecIso_inv_hom_pt R p]
    rw [← himg]; exact hWK.image ψ.inv.base.hom.continuous_toFun
  have hW₀U : W₀ ≤ spfQuotOpen I0 U := fun _ hq => hWU hq
  let p₀ : SpfBasisIdx A U := ⟨I0, ⟨W₀, hW₀K, hW₀U⟩⟩
  refine Filter.mem_of_superset (inducedTopCommRing_ker_mem_nhds spfProjRes p₀) fun s hs => ?_
  have hs0 : (X₀.presheaf.map (homOfLE hW₀U).op).hom (s.1 I0) = 0 := hs
  have hleψ : W ≤ (Opens.map ψ.inv.base).obj W₀ := fun p hp => by
    change ψ.hom.base (ψ.inv.base p) ∈ W; rwa [discSpecIso_inv_hom_pt R p]
  have hWtop : W ≤ (Opens.map ψ.inv.base).obj (spfQuotOpen I0 U) :=
    fun p hp => specToSpfSub R U (hWU hp)
  have hmc : (ψ.inv.app (spfQuotOpen I0 U) ≫
        (Spec R).presheaf.map (homOfLE (specToSpfSub R U)).op) ≫
      (Spec R).presheaf.map (homOfLE hWU).op =
      X₀.presheaf.map (homOfLE hW₀U).op ≫
        (ψ.inv.app W₀ ≫ (Spec R).presheaf.map (homOfLE hleψ).op) := by
    have hr : X₀.presheaf.map (homOfLE hW₀U).op ≫
        (ψ.inv.app W₀ ≫ (Spec R).presheaf.map (homOfLE hleψ).op) =
        ψ.inv.app (spfQuotOpen I0 U) ≫
          ((Spec R).presheaf.map (homOfLE (fun _ h => hW₀U h)).op ≫
            (Spec R).presheaf.map (homOfLE hleψ).op) :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (Spec R).presheaf.map (homOfLE hleψ).op)
          (ψ.inv.c.naturality (homOfLE hW₀U).op))).trans (Category.assoc _ _ _)
    exact ((Category.assoc _ _ _).trans (congrArg _
      ((presheaf_map_comp₂ (Spec R).presheaf _ _ (homOfLE hWtop).op).trans
        (presheaf_map_comp₂ (Spec R).presheaf _ _ (homOfLE hWtop).op).symm))).trans hr.symm
  refine (ConcreteCategory.congr_hom hmc (s.1 I0)).trans ?_
  let tail := (ψ.inv.app W₀ ≫ (Spec R).presheaf.map (homOfLE hleψ).op).hom
  exact (congrArg tail hs0).trans (map_zero tail)

private noncomputable def specToSpfCNat (R : CommRingCat.{u}) :
    (spfTLRS (discreteAdmissible.obj R)).toLRS.presheaf ⟶
      (Opens.map (specToSpfBase R)).op ⋙ (schemeTLRS (Spec R)).toLRS.presheaf where
  app U := mkRingCatHom (specToSpfApp R U.unop)
  naturality {U₁ U₂} i := by
    apply CommRingCat.hom_ext; ext s
    let X₀ := Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ (discBotIdeal R).1))
    let ψ := discSpecIso R
    have hUI : spfQuotOpen (discBotIdeal R) U₂.unop ≤ spfQuotOpen (discBotIdeal R) U₁.unop :=
      fun _ h => leOfHom i.unop h
    have hUR : (Opens.map (specToSpfBase R)).obj U₂.unop ≤
        (Opens.map (specToSpfBase R)).obj U₁.unop := fun _ h => leOfHom i.unop h
    have hU21 : (Opens.map (specToSpfBase R)).obj U₂.unop ≤
        (Opens.map ψ.inv.base).obj (spfQuotOpen (discBotIdeal R) U₁.unop) :=
      fun p hp => specToSpfSub R U₁.unop (hUR hp)
    have hl : X₀.presheaf.map (homOfLE hUI).op ≫
        (ψ.inv.app (spfQuotOpen (discBotIdeal R) U₂.unop) ≫
          (Spec R).presheaf.map (homOfLE (specToSpfSub R U₂.unop)).op) =
        (ψ.inv.app (spfQuotOpen (discBotIdeal R) U₁.unop) ≫
          (Spec R).presheaf.map (homOfLE (specToSpfSub R U₁.unop)).op) ≫
          (Spec R).presheaf.map (homOfLE hUR).op := by
      let m₂ := (Spec R).presheaf.map (homOfLE (specToSpfSub R U₂.unop)).op
      have h1 : X₀.presheaf.map (homOfLE hUI).op ≫
          (ψ.inv.app (spfQuotOpen (discBotIdeal R) U₂.unop) ≫ m₂) =
          ψ.inv.app (spfQuotOpen (discBotIdeal R) U₁.unop) ≫
            ((Spec R).presheaf.map (homOfLE (fun _ h => hUI h)).op ≫ m₂) :=
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ m₂) (ψ.inv.c.naturality (homOfLE hUI).op))).trans
          (Category.assoc _ _ _)
      exact h1.trans ((congrArg _
        ((presheaf_map_comp₂ (Spec R).presheaf _ _ (homOfLE hU21).op).trans
          (presheaf_map_comp₂ (Spec R).presheaf _ _ (homOfLE hU21).op).symm)).trans
        (Category.assoc _ _ _).symm)
    exact ConcreteCategory.congr_hom hl (s.1 (discBotIdeal R))

private lemma specToSpf_isLocal (R : CommRingCat.{u}) (p : (Spec R).carrier) :
    IsLocalHom (({ base := specToSpfBase R, c := specToSpfCNat R } :
      (schemeTLRS (Spec R)).toLRS.toPresheafedSpace ⟶
        (spfTLRS (discreteAdmissible.obj R)).toLRS.toPresheafedSpace).stalkMap p).hom := by
  refine ⟨fun z hz => ?_⟩
  let A := discreteAdmissible.obj R
  let I0 := discBotIdeal R
  let ψ := discSpecIso R
  let q := ψ.inv.base p
  have hq : quotToSpf I0 q = specToSpfBase R p :=
    congrArg (specToSpfBase R) (discSpecIso_inv_hom_pt R p)
  let z' : TopCat.Presheaf.stalk (C := CommRingCat.{u})
    (spfPresheaf A ⋙ forgetTop) (specToSpfBase R p) := z
  change IsUnit z'
  rw [spfStalk_isUnit_iff I0 hq]
  obtain ⟨U, hpU, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := CommRingCat.{u}) (spfPresheaf A ⋙ forgetTop) z'
  rw [spfStalkEval_germ I0 hq U hpU s]
  have hsg := presheaf_map_push_germ (specToSpfBase R) (spfPresheaf A ⋙ forgetTop)
    (Spec R).presheaf (specToSpfCNat R) U p hpU s
  have hz' : IsUnit (((Spec R).presheaf.germ
      ((Opens.map (specToSpfBase R)).obj U) p hpU).hom (specToSpfApp R U s)) := hsg ▸ hz
  apply (ψ.inv.toLRSHom.prop p).map_nonunit
  have hqU : q ∈ spfQuotOpen I0 U := show quotToSpf I0 q ∈ U from hq.symm ▸ hpU
  have hψg := (presheaf_map_push_germ ψ.inv.base
    (Spec (CommRingCat.of (A.obj.carrier ⧸ I0.1))).presheaf
    (Spec R).presheaf ψ.inv.c (spfQuotOpen I0 U) p hqU (s.1 I0)).trans
    (commRing_germ_res (Spec R).presheaf (specToSpfSub R U) p hpU
      ((ψ.inv.app (spfQuotOpen I0 U)).hom (s.1 I0))).symm
  exact hψg.symm ▸ hz'

private noncomputable def specToSpfMor (R : CommRingCat.{u}) :
    schemeTLRS (Spec R) ⟶ spfTLRS (discreteAdmissible.obj R) where
  toLRSHom :=
    { base := specToSpfBase R
      c := specToSpfCNat R
      prop := specToSpf_isLocal R }
  continuous_app := specToSpfApp_cont R

private lemma spfQuotTrans_comp_apply {A : AdmissibleRing.{u}}
    (U : Opens (spfCarrier A)) {I₁ I₂ I₃ : DefIdeal A} (h₁₂ : I₁.1 ≤ I₂.1) (h₂₃ : I₂.1 ≤ I₃.1)
    (x : (Spec (CommRingCat.of (A.obj.carrier ⧸ I₁.1))).presheaf.obj (op (spfQuotOpen I₁ U))) :
    spfQuotTrans U h₂₃ (spfQuotTrans U h₁₂ x) = spfQuotTrans U (h₁₂.trans h₂₃) x := by
  have hcomp : (Ideal.Quotient.factor h₂₃).comp (Ideal.Quotient.factor h₁₂) =
      Ideal.Quotient.factor (h₁₂.trans h₂₃) := by
    refine RingHom.ext fun y => ?_; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
  let f₁ := CommRingCat.ofHom (Ideal.Quotient.factor h₁₂)
  let f₂ := CommRingCat.ofHom (Ideal.Quotient.factor h₂₃)
  let f₃ := CommRingCat.ofHom (Ideal.Quotient.factor (h₁₂.trans h₂₃))
  have hspec : Spec.map f₂ ≫ Spec.map f₁ = Spec.map f₃ :=
    (Spec.map_comp f₁ f₂).symm.trans (congrArg Spec.map (CommRingCat.hom_ext hcomp))
  let X₃ := Spec (CommRingCat.of (A.obj.carrier ⧸ I₃.1))
  have h₁₃ : spfQuotOpen I₃ U ≤
      (Opens.map (Spec.map f₂).base).obj
        ((Opens.map (Spec.map f₁).base).obj (spfQuotOpen I₁ U)) := fun q hq =>
    spfQuotTrans.spfQuotSub U h₁₂ (spfQuotTrans.spfQuotSub U h₂₃ hq)
  have hnat := (Spec.map f₂).c.naturality (homOfLE (spfQuotTrans.spfQuotSub U h₁₂)).op
  have hmc : X₃.presheaf.map (homOfLE (fun _ h => spfQuotTrans.spfQuotSub U h₁₂ h)).op ≫
      X₃.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub U h₂₃)).op =
      X₃.presheaf.map (homOfLE h₁₃).op :=
    (X₃.presheaf.map_comp _ _).symm.trans (congrArg X₃.presheaf.map (Subsingleton.elim _ _))
  have hmor : ((Spec.map f₁).app (spfQuotOpen I₁ U) ≫
      (Spec (CommRingCat.of (A.obj.carrier ⧸ I₂.1))).presheaf.map
        (homOfLE (spfQuotTrans.spfQuotSub U h₁₂)).op) ≫
      ((Spec.map f₂).app (spfQuotOpen I₂ U) ≫
        X₃.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub U h₂₃)).op) =
      (Spec.map f₃).app (spfQuotOpen I₁ U) ≫
        X₃.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub U (h₁₂.trans h₂₃))).op :=
    ((Category.assoc _ _ _).trans (congrArg ((Spec.map f₁).app (spfQuotOpen I₁ U) ≫ ·)
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ X₃.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub U h₂₃)).op) hnat)).trans
        ((Category.assoc _ _ _).trans (congrArg _ hmc))))).trans
      (scheme_comp_app_res (Spec.map f₂) (Spec.map f₁) (Spec.map f₃) hspec
        (spfQuotOpen I₁ U) (spfQuotOpen I₃ U) _ h₁₃).symm
  exact ConcreteCategory.congr_hom hmor x

private lemma spfQuotTrans_refl_apply {A : AdmissibleRing.{u}}
    (U : Opens (spfCarrier A)) (I : DefIdeal A) (hII : I.1 ≤ I.1)
    (x : (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj (op (spfQuotOpen I U))) :
    spfQuotTrans U hII x = x := by
  have hfid : Ideal.Quotient.factor hII = RingHom.id (A.obj.carrier ⧸ I.1) := by
    refine RingHom.ext fun y => ?_; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
  have hsid : Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hII)) =
      𝟙 (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))) :=
    (congrArg Spec.map (CommRingCat.hom_ext hfid)).trans (Spec.map_id _)
  exact ConcreteCategory.congr_hom (scheme_eq_id_app_res _ hsid (spfQuotOpen I U) _) x

private noncomputable def spfToSpecApp (R : CommRingCat.{u}) (V : Opens (Spec R).carrier) :
    ((Spec R).presheaf.obj (op V)).carrier →+*
      spfSectionSubring (discreteAdmissible.obj R) ((Opens.map (spfToSpecBase R)).obj V) where
  toFun s :=
    ⟨fun I => spfQuotTrans ((Opens.map (spfToSpecBase R)).obj V)
        (bot_le : (discBotIdeal R).1 ≤ I.1) (((discSpecIso R).hom.app V).hom s),
      fun _ _ hIJ => spfQuotTrans_comp_apply _ bot_le hIJ _⟩
  map_one' := Subtype.ext (funext fun I =>
    (congrArg (spfQuotTrans _ (bot_le : (discBotIdeal R).1 ≤ I.1))
      (map_one ((discSpecIso R).hom.app V).hom)).trans (map_one _))
  map_mul' _ _ := Subtype.ext (funext fun I =>
    (congrArg (spfQuotTrans _ (bot_le : (discBotIdeal R).1 ≤ I.1))
      (map_mul ((discSpecIso R).hom.app V).hom _ _)).trans (map_mul _ _ _))
  map_zero' := Subtype.ext (funext fun I =>
    (congrArg (spfQuotTrans _ (bot_le : (discBotIdeal R).1 ≤ I.1))
      (map_zero ((discSpecIso R).hom.app V).hom)).trans (map_zero _))
  map_add' _ _ := Subtype.ext (funext fun I =>
    (congrArg (spfQuotTrans _ (bot_le : (discBotIdeal R).1 ≤ I.1))
      (map_add ((discSpecIso R).hom.app V).hom _ _)).trans (map_add _ _ _))

private lemma inducedTopCommRing_continuous_of_finset
    {S₁ : Type u} [CommRing S₁] {ι₁ : Type u} {T₁ : ι₁ → Type u} [∀ i, CommRing (T₁ i)]
    (φ₁ : (i : ι₁) → S₁ →+* T₁ i)
    {S₂ : Type u} [CommRing S₂] {ι₂ : Type u} {T₂ : ι₂ → Type u} [∀ j, CommRing (T₂ j)]
    (φ₂ : (j : ι₂) → S₂ →+* T₂ j)
    (g : S₁ →+* S₂)
    (h : ∀ j : ι₂, ∃ (α : Type u) (F : Finset α) (c : α → ι₁),
      ∀ s : S₁, (∀ a ∈ F, φ₁ (c a) s = 0) → φ₂ j (g s) = 0) :
    @Continuous S₁ S₂
      (inducedTopCommRing S₁ T₁ φ₁).topSpace
      (inducedTopCommRing S₂ T₂ φ₂).topSpace g :=
  (inducedTopCommRing_continuous_iff (R := inducedTopCommRing S₁ T₁ φ₁) (φ := φ₂) g).mpr
    fun j =>
      let ⟨α, F, c, hc⟩ := h j
      Filter.mem_of_superset
        (@finset_mem_nhds_zero (inducedTopCommRing S₁ T₁ φ₁).carrier
          (inducedTopCommRing S₁ T₁ φ₁).topSpace 0 α F
          (fun a => (RingHom.ker (φ₁ (c a)) : Set S₁))
          (fun a _ => inducedTopCommRing_ker_mem_nhds φ₁ (c a)))
        hc

private lemma spfToSpecApp_res_zero (R : CommRingCat.{u}) (V : Opens (Spec R).carrier)
    (I : DefIdeal (discreteAdmissible.obj R))
    (W : Opens (Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I.1))).carrier)
    (hWV : W ≤ spfQuotOpen I ((Opens.map (spfToSpecBase R)).obj V))
    (B : Opens (Spec R).carrier) (hBV : B ≤ V)
    (U₀ : Opens (Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I.1))).carrier)
    (hUW : U₀ ≤ W)
    (hUB : U₀ ≤ (Opens.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I.1))).base).obj B)
    (s : ((Spec R).presheaf.obj (op V)).carrier)
    (hs : ((Spec R).presheaf.map (homOfLE hBV).op).hom s = 0) :
    ((Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I.1))).presheaf.map
      (homOfLE hUW).op).hom
      (((Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I.1))).presheaf.map
        (homOfLE hWV).op).hom ((spfToSpecApp R V s).1 I)) = 0 := by
  let A := discreteAdmissible.obj R
  let I0 := discBotIdeal R
  let ψ := discSpecIso R
  let fI := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I.1))
  let XI := Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))
  let gI := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (bot_le : I0.1 ≤ I.1)))
  have hcomp : gI ≫ ψ.hom = fI :=
    (Spec.map_comp (discRingIso R).hom
      (CommRingCat.ofHom (Ideal.Quotient.factor (bot_le : I0.1 ≤ I.1)))).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))
  have hUV : U₀ ≤ (Opens.map fI.base).obj V := hUW.trans hWV
  have hUV' : U₀ ≤ (Opens.map gI.base).obj ((Opens.map ψ.hom.base).obj V) := hUV
  have hle0 : I0.1 ≤ I.1 := bot_le
  have hsub0 := spfQuotTrans.spfQuotSub ((Opens.map (spfToSpecBase R)).obj V) hle0
  have htailL := presheaf_map_comp₃ XI.presheaf
    (homOfLE hsub0).op (homOfLE hWV).op (homOfLE hUW).op (homOfLE hUV').op
  have hl : (XI.presheaf.map (homOfLE hUW).op).hom
      ((XI.presheaf.map (homOfLE hWV).op).hom ((spfToSpecApp R V s).1 I)) =
      (fI.app V ≫ XI.presheaf.map (homOfLE hUV).op).hom s := by
    have hm : (ψ.hom.app V ≫ (gI.app ((Opens.map ψ.hom.base).obj V) ≫
        XI.presheaf.map (homOfLE hsub0).op)) ≫
        (XI.presheaf.map (homOfLE hWV).op ≫ XI.presheaf.map (homOfLE hUW).op) =
        fI.app V ≫ XI.presheaf.map (homOfLE hUV).op :=
      ((Category.assoc _ _ _).trans (congrArg (ψ.hom.app V ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg _ htailL)))).trans
        (scheme_comp_app_res gI ψ.hom fI hcomp V U₀ hUV hUV').symm
    exact ConcreteCategory.congr_hom hm s
  let mR := XI.presheaf.map (homOfLE hUB).op
  have hr : (Spec R).presheaf.map (homOfLE hBV).op ≫ (fI.app B ≫ mR) =
      fI.app V ≫ XI.presheaf.map (homOfLE hUV).op :=
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ mR) (fI.c.naturality (homOfLE hBV).op))).trans
      (Category.assoc _ _ _)).trans
      (congrArg (fI.app V ≫ ·)
        (presheaf_map_comp₂ XI.presheaf
          (homOfLE ((Opens.map fI.base).map (homOfLE hBV)).le).op
          (homOfLE hUB).op (homOfLE hUV).op))
  refine hl.trans ((ConcreteCategory.congr_hom hr.symm s).trans ?_)
  exact (congrArg (fI.app B ≫ mR).hom hs).trans (map_zero (fI.app B ≫ mR).hom)

private lemma compact_cover_basicOpen_raw {R₀ : Type u} [CommRing R₀]
    (V : Opens (PrimeSpectrum R₀)) (J : Ideal R₀)
    (W : Opens (PrimeSpectrum (R₀ ⧸ J))) (hWK : IsCompact (W : Set (PrimeSpectrum (R₀ ⧸ J))))
    (hWV : ∀ q ∈ W, PrimeSpectrum.comap (Ideal.Quotient.mk J) q ∈ V) :
    ∃ (F : Finset R₀), (∀ a ∈ F, PrimeSpectrum.basicOpen a ≤ V) ∧
      ∀ q ∈ W, ∃ a ∈ F, q ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk J a) := by
  classical
  have hcov : ∀ q : W, ∃ a : R₀, PrimeSpectrum.basicOpen a ≤ V ∧
      q.1 ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk J a) := fun q => by
    obtain ⟨_, ⟨a, rfl⟩, hqa, haV⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp
        (PrimeSpectrum.isBasis_basic_opens (R := R₀)) (hWV q.1 q.2)
    exact ⟨a, haV, hqa⟩
  choose aFn haV hqa using hcov
  obtain ⟨G, hG⟩ := hWK.elim_finite_subcover
    (fun q : W => (PrimeSpectrum.basicOpen (Ideal.Quotient.mk J (aFn q)) :
      Set (PrimeSpectrum (R₀ ⧸ J))))
    (fun q => (PrimeSpectrum.basicOpen (Ideal.Quotient.mk J (aFn q))).isOpen)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqa ⟨q, hq⟩⟩)
  refine ⟨G.image aFn, ?_, fun q hq => ?_⟩
  · intro a ha
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
    exact haV w
  · obtain ⟨w, hwG, hqw⟩ := Set.mem_iUnion₂.mp (hG hq)
    exact ⟨aFn w, Finset.mem_image_of_mem aFn hwG, hqw⟩

private lemma spfToSpecApp_zero_of_cover (R : CommRingCat.{u}) (V : Opens (Spec R).carrier)
    (I : DefIdeal (discreteAdmissible.obj R))
    (W : Opens (Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I.1))).carrier)
    (hWV : W ≤ spfQuotOpen I ((Opens.map (spfToSpecBase R)).obj V))
    (F : Finset R.carrier)
    (hFV : ∀ a ∈ F, (PrimeSpectrum.basicOpen a : Opens (Spec R).carrier) ≤ V)
    (hcov : ∀ q ∈ W, ∃ a ∈ F,
      q ∈ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I.1 a) :
        Opens (Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I.1))).carrier))
    (s : ((Spec R).presheaf.obj (op V)).carrier)
    (hs : ∀ (a : R.carrier) (ha : a ∈ F),
      ((Spec R).presheaf.map (homOfLE (hFV a ha)).op).hom s = 0) :
    ((Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I.1))).presheaf.map
      (homOfLE hWV).op).hom ((spfToSpecApp R V s).1 I) = 0 := by
  let XI := Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I.1))
  refine scheme_section_eq_zero (X := XI) W _ fun q hq => ?_
  obtain ⟨a, haF, hqa⟩ := hcov q hq
  let bI : Opens XI.carrier := PrimeSpectrum.basicOpen (Ideal.Quotient.mk I.1 a)
  exact ⟨W ⊓ bI, inf_le_left, ⟨hq, hqa⟩,
    spfToSpecApp_res_zero R V I W hWV (PrimeSpectrum.basicOpen a) (hFV a haF)
      (W ⊓ bI) inf_le_left (fun _ hz => hz.2) s (hs a haF)⟩

private lemma spfToSpecApp_vanish (R : CommRingCat.{u}) (V : Opens (Spec R).carrier)
    (p : SpfBasisIdx (discreteAdmissible.obj R) ((Opens.map (spfToSpecBase R)).obj V)) :
    ∃ (α : Type u) (F : Finset α) (c : α → CompactLe V),
      ∀ s : ((Spec R).presheaf.obj (op V)).carrier,
        (∀ a ∈ F, schemeProjRes (Spec R) (c a) s = 0) →
        spfProjRes p (spfToSpecApp R V s) = 0 :=
  let ⟨F, hFV, hcov⟩ :=
    compact_cover_basicOpen_raw (R₀ := R.carrier) V p.1.1 p.2.1 p.2.2.1 p.2.2.2
  have hFV' : ∀ a ∈ F, (PrimeSpectrum.basicOpen a : Opens (Spec R).carrier) ≤ V := hFV
  let cFn : {a : R.carrier // a ∈ F} → CompactLe V := fun a =>
    ⟨PrimeSpectrum.basicOpen a.1, PrimeSpectrum.isCompact_basicOpen a.1, hFV' a.1 a.2⟩
  let Sub := {a : R.carrier // a ∈ F}
  let ft : Fintype Sub := Fintype.ofFinite Sub
  ⟨Sub, @Finset.univ Sub ft, cFn,
    fun s hs => spfToSpecApp_zero_of_cover R V p.1 p.2.1 p.2.2.2 F hFV' hcov s
      fun a ha => hs ⟨a, ha⟩ (@Finset.mem_univ Sub ft ⟨a, ha⟩)⟩

private lemma spfToSpecApp_cont (R : CommRingCat.{u}) (V : Opens (Spec R).carrier) :
    @Continuous ((schemeTopPresheaf (Spec R)).obj (op V)).carrier
      ((spfPresheaf (discreteAdmissible.obj R)).obj
        (op ((Opens.map (spfToSpecBase R)).obj V))).carrier
      ((schemeTopPresheaf (Spec R)).obj (op V)).topSpace
      ((spfPresheaf (discreteAdmissible.obj R)).obj
        (op ((Opens.map (spfToSpecBase R)).obj V))).topSpace
      (spfToSpecApp R V) :=
  inducedTopCommRing_continuous_of_finset
    (schemeProjRes (Spec R) (U := V))
    (spfProjRes (A := discreteAdmissible.obj R) (U := (Opens.map (spfToSpecBase R)).obj V))
    (spfToSpecApp R V)
    (spfToSpecApp_vanish R V)

private noncomputable def spfToSpecCNat (R : CommRingCat.{u}) :
    (schemeTLRS (Spec R)).toLRS.presheaf ⟶
      (Opens.map (spfToSpecBase R)).op ⋙ (spfTLRS (discreteAdmissible.obj R)).toLRS.presheaf where
  app V := CommRingCat.ofHom (spfToSpecApp R V.unop)
  naturality _ _ i := CommRingCat.hom_ext (RingHom.ext fun s =>
    Subtype.ext (funext fun _ =>
      (congrArg (spfQuotTrans _ bot_le)
        (ConcreteCategory.congr_hom ((discSpecIso R).hom.c.naturality i) s)).trans
        (spfQuotTrans_res (fun _ h => leOfHom i.unop h) bot_le _)))

private lemma spfToSpec_isLocal (R : CommRingCat.{u})
    (x : spfCarrier (discreteAdmissible.obj R)) :
    IsLocalHom (({ base := spfToSpecBase R, c := spfToSpecCNat R } :
      (spfTLRS (discreteAdmissible.obj R)).toLRS.toPresheafedSpace ⟶
        (schemeTLRS (Spec R)).toLRS.toPresheafedSpace).stalkMap x).hom := by
  refine ⟨fun z hz => ?_⟩
  let A := discreteAdmissible.obj R
  let I0 := discBotIdeal R
  let ψ := discSpecIso R
  obtain ⟨V, hxV, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := CommRingCat.{u}) (Spec R).presheaf z
  have hsg := presheaf_map_push_germ (spfToSpecBase R) (Spec R).presheaf
    (spfPresheaf A ⋙ forgetTop) (spfToSpecCNat R) V x hxV s
  have hz' : IsUnit ((TopCat.Presheaf.germ (spfPresheaf A ⋙ forgetTop)
      ((Opens.map (spfToSpecBase R)).obj V) x hxV).hom (spfToSpecApp R V s)) := hsg ▸ hz
  let q := ψ.inv.base x.1
  have hq : quotToSpf I0 q = x := Subtype.ext (discSpecIso_inv_hom_pt R x.1)
  rw [spfStalk_isUnit_iff I0 hq, spfStalkEval_germ I0 hq _ hxV] at hz'
  have hid := spfQuotTrans_refl_apply ((Opens.map (spfToSpecBase R)).obj V) I0 bot_le
    ((ψ.hom.app V).hom s)
  have hqV : ψ.hom.base q ∈ V :=
    show ψ.hom.base (ψ.inv.base x.1) ∈ V from (discSpecIso_inv_hom_pt R x.1).symm ▸ hxV
  have hz0 : IsUnit (((Spec (CommRingCat.of (A.obj.carrier ⧸ I0.1))).presheaf.germ
      ((Opens.map ψ.hom.base).obj V) q hqV).hom ((ψ.hom.app V).hom s)) := hid ▸ hz'
  have hψg := presheaf_map_push_germ ψ.hom.base (Spec R).presheaf
    (Spec (CommRingCat.of (A.obj.carrier ⧸ I0.1))).presheaf ψ.hom.c V q hqV s
  have hu := isLocal_of_eq _ (ψ.hom.toLRSHom.prop q) hψg hz0
  have hgen : ∀ (p : (Spec R).carrier) (hp : p = ψ.hom.base q) (hpV : p ∈ V),
      IsUnit (((Spec R).presheaf.germ V p hpV).hom s) := by
    rintro _ rfl _; exact hu
  exact hgen x.1 (congrArg Subtype.val hq).symm hxV

private noncomputable def spfToSpecMor (R : CommRingCat.{u}) :
    spfTLRS (discreteAdmissible.obj R) ⟶ schemeTLRS (Spec R) where
  toLRSHom :=
    { base := spfToSpecBase R
      c := spfToSpecCNat R
      prop := spfToSpec_isLocal R }
  continuous_app := spfToSpecApp_cont R

private lemma specToSpf_hom_inv_val (R : CommRingCat.{u}) (V : Opens (Spec R).carrier)
    (s : (Spec R).presheaf.obj (op V)) :
    specToSpfApp R ((Opens.map (spfToSpecBase R)).obj V) (spfToSpecApp R V s) = s := by
  let I0 := discBotIdeal R
  let ψ := discSpecIso R
  let UV := (Opens.map (spfToSpecBase R)).obj V
  have hid := spfQuotTrans_refl_apply UV I0 bot_le ((ψ.hom.app V).hom s)
  have hsc := (scheme_id_app_res V le_rfl).symm.trans
    (scheme_comp_app_res ψ.inv ψ.hom (𝟙 (Spec R)) ψ.inv_hom_id V V le_rfl (specToSpfSub R UV))
  let m : (Spec (CommRingCat.of ((discreteAdmissible.obj R).obj.carrier ⧸ I0.1))).presheaf.obj
      (op (spfQuotOpen I0 UV)) ⟶ (Spec R).presheaf.obj (op V) :=
    ψ.inv.app (spfQuotOpen I0 UV) ≫ (Spec R).presheaf.map (homOfLE (specToSpfSub R UV)).op
  exact (congrArg m.hom hid).trans (ConcreteCategory.congr_hom hsc.symm s)

private lemma tlrs_comp_eq_id {X Y : TopLocallyRingedSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ X)
    (hb : ∀ x : X.carrier, g.toLRSHom.base (f.toLRSHom.base x) = x)
    (hc : ∀ (U : Opens X.carrier) (s : (X.presheaf.obj (op U)).carrier),
      (X.presheaf.map (homOfLE (fun x (hx : x ∈ U) =>
        show g.toLRSHom.base (f.toLRSHom.base x) ∈ U from (hb x).symm ▸ hx)).op).hom
        ((f.appTop ((Opens.map g.toLRSHom.base).obj U)).hom
          ((g.appTop U).hom s)) = s) :
    f ≫ g = 𝟙 X := by
  have hbase : (f ≫ g).toLRSHom.base = (𝟙 X : X ⟶ X).toLRSHom.base := TopCat.ext hb
  exact tlrs_hom_ext hbase hc

private lemma specToSpf_hom_inv (R : CommRingCat.{u}) :
    specToSpfMor R ≫ spfToSpecMor R = 𝟙 (schemeTLRS (Spec R)) :=
  tlrs_comp_eq_id (specToSpfMor R) (spfToSpecMor R) (fun _ => rfl) fun V s =>
    (ConcreteCategory.congr_hom ((Spec R).presheaf.map_id (op V))
      (specToSpfApp R ((Opens.map (spfToSpecBase R)).obj V) (spfToSpecApp R V s))).trans
      (specToSpf_hom_inv_val R V s)

private lemma specToSpf_inv_hom_val (R : CommRingCat.{u})
    (U : Opens (spfCarrier (discreteAdmissible.obj R)))
    (s : spfSectionSubring (discreteAdmissible.obj R) U) :
    spfToSpecApp R ((Opens.map (specToSpfBase R)).obj U) (specToSpfApp R U s) = s := by
  let A := discreteAdmissible.obj R
  let I0 := discBotIdeal R
  let ψ := discSpecIso R
  refine Subtype.ext (funext fun I => ?_)
  refine (congrArg (spfQuotTrans U (bot_le : I0.1 ≤ I.1)) ?_).trans (s.2 (bot_le : I0.1 ≤ I.1))
  let X₀ := Spec (CommRingCat.of (A.obj.carrier ⧸ I0.1))
  have hsub2 : spfQuotOpen I0 U ≤
      (Opens.map ψ.hom.base).obj ((Opens.map ψ.inv.base).obj (spfQuotOpen I0 U)) :=
    fun q hq => specToSpfSub R U hq
  have hsc := (scheme_id_app_res (spfQuotOpen I0 U) le_rfl).symm.trans
    (scheme_comp_app_res ψ.hom ψ.inv (𝟙 X₀) ψ.hom_inv_id
      (spfQuotOpen I0 U) (spfQuotOpen I0 U) le_rfl hsub2)
  have hmc : (ψ.inv.app (spfQuotOpen I0 U) ≫
        (Spec R).presheaf.map (homOfLE (specToSpfSub R U)).op) ≫
      ψ.hom.app ((Opens.map (specToSpfBase R)).obj U) = 𝟙 _ :=
    ((Category.assoc _ _ _).trans (congrArg (ψ.inv.app (spfQuotOpen I0 U) ≫ ·)
      (ψ.hom.c.naturality (homOfLE (specToSpfSub R U)).op))).trans hsc.symm
  exact ConcreteCategory.congr_hom hmc (s.1 I0)

private lemma specToSpf_inv_hom (R : CommRingCat.{u}) :
    spfToSpecMor R ≫ specToSpfMor R = 𝟙 (spfTLRS (discreteAdmissible.obj R)) :=
  tlrs_comp_eq_id (spfToSpecMor R) (specToSpfMor R) (fun _ => rfl) fun U s =>
    (spfResRingHom_self U (fun _ hx => hx)
      (spfToSpecApp R ((Opens.map (specToSpfBase R)).obj U) (specToSpfApp R U s))).trans
      (specToSpf_inv_hom_val R U s)

private noncomputable def specTLRSIso (R : CommRingCat.{u}) :
    schemeTLRS (Spec R) ≅ spfTLRS (discreteAdmissible.obj R) where
  hom := specToSpfMor R
  inv := spfToSpecMor R
  hom_inv_id := specToSpf_hom_inv R
  inv_hom_id := specToSpf_inv_hom R

private lemma tlrs_isOpenImmersion_of_iso {W X : TopLocallyRingedSpace.{u}} (e : W ≅ X) :
    TopLocallyRingedSpace.IsOpenImmersion e.hom := by
  let hhomeo : W.carrier ≃ₜ X.carrier :=
    TopCat.homeoOfIso
      { hom := e.hom.toLRSHom.base
        inv := e.inv.toLRSHom.base
        hom_inv_id := congrArg (fun k => k.toLRSHom.base) e.hom_inv_id
        inv_hom_id := congrArg (fun k => k.toLRSHom.base) e.inv_hom_id }
  refine ⟨hhomeo.isOpenEmbedding, fun V => ?_⟩
  let imV : Opens X.carrier :=
    ⟨e.hom.toLRSHom.base '' (V : Set W.carrier), hhomeo.isOpenEmbedding.isOpenMap _ V.isOpen⟩
  have hpre : imV ≤ (Opens.map e.inv.toLRSHom.base).obj V := by
    rintro _ ⟨y, hy, rfl⟩
    show e.inv.toLRSHom.base (e.hom.toLRSHom.base y) ∈ V
    have hy' : e.inv.toLRSHom.base (e.hom.toLRSHom.base y) = y := hhomeo.symm_apply_apply y
    rwa [hy']
  have hsubV : V ≤ (Opens.map e.hom.toLRSHom.base).obj imV := fun y hy => ⟨y, hy, rfl⟩
  let invM : W.presheaf.obj (op V) ⟶ X.presheaf.obj (op imV) :=
    e.inv.appTop V ≫ X.presheaf.map (homOfLE hpre).op
  refine ⟨⟨invM, ?_, ?_⟩⟩
  · have hnat : W.presheaf.map (homOfLE hsubV).op ≫ e.inv.appTop V =
        e.inv.appTop ((Opens.map e.hom.toLRSHom.base).obj imV) ≫
          X.presheaf.map (homOfLE (fun _ h => hsubV h)).op :=
      topCommRingHom_ext (CommRingCat.hom_ext_iff.mp
        (e.inv.toLRSHom.c.naturality (homOfLE hsubV).op))
    have hgen : ∀ (k : X ⟶ X) (hk : k = 𝟙 X)
        (hs : imV ≤ (Opens.map k.toLRSHom.base).obj imV),
        k.appTop imV ≫ X.presheaf.map (homOfLE hs).op = 𝟙 _ := by
      rintro _ rfl hs
      exact (Category.id_comp _).trans
        ((congrArg X.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans (X.presheaf.map_id _))
    have hmid : (W.presheaf.map (homOfLE hsubV).op ≫ e.inv.appTop V) ≫
        X.presheaf.map (homOfLE hpre).op =
        e.inv.appTop ((Opens.map e.hom.toLRSHom.base).obj imV) ≫
          X.presheaf.map (homOfLE (fun x hx => hsubV (hpre hx))).op :=
      (congrArg (· ≫ _) hnat).trans
        ((Category.assoc _ _ _).trans (congrArg _ (presheaf_map_comp₂ X.presheaf _ _ _)))
    exact ((Category.assoc _ _ _).trans (congrArg (e.hom.appTop imV ≫ ·)
      ((Category.assoc _ _ _).symm.trans hmid))).trans
      ((Category.assoc _ _ _).symm.trans (hgen (e.inv ≫ e.hom) e.inv_hom_id _))
  · have hnat : X.presheaf.map (homOfLE hpre).op ≫ e.hom.appTop imV =
        e.hom.appTop ((Opens.map e.inv.toLRSHom.base).obj V) ≫
          W.presheaf.map (homOfLE (fun _ h => hpre h)).op :=
      topCommRingHom_ext (CommRingCat.hom_ext_iff.mp
        (e.hom.toLRSHom.c.naturality (homOfLE hpre).op))
    have hgen : ∀ (k : W ⟶ W) (hk : k = 𝟙 W)
        (hs : V ≤ (Opens.map k.toLRSHom.base).obj V),
        k.appTop V ≫ W.presheaf.map (homOfLE hs).op = 𝟙 _ := by
      rintro _ rfl hs
      exact (Category.id_comp _).trans
        ((congrArg W.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans (W.presheaf.map_id _))
    have hmid : (X.presheaf.map (homOfLE hpre).op ≫ e.hom.appTop imV) ≫
        W.presheaf.map (homOfLE hsubV).op =
        e.hom.appTop ((Opens.map e.inv.toLRSHom.base).obj V) ≫
          W.presheaf.map (homOfLE (fun y hy => hpre (hsubV hy))).op :=
      (congrArg (· ≫ _) hnat).trans
        ((Category.assoc _ _ _).trans (congrArg _ (presheaf_map_comp₂ W.presheaf _ _ _)))
    exact ((Category.assoc _ _ _).trans (congrArg (e.inv.appTop V ≫ ·)
      ((Category.assoc _ _ _).symm.trans hmid))).trans
      ((Category.assoc _ _ _).symm.trans (hgen (e.hom ≫ e.inv) e.hom_inv_id _))

private lemma tlrs_isOpenImmersion_comp {W Y X : TopLocallyRingedSpace.{u}}
    {f : W ⟶ Y} {g : Y ⟶ X}
    (hf : TopLocallyRingedSpace.IsOpenImmersion f)
    (hg : TopLocallyRingedSpace.IsOpenImmersion g) :
    TopLocallyRingedSpace.IsOpenImmersion (f ≫ g) := by
  refine ⟨hg.1.comp hf.1, fun V => ?_⟩
  let U := immImg f hf V
  let Z := immImg g hg U
  have hZ : (⟨(f ≫ g).toLRSHom.base '' (V : Set W.carrier),
      (hg.1.comp hf.1).isOpenMap _ V.isOpen⟩ : Opens X.carrier) = Z := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => ⟨f.toLRSHom.base y, ⟨y, hy, rfl⟩, h⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, h⟩ => ⟨y, hy, h⟩⟩
  have hiso : IsIso ((immIso g hg U).hom ≫ (immIso f hf V).hom) := inferInstance
  have hsubU : U ≤ (Opens.map g.toLRSHom.base).obj Z := Set.subset_preimage_image g.toLRSHom.base _
  have hsubV : V ≤ (Opens.map f.toLRSHom.base).obj U := Set.subset_preimage_image f.toLRSHom.base _
  have hn : Y.presheaf.map (homOfLE hsubU).op ≫ f.appTop U =
      f.appTop ((Opens.map g.toLRSHom.base).obj Z) ≫
        W.presheaf.map (homOfLE (fun _ h => hsubU h)).op :=
    topCommRingHom_ext (CommRingCat.hom_ext_iff.mp (f.toLRSHom.c.naturality (homOfLE hsubU).op))
  have heq : (f ≫ g).appTop Z ≫
      W.presheaf.map (homOfLE (fun y hy => hsubU (hsubV hy))).op =
      (immIso g hg U).hom ≫ (immIso f hf V).hom := by
    have hr : (immIso g hg U).hom ≫ (immIso f hf V).hom =
        g.appTop Z ≫ (f.appTop ((Opens.map g.toLRSHom.base).obj Z) ≫
          W.presheaf.map (homOfLE (fun y hy => hsubU (hsubV hy))).op) :=
      (Category.assoc _ _ _).trans (congrArg (g.appTop Z ≫ ·)
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (presheaf_map_comp₂ W.presheaf _ _ _)))))
    exact (Category.assoc (g.appTop Z) (f.appTop _) _).trans hr.symm
  have hgen : ∀ (Z' : Opens X.carrier) (hZ' : Z' = Z)
      (hs : V ≤ (Opens.map (f ≫ g).toLRSHom.base).obj Z'),
      IsIso ((f ≫ g).appTop Z' ≫ W.presheaf.map (homOfLE hs).op) := by
    rintro _ rfl _; exact heq.symm ▸ hiso
  exact hgen _ hZ _

private lemma schemeTLRS_isFormalScheme (S : Scheme.{u}) :
    IsFormalScheme (schemeTLRS S) := by
  intro x
  obtain ⟨U, hUA, hxU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show x ∈ (⊤ : S.Opens) from trivial)
  let R := Γ(S, U)
  let US : Scheme.{u} := AlgebraicGeometry.Scheme.Opens.toScheme U
  let uIota : US ⟶ S := AlgebraicGeometry.Scheme.Opens.ι U
  let aIso : US ≅ Spec R := hUA.isoSpec
  let e : spfTLRS (discreteAdmissible.obj R) ≅ schemeTLRS US :=
    (specTLRSIso R).symm ≪≫
      { hom := schemeTLRSMap aIso.inv
        inv := schemeTLRSMap aIso.hom
        hom_inv_id := topLRSHom_ext (congrArg (fun k => k.toLRSHom) aIso.inv_hom_id)
        inv_hom_id := topLRSHom_ext (congrArg (fun k => k.toLRSHom) aIso.hom_inv_id) }
  refine ⟨discreteAdmissible.obj R, spfPresheaf_isTopSheaf _, spfPresheaf_isRingSheaf _,
    spfPresheaf_isLocal _, e.hom ≫ schemeTLRSMap uIota,
    tlrs_isOpenImmersion_comp (tlrs_isOpenImmersion_of_iso e)
      (schemeTLRSMap_isOpenImmersion uIota), ?_⟩
  obtain ⟨uPt, huPt⟩ : x ∈ Set.range uIota.base := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]; exact hxU
  refine ⟨e.inv.toLRSHom.base uPt, ?_⟩
  have h1 : e.hom.toLRSHom.base (e.inv.toLRSHom.base uPt) = uPt :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.toLRSHom.base) e.inv_hom_id) uPt
  exact (congrArg uIota.base h1).trans huPt

private noncomputable def schemeToFormal : Scheme.{u} ⥤ FormalScheme.{u} where
  obj S := ⟨schemeTLRS S, schemeTLRS_isFormalScheme S⟩
  map f := ObjectProperty.homMk (schemeTLRSMap f)
  map_id _ := ObjectProperty.hom_ext _ (topLRSHom_ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (topLRSHom_ext rfl)

private noncomputable def specToFormalIso (R : CommRingCat.{u}) :
    schemeToFormal.obj (Spec R) ≅ (specFormal spfFunctor).obj (op R) :=
  ObjectProperty.isoMk _ (specTLRSIso R)

private lemma specTLRSIso_global_val (R : CommRingCat.{u}) (a : R.carrier) :
    specToSpfApp R ⊤ ((spfGlobalHom (discreteAdmissible.obj R)).hom a) =
      (Scheme.ΓSpecIso R).inv.hom a := by
  let rIso := discRingIso R
  let topR : Opens (Spec R).carrier :=
    (Opens.map (Spec.map rIso.inv).base).obj (spfQuotOpen (discBotIdeal R) ⊤)
  have hid : (Spec R).presheaf.map (homOfLE (specToSpfSub R ⊤)).op =
      𝟙 ((Spec R).presheaf.obj (op topR)) :=
    (congrArg (Spec R).presheaf.map (Subsingleton.elim _ (𝟙 (op topR)))).trans
      ((Spec R).presheaf.map_id (op topR))
  have htail : (discSpecIso R).inv.app (spfQuotOpen (discBotIdeal R) ⊤) ≫
      (Spec R).presheaf.map (homOfLE (specToSpfSub R ⊤)).op = (Spec.map rIso.inv).appTop :=
    (congrArg ((Spec.map rIso.inv).app _ ≫ ·) hid).trans (Category.comp_id _)
  exact (ConcreteCategory.congr_hom htail _).trans
    ((ConcreteCategory.congr_hom (gammaSpecIso_inv_nat rIso.inv) (rIso.hom.hom a)).trans
      (congrArg (Scheme.ΓSpecIso R).inv.hom (ConcreteCategory.congr_hom rIso.hom_inv_id a)))

private lemma specTLRSIso_global (R : CommRingCat.{u}) :
    spfGlobalHom (discreteAdmissible.obj R) ≫ (specTLRSIso R).hom.appTop ⊤ =
      { hom := (Scheme.ΓSpecIso R).inv.hom
        continuous_hom := continuous_bot } :=
  topCommRingHom_ext (RingHom.ext (specTLRSIso_global_val R))

private lemma specToFormalIso_natural {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (specToFormalIso S).inv ≫ schemeToFormal.map (Spec.map φ) =
      (specFormal spfFunctor).map φ.op ≫ (specToFormalIso R).inv := by
  suffices h : schemeToFormal.map (Spec.map φ) ≫ (specToFormalIso R).hom =
      (specToFormalIso S).hom ≫ (specFormal spfFunctor).map φ.op by
    have h1 := congrArg ((specToFormalIso S).inv ≫ · ≫ (specToFormalIso R).inv) h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h1
  apply (spfAdjunction.homEquiv (schemeToFormal.obj (Spec S)) (discreteAdmissible.obj R)).injective
  have hnl := spfAdjunction.natural_left (schemeToFormal.map (Spec.map φ))
    (discreteAdmissible.obj R) (specToFormalIso R).hom
  have hnr := spfAdjunction.natural_right (schemeToFormal.obj (Spec S))
    (discreteAdmissible.map φ) (specToFormalIso S).hom
  refine (hnl.trans (congrArg (· ≫ (schemeTLRSMap (Spec.map φ)).appTop ⊤)
    (specTLRSIso_global R))).trans (Eq.trans ?_
    (hnr.trans (congrArg ((discreteAdmissible.map φ).hom ≫ ·) (specTLRSIso_global S))).symm)
  exact topCommRingHom_ext (CommRingCat.hom_ext_iff.mp (gammaSpecIso_inv_nat φ))

/-! ### Part 3: Power-Series Limit `k[[X]] = lim_n B_n[X]/(X^{n+1})` and Disproof -/

private noncomputable def psTopRing : TopCommRing.{u} :=
  inducedTopCommRing (PowerSeries BaseField.{u})
    (fun n : ULift.{u} ℕ => TruncPoly BaseField.{u} n.down)
    (fun n : ULift.{u} ℕ => psTrunc BaseField.{u} n.down)

private noncomputable def psInvPair (g : PowerSeries BaseField.{u}) :
    (n : ℕ) → Fin (n + 1) → BaseField.{u}
  | 0 => fun _ => 1
  | m + 1 => fun j =>
      if hj : j.1 < m + 1 then psInvPair g m ⟨j.1, hj⟩
      else - ∑ i : Fin (m + 1), psInvPair g m i * PowerSeries.coeff (m + 1 - i.1) g

private lemma psInvPair_lt (g : PowerSeries BaseField.{u}) :
    ∀ {a b : ℕ} (h : a ≤ b) (i : Fin (a + 1)),
      psInvPair g b ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩ = psInvPair g a i
  | _, _, h, i => by
    induction h with
    | refl => rfl
    | @step k h ih =>
      have hlt : i.1 < k + 1 := Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)
      exact (dif_pos hlt).trans ih

private lemma ps_isUnit_of_coeff_zero_eq_one {g : PowerSeries BaseField.{u}}
    (hc1 : PowerSeries.coeff 0 g = 1) : IsUnit g := by
  let invC : ℕ → BaseField.{u} := fun n => psInvPair g n (Fin.last n)
  have hinv0 : invC 0 = 1 := rfl
  have hinvS : ∀ m : ℕ, invC (m + 1) =
      - ∑ i : Fin (m + 1), invC i.1 * PowerSeries.coeff (m + 1 - i.1) g := fun m => by
    change dite (m + 1 < m + 1) _ _ = _
    rw [dif_neg (lt_irrefl (m + 1))]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (· * PowerSeries.coeff (m + 1 - i.1) g)
      (psInvPair_lt g (Nat.le_of_lt_succ i.2) (Fin.last i.1))
  refine IsUnit.of_mul_eq_one (PowerSeries.mk invC) (PowerSeries.ext fun n => ?_)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, PowerSeries.coeff_mk, hc1, hinv0, mul_one, if_true]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', Nat.sub_zero, hc1, one_mul, PowerSeries.coeff_mk, hinvS m]
    have hsum : ∑ x ∈ Finset.range (m + 1),
        PowerSeries.coeff (x + 1) g * PowerSeries.coeff (m + 1 - (x + 1)) (PowerSeries.mk invC) =
        ∑ i : Fin (m + 1), invC i.1 * PowerSeries.coeff (m + 1 - i.1) g := by
      have h1 : ∑ x ∈ Finset.range (m + 1),
          PowerSeries.coeff (x + 1) g *
            PowerSeries.coeff (m + 1 - (x + 1)) (PowerSeries.mk invC) =
          ∑ x ∈ Finset.range (m + 1),
            PowerSeries.coeff (m + 1 - x) g * invC x := by
        rw [← Finset.sum_range_reflect
          (fun k => PowerSeries.coeff (k + 1) g *
            PowerSeries.coeff (m + 1 - (k + 1)) (PowerSeries.mk invC)) (m + 1)]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxm : x ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
        have ha : m + 1 - 1 - x + 1 = m + 1 - x := by omega
        have hb : m + 1 - (m + 1 - x) = x := by omega
        rw [ha, hb, PowerSeries.coeff_mk]
      rw [h1, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum, add_neg_cancel]

private lemma ps_isUnit_of_constantCoeff_ne_zero {g : PowerSeries BaseField.{u}}
    (hc : PowerSeries.constantCoeff g ≠ 0) : IsUnit g := by
  let c : BaseField.{u} := PowerSeries.constantCoeff g
  have h1 : PowerSeries.coeff 0 (PowerSeries.C c⁻¹ * g) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C]
    exact inv_mul_cancel₀ hc
  obtain ⟨u, hu⟩ := ps_isUnit_of_coeff_zero_eq_one h1
  refine IsUnit.of_mul_eq_one (PowerSeries.C c⁻¹ * ↑u⁻¹) ?_
  calc
    g * (PowerSeries.C c⁻¹ * ↑u⁻¹) = (PowerSeries.C c⁻¹ * g) * ↑u⁻¹ := by
      rw [← mul_assoc, mul_comm g (PowerSeries.C c⁻¹)]
    _ = ↑u * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

private lemma psIdealX_pow_eq_ker (n : ℕ) :
    ((Ideal.span ({PowerSeries.X} : Set (PowerSeries BaseField.{u}))) ^ (n + 1) :
      Ideal (PowerSeries BaseField.{u})) =
      RingHom.ker (psTrunc BaseField.{u} n) :=
  Ideal.ext fun f => (mem_ker_psTrunc_iff n f).symm

private lemma psTrunc_zero_iff (n : ℕ) (f : PowerSeries BaseField.{u}) :
    psTrunc BaseField.{u} n f = 0 ↔ ∀ m ≤ n, PowerSeries.coeff m f = 0 := by
  rw [mem_ker_psTrunc_iff n f, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h m hm => h m (Nat.lt_succ_of_le hm), fun h m hm => h m (Nat.le_of_lt_succ hm)⟩

private lemma psTopRing_isAdmissible : IsAdmissibleRing psTopRing.{u}.carrier := by
  let _ : TopologicalSpace (PowerSeries BaseField.{u}) := psTopRing.{u}.topSpace
  let _ : IsTopologicalRing (PowerSeries BaseField.{u}) := psTopRing.{u}.isTopRing
  let IX : Ideal (PowerSeries BaseField.{u}) := Ideal.span {PowerSeries.X}
  have hker_open : ∀ n : ℕ, IsOpen (RingHom.ker (psTrunc BaseField.{u} n) :
      Set (PowerSeries BaseField.{u})) := fun n => by
    rw [isOpen_iff_mem_nhds]
    intro f hf
    have h0 := inducedTopCommRing_ker_mem_nhds
      (fun m : ULift.{u} ℕ => psTrunc BaseField.{u} m.down) ⟨n⟩
    have hc := (continuous_add_const (-f)).continuousAt (x := f)
    rw [ContinuousAt, add_neg_cancel] at hc
    refine Filter.mem_of_superset (hc h0) fun g hg => ?_
    have hgf : g - f ∈ RingHom.ker (psTrunc BaseField.{u} n) :=
      show psTrunc BaseField.{u} n (g - f) = 0 from (sub_eq_add_neg g f).symm ▸ hg
    have hsum := (RingHom.ker (psTrunc BaseField.{u} n)).add_mem hgf hf
    rwa [sub_add_cancel] at hsum
  have hpow_sub : ∀ U ∈ nhds (0 : PowerSeries BaseField.{u}),
      ∃ m : ℕ, m > 0 ∧ ((IX ^ m : Ideal _) : Set (PowerSeries BaseField.{u})) ⊆ U := by
    intro U hU
    obtain ⟨F, hF⟩ := inducedTopCommRing_nhds_zero_mem
      (fun m : ULift.{u} ℕ => psTrunc BaseField.{u} m.down) hU
    let N : ℕ := F.sup ULift.down
    refine ⟨N + 1, Nat.succ_pos N, Set.Subset.trans ?_ hF⟩
    intro f hf
    have hf' : f ∈ RingHom.ker (psTrunc BaseField.{u} N) :=
      (psIdealX_pow_eq_ker.{u} N) ▸ hf
    clear hf; rename' hf' => hf
    refine Set.mem_iInter₂.mpr fun m hm => ?_
    have hf0 : ∀ k ≤ N, PowerSeries.coeff k f = 0 :=
      (psTrunc_zero_iff N f).mp hf
    exact (psTrunc_zero_iff m.down f).mpr
      fun k hk => hf0 k (hk.trans (Finset.le_sup (f := ULift.down) hm))

  have hIX_open : IsOpen (IX : Set (PowerSeries BaseField.{u})) := by
    have h1 : IX = RingHom.ker (psTrunc BaseField.{u} 0) :=
      (pow_one IX).symm.trans (psIdealX_pow_eq_ker.{u} 0)
    exact h1.symm ▸ hker_open 0
  refine ⟨psTopRing.{u}.isTopRing, ?_, ⟨IX, hIX_open, hpow_sub⟩, ?_, ?_⟩
  · intro U hU
    obtain ⟨m, hm, hsub⟩ := hpow_sub U hU
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    refine ⟨IX ^ (n + 1), ?_, hsub⟩
    change IsOpen (((IX ^ (n + 1) : Ideal _) : Set (PowerSeries BaseField.{u})))
    rw [psIdealX_pow_eq_ker.{u} n]; exact hker_open n
  · refine ⟨fun f g hfg => ?_⟩
    have hne : ∃ n : ℕ, PowerSeries.coeff n f ≠ PowerSeries.coeff n g :=
      Classical.byContradiction fun hall =>
        hfg (PowerSeries.ext fun n => Classical.not_not.mp fun hn => hall ⟨n, hn⟩)
    obtain ⟨n, hn⟩ := hne
    let Kn := RingHom.ker (psTrunc BaseField.{u} n)
    have hKn := hker_open n
    refine ⟨(· + f) '' (Kn : Set (PowerSeries BaseField.{u})),
      (· + g) '' (Kn : Set (PowerSeries BaseField.{u})),
      (Homeomorph.addRight f).isOpenMap _ hKn,
      (Homeomorph.addRight g).isOpenMap _ hKn,
      ⟨0, Kn.zero_mem, zero_add f⟩, ⟨0, Kn.zero_mem, zero_add g⟩,
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    have hu0 := (psTrunc_zero_iff n u).mp hu n le_rfl
    have hv0 := (psTrunc_zero_iff n v).mp hv n le_rfl
    have heq' : (v : PowerSeries BaseField.{u}) + g = (u : PowerSeries BaseField.{u}) + f := heq
    have hc : PowerSeries.coeff n v + PowerSeries.coeff n g =
        PowerSeries.coeff n u + PowerSeries.coeff n f :=
      ((map_add (PowerSeries.coeff n) v g).symm.trans (congrArg (PowerSeries.coeff n) heq')).trans
        (map_add (PowerSeries.coeff n) u f)
    rw [hu0, hv0, zero_add, zero_add] at hc
    exact hn hc.symm
  · intro s hs
    let Jk : ∀ k : ℕ, {J : Ideal (PowerSeries BaseField.{u}) //
        @IsOpen (PowerSeries BaseField.{u}) psTopRing.{u}.topSpace (J : Set _)} :=
      fun k => ⟨RingHom.ker (psTrunc BaseField.{u} k), hker_open k⟩
    let cFn : ℕ → BaseField.{u} := fun k =>
      let fk := Classical.choose (Ideal.Quotient.mk_surjective (s (Jk k)))
      PowerSeries.coeff k fk
    let f : PowerSeries BaseField.{u} := PowerSeries.mk cFn
    have hfk : ∀ k : ℕ, Ideal.Quotient.mk (Jk k).1 f = s (Jk k) := fun k => by
      have hspec : ∀ m : ℕ,
          Ideal.Quotient.mk (Jk m).1
            (Classical.choose (Ideal.Quotient.mk_surjective (s (Jk m)))) = s (Jk m) :=
        fun m => Classical.choose_spec (Ideal.Quotient.mk_surjective (s (Jk m)))
      rw [← hspec k, Ideal.Quotient.eq]
      change psTrunc BaseField.{u} k (f - _) = 0
      rw [psTrunc_zero_iff k]
      intro m hm
      rw [map_sub, PowerSeries.coeff_mk]
      have hle : (Jk k).1 ≤ (Jk m).1 := fun g hg => by
        change psTrunc BaseField.{u} k g = 0 at hg
        change psTrunc BaseField.{u} m g = 0
        rw [psTrunc_zero_iff k g] at hg
        rw [psTrunc_zero_iff m g]
        exact fun i hi => hg i (hi.trans hm)
      have hcomp := hs hle
      rw [← hspec k, ← hspec m] at hcomp
      have hcomp' : Ideal.Quotient.mk (Jk m).1
          (Classical.choose (Ideal.Quotient.mk_surjective (s (Jk k)))) =
          Ideal.Quotient.mk (Jk m).1
          (Classical.choose (Ideal.Quotient.mk_surjective (s (Jk m)))) := hcomp
      have hdiff : Classical.choose (Ideal.Quotient.mk_surjective (s (Jk k))) -
          Classical.choose (Ideal.Quotient.mk_surjective (s (Jk m))) ∈ (Jk m).1 :=
        (Submodule.Quotient.eq (Jk m).1).mp hcomp'
      have hcm : PowerSeries.coeff m (Classical.choose (Ideal.Quotient.mk_surjective (s (Jk k)))) -
          PowerSeries.coeff m (Classical.choose (Ideal.Quotient.mk_surjective (s (Jk m)))) = 0 :=
        (map_sub (PowerSeries.coeff m)
          (Classical.choose (Ideal.Quotient.mk_surjective (s (Jk k))))
          (Classical.choose (Ideal.Quotient.mk_surjective (s (Jk m))))).symm.trans
          ((psTrunc_zero_iff m _).mp hdiff m le_rfl)
      exact sub_eq_zero.mpr (sub_eq_zero.mp hcm).symm
    refine ⟨f, fun J => ?_⟩
    let Jset : Set (PowerSeries BaseField.{u}) := (J.1 : Set psTopRing.{u}.carrier)
    have hJopen : @IsOpen (PowerSeries BaseField.{u}) psTopRing.{u}.topSpace Jset := J.2
    have hJ0 : (0 : PowerSeries BaseField.{u}) ∈ Jset := J.1.zero_mem
    have hJnhds : Jset ∈ @nhds (PowerSeries BaseField.{u}) psTopRing.{u}.topSpace 0 :=
      hJopen.mem_nhds hJ0
    obtain ⟨m, hm, hsub⟩ := hpow_sub Jset hJnhds
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hle : (Jk k).1 ≤ J.1 := by
      intro g hg; apply hsub
      change g ∈ ((IX ^ (k + 1) : Ideal (PowerSeries BaseField.{u})) : Set _)
      change g ∈ (IX ^ (k + 1) : Ideal (PowerSeries BaseField.{u}))
      rwa [psIdealX_pow_eq_ker.{u} k]
    rw [← hs hle, ← hfk k]; rfl

private noncomputable def psAdmissible : AdmissibleRing.{u} :=
  ⟨psTopRing.{u}, psTopRing_isAdmissible.{u}⟩

private lemma spfCarrier_ps_subsingleton : Subsingleton (spfCarrier psAdmissible.{u}) := by
  let IX : DefIdeal psAdmissible.{u} :=
    ⟨Ideal.span {PowerSeries.X}, by
      have h1 : (Ideal.span ({PowerSeries.X} : Set (PowerSeries BaseField.{u}))) =
          RingHom.ker (psTrunc BaseField.{u} 0) :=
        (pow_one _).symm.trans (psIdealX_pow_eq_ker.{u} 0)
      change @IsOpen (PowerSeries BaseField.{u}) psTopRing.{u}.topSpace
        ((Ideal.span ({PowerSeries.X} : Set (PowerSeries BaseField.{u})) : Ideal _) : Set _)
      rw [h1]
      exact (@IsOpen.preimage (PowerSeries BaseField.{u}) (TruncPoly BaseField.{u} 0)
        psTopRing.{u}.topSpace ⊥ (psTrunc BaseField.{u} 0)
        (continuous_iInf_dom (i := (⟨0⟩ : ULift.{u} ℕ))
          (@continuous_induced_dom _ _ (psTrunc BaseField.{u} 0) ⊥))
        {0} trivial),
     fun U hU => by
      obtain ⟨F, hF⟩ := inducedTopCommRing_nhds_zero_mem
        (fun m : ULift.{u} ℕ => psTrunc BaseField.{u} m.down) hU
      refine ⟨F.sup ULift.down + 1, Nat.succ_pos _, Set.Subset.trans ?_ hF⟩
      intro g hg
      have hg1 : g ∈ (Ideal.span ({PowerSeries.X} : Set (PowerSeries BaseField.{u}))) ^
          (F.sup ULift.down + 1) := hg
      rw [psIdealX_pow_eq_ker.{u} (F.sup ULift.down)] at hg1
      have hg0 := (psTrunc_zero_iff (F.sup ULift.down) g).mp hg1
      exact Set.mem_iInter₂.mpr fun m (hm : m ∈ F) =>
        (psTrunc_zero_iff m.down g).mpr
          fun k (hk : k ≤ m.down) => hg0 k (hk.trans (Finset.le_sup (f := ULift.down) hm))⟩
  have heq : ∀ p : spfCarrier psAdmissible.{u}, p.1.asIdeal = IX.1 := fun p => by
    refine le_antisymm (fun g hg => ?_) (defIdeal_le_open_prime IX p)
    by_cases hc : PowerSeries.constantCoeff g = 0
    · exact Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr hc)
    · exfalso
      have hu : IsUnit g := ps_isUnit_of_constantCoeff_ne_zero hc
      exact p.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.1.asIdeal hg hu)
  exact ⟨fun p₁ p₂ => Subtype.ext (PrimeSpectrum.ext ((heq p₁).trans (heq p₂).symm))⟩

/-! #### Cofiltered inverse system `discDiag : (ULift ℕ)ᵒᵖ ⥤ CommRingCat` -/

private structure IdxCat : Type u where
  val : ℕ

private instance idxCatSmallCategory : SmallCategory IdxCat.{u} where
  Hom a b := ULift.{u} (PLift (b.val ≤ a.val))
  id a := ⟨⟨le_refl a.val⟩⟩
  comp f g := ⟨⟨g.down.down.trans f.down.down⟩⟩

private def idxMor {a b : ℕ} (h : a ≤ b) : (⟨b⟩ : IdxCat.{u}) ⟶ ⟨a⟩ := ⟨⟨h⟩⟩

private instance idxCatIsCofiltered : IsCofiltered IdxCat.{u} where
  cone_objs X Y :=
    ⟨⟨max X.val Y.val⟩, idxMor (le_max_left X.val Y.val),
      idxMor (le_max_right X.val Y.val), trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, rfl⟩
  nonempty := ⟨⟨0⟩⟩

private structure SubB (n : ℕ) : Type u where
  val : AmbRing.{u}
  prop : val ∈ subB.{u} n

private lemma subB_ext {n : ℕ} {x y : SubB.{u} n} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable instance subBCommRing (n : ℕ) : CommRing (SubB.{u} n) where
  zero := ⟨0, (subB.{u} n).zero_mem⟩
  one := ⟨1, (subB.{u} n).one_mem⟩
  add x y := ⟨x.val + y.val, (subB.{u} n).add_mem x.prop y.prop⟩
  mul x y := ⟨x.val * y.val, (subB.{u} n).mul_mem x.prop y.prop⟩
  neg x := ⟨-x.val, (subB.{u} n).neg_mem x.prop⟩
  sub x y := ⟨x.val - y.val, (subB.{u} n).sub_mem x.prop y.prop⟩
  nsmul k x := ⟨k • x.val, by
    rw [nsmul_eq_mul]; exact (subB.{u} n).mul_mem ((subB.{u} n).natCast_mem k) x.prop⟩
  zsmul k x := ⟨k • x.val, by
    rw [zsmul_eq_mul]; exact (subB.{u} n).mul_mem ((subB.{u} n).intCast_mem k) x.prop⟩
  npow k x := ⟨x.val ^ k, (subB.{u} n).pow_mem x.prop k⟩
  natCast k := ⟨k, (subB.{u} n).natCast_mem k⟩
  intCast k := ⟨k, (subB.{u} n).intCast_mem k⟩
  add_assoc _ _ _ := subB_ext (add_assoc _ _ _)
  zero_add _ := subB_ext (zero_add _)
  add_zero _ := subB_ext (add_zero _)
  add_comm _ _ := subB_ext (add_comm _ _)
  mul_assoc _ _ _ := subB_ext (mul_assoc _ _ _)
  one_mul _ := subB_ext (one_mul _)
  mul_one _ := subB_ext (mul_one _)
  mul_comm _ _ := subB_ext (mul_comm _ _)
  left_distrib _ _ _ := subB_ext (left_distrib _ _ _)
  right_distrib _ _ _ := subB_ext (right_distrib _ _ _)
  zero_mul _ := subB_ext (zero_mul _)
  mul_zero _ := subB_ext (mul_zero _)
  neg_add_cancel _ := subB_ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := subB_ext (sub_eq_add_neg _ _)
  nsmul_zero _ := subB_ext (zero_nsmul _)
  nsmul_succ k _ := subB_ext (succ_nsmul _ k)
  zsmul_zero' _ := subB_ext (zero_zsmul _)
  zsmul_succ' k _ := subB_ext (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := subB_ext (SubNegMonoid.zsmul_neg' k _)
  npow_zero _ := subB_ext (pow_zero _)
  npow_succ k _ := subB_ext (pow_succ _ k)
  natCast_zero := subB_ext Nat.cast_zero
  natCast_succ k := subB_ext (Nat.cast_succ k)
  intCast_ofNat k := subB_ext (Int.cast_natCast k)
  intCast_negSucc k := subB_ext (Int.cast_negSucc k)

private noncomputable def subBConst (n : ℕ) : BaseField.{u} →+* SubB.{u} n where
  toFun c := ⟨algebraMap BaseField.{u} AmbRing.{u} c, (subB.{u} n).algebraMap_mem c⟩
  map_zero' := subB_ext (map_zero _)
  map_one' := subB_ext (map_one _)
  map_add' a b := subB_ext (map_add _ a b)
  map_mul' a b := subB_ext (map_mul _ a b)

private def subBIncl {n m : ℕ} (h : n ≤ m) : SubB.{u} m →+* SubB.{u} n where
  toFun x := ⟨x.val, subB_antitone.{u} h x.prop⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma truncMap_eq_id {R₀ : Type u} [CommRing R₀] (n : ℕ)
    (φ : R₀ →+* R₀) (hφ : ∀ r, φ r = r) :
    truncMap φ (le_refl n) = RingHom.id (TruncPoly R₀ n) :=
  RingHom.ext fun x => truncPoly_ext fun _ hk =>
    (truncCoeff_truncMap φ (le_refl n) hk x).trans (hφ (truncCoeff _ hk x))

private lemma truncMap_eq_comp {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {n₁ n₂ n₃ : ℕ} (h₁ : n₂ ≤ n₁) (h₂ : n₃ ≤ n₂)
    (φ₁ : R₁ →+* R₂) (φ₂ : R₂ →+* R₃) (φ₁₂ : R₁ →+* R₃)
    (hφ : ∀ r, φ₁₂ r = φ₂ (φ₁ r)) :
    truncMap φ₁₂ (h₂.trans h₁) = (truncMap φ₂ h₂).comp (truncMap φ₁ h₁) :=
  RingHom.ext fun x => truncPoly_ext fun _ hk =>
    ((truncCoeff_truncMap φ₁₂ (h₂.trans h₁) hk x).trans (hφ _)).trans
      ((truncCoeff_truncMap φ₂ h₂ hk (truncMap φ₁ h₁ x)).trans
        (congrArg φ₂ (truncCoeff_truncMap φ₁ h₁ (hk.trans h₂) x))).symm

private lemma commRingCat_ofHom_eq_id {R₀ : Type u} [CommRing R₀]
    (ψ : R₀ →+* R₀) (hψ : ψ = RingHom.id R₀) :
    CommRingCat.ofHom ψ = 𝟙 (CommRingCat.of R₀) :=
  hψ ▸ rfl

private lemma commRingCat_ofHom_eq_comp {R₁ R₂ R₃ : Type u}
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (ψ₁ : R₁ →+* R₂) (ψ₂ : R₂ →+* R₃) (ψ₁₂ : R₁ →+* R₃)
    (hψ : ψ₁₂ = ψ₂.comp ψ₁) :
    CommRingCat.ofHom ψ₁₂ = CommRingCat.ofHom ψ₁ ≫ CommRingCat.ofHom ψ₂ :=
  hψ ▸ rfl

private noncomputable def discMap {n m : ℕ} (h : n ≤ m) :
    TruncPoly (SubB.{u} m) m →+* TruncPoly (SubB.{u} n) n :=
  truncMap (subBIncl.{u} h) h

private lemma truncCoeff_discMap {n m k : ℕ} (h : n ≤ m) (hk : k ≤ n)
    (x : TruncPoly (SubB.{u} m) m) :
    truncCoeff k hk (discMap.{u} h x) = subBIncl.{u} h (truncCoeff k (hk.trans h) x) :=
  truncCoeff_truncMap (subBIncl.{u} h) h hk x

private noncomputable def discDiag : IdxCat.{u} ⥤ CommRingCat.{u} where
  obj j := CommRingCat.of (TruncPoly (SubB.{u} j.val) j.val)
  map f := CommRingCat.ofHom (discMap.{u} f.down.down)
  map_id j := commRingCat_ofHom_eq_id _
    (truncMap_eq_id j.val (subBIncl.{u} (le_refl j.val)) (fun _ => rfl))
  map_comp f g := commRingCat_ofHom_eq_comp _ _ _
    (truncMap_eq_comp f.down.down g.down.down
      (subBIncl.{u} f.down.down) (subBIncl.{u} g.down.down)
      (subBIncl.{u} (g.down.down.trans f.down.down)) (fun _ => rfl))

private noncomputable def psProjHom (n : ℕ) :
    PowerSeries BaseField.{u} →+* TruncPoly (SubB.{u} n) n :=
  (truncMap (subBConst.{u} n) (le_refl n)).comp (psTrunc BaseField.{u} n)

private lemma truncCoeff_psProjHom {n k : ℕ} (hk : k ≤ n) (g : PowerSeries BaseField.{u}) :
    truncCoeff k hk (psProjHom.{u} n g) = subBConst.{u} n (PowerSeries.coeff k g) :=
  (truncCoeff_truncMap (subBConst.{u} n) (le_refl n) hk (psTrunc BaseField.{u} n g)).trans
    (congrArg (subBConst.{u} n) (truncCoeff_psTrunc hk g))

private lemma subBConst_injective (n : ℕ) :
    Function.Injective (subBConst.{u} n) := fun c₁ c₂ h => by
  by_contra hne
  have h10 : (1 : SubB.{u} n) = 0 := by
    rw [← map_one (subBConst.{u} n), ← mul_inv_cancel₀ (sub_ne_zero.mpr hne),
      map_mul, map_sub, h, sub_self, zero_mul]
  have hval : (1 : subB.{u} 0) = 0 := Subtype.ext (congrArg SubB.val h10)
  have hev : evalZeroHom.{u} 1 = evalZeroHom.{u} 0 := congrArg evalZeroHom.{u} hval
  rw [map_one, map_zero] at hev
  exact one_ne_zero hev

private noncomputable def psCone : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u}) where
  pt := psAdmissible.{u}.obj
  π :=
    { app := fun j =>
        { hom := (psProjHom.{u} j.val :
            psAdmissible.{u}.obj.carrier →+*
              ((discDiag.{u} ⋙ discreteTopCommRing.{u}).obj j).carrier)
          continuous_hom :=
            (@continuous_ringHom_to_bot_iff (PowerSeries BaseField.{u})
              (TruncPoly (SubB.{u} j.val) j.val) _ _
              psTopRing.{u}.topSpace psTopRing.{u}.isTopRing (psProjHom.{u} j.val)).mpr
              (Filter.mem_of_superset
                (inducedTopCommRing_ker_mem_nhds
                  (fun m : ULift.{u} ℕ => psTrunc BaseField.{u} m.down) ⟨j.val⟩)
                fun f hf => by
                  have h0 : psTrunc BaseField.{u} j.val f = 0 := hf
                  change truncMap (subBConst.{u} j.val) (le_refl j.val)
                    (psTrunc BaseField.{u} j.val f) = 0
                  rw [h0, map_zero]) }
      naturality := fun {j₁ j₂} f => topCommRingHom_ext (RingHom.ext fun g =>
        show psProjHom.{u} j₂.val (g : PowerSeries BaseField.{u}) =
          discMap.{u} f.down.down (psProjHom.{u} j₁.val (g : PowerSeries BaseField.{u})) from
          truncPoly_ext fun _ hk =>
            (truncCoeff_psProjHom hk (g : PowerSeries BaseField.{u})).trans
              ((truncCoeff_discMap f.down.down hk _).trans
                (congrArg (subBIncl.{u} f.down.down)
                  (truncCoeff_psProjHom (hk.trans f.down.down)
                    (g : PowerSeries BaseField.{u})))).symm) }

private lemma subB_mem_bot_extract {x : AmbRing.{u}} (hx : ∀ n : ℕ, x ∈ subB.{u} n) :
    ∃! c : BaseField.{u}, algebraMap BaseField.{u} AmbRing.{u} c = x := by
  obtain ⟨c, rfl⟩ := mem_bot_of_forall_mem_subB hx
  exact ⟨c, rfl, fun _ hd => subBConst_injective 0 (subB_ext hd)⟩

private noncomputable def coneApp
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) (n : ℕ) :
    s.pt.carrier →+* TruncPoly (SubB.{u} n) n :=
  (s.π.app ⟨n⟩).hom

private lemma coneApp_w
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) {n m : ℕ} (h : n ≤ m)
    (r : s.pt.carrier) :
    discMap.{u} h (coneApp s m r) = coneApp s n r :=
  congrArg (fun f => (f.hom r : TruncPoly (SubB.{u} n) n)) (s.w (idxMor h))

private lemma psCone_coeff_mem
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) (r : s.pt.carrier) (k n : ℕ) :
    (truncCoeff k (le_refl k) (coneApp s k r)).val ∈ subB.{u} n := by
  by_cases hkn : k ≤ n
  · have hw := (truncCoeff_discMap hkn (le_refl k) (coneApp s n r)).symm.trans
      (congrArg (truncCoeff k (le_refl k)) (coneApp_w s hkn r))
    have heq : (truncCoeff k (le_refl k) (coneApp s k r)).val =
        (truncCoeff k hkn (coneApp s n r)).val := congrArg SubB.val hw.symm
    rw [heq]
    exact (truncCoeff k hkn (coneApp s n r)).prop
  · exact subB_antitone.{u} (le_of_not_ge hkn) (truncCoeff k (le_refl k) (coneApp s k r)).prop

private noncomputable def psConeCoeff
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) (r : s.pt.carrier) (k : ℕ) :
    BaseField.{u} :=
  (subB_mem_bot_extract (psCone_coeff_mem s r k)).choose

private lemma psConeCoeff_spec
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) (r : s.pt.carrier) (k : ℕ) :
    algebraMap BaseField.{u} AmbRing.{u} (psConeCoeff s r k) =
      (truncCoeff k (le_refl k) (coneApp s k r)).val :=
  (subB_mem_bot_extract (psCone_coeff_mem s r k)).choose_spec.1

private lemma psConeCoeff_eq
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) (r : s.pt.carrier)
    {k n : ℕ} (hk : k ≤ n) :
    subBConst.{u} n (psConeCoeff s r k) = truncCoeff k hk (coneApp s n r) :=
  subB_ext <| (psConeCoeff_spec s r k).trans <| congrArg SubB.val <|
    ((truncCoeff_discMap hk (le_refl k) (coneApp s n r)).symm.trans
      (congrArg (truncCoeff k (le_refl k)) (coneApp_w s hk r))).symm

private lemma psProjHom_mk_coneCoeff
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) (r : s.pt.carrier) (n : ℕ) :
    psProjHom.{u} n (PowerSeries.mk (psConeCoeff s r)) = coneApp s n r :=
  truncPoly_ext fun i hi =>
    (truncCoeff_psProjHom hi _).trans
      ((congrArg (subBConst.{u} n) (PowerSeries.coeff_mk i (psConeCoeff s r))).trans
        (psConeCoeff_eq s r hi))

private lemma psProjHom_eq_coeff {k : ℕ} {f g : PowerSeries BaseField.{u}}
    (h : psProjHom.{u} k f = psProjHom.{u} k g) :
    PowerSeries.coeff k f = PowerSeries.coeff k g :=
  subBConst_injective k <|
    (truncCoeff_psProjHom (le_refl k) f).symm.trans
      ((congrArg (truncCoeff k (le_refl k)) h).trans (truncCoeff_psProjHom (le_refl k) g))

private noncomputable def psConeLiftRing
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) :
    s.pt.carrier →+* PowerSeries BaseField.{u} where
  toFun r := PowerSeries.mk (psConeCoeff s r)
  map_zero' := PowerSeries.ext fun k => psProjHom_eq_coeff <|
    (psProjHom_mk_coneCoeff s 0 k).trans ((map_zero _).trans (map_zero _).symm)
  map_one' := PowerSeries.ext fun k => psProjHom_eq_coeff <|
    (psProjHom_mk_coneCoeff s 1 k).trans ((map_one _).trans (map_one _).symm)
  map_add' x y := PowerSeries.ext fun k => psProjHom_eq_coeff <|
    (psProjHom_mk_coneCoeff s (x + y) k).trans <|
      (map_add (coneApp s k) x y).trans <|
        (congrArg₂ (· + ·) (psProjHom_mk_coneCoeff s x k).symm
          (psProjHom_mk_coneCoeff s y k).symm).trans (map_add (psProjHom.{u} k) _ _).symm
  map_mul' x y := PowerSeries.ext fun k => psProjHom_eq_coeff <|
    (psProjHom_mk_coneCoeff s (x * y) k).trans <|
      (map_mul (coneApp s k) x y).trans <|
        (congrArg₂ (· * ·) (psProjHom_mk_coneCoeff s x k).symm
          (psProjHom_mk_coneCoeff s y k).symm).trans (map_mul (psProjHom.{u} k) _ _).symm

private noncomputable def psConeLift
    (s : Cone (discDiag.{u} ⋙ discreteTopCommRing.{u})) : s.pt ⟶ psCone.{u}.pt where
  hom := (psConeLiftRing s : s.pt.carrier →+* psCone.{u}.pt.carrier)
  continuous_hom := by
    refine (inducedTopCommRing_continuous_iff (R := s.pt)
      (φ := fun m : ULift.{u} ℕ => psTrunc BaseField.{u} m.down)
      (psConeLiftRing s)).mpr fun n => ?_
    let _ : TopologicalSpace s.pt.carrier := s.pt.topSpace
    have _ : IsTopologicalRing s.pt.carrier := s.pt.isTopRing
    have hcont : @Continuous s.pt.carrier (TruncPoly (SubB.{u} n.down) n.down)
        s.pt.topSpace ⊥ (coneApp s n.down) := (s.π.app ⟨n.down⟩).continuous_hom
    have hker : (RingHom.ker (coneApp s n.down) : Set s.pt.carrier) ∈
        nhds (0 : s.pt.carrier) :=
      (continuous_ringHom_to_bot_iff (coneApp s n.down)).mp hcont
    refine Filter.mem_of_superset hker fun r hr => ?_
    have hr0 : coneApp s n.down r = 0 := hr
    refine (psTrunc_zero_iff n.down (psConeLiftRing s r)).mpr fun k hk => ?_
    apply subBConst_injective n.down
    have hck : PowerSeries.coeff k (psConeLiftRing s r) = psConeCoeff s r k :=
      PowerSeries.coeff_mk k (psConeCoeff s r)
    rw [map_zero, hck, psConeCoeff_eq s r hk, hr0, map_zero]

private noncomputable def psConeIsLimit : IsLimit psCone.{u} where
  lift s := psConeLift s
  fac s j := topCommRingHom_ext (RingHom.ext fun r =>
    show psProjHom.{u} j.val (PowerSeries.mk (psConeCoeff s r)) = coneApp s j.val r from
      psProjHom_mk_coneCoeff s r j.val)
  uniq s m hm := topCommRingHom_ext (RingHom.ext fun r =>
    PowerSeries.ext fun k => psProjHom_eq_coeff
      (f := (m.hom r : PowerSeries BaseField.{u}))
      (g := PowerSeries.mk (psConeCoeff s r)) <|
      (congrArg (fun f => (f.hom r : TruncPoly (SubB.{u} k) k)) (hm ⟨k⟩)).trans
        (psProjHom_mk_coneCoeff s r k).symm)

/-! #### Compatible `ℙ¹_k`-cocone over `Spec(B_n[X]/(X^{n+1}))` and contradiction -/

private noncomputable instance truncPolySubBAlgebra (n : ℕ) :
    Algebra BaseField.{u} (TruncPoly (SubB.{u} n) n) :=
  RingHom.toAlgebra ((truncC (R := SubB.{u} n) n).comp (subBConst.{u} n))

private noncomputable def subBGenA (n : ℕ) : SubB.{u} n := ⟨genA.{u} n, genA_mem le_rfl⟩
private noncomputable def subBGenB (n : ℕ) : SubB.{u} n := ⟨genB.{u} n, genB_mem le_rfl⟩
private noncomputable def subBGenU (n : ℕ) : SubB.{u} n := ⟨genU.{u} n, genU_mem le_rfl⟩
private noncomputable def subBGenV (n : ℕ) : SubB.{u} n := ⟨genV.{u} n, genV_mem le_rfl⟩

private noncomputable def levelP1MorRaw (n : ℕ) :
    Spec (CommRingCat.of (TruncPoly (SubB.{u} n) n)) ⟶ p1Scheme BaseField.{u} :=
  specToP1 (K := BaseField.{u}) (R := TruncPoly (SubB.{u} n) n)
    (truncC n (subBGenA.{u} n))
    (truncC n (subBGenB.{u} n))
    (truncC n (subBGenU.{u} n))
    (truncC n (subBGenV.{u} n))
    (by
      rw [← map_mul, ← map_mul, ← map_add, ← map_one (truncC (R := SubB.{u} n) n)]
      exact congrArg (truncC n) (subB_ext (gen_bezout.{u} n)))

private noncomputable def levelP1Mor (n : ℕ) :
    Spec (discDiag.{u}.obj ⟨n⟩) ⟶ p1Scheme BaseField.{u} :=
  levelP1MorRaw.{u} n

private lemma levelP1Mor_natural {m n : ℕ} (h : n ≤ m) :
    Spec.map (discDiag.{u}.map (idxMor h)) ≫
      levelP1Mor.{u} m = levelP1Mor.{u} n := by
  let algHom : TruncPoly (SubB.{u} m) m →ₐ[BaseField.{u}] TruncPoly (SubB.{u} n) n :=
    { toRingHom := discMap.{u} h
      commutes' := fun c =>
        truncMap_truncC (subBIncl.{u} h) h (subBConst.{u} m c) }
  have hraw : Spec.map (CommRingCat.ofHom algHom.toRingHom) ≫ levelP1MorRaw.{u} m =
      levelP1MorRaw.{u} n :=
    specToP1_comp (K := BaseField.{u}) algHom
      (truncC m (subBGenA.{u} m)) (truncC m (subBGenB.{u} m))
      (truncC m (subBGenU.{u} m)) (truncC m (subBGenV.{u} m)) _
      (truncC n (subBGenA.{u} n)) (truncC n (subBGenB.{u} n))
      (truncC n (subBGenU.{u} n)) (truncC n (subBGenV.{u} n)) _
      (by
        change truncC n (subBGenA.{u} n) *
            truncMap (subBIncl.{u} h) h (truncC m (subBGenB.{u} m)) =
          truncC n (subBGenB.{u} n) *
            truncMap (subBIncl.{u} h) h (truncC m (subBGenA.{u} m))
        rw [truncMap_truncC, truncMap_truncC, ← map_mul, ← map_mul]
        exact congrArg (truncC n) (subB_ext (gen_prop.{u} n m)))
  exact hraw

private noncomputable def p1Cocone :
    Cocone (discDiag.{u}.op ⋙ specFormal spfFunctor.{u}) where
  pt := schemeToFormal.obj (p1Scheme BaseField.{u})
  ι :=
    { app := fun j =>
        (specToFormalIso (discDiag.{u}.obj j.unop)).inv ≫
          schemeToFormal.map (levelP1Mor.{u} j.unop.val)
      naturality := fun {_ _} f => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          Functor.comp_map, Functor.op_map]
        rw [← Category.assoc, ← specToFormalIso_natural (discDiag.{u}.map f.unop),
          Category.assoc, ← schemeToFormal.map_comp]
        exact congrArg ((specToFormalIso _).inv ≫ schemeToFormal.map ·)
          (levelP1Mor_natural f.unop.down.down) }

private noncomputable def truncEvalZero (R : Type u) [CommRing R] :
    TruncPoly R 0 →+* R :=
  Ideal.Quotient.lift (Ideal.span {Polynomial.X ^ 1})
    (Polynomial.eval₂RingHom (RingHom.id R) 0)
    (fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp only [pow_one, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, zero_mul])

private lemma truncEvalZero_truncC {R : Type u} [CommRing R] (r : R) :
    truncEvalZero R (truncC 0 r) = r :=
  Polynomial.eval₂_C (RingHom.id R) 0

private def subBToSub (n : ℕ) : SubB.{u} n →+* subB.{u} n where
  toFun x := ⟨x.val, x.prop⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma baseField_bot_isPrime : (⊥ : Ideal BaseField.{u}).IsPrime :=
  Ideal.isPrime_bot

private lemma p1MorZero_points_ne :
    ∃ x₀ x₁ : (Spec (discDiag.{u}.obj ⟨0⟩)).carrier,
      (levelP1Mor.{u} 0).base x₀ ≠ (levelP1Mor.{u} 0).base x₁ := by
  let p₀ : TruncPoly (SubB.{u} 0) 0 →+* BaseField.{u} :=
    evalZeroHom.{u}.comp ((subBToSub.{u} 0).comp (truncEvalZero (SubB.{u} 0)))
  let p₁ : TruncPoly (SubB.{u} 0) 0 →+* BaseField.{u} :=
    evalInfHom.{u}.comp ((subBToSub.{u} 0).comp (truncEvalZero (SubB.{u} 0)))
  let bp : PrimeSpectrum BaseField.{u} := ⟨⊥, baseField_bot_isPrime.{u}⟩
  let x₀' : PrimeSpectrum (TruncPoly (SubB.{u} 0) 0) := PrimeSpectrum.comap p₀ bp
  let x₁' : PrimeSpectrum (TruncPoly (SubB.{u} 0) 0) := PrimeSpectrum.comap p₁ bp
  have hne : (levelP1MorRaw.{u} 0).base x₀' ≠ (levelP1MorRaw.{u} 0).base x₁' :=
    specToP1_points_ne (K := BaseField.{u}) (R := TruncPoly (SubB.{u} 0) 0)
      (truncC 0 (subBGenA.{u} 0)) (truncC 0 (subBGenB.{u} 0))
      (truncC 0 (subBGenU.{u} 0)) (truncC 0 (subBGenV.{u} 0)) _ p₀ p₁
      ((congrArg (fun z => evalZeroHom.{u} (subBToSub.{u} 0 z))
        (truncEvalZero_truncC (subBGenB.{u} 0))).trans evalZeroHom_genB.{u})
      ((congrArg (fun z => evalInfHom.{u} (subBToSub.{u} 0 z))
        (truncEvalZero_truncC (subBGenA.{u} 0))).trans evalInfHom_genA.{u})
      ((congrArg (fun z => evalInfHom.{u} (subBToSub.{u} 0 z))
        (truncEvalZero_truncC (subBGenB.{u} 0))).trans evalInfHom_genB.{u})
  exact ⟨x₀', x₁', hne⟩

private lemma not_isColimit_psSpfCocone :
    ¬ Nonempty (IsColimit (spfCocone spfFunctor.{u} discDiag.{u}
        psAdmissible.{u} psCone.{u} rfl)) := by
  rintro ⟨hc⟩
  let desc : spfFunctor.{u}.obj (op psAdmissible.{u}) ⟶ p1Cocone.{u}.pt :=
    hc.desc p1Cocone.{u}
  let j₀ : (IdxCat.{u})ᵒᵖ := op ⟨0⟩
  have hfac : (spfCocone spfFunctor.{u} discDiag.{u} psAdmissible.{u} psCone.{u} rfl).ι.app j₀ ≫
      desc = p1Cocone.{u}.ι.app j₀ := hc.fac p1Cocone.{u} j₀
  have hfac' : (specToFormalIso (discDiag.{u}.obj ⟨0⟩)).hom ≫
      (spfCocone spfFunctor.{u} discDiag.{u} psAdmissible.{u} psCone.{u} rfl).ι.app j₀ ≫
      desc = schemeToFormal.map (levelP1Mor.{u} 0) :=
    (congrArg ((specToFormalIso (discDiag.{u}.obj ⟨0⟩)).hom ≫ ·) hfac).trans
      (Iso.hom_inv_id_assoc (specToFormalIso (discDiag.{u}.obj ⟨0⟩))
        (schemeToFormal.map (levelP1Mor.{u} 0)))
  obtain ⟨x₀, x₁, hne⟩ := p1MorZero_points_ne.{u}
  let ι₀ := (spfCocone spfFunctor.{u} discDiag.{u} psAdmissible.{u} psCone.{u} rfl).ι.app j₀
  let e₀ := (specToFormalIso (discDiag.{u}.obj ⟨0⟩)).hom
  have hsub : (ι₀.hom.toLRSHom.base (e₀.hom.toLRSHom.base x₀) : spfCarrier psAdmissible.{u}) =
      (ι₀.hom.toLRSHom.base (e₀.hom.toLRSHom.base x₁) : spfCarrier psAdmissible.{u}) :=
    @Subsingleton.elim (spfCarrier psAdmissible.{u}) spfCarrier_ps_subsingleton.{u} _ _
  have h0 := ConcreteCategory.congr_hom (congrArg (fun k => k.hom.toLRSHom.base) hfac') x₀
  have h1 := ConcreteCategory.congr_hom (congrArg (fun k => k.hom.toLRSHom.base) hfac') x₁
  exact hne (h0.symm.trans ((congrArg desc.hom.toLRSHom.base hsub).trans h1))

end Mo361964Proof

/-- Counterexample disproving MathOverflow 361964: the `(X)`-adic formal power series ring
`A = k[[X]]` over `k = ℚ` is the limit in `TopCommRing` of the cofiltered discrete
system `A_n = B_n[X]/(X^{n+1})` for Jouanolou-shifted Laurent subalgebras `B_n` with
intersection `k`, yet `Spf(A)` is not the colimit of `Spec(A_n)` in `FormalScheme`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361964.main) := fun hmain =>
  Mo361964Proof.not_isColimit_psSpfCocone
    (hmain Mo361964Proof.spfFunctor ⟨Mo361964Proof.spfAdjunction⟩
      Mo361964Proof.IdxCat Mo361964Proof.discDiag
      Mo361964Proof.psAdmissible Mo361964Proof.psCone rfl ⟨Mo361964Proof.psConeIsLimit⟩)
