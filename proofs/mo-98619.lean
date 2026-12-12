import OMAStatements.S_mo_98619
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Localization.Cardinality
open Cardinal Function
open scoped nonZeroDivisors

universe u v w

namespace Luroth

noncomputable section

private abbrev RF (F : Type u) (I : Type v) [Field F] :=
  FractionRing (MvPolynomial I F)

private def indet {F : Type u} {I : Type v} [Field F] (i : I) : RF F I :=
  algebraMap (MvPolynomial I F) (RF F I) (MvPolynomial.X i)

private theorem q0 {F : Type u} {I : Type v} [Field F] (i : I) :
    (indet i : RF F I) ≠ 0 :=
  by simpa only [indet, map_zero] using
    (IsFractionRing.injective (MvPolynomial I F) (RF F I)).ne
      (MvPolynomial.X_ne_zero (R := F) (s := i))

private theorem q1 {F : Type u} {I : Type v} [Field F] :
    Injective (indet (F := F) (I := I)) :=
  (IsFractionRing.injective (MvPolynomial I F) (RF F I)).comp MvPolynomial.X_injective

private def q2 {F : Type u} {I : Type v} {J : Type w} [Field F] (e : I ↪ J) :
    RF F I →+* RF F J :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial J F) (RF F J)).comp (MvPolynomial.rename e).toRingHom)
    ((IsFractionRing.injective (MvPolynomial J F) (RF F J)).comp
      (MvPolynomial.rename_injective e e.injective))

@[simp] private theorem q3 {F : Type u} {I : Type v} {J : Type w}
    [Field F] (e : I ↪ J) (p : MvPolynomial I F) :
    q2 e (algebraMap _ (RF F I) p) = algebraMap _ (RF F J) (MvPolynomial.rename e p) :=
  IsFractionRing.lift_algebraMap _ _

@[simp] private theorem q4 {F : Type u} {I : Type v} {J : Type w}
    [Field F] (e : I ↪ J) (i : I) :
    q2 e (indet i : RF F I) = (indet (e i) : RF F J) := by
  simp [indet]

private theorem q5 {F : Type u} {I : Type v} {J : Type v} {K : Type v}
    [Field F] (e : I ↪ J) (d : J ↪ K) :
    (q2 (F := F) d).comp (q2 e) = q2 (e.trans d) := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial I F)
  intro p
  simp [MvPolynomial.rename_rename, Function.Embedding.trans, Function.comp_def]

private theorem q6 {F : Type u} [Field F]
    (h : (⊥ : Subfield F) = ⊤) : Countable F := by
  have hsurj : Surjective (fun p : ℤ × ℤ => (p.1 : F) / (p.2 : F)) := by
    intro x
    have hx : x ∈ Subfield.closure (∅ : Set F) := by
      rw [Subfield.closure_empty, h]
      trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hx
    rw [Subring.closure_empty] at ha hb
    obtain ⟨m, rfl⟩ := Subring.mem_bot.mp ha
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hb
    exact ⟨(m, n), rfl⟩
  exact Function.Surjective.countable hsurj

private theorem q7 {F : Type u} {I : Type v} [Field F] [Countable F] [Infinite I] :
    #(RF F I) = lift.{u} #I := by
  rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max_lift]
  have hi : ℵ₀ ≤ lift.{u} #I := Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk I)
  have hf : lift.{v} #F ≤ ℵ₀ := by
    simpa using Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α := F))
  rw [sup_eq_right.mpr (hf.trans hi), sup_eq_left.mpr hi]

private def q8 (I : Type v) (J : Type w) : J ↪ I ⊕ J :=
  ⟨Sum.inr, Sum.inr_injective⟩

private def q9 {K : Type u} {I : Type v} [Field K] : K →+* RF K I :=
  (algebraMap (MvPolynomial I K) (RF K I)).comp MvPolynomial.C

private def qa {F : Type u} {I : Type v} {J : Type w} [Field F] :
    MvPolynomial (I ⊕ J) F →+* MvPolynomial I (RF F J) :=
  (MvPolynomial.map (algebraMap (MvPolynomial J F) (RF F J))).comp
    (MvPolynomial.sumAlgEquiv F I J).toRingEquiv.toRingHom

private theorem qb {F : Type u} {I : Type v} {J : Type w} [Field F] :
    Injective (qa (F := F) (I := I) (J := J)) :=
  (MvPolynomial.map_injective _ (IsFractionRing.injective _ _)).comp
    (MvPolynomial.sumAlgEquiv F I J).injective

private def qc {F : Type u} {I : Type v} {J : Type w} [Field F] :
    RF F (I ⊕ J) →+* RF (RF F J) I :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial I (RF F J)) (RF (RF F J) I)).comp qa)
    ((IsFractionRing.injective _ _).comp qb)

private theorem qd {F : Type u} {I : Type v} {J : Type w} [Field F]
    (p : MvPolynomial (I ⊕ J) F) :
    qc (algebraMap _ (RF F (I ⊕ J)) p) = algebraMap _ (RF (RF F J) I) (qa p) :=
  IsFractionRing.lift_algebraMap _ _

@[simp] private theorem qe {F : Type u} {I : Type v} {J : Type w} [Field F] (i : I) :
    qc (indet (Sum.inl i) : RF F (I ⊕ J)) = (indet i : RF (RF F J) I) := by
  simp [indet, qd, qa]

private theorem qf {F : Type u} {I : Type v} {J : Type w} [Field F] (a : RF F J) :
    qc (q2 (q8 I J) a) = (q9 a : RF (RF F J) I) := by
  suffices h : qc.comp (q2 (F := F) (q8 I J)) = q9 by
    exact DFunLike.congr_fun h a
  apply IsFractionRing.ringHom_ext (A := MvPolynomial J F)
  intro p
  simp only [RingHom.comp_apply, q3, qd]
  have eq : (qa (F := F) (I := I) (J := J)).comp
      (MvPolynomial.rename Sum.inr).toRingHom =
      MvPolynomial.C.comp (algebraMap (MvPolynomial J F) (RF F J)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [qa]
    · intro j
      simp [qa]
  exact congrArg (algebraMap (MvPolynomial I (RF F J)) (RF (RF F J) I))
    (DFunLike.congr_fun eq p)

private def qg {F : Type u} {I : Type v} {J : Type w} [Field F] :
    RF F (I ⊕ J) ≃+* RF (RF F J) I :=
  RingEquiv.ofBijective qc ⟨qc.injective, by
    intro z
    let range := (qc (F := F) (I := I) (J := J)).fieldRange
    change z ∈ range
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial I (RF F J)) z
    have all (r : MvPolynomial I (RF F J)) : algebraMap _ (RF (RF F J) I) r ∈ range := by
      induction r using MvPolynomial.induction_on with
      | C a =>
        exact ⟨q2 (q8 I J) a, qf a⟩
      | add p q hp hq =>
        simpa only [map_add] using range.add_mem hp hq
      | mul_X p i hp =>
        have hi : (indet i : RF (RF F J) I) ∈ range :=
          ⟨indet (Sum.inl i), qe i⟩
        simpa only [map_mul, indet] using range.mul_mem hp hi
    exact range.div_mem (all p) (all q)⟩

section InvertVariables

variable {K : Type u} {I : Type v} [Field K]

private abbrev qh (K : Type u) (I : Type v) [Field K] :
    Submonoid (MvPolynomial I K) :=
  Submonoid.closure (Set.range MvPolynomial.X)

private abbrev qi (K : Type u) (I : Type v) [Field K] :=
  Localization (qh K I)

private def qj (i : I) : (qi K I)ˣ :=
  (IsLocalization.map_units (M := qh K I) (qi K I)
    ⟨MvPolynomial.X i, Submonoid.subset_closure ⟨i, rfl⟩⟩).unit

@[simp] private theorem qk (i : I) :
    (qj (K := K) i : qi K I) = algebraMap (MvPolynomial I K) _ (MvPolynomial.X i) :=
  IsUnit.unit_spec _

private def ql : K →+* qi K I :=
  (algebraMap (MvPolynomial I K) (qi K I)).comp MvPolynomial.C

private def qm (c : I → Kˣ) (i : I) : (qi K I)ˣ :=
  Units.map (ql (K := K) (I := I)).toMonoidHom (c i) * (qj (K := K) i)⁻¹

private def qn (σ : K →+* K) (c : I → Kˣ) :
    MvPolynomial I K →+* qi K I :=
  MvPolynomial.eval₂Hom (ql.comp σ) fun i => qm c i

private def qo (σ : K →+* K) (c : I → Kˣ) :
    qi K I →+* qi K I :=
  IsLocalization.lift (M := qh K I) (g := qn σ c) (by
    rintro ⟨p, hp⟩
    induction hp using Submonoid.closure_induction with
    | mem p hp =>
      obtain ⟨i, rfl⟩ := hp
      simpa [qn] using (qm c i).isUnit
    | one => simp
    | mul p q _ _ hp hq => simpa only [map_mul] using hp.mul hq)

private theorem qp (σ : K →+* K) (c : I → Kˣ)
    (p : MvPolynomial I K) :
    qo σ c (algebraMap _ (qi K I) p) = qn σ c p :=
  IsLocalization.lift_eq _ _

private theorem qq (σ : K →+* K) (c : I → Kˣ) (a : K) :
    qo σ c (ql a) = ql (σ a) := by
  simp [ql, qp, qn]

private theorem qr (σ : K →+* K) (c : I → Kˣ) (i : I) :
    qo σ c (qj (K := K) i) * (qj (K := K) i : qi K I) =
      ql (c i : K) := by
  have h : qo σ c (qj (K := K) i) = (qm c i : qi K I) := by
    rw [qk, qp, qn, MvPolynomial.eval₂Hom_X']
  rw [h]
  change ((↑(qm c i * qj (K := K) i)) : qi K I) = _
  simp only [qm, mul_assoc, inv_mul_cancel, mul_one]
  rfl

private theorem qs (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) :
    Involutive (qo σ c) := by
  let f := qo σ c
  suffices eq : f.comp f = RingHom.id _ from fun z => DFunLike.congr_fun eq z
  apply IsLocalization.ringHom_ext (M := qh K I)
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (f (ql a)) = ql a
    rw [qq, qq, hσ]
  · intro i
    change f (f (algebraMap _ (qi K I) (MvPolynomial.X i))) = _
    rw [← qk (K := K) i]
    have he := congrArg f (qr σ c i)
    rw [map_mul, qq, hc] at he
    have hu : IsUnit (f (qj (K := K) i)) := (qj (K := K) i).isUnit.map f
    exact hu.mul_right_cancel (he.trans ((mul_comm _ _).trans (qr σ c i)).symm)

private theorem qt (m : qh K I) : (m : MvPolynomial I K) ≠ 0 := by
  rcases m with ⟨p, hp⟩
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    exact (MvPolynomial.X_ne_zero (R := K) (s := i))
  | one => exact (one_ne_zero : (1 : MvPolynomial I K) ≠ 0)
  | mul p q _ _ hp hq => exact mul_ne_zero hp hq

private def qu : qi K I →+* RF K I :=
  IsLocalization.lift (M := qh K I)
    (g := algebraMap (MvPolynomial I K) (RF K I))
    (fun m => IsUnit.mk0 _ (by
      simpa only [map_zero] using (IsFractionRing.injective _ (RF K I)).ne (qt m)))

private theorem qv (p : MvPolynomial I K) :
    qu (algebraMap _ (qi K I) p) = algebraMap _ (RF K I) p :=
  IsLocalization.lift_eq _ _

private theorem qw : Injective (qu (K := K) (I := I)) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (qh K I) qu).mpr
  intro x y
  rw [qv, qv]
  exact ⟨fun hxy => by simpa only [qv] using congrArg qu hxy,
    fun h => congrArg (algebraMap (MvPolynomial I K) (qi K I))
      ((IsFractionRing.injective _ (RF K I)) h)⟩

private theorem qx : Injective (algebraMap (MvPolynomial I K) (qi K I)) := by
  intro p q h
  apply IsFractionRing.injective _ (RF K I)
  simpa only [qv] using congrArg qu h

private def qy (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) : RF K I →+* RF K I :=
  IsFractionRing.lift
    (g := qu.comp ((qo σ c).comp (algebraMap (MvPolynomial I K) (qi K I))))
    (qw.comp ((qs σ hσ c hc).injective.comp
      qx))

private theorem qz (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) (a : K) :
    qy σ hσ c hc (q9 a) = (q9 (σ a) : RF K I) := by
  rw [show (q9 a : RF K I) = algebraMap (MvPolynomial I K) (RF K I) (MvPolynomial.C a) by rfl,
    qy, IsFractionRing.lift_algebraMap]
  change qu (qo σ c (ql a)) = _
  rw [qq]
  exact qv (MvPolynomial.C (σ a))

private theorem qA (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) (i : I) :
    qy σ hσ c hc (indet i : RF K I) * indet i = q9 (c i : K) := by
  simp only [indet, qy, IsFractionRing.lift_algebraMap]
  change qu (qo σ c (algebraMap _ (qi K I) (MvPolynomial.X i))) *
    algebraMap _ (RF K I) (MvPolynomial.X i) = _
  rw [← qv (MvPolynomial.X i), ← map_mul, ← qk (K := K) i,
    qr]
  exact qv (MvPolynomial.C (c i : K))

private theorem qB (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) :
    Involutive (qy σ hσ c hc) := by
  let f := qy σ hσ c hc
  suffices eq : f.comp f = RingHom.id _ from fun z => DFunLike.congr_fun eq z
  apply IsFractionRing.ringHom_ext (A := MvPolynomial I K)
  have extEq : (f.comp f).comp (algebraMap (MvPolynomial I K) (RF K I)) =
      (RingHom.id _).comp (algebraMap (MvPolynomial I K) (RF K I)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (f (q9 a)) = q9 a
      rw [qz, qz, hσ]
    · intro i
      change f (f (indet i)) = indet i
      have he := congrArg f (qA σ hσ c hc i)
      rw [map_mul, qz, hc] at he
      have hfi : f (indet i) ≠ 0 := by
        simpa only [map_zero] using f.injective.ne (q0 i)
      apply mul_right_cancel₀ hfi
      exact he.trans ((mul_comm _ _).trans (qA σ hσ c hc i)).symm
  exact DFunLike.congr_fun extEq

end InvertVariables
private structure qC (K : Type*) [Field K] where
  hom : K →+* K
  square : Function.Involutive hom

private def qC.fixed {K : Type*} [Field K] (σ : qC K) : Subfield K where
  carrier := {z | σ.hom z = z}
  zero_mem' := σ.hom.map_zero
  one_mem' := σ.hom.map_one
  add_mem' := by intro a b ha hb; change σ.hom a = a at ha; change σ.hom b = b at hb
                 change σ.hom (a + b) = a + b; rw [map_add, ha, hb]
  mul_mem' := by intro a b ha hb; change σ.hom a = a at ha; change σ.hom b = b at hb
                 change σ.hom (a * b) = a * b; rw [map_mul, ha, hb]
  neg_mem' := by intro a ha; change σ.hom a = a at ha
                 change σ.hom (-a) = -a; rw [map_neg, ha]
  inv_mem' := by intro a ha; change σ.hom a = a at ha
                 change σ.hom a⁻¹ = a⁻¹; rw [map_inv₀, ha]

private theorem qD {K : Type*} [Field K]
    (σ : qC K) (s : K) (hs : σ.hom s = 1 - s) (hn : s ≠ 1 - s)
    (z : K) :
    ∃ a ∈ σ.fixed, ∃ b ∈ σ.fixed,
      a ^ 2 + a * b - (s ^ 2 - s) * b ^ 2 = z * σ.hom z := by
  let b := (z - σ.hom z) / (s - σ.hom s)
  have hb : σ.hom b = b := by
    dsimp [b]
    rw [map_div₀, map_sub, map_sub, σ.square, σ.square, ← neg_sub z (σ.hom z),
      ← neg_sub s (σ.hom s), neg_div_neg_eq]
  let a := z - s * b
  have hdiff : s - σ.hom s ≠ 0 := sub_ne_zero.mpr (hs ▸ hn)
  have he : (s - σ.hom s) * b = z - σ.hom z := by
    dsimp [b]
    rw [mul_comm, div_mul_cancel₀ _ hdiff]
  have hza : a + s * b = z := by dsimp [a]; ring
  have hzb : a + σ.hom s * b = σ.hom z := by
    dsimp [a]
    linear_combination -he
  have ha : σ.hom a = a := by
    dsimp [a]
    rw [map_sub, map_mul, hb]
    dsimp [a] at hzb
    linear_combination -hzb
  refine ⟨a, ha, b, hb, ?_⟩
  calc
    _ = (a + s * b) * (a + σ.hom s * b) := by rw [hs]; ring
    _ = _ := by rw [hza, hzb]

private theorem qE {K : Type*} [Field K] (σ : qC K)
    (s : K) (hs : σ.hom s = 1 - s) (hn : s ≠ 1 - s)
    {r : K} (hr : r ∈ σ.fixed) : r ^ 2 - r ≠ s ^ 2 - s := by
  intro he
  have hz : (r - s) * (r - (1 - s)) = 0 := by linear_combination he
  change σ.hom r = r at hr
  rcases mul_eq_zero.mp hz with h | h
  · rw [sub_eq_zero.mp h, hs] at hr
    exact hn hr.symm
  · have hrs := sub_eq_zero.mp h
    rw [hrs, map_sub, map_one, hs] at hr
    exact hn (by linear_combination hr)

private def qF {F : Type u} {X : Type v} [Field F] :
    MvPolynomial (Option X) F →+* MvPolynomial (Option X) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun
    | none => 1 - MvPolynomial.X none
    | some x => MvPolynomial.X (some x))

private theorem qG {F : Type u} {X : Type v} [Field F] :
    Involutive (qF (F := F) (X := X)) := by
  suffices eq : (qF (F := F) (X := X)).comp qF = RingHom.id _ from
    fun z => DFunLike.congr_fun eq z
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [qF]
  · intro x
    cases x <;> simp [qF]

private def qH {F : Type u} {X : Type v} [Field F] :
    RF F (Option X) →+* RF F (Option X) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Option X) F) (RF F (Option X))).comp qF)
    ((IsFractionRing.injective _ _).comp qG.injective)

private theorem qI {F : Type u} {X : Type v} [Field F]
    (p : MvPolynomial (Option X) F) :
    qH (algebraMap _ (RF F (Option X)) p) =
      algebraMap _ (RF F (Option X)) (qF p) :=
  IsFractionRing.lift_algebraMap _ _

private def qJ {F : Type u} {X : Type v} [Field F] : qC (RF F (Option X)) :=
  ⟨qH, by
    suffices eq : (qH (F := F) (X := X)).comp qH = RingHom.id _ from
      fun z => DFunLike.congr_fun eq z
    apply IsFractionRing.ringHom_ext (A := MvPolynomial (Option X) F)
    intro q
    simp only [RingHom.comp_apply, RingHom.id_apply, qI]
    rw [show qF (qF q) = q from qG q]⟩

private theorem qK {F : Type u} {X : Type v} [Field F] :
    qJ.hom (indet none : RF F (Option X)) = 1 - indet none := by
  simp [qJ, indet, qI, qF]

private theorem qL {F : Type u} {X : Type v} [Field F] (x : X) :
    (indet (some x) : RF F (Option X)) ∈ qJ.fixed := by
  change qJ.hom (indet (some x) : RF F (Option X)) = _
  simp [qJ, indet, qI, qF]

private theorem qM {F : Type u} {X : Type v} [Field F] :
    (indet none : RF F (Option X)) ≠ 1 - indet none := by
  intro he
  have pe : (MvPolynomial.X none : MvPolynomial (Option X) F) = 1 - MvPolynomial.X none :=
    (IsFractionRing.injective _ (RF F (Option X))) (by simpa [indet] using he)
  have ev := congrArg (MvPolynomial.eval (fun _ : Option X => (0 : F))) pe
  simpa using ev

private def qN {K : Type*} {I : Type*} [Field K] (σ : qC K)
    (e : K ↪ I) (i : I) : Kˣ := by
  classical
  let z := Function.invFun e i
  exact if h : σ.hom z = z ∧ z ≠ 0 then Units.mk0 z h.2 else 1

private theorem qO {K : Type*} {I : Type*} [Field K] (σ : qC K)
    (e : K ↪ I) (i : I) :
    σ.hom (qN σ e i : K) = (qN σ e i : K) := by
  dsimp only [qN]
  split
  · rename_i h
    exact h.1
  · simp

private theorem qP {K : Type*} {I : Type*} [Field K] (σ : qC K)
    (e : K ↪ I) (b : K) (hb : b ∈ σ.fixed) (hn : b ≠ 0) :
    (qN σ e (e b) : K) = b := by
  change σ.hom b = b at hb
  simp [qN, Function.leftInverse_invFun e.injective b, hb, hn]

private def qQ {F : Type u} {I J : Type v} [Field F]
    (σ : qC (RF F J)) (e : RF F J ↪ I) : qC (RF F (I ⊕ J)) :=
  let equiv := qg (F := F) (I := I) (J := J)
  let f := qy σ.hom σ.square (qN σ e) (qO σ e)
  ⟨equiv.symm.toRingHom.comp (f.comp equiv.toRingHom), by
    intro z
    change equiv.symm (f (equiv (equiv.symm (f (equiv z))))) = z
    rw [equiv.apply_symm_apply, qB, equiv.symm_apply_apply]⟩

private theorem qR {F : Type u} {I J : Type v} [Field F]
    (σ : qC (RF F J)) (e : RF F J ↪ I) (z : RF F J) :
    (qQ σ e).hom (q2 (q8 I J) z) =
      q2 (q8 I J) (σ.hom z) := by
  apply (qg (F := F) (I := I) (J := J)).injective
  change qg (qg.symm (qy σ.hom σ.square (qN σ e) (qO σ e)
    (qg (q2 (q8 I J) z)))) = qg (q2 (q8 I J) (σ.hom z))
  rw [RingEquiv.apply_symm_apply]
  change qy σ.hom σ.square (qN σ e) (qO σ e)
    (qc (q2 (q8 I J) z)) = qc (q2 (q8 I J) (σ.hom z))
  rw [qf, qf, qz]

private theorem qS {F : Type u} {I J : Type v} [Field F]
    (σ : qC (RF F J)) (e : RF F J ↪ I) (b : RF F J) (hb : b ∈ σ.fixed) :
    ∃ z, z * (qQ σ e).hom z = q2 (q8 I J) b := by
  by_cases bz : b = 0
  · exact ⟨0, by simp [bz]⟩
  refine ⟨indet (Sum.inl (e b)), ?_⟩
  apply (qg (F := F) (I := I) (J := J)).injective
  rw [map_mul, mul_comm]
  change qg (qg.symm (qy σ.hom σ.square (qN σ e) (qO σ e)
    (qg (indet (Sum.inl (e b)))))) * qg (indet (Sum.inl (e b))) = _
  rw [RingEquiv.apply_symm_apply]
  change qy σ.hom σ.square (qN σ e) (qO σ e)
    (qc (indet (Sum.inl (e b)))) * qc (indet (Sum.inl (e b))) =
      qc (q2 (q8 I J) b)
  rw [qe, qA, qf, qP σ e b hb bz]

private abbrev Level (X : Type v) : ℕ → Type v
  | 0 => Option X
  | n + 1 => X ⊕ Level X n

private def qT {X : Type v} : (n : ℕ) → Level X n → Option (ℕ × X)
  | 0, none => none
  | 0, some x => some (0, x)
  | n + 1, Sum.inl x => some (n + 1, x)
  | n + 1, Sum.inr i => qT n i

private theorem qU {X : Type v} (n : ℕ) (i : Level X n) {k : ℕ} {x : X}
    (h : qT n i = some (k, x)) : k ≤ n := by
  induction n with
  | zero =>
    cases i with
    | none => simp [qT] at h
    | some y =>
      have he := congrArg Prod.fst (Option.some.inj h)
      exact le_of_eq he.symm
  | succ n ih =>
    cases i with
    | inl y =>
      have he := congrArg Prod.fst (Option.some.inj h)
      exact le_of_eq he.symm
    | inr j => exact (ih j h).step

private theorem qV {X : Type v} (n : ℕ) :
    Injective (qT (X := X) n) := by
  induction n with
  | zero =>
    intro a b h
    cases a <;> cases b <;> simp_all [qT]
  | succ n ih =>
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        have he := congrArg Prod.snd (Option.some.inj h)
        exact congrArg Sum.inl he
      | inr j =>
        exact (Nat.not_succ_le_self n (qU n j h.symm)).elim
    | inr i =>
      cases b with
      | inl y =>
        exact (Nat.not_succ_le_self n (qU n i h)).elim
      | inr j => exact congrArg Sum.inr (ih h)

private def qW (X : Type v) [Infinite X] : Option (ℕ × X) ≃ X := by
  apply Classical.choice
  apply Cardinal.eq.mp
  have hp : #(ℕ × X) = #X := by
    simp [Cardinal.mk_prod, Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk X)]
  rw [Cardinal.mk_option, hp, Cardinal.add_one_eq (Cardinal.aleph0_le_mk X)]

private def qX (X : Type v) [Infinite X] (n : ℕ) : Level X n ↪ X :=
  (⟨qT n, qV n⟩ : Level X n ↪ Option (ℕ × X)).trans
    (qW X).toEmbedding

private def qY (F : Type u) (X : Type v) [Field F] [Infinite X] (n : ℕ) :
    RF F (Level X n) →+* RF F X :=
  q2 (qX X n)

private theorem qZ (F : Type u) (X : Type v) [Field F] [Infinite X] (n : ℕ)
    (a : RF F (Level X n)) :
    qY F X (n + 1) (q2 (q8 X (Level X n)) a) = qY F X n a := by
  have eq : (q8 X (Level X n)).trans (qX X (n + 1)) =
      qX X n := by
    ext i
    rfl
  exact DFunLike.congr_fun (by simp only [qY, q5, eq] :
    (qY F X (n + 1)).comp (q2 (q8 X (Level X n))) = qY F X n) a

private def z0 (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] (n : ℕ) :
    RF F (Level X n) ↪ X := by
  apply Classical.choice
  apply Cardinal.lift_mk_le'.mp
  have le : #(RF F (Level X n)) ≤ lift.{u} #X :=
    (Cardinal.mk_le_of_injective (qY F X n).injective).trans_eq q7
  simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{v}.mpr le

private def z1 (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    (n : ℕ) → qC (RF F (Level X n))
  | 0 => qJ
  | n + 1 => qQ (z1 F X n) (z0 F X n)

private def z2 (X : Type v) : (n : ℕ) → Level X n
  | 0 => none
  | n + 1 => Sum.inr (z2 X n)

private def sAt (F : Type u) (X : Type v) [Field F] (n : ℕ) : RF F (Level X n) :=
  indet (z2 X n)

private theorem z3 (F : Type u) (X : Type v) [Field F] (n : ℕ) :
    q2 (q8 X (Level X n)) (sAt F X n) = sAt F X (n + 1) := by
  simp [sAt, z2, q8]

private theorem z4 (F : Type u) (X : Type v) [Field F] [Infinite X] (n : ℕ) :
    qY F X n (sAt F X n) = qY F X 0 (sAt F X 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← z3, qZ, ih]

private theorem z5 (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] (n : ℕ) :
    (z1 F X n).hom (sAt F X n) = 1 - sAt F X n := by
  induction n with
  | zero => exact qK
  | succ n ih =>
    rw [← z3]
    change (qQ (z1 F X n) (z0 F X n)).hom
      (q2 (q8 X (Level X n)) (sAt F X n)) = _
    rw [qR, ih, map_sub, map_one]

private theorem z6 (F : Type u) (X : Type v) [Field F] (n : ℕ) :
    sAt F X n ≠ 1 - sAt F X n := by
  induction n with
  | zero => exact qM
  | succ n ih =>
    intro h
    apply ih
    apply (q2 (F := F) (q8 X (Level X n))).injective
    simpa only [map_sub, map_one, z3] using h

private def z7 (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X]
    (n : ℕ) : Subfield (RF F X) :=
  (z1 F X n).fixed.map (qY F X n)

private theorem z8 (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    Monotone (z7 F X) := by
  apply monotone_nat_of_le_succ
  intro n a ha
  obtain ⟨b, hb, rfl⟩ := Subfield.mem_map.mp ha
  apply Subfield.mem_map.mpr
  refine ⟨q2 (q8 X (Level X n)) b, ?_, qZ F X n b⟩
  change (z1 F X n).hom b = b at hb
  change (qQ (z1 F X n) (z0 F X n)).hom _ = _
  rw [qR, hb]

private def z9 (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    Subfield (RF F X) :=
  ⨆ n, z7 F X n

private theorem za {F : Type u} {X : Type v} [Field F] [Countable F]
    [Infinite X] {b : RF F X} :
    b ∈ z9 F X ↔ ∃ n, b ∈ z7 F X n :=
  Subfield.mem_iSup_of_directed (z8 F X).directed_le

private theorem zb (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    #(z9 F X) = lift.{u} #X := by
  apply le_antisymm
  · exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq q7
  · let f : X → z9 F X := fun x =>
      ⟨qY F X 0 (indet (some x)),
        za.mpr ⟨0, Subfield.mem_map.mpr ⟨_, qL x, rfl⟩⟩⟩
    have inj : Injective f := fun x y h =>
      Option.some.inj (q1 ((qY F X 0).injective (congrArg Subtype.val h)))
    apply Cardinal.lift_le.{v}.mp
    simpa only [Cardinal.lift_lift] using Cardinal.lift_mk_le_lift_mk_of_injective inj

private def zc (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    z9 F X :=
  ⟨qY F X 0 (sAt F X 0 ^ 2 - sAt F X 0), za.mpr
    ⟨0, Subfield.mem_map.mpr ⟨_, by
      change (z1 F X 0).hom (_ ^ 2 - _) = _
      rw [map_sub, map_pow, z5]
      ring, rfl⟩⟩⟩

private theorem zd (F : Type u) (X : Type v) [Field F] [Countable F]
    [Infinite X] (n : ℕ) :
    qY F X n (sAt F X n ^ 2 - sAt F X n) = ↑(zc F X) := by
  simp only [zc, map_pow, map_sub, z4]

private theorem ze (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X]
    (r : z9 F X) : r ^ 2 - r ≠ zc F X := by
  intro eq
  obtain ⟨n, hn⟩ := za.mp r.property
  obtain ⟨a, ha, ea⟩ := Subfield.mem_map.mp hn
  apply qE (z1 F X n) (sAt F X n) (z5 F X n) (z6 F X n) ha
  apply (qY F X n).injective
  rw [map_sub, map_pow, ea, zd]
  exact congrArg Subtype.val eq

private theorem zf (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X]
    (r : z9 F X) :
    ∃ a b : z9 F X, a ^ 2 + a * b - zc F X * b ^ 2 = r := by
  obtain ⟨n, hn⟩ := za.mp r.property
  obtain ⟨c, hc, ec⟩ := Subfield.mem_map.mp hn
  obtain ⟨z, hz⟩ := qS (z1 F X n) (z0 F X n) c hc
  obtain ⟨a, ha, b, hb, he⟩ :=
    qD (z1 F X (n + 1)) (sAt F X (n + 1))
      (z5 F X (n + 1)) (z6 F X (n + 1)) z
  change z * (z1 F X (n + 1)).hom z = q2 (q8 X (Level X n)) c at hz
  rw [hz] at he
  let f := qY F X (n + 1)
  refine ⟨⟨f a, za.mpr ⟨_, Subfield.mem_map.mpr ⟨a, ha, rfl⟩⟩⟩,
    ⟨f b, za.mpr ⟨_, Subfield.mem_map.mpr ⟨b, hb, rfl⟩⟩⟩, ?_⟩
  apply Subtype.ext
  have he' := congrArg f he
  change f a ^ 2 + f a * f b - (zc F X : RF F X) * f b ^ 2 = (r : RF F X)
  rw [← zd F X (n + 1), ← ec, ← qZ F X n c]
  simpa only [f, map_add, map_sub, map_mul, map_pow] using he'
section RationalObstruction

private def zg {K : Type u} {L : Type v} [Field K] [Field L] (f : K →+* L) :
    RatFunc K →+* RatFunc L :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial L) (RatFunc L)).comp (Polynomial.mapRingHom f))
    ((IsFractionRing.injective _ _).comp (Polynomial.map_injective f f.injective))

@[simp] private theorem zh {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (p : Polynomial K) :
    zg f (algebraMap _ (RatFunc K) p) = algebraMap _ (RatFunc L) (p.map f) :=
  IsFractionRing.lift_algebraMap _ _

@[simp] private theorem zi {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) : zg f RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_X, zh, Polynomial.map_X]

@[simp] private theorem zj {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (a : K) : zg f (RatFunc.C a) = RatFunc.C (f a) := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, zh, Polynomial.map_C]

private theorem zk {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (z : RatFunc K) (hz : z ≠ 0) :
    (zg f z).intDegree = z.intDegree := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (Polynomial K) z
  have hp : algebraMap (Polynomial K) (RatFunc K) p ≠ 0 := fun h => hz (by simp [h])
  have hq' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := RatFunc K) hq
  have hp' : zg f (algebraMap _ (RatFunc K) p) ≠ 0 := by
    simpa only [map_zero] using (zg f).injective.ne hp
  have hq'' : zg f (algebraMap _ (RatFunc K) q) ≠ 0 := by
    simpa only [map_zero] using (zg f).injective.ne hq'
  rw [map_div₀, RatFunc.intDegree_div hp' hq'', RatFunc.intDegree_div hp hq']
  simp only [zh, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_map_eq_of_injective f.injective]

private theorem zl {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (σ : L →+* L) (h : ∀ a, σ (f a) = f a) (z : RatFunc K) :
    zg σ (zg f z) = zg f z := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (Polynomial K) z
  have eq : σ.comp f = f := RingHom.ext h
  simp only [map_div₀, zh, Polynomial.map_map, eq]

private theorem zm {K : Type u} [Field K] (t : K) (ht : ∀ r : K, r ^ 2 - r ≠ t)
    (a b : RatFunc K) :
    a ^ 2 + a * b - RatFunc.C t * b ^ 2 ≠ RatFunc.X := by
  intro eq
  let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C t
  have dp : p.natDegree = 2 := by
    change (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C t : Polynomial K).natDegree = 2
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp
  have ip : Irreducible p := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [dp])
    intro r hr
    apply ht r
    have h : r ^ 2 - r - t = 0 := by simpa [Polynomial.IsRoot, p] using hr
    exact sub_eq_zero.mp h
  letI : Fact (Irreducible p) := ⟨ip⟩
  let L := AdjoinRoot p
  let f : K →+* L := AdjoinRoot.of p
  let s : L := AdjoinRoot.root p
  have hs : s ^ 2 - s = f t := by
    apply sub_eq_zero.mp
    simpa [p, f, s] using AdjoinRoot.eval₂_root p
  let σ : L →+* L := AdjoinRoot.lift f (1 - s) (by
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    linear_combination hs)
  have hσf (r : K) : σ (f r) = f r := AdjoinRoot.lift_of _
  have hσs : σ s = 1 - s := AdjoinRoot.lift_root _
  let a' := zg f a
  let b' := zg f b
  let z := a' + RatFunc.C s * b'
  have hzσ : zg σ z = a' + RatFunc.C (1 - s) * b' := by
    simp only [z, map_add, map_mul, zj, hσs, a', b', zl f σ hσf]
  have hprod : z * zg σ z = RatFunc.X := by
    rw [hzσ]
    calc
      z * (a' + RatFunc.C (1 - s) * b') =
          a' ^ 2 + a' * b' - (RatFunc.C s ^ 2 - RatFunc.C s) * b' ^ 2 := by
        simp only [z, map_sub, map_one]
        ring
      _ = RatFunc.X := by
        rw [← map_pow (RatFunc.C : L →+* RatFunc L), ← map_sub (RatFunc.C : L →+* RatFunc L), hs]
        simpa only [a', b', map_sub, map_add, map_pow, map_mul, zj, zi]
          using congrArg (zg f) eq
  have hz : z ≠ 0 := by
    intro h
    exact RatFunc.X_ne_zero (by simpa [h] using hprod.symm)
  have he := congrArg RatFunc.intDegree hprod
  have hz' : zg σ z ≠ 0 := by simpa only [map_zero] using (zg σ).injective.ne hz
  rw [RatFunc.intDegree_mul hz hz', zk σ z hz,
    RatFunc.intDegree_X] at he
  omega

private abbrev zn (X : Type v) (i : X) := { j : X // j ≠ i }

private def zo {F : Type u} {X : Type v} [Field F] (i : X) :
    MvPolynomial X F →+* Polynomial (RF F (zn X i)) := by
  classical
  exact (Polynomial.mapRingHom (algebraMap (MvPolynomial (zn X i) F)
    (RF F (zn X i)))).comp
    ((MvPolynomial.optionEquivLeft F (zn X i)).toRingEquiv.toRingHom.comp
      (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm).toRingHom)

private theorem zp {F : Type u} {X : Type v} [Field F] (i : X) :
    Injective (zo (F := F) i) := by
  classical
  exact (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
    ((MvPolynomial.optionEquivLeft F (zn X i)).injective.comp
      (MvPolynomial.rename_injective _ (Equiv.optionSubtypeNe i).symm.injective))

private def zq {F : Type u} {X : Type v} [Field F] (i : X) :
    RF F X →+* RatFunc (RF F (zn X i)) :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial (RF F (zn X i))) (RatFunc (RF F (zn X i)))).comp (zo i))
    ((IsFractionRing.injective _ _).comp (zp i))

private theorem zr {F : Type u} {X : Type v} [Field F] (i : X)
    (p : MvPolynomial X F) :
    zq i (algebraMap _ (RF F X) p) =
      algebraMap _ (RatFunc (RF F (zn X i))) (zo i p) :=
  IsFractionRing.lift_algebraMap _ _

private theorem zs {F : Type u} {X : Type v} [Field F] (i : X) :
    zq i (indet i : RF F X) = RatFunc.X := by
  classical
  simp [indet, zr, zo]

private theorem zt {F : Type u} {X : Type v} {Y : Type w} [Field F]
    (i : X) (e : Y → zn X i) (p : MvPolynomial Y F) :
    zo i (MvPolynomial.rename (fun j => (e j).val) p) =
      Polynomial.C (algebraMap _ (RF F (zn X i)) (MvPolynomial.rename e p)) := by
  classical
  suffices eq : (zo (F := F) i).comp (MvPolynomial.rename (fun j => (e j).val)).toRingHom =
      (Polynomial.C.comp (algebraMap (MvPolynomial (zn X i) F) (RF F (zn X i)))).comp
        (MvPolynomial.rename e).toRingHom from DFunLike.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [zo]
  · intro j
    simp [zo, (e j).property]

private theorem zu {F : Type u} {X : Type v} [Field F] [Infinite X]
    (t : RF F X) (hn : ∀ z : RF F X, z ^ 2 - z ≠ t)
    (hall : ∀ z : RF F X, ∃ a b : RF F X, a ^ 2 + a * b - t * b ^ 2 = z) :
    False := by
  classical
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial X F) t
  obtain ⟨S, p', q', rfl, rfl⟩ := MvPolynomial.exists_finset_rename₂ p q
  obtain ⟨i, hi⟩ := S.exists_notMem
  let e : S → zn X i := fun j => ⟨j, fun h => hi (h ▸ j.property)⟩
  let t' : RF F (zn X i) :=
    algebraMap _ _ (MvPolynomial.rename e p') / algebraMap _ _ (MvPolynomial.rename e q')
  have ht : zq i
      (algebraMap _ (RF F X) (MvPolynomial.rename Subtype.val p') /
        algebraMap _ (RF F X) (MvPolynomial.rename Subtype.val q')) = RatFunc.C t' := by
    rw [map_div₀, zr, zr]
    have hp := zt i e p'
    have hq := zt i e q'
    change zo i (MvPolynomial.rename Subtype.val p') = _ at hp
    change zo i (MvPolynomial.rename Subtype.val q') = _ at hq
    simp only [hp, hq, RatFunc.algebraMap_C, t', map_div₀]
  have hnt : ∀ z : RF F (zn X i), z ^ 2 - z ≠ t' := by
    intro z hz
    let inc : zn X i ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    apply hn (q2 inc z)
    rw [← map_pow, ← map_sub, hz]
    simp [t', inc, MvPolynomial.rename_rename, Function.comp_def] <;> rfl
  obtain ⟨a, b, eq⟩ := hall (indet i)
  apply zm t' hnt (zq i a) (zq i b)
  simpa only [map_sub, map_add, map_mul, map_pow, ht, zs]
    using congrArg (zq i) eq

end RationalObstruction
end

end Luroth

theorem OMA.solution : type_of% @OMA.S_mo_98619.main := by
  intro F _ hp X hX
  letI : Countable F := Luroth.q6 hp
  letI : Uncountable X := hX
  refine ⟨Luroth.z9 F X, Luroth.zb F X, ?_⟩
  rintro ⟨e⟩
  let t := Luroth.zc F X
  refine Luroth.zu (e t) ?_ ?_
  · intro z hz
    obtain ⟨r, rfl⟩ := e.surjective z
    apply Luroth.ze F X r
    apply e.toRingHom.injective
    change e.toRingHom (r ^ 2 - r) = e.toRingHom t
    rw [map_sub, map_pow]
    exact hz
  · intro z
    obtain ⟨r, rfl⟩ := e.surjective z
    obtain ⟨a, b, he⟩ := Luroth.zf F X r
    refine ⟨e a, e b, ?_⟩
    change e.toRingHom a ^ 2 + e.toRingHom a * e.toRingHom b -
      e.toRingHom (Luroth.zc F X) * e.toRingHom b ^ 2 = e.toRingHom r
    simpa only [map_sub, map_add, map_mul, map_pow] using congrArg e.toRingHom he
